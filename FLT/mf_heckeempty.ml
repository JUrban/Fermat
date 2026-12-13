(* ========================================================================= *)
(* The full Hecke ring of weight 2 as gamma0_hecke_algebra N {}, with        *)
(* heckeops N, hecke l 2 and uop q 2. The only needs line is                 *)
(* FLT/mf_heckeintegral.ml, whose closure has FLT/mf_heckealg.ml.            *)
(*                                                                           *)
(*   The family gamma0_hecke_algebra_ops N S rule by rule                    *)
(*   (GAMMA0_HECKE_ALGEBRA_OPS_ID, _HECKE, _UOP, _SUB, _COMPOSE): its        *)
(*   operators depend only on the values on the upper half plane             *)
(*   (GAMMA0_HECKE_ALGEBRA_OPS_UHP_EQ), and it is closed under 0, sums and   *)
(*   the multiples by Cx(&m) (GAMMA0_HECKE_ALGEBRA_OPS_ZERO, _ADD, _NMUL).   *)
(*                                                                           *)
(*   T_n (GAMMA0_HECKE_ALGEBRA_OPS_HECKE_ALL, through INDUCT_COPRIME_STRONG: *)
(*   T_a T_b = T_(ab) for coprime a and b, and T_(l^(r+2)) = T_l             *)
(*   T_(l^(r+1)) - l T_(l^r), as in GAMMA0_HECKE_ALGEBRA_OPS_HECKE_POWER)    *)
(*   and U_d (GAMMA0_HECKE_ALGEBRA_OPS_UOP_ALL: U_1 = 1 (UOP_1_HECKEEMPTY)   *)
(*   and U_(q d) = U_q U_d) lie in the family for S = {} on S_2 x the upper  *)
(*   half plane, and so does every operator of heckeops N                    *)
(*   (GAMMA0_HECKEOPS_IN_ALGEBRA_OPS). Hence gamma0_hecke_ring N =           *)
(*   gamma0_hecke_algebra N {} (GAMMA0_HECKE_RING_ALGEBRA_EMPTY).            *)
(*                                                                           *)
(*   GAMMA0_HECKE_ALGEBRA_OPS_QCOEFF (from GAMMA0_HECKEOPS_QCOEFF): a(n) of  *)
(*   a cusp form of weight 2 on Gamma0(N) is a(1) of its image under a       *)
(*   member of the family for S = {}; at a prime level p this is             *)
(*   GAMMA0_HECKE_ALGEBRA_OPS_QCOEFF_PRIME, and                              *)
(*   GAMMA0_HECKE_ALGEBRA_QCOEFF_EMPTY gives the same for the elements of    *)
(*   the ring gamma0_hecke_algebra N {}.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 18 theorems of this file are kept.  *)

needs "FLT/mf_heckeintegral.ml";;

(* ------------------------------------------------------------------------- *)
(* The generating family of gamma0_hecke_algebra N S: its rules one at a     *)
(* time, the inclusion in heckeops N, values on the upper half plane, 0,     *)
(* sums and multiples.                                                       *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_OPS_ID = prove
 (`!N S. gamma0_hecke_algebra_ops N S (\f:complex->complex. f)`,
  REWRITE_TAC[gamma0_hecke_algebra_ops_RULES]);;

let GAMMA0_HECKE_ALGEBRA_OPS_HECKE = prove
 (`!N S l. prime l /\ ~(l divides N) /\ ~(l IN S)
             ==> gamma0_hecke_algebra_ops N S (hecke l 2)`,
  REWRITE_TAC[gamma0_hecke_algebra_ops_RULES]);;

let GAMMA0_HECKE_ALGEBRA_OPS_UOP = prove
 (`!N S q. prime q /\ q divides N /\ ~(q IN S)
             ==> gamma0_hecke_algebra_ops N S (uop q 2)`,
  REWRITE_TAC[gamma0_hecke_algebra_ops_RULES]);;

let GAMMA0_HECKE_ALGEBRA_OPS_SUB = prove
 (`!N S s1 s2.
        gamma0_hecke_algebra_ops N S s1 /\
        gamma0_hecke_algebra_ops N S s2
        ==> gamma0_hecke_algebra_ops N S (\f z. s1 f z - s2 f z)`,
  REWRITE_TAC[gamma0_hecke_algebra_ops_RULES]);;

let GAMMA0_HECKE_ALGEBRA_OPS_COMPOSE = prove
 (`!N S s1 s2.
        gamma0_hecke_algebra_ops N S s1 /\
        gamma0_hecke_algebra_ops N S s2
        ==> gamma0_hecke_algebra_ops N S (\f. s1 (s2 f))`,
  REWRITE_TAC[gamma0_hecke_algebra_ops_RULES]);;

let GAMMA0_HECKE_ALGEBRA_OPS_UHP_EQ = prove
 (`!N S s. gamma0_hecke_algebra_ops N S s
             ==> !f g z. (!w. w IN upper_halfplane ==> f w = g w) /\
                 z IN upper_halfplane
                         ==> s f z = s g z`,
  MESON_TAC[GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS; HECKEOPS_UHP_EQ]);;

let GAMMA0_HECKE_ALGEBRA_OPS_ZERO = prove
 (`!N S. gamma0_hecke_algebra_ops N S (\f z. Cx(&0))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`N:num`; `S:num->bool`; `\f:complex->complex. f`;
                 `\f:complex->complex. f`] GAMMA0_HECKE_ALGEBRA_OPS_SUB) THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_ID; COMPLEX_SUB_REFL]);;

let GAMMA0_HECKE_ALGEBRA_OPS_ADD = prove
 (`!N S s1 s2.
        gamma0_hecke_algebra_ops N S s1 /\
        gamma0_hecke_algebra_ops N S s2
        ==> gamma0_hecke_algebra_ops N S (\f z. s1 f z + s2 f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `gamma0_hecke_algebra_ops N S
      (\f z. Cx(&0) - (s2:(complex->complex)->complex->complex) f z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `S:num->bool`;
                   `\f:complex->complex. \z:complex. Cx(&0)`;
                   `s2:(complex->complex)->complex->complex`]
      GAMMA0_HECKE_ALGEBRA_OPS_SUB) THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `S:num->bool`;
                 `s1:(complex->complex)->complex->complex`;
                 `\f z. Cx(&0) -
                        (s2:(complex->complex)->complex->complex) f z`]
    GAMMA0_HECKE_ALGEBRA_OPS_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_SUB_LZERO; COMPLEX_SUB_RNEG]);;

let GAMMA0_HECKE_ALGEBRA_OPS_NMUL = prove
 (`!N S s.
        gamma0_hecke_algebra_ops N S s
        ==> !m. gamma0_hecke_algebra_ops N S (\f z. Cx(&m) * s f z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LZERO; GAMMA0_HECKE_ALGEBRA_OPS_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\f z. Cx(&(SUC m)) * (s:(complex->complex)->complex->complex) f z) =
    (\f z. (\f z. Cx(&m) * s f z) f z + s f z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_ADD THEN ASM_REWRITE_TAC[]]);;

let UOP_1_HECKEEMPTY = prove
 (`!k f z. uop 1 k f z = f z`,
  SUBGOAL_THEN `upmats 1 = {ring_matrix_1 integer_ring}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UPMATS; IN_SING; INTEGER_MATRIX_1_MAT2;
                ARITH_RULE `b < 1 <=> b = 0`; UNWIND_THM2] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[uop; VSUM_SING; SLASH_ID; COMPLEX_POW_ONE;
                    COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Every T_n with (n,N) = 1 and every U_d with d | N is, on S_k x the upper  *)
(* half plane, an element of the family for S = {} (weight 2).               *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_OPS_HECKE_POWER = prove
 (`!N p. prime p /\ ~(p divides N)
           ==> !r. ?s. gamma0_hecke_algebra_ops N {} s /\
                       !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                           z IN upper_halfplane
                             ==> hecke (p EXP r) 2 f z = s f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!r. (?s. gamma0_hecke_algebra_ops N {} s /\
             !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                 z IN upper_halfplane
                   ==> hecke (p EXP r) 2 f z = s f z) /\
        (?s. gamma0_hecke_algebra_ops N {} s /\
             !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                 z IN upper_halfplane
                   ==> hecke (p EXP (r + 1)) 2 f z = s f z)`
  (fun th -> GEN_TAC THEN ACCEPT_TAC(CONJUNCT1(SPEC `r:num` th))) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1] THEN CONJ_TAC THENL
     [EXISTS_TAC `\f:complex->complex. f` THEN
      REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_ID; HECKE_1];
      EXISTS_TAC `hecke p 2` THEN
      ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_OPS_HECKE; NOT_IN_EMPTY]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s0:(complex->complex)->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e0")))
    (X_CHOOSE_THEN `s1:(complex->complex)->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1")))) THEN
  REWRITE_TAC[ADD1] THEN CONJ_TAC THENL
   [EXISTS_TAC `s1:(complex->complex)->complex->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\f z. hecke p 2 ((s1:(complex->complex)->complex->complex) f) z -
          Cx(&(p EXP (2 - 1))) *
          (s0:(complex->complex)->complex->complex) f z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_SUB THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_COMPOSE THEN
      ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_OPS_HECKE; NOT_IN_EMPTY];
      MATCH_ACCEPT_TAC(MATCH_MP GAMMA0_HECKE_ALGEBRA_OPS_NMUL
        (ASSUME `gamma0_hecke_algebra_ops N {}
                   (s0:(complex->complex)->complex->complex)`))];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
  STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `r + 1`; `2`; `f:complex->complex`]
    HECKE_PRIME_POWER_GAMMA0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[ADD_SUB] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `hecke p 2 ((s1:(complex->complex)->complex->complex) f) z =
    hecke p 2 (hecke (p EXP (r + 1)) 2 f) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HECKE_UHP_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "e1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:(complex->complex)->complex->complex) f z = hecke (p EXP r) 2 f z`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "e0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_POW; CX_POW] THEN
  SPEC_TAC(`Cx(&p) pow (2 - 1)`,`c:complex`) THEN CONV_TAC COMPLEX_RING);;

let GAMMA0_HECKE_ALGEBRA_OPS_HECKE_ALL = prove
 (`!N n. ~(n = 0) /\ coprime(n,N)
           ==> ?s. gamma0_hecke_algebra_ops N {} s /\
                   !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                       z IN upper_halfplane
                         ==> hecke n 2 f z = s f z`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `n = 1` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `\f:complex->complex. f` THEN
    REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_ID; HECKE_1];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `1 < n` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN REWRITE_TAC[COPRIME_LMUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a")
       (LABEL_TAC "b"))))) THEN
    STRIP_TAC THEN
    REMOVE_THEN "a" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sa:(complex->complex)->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ha"))) THEN
    REMOVE_THEN "b" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sb:(complex->complex)->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hb"))) THEN
    EXISTS_TAC `\f. (sa:(complex->complex)->complex->complex)
                     ((sb:(complex->complex)->complex->complex) f)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_COMPOSE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `hecke a 2 (hecke b 2 f) z` THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`N:num`; `a:num`; `b:num`; `2`; `f:complex->complex`]
        HECKE_MUL_COPRIME_GAMMA0) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN ASM_ARITH_TAC;
        DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(sa:(complex->complex)->complex->complex) (hecke b 2 f) z` THEN
    CONJ_TAC THENL
     [USE_THEN "ha" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`N:num`; `b:num`; `2`; `f:complex->complex`]
        HECKE_MODULAR_FORM_GAMMA0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(MATCH_MP GAMMA0_HECKE_ALGEBRA_OPS_UHP_EQ
        (ASSUME `gamma0_hecke_algebra_ops N {}
                   (sa:(complex->complex)->complex->complex)`)) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      USE_THEN "hb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`q:num`; `r:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[COPRIME_LEXP] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`]
      GAMMA0_HECKE_ALGEBRA_OPS_HECKE_POWER) THEN
    ASM_SIMP_TAC[GSYM PRIME_COPRIME_EQ] THEN
    DISCH_THEN(ACCEPT_TAC o SPEC `r:num`)]);;

let GAMMA0_HECKE_ALGEBRA_OPS_UOP_ALL = prove
 (`!N p. ~(p = 0) /\ p divides N
           ==> ?s. gamma0_hecke_algebra_ops N {} s /\
                   !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                       z IN upper_halfplane
                         ==> uop p 2 f z = s f z`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `p:num` THEN
  DISCH_THEN(LABEL_TAC "W") THEN STRIP_TAC THEN
  ASM_CASES_TAC `p = 1` THENL
   [EXISTS_TAC `\f:complex->complex. f` THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_ID; UOP_1_HECKEEMPTY];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `~(d = 0) /\ d divides N /\ q divides N` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES];
      UNDISCH_TAC `((q:num) * d) divides N` THEN CONV_TAC NUMBER_RULE;
      UNDISCH_TAC `((q:num) * d) divides N` THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  REMOVE_THEN "W" (MP_TAC o SPEC `d:num`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC PRIME_FACTOR_LT THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sd:(complex->complex)->complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ed"))) THEN
  EXISTS_TAC `\f. uop q 2 ((sd:(complex->complex)->complex->complex) f)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_UOP THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
  STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `d:num`; `2`; `f:complex->complex`;
                `qcoefficient (&1) f`] UOP_UOP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      ASM_REWRITE_TAC[];
      ARITH_TAC;
      MATCH_MP_TAC MODULAR_FORM_GAMMA0_QEXPANSION THEN
      MAP_EVERY EXISTS_TAC [`2`; `N:num`] THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC UOP_UHP_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[PRIME_0];
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    USE_THEN "ed" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every operator of heckeops N agrees on S_k x the upper half plane with    *)
(* one of the family for S = {}; in weight 2 the Hecke ring is               *)
(* gamma0_hecke_algebra N {}; the theorems on a_1(t f) = a_n(f).             *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKEOPS_IN_ALGEBRA_OPS = prove
 (`!N s. heckeops N s
           ==> ?t. gamma0_hecke_algebra_ops N {} t /\
                   !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                       z IN upper_halfplane
                         ==> s f z = t f z`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`s:(complex->complex)->complex->complex`,
           `s:(complex->complex)->complex->complex`) THEN
  SUBGOAL_THEN
   `!s. heckeops N s
        ==> heckeops N s /\
            ?t. gamma0_hecke_algebra_ops N {} t /\
                !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                    z IN upper_halfplane ==> s f z = t f z`
  (fun th -> GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP th) THEN
             DISCH_THEN(ACCEPT_TAC o CONJUNCT2)) THEN
  MATCH_MP_TAC heckeops_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[heckeops_RULES];
    EXISTS_TAC `\f:complex->complex. f` THEN
    REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_ID];
    REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[HECKEOPS_HECKE];
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_HECKE_ALL THEN
      ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[HECKEOPS_UOP];
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_UOP_ALL THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                         `s2:(complex->complex)->complex->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `t1:(complex->complex)->complex->complex`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `t2:(complex->complex)->complex->complex`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2"))))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[HECKEOPS_SUB]; ALL_TAC] THEN
    EXISTS_TAC `\f z. (t1:(complex->complex)->complex->complex) f z -
                      (t2:(complex->complex)->complex->complex) f z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_SUB THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN BINOP_TAC THENL
     [USE_THEN "e1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "e2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                         `s2:(complex->complex)->complex->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `t1:(complex->complex)->complex->complex`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e1"))))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `t2:(complex->complex)->complex->complex`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2"))))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[HECKEOPS_COMPOSE]; ALL_TAC] THEN
    EXISTS_TAC `\f. (t1:(complex->complex)->complex->complex)
                      ((t2:(complex->complex)->complex->complex) f)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_OPS_COMPOSE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `(t1:(complex->complex)->complex->complex)
        ((s2:(complex->complex)->complex->complex) f) z` THEN
    CONJ_TAC THENL
     [USE_THEN "e1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(MATCH_MP HECKEOPS_CUSP
        (ASSUME `heckeops N
                   (s2:(complex->complex)->complex->complex)`)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(MATCH_MP GAMMA0_HECKE_ALGEBRA_OPS_UHP_EQ
        (ASSUME `gamma0_hecke_algebra_ops N {}
                   (t1:(complex->complex)->complex->complex)`)) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      USE_THEN "e2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let GAMMA0_HECKE_RING_ALGEBRA_EMPTY = prove
 (`!N. gamma0_hecke_ring N = gamma0_hecke_algebra N {}`,
  GEN_TAC THEN
  REWRITE_TAC[gamma0_hecke_algebra; GSYM GAMMA0_HECKE_SUBRING_HECKEOPS] THEN
  REWRITE_TAC[gamma0_hecke_subring] THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:(complex->complex)->complex->complex` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
      (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`]
      GAMMA0_HECKEOPS_IN_ALGEBRA_OPS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(complex->complex)->complex->complex`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:(complex->complex)->complex->complex` THEN
    ASM_REWRITE_TAC[heckerest; FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    MESON_TAC[GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS]]);;
