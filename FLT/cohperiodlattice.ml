(* ======================================================================= *)
(* The period lattice of the weight 2 cusp forms on Gamma_0(N) (the Z-span *)
(* of the period functionals f |-> eperiod f A, A IN congruence_subgroup_0 *)
(* N, taken as functionals on the cusp forms) is stable under every Hecke  *)
(* generator (hecke n 2 with coprime(n,N), uop p 2 with p divides N), so   *)
(* under T_l and U_l at every prime l.                                     *)
(* ======================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

needs "Library/modules.ml";;
needs "FLT/mf_periods.ml";;
needs "FLT/mf_heckecomm.ml";;
needs "FLT/mf_heckealgebra.ml";;

let gamma0_period_lattice = new_definition
 `gamma0_period_lattice N =
    {x:(complex->complex)->complex |
       ?s c. FINITE s /\ s SUBSET congruence_subgroup_0 N /\
             !f. cusp_form 2 (congruence_subgroup_0 N) f
                 ==> x f = vsum s (\A. Cx(real_of_int(c A)) * eperiod f A)}`;;

(* ----------------------------------------------------------------------- *)
(* HECKEGEN_PERIOD_LATTICE_STABLE (every Hecke generator                   *)
(* of heckegen N): x IN gamma0_period_lattice N gives x o s in it, by      *)
(* EPERIOD_HECKE / EPERIOD_UOP. Local: lat0 (zero, the periods, agreement  *)
(* on cusp forms), ladd, lcmul (integer multiples), lvsum (finite sums),   *)
(* hcocin (hcoc in Gamma_0(N)), hgen (any operator whose periods are sums  *)
(* of periods at hcoc over a finite R).                                    *)
(* ----------------------------------------------------------------------- *)
let HECKEGEN_PERIOD_LATTICE_STABLE =
  let lat0 = prove
   (`!N. (\f:complex->complex. vec 0:complex) IN gamma0_period_lattice N /\
         (!A. A IN congruence_subgroup_0 N
          ==> (\f. eperiod f A) IN gamma0_period_lattice N) /\
         (!x y. x IN gamma0_period_lattice N /\
                (!f. cusp_form 2 (congruence_subgroup_0 N) f ==> y f = x f)
                ==> y IN gamma0_period_lattice N)`,
    GEN_TAC THEN REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`{}:mat2->bool`; `\A:mat2. &0:int`] THEN
      SIMP_TAC[FINITE_EMPTY; EMPTY_SUBSET; VSUM_CLAUSES];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`{A:mat2}`; `\B:mat2. &1:int`] THEN
      ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; VSUM_SING; int_of_num_th;
                   COMPLEX_MUL_LID];
      MESON_TAC[]]) in
  let ladd = prove
   (`!N x y. x IN gamma0_period_lattice N /\ y IN gamma0_period_lattice N
             ==> (\f. x f + y f) IN gamma0_period_lattice N`,
    REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s1:mat2->bool`
       (X_CHOOSE_THEN `c1:mat2->int` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `s2:mat2->bool`
       (X_CHOOSE_THEN `c2:mat2->int` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`s1 UNION s2:mat2->bool`;
      `\A:mat2. (if A IN s1 then (c1:mat2->int) A else &0:int) +
                   (if A IN s2 then (c2:mat2->int) A else &0:int)`] THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[int_add_th; CX_ADD; COMPLEX_ADD_RDISTRIB] THEN
    ASM_SIMP_TAC[VSUM_ADD; FINITE_UNION] THEN
    REWRITE_TAC[COND_RAND; COND_RATOR; int_of_num_th; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
    BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]) in
  let lcmul = prove
   (`!N k x. x IN gamma0_period_lattice N
             ==> (\f. Cx(real_of_int k) * x f) IN gamma0_period_lattice N`,
    REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool`
      (X_CHOOSE_THEN `c:mat2->int` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`s:mat2->bool`; `\A:mat2. (k:int) * (c:mat2->int) A`] THEN
    ASM_SIMP_TAC[int_mul_th; CX_MUL; GSYM VSUM_COMPLEX_LMUL;
                 COMPLEX_MUL_ASSOC]) in
  let lvsum = prove
   (`!N (k:K->bool) (y:K->(complex->complex)->complex).
        FINITE k /\ (!i. i IN k ==> y i IN gamma0_period_lattice N)
        ==> (\f. vsum k (\i. y i f)) IN gamma0_period_lattice N`,
    GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY; lat0] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ladd THEN
    REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[]) in
  let hcocin = prove
   (`!N n A M.
    (?h. h IN congruence_subgroup_0 N /\
     ring_matrix_mul integer_ring M A =
         ring_matrix_mul integer_ring h (hact n A M))
               ==> hcoc N n A M IN congruence_subgroup_0 N`,
    REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[hcoc]) in
  let hgen = prove
   (`!N n R (s:(complex->complex)->complex->complex) x.
        FINITE R /\
        (!A M. A IN congruence_subgroup_0 N /\ M IN R
         ==> hcoc N n A M IN congruence_subgroup_0 N) /\
        (!f. cusp_form 2 (congruence_subgroup_0 N) f
         ==> cusp_form 2 (congruence_subgroup_0 N) (s f)) /\
        (!f A. cusp_form 2 (congruence_subgroup_0 N) f /\
         A IN congruence_subgroup_0 N
               ==> eperiod (s f) A = vsum R (\M. eperiod f (hcoc N n A M))) /\
        x IN gamma0_period_lattice N
        ==> (\f. x (s f)) IN gamma0_period_lattice N`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(x:(complex->complex)->complex) IN gamma0_period_lattice N`
        THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [gamma0_period_lattice] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `s0:mat2->bool`
      (X_CHOOSE_THEN `c:mat2->int` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(SPEC `N:num` lat0))) THEN
    EXISTS_TAC `\f. vsum (s0:mat2->bool)
      (\A. Cx(real_of_int(c A)) * vsum (R:mat2->bool)
             (\M. eperiod f (hcoc N n A M)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC lvsum THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC lcmul THEN MATCH_MP_TAC lvsum THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `N:num` lat0))) THEN
      ASM_SMT_TAC[SUBSET];
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM SET_TAC[]]) in
  prove
   (`!N s x. ~(N = 0) /\ heckegen N s /\ x IN gamma0_period_lattice N
            ==> (\f. x (s f)) IN gamma0_period_lattice N`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!f. cusp_form 2 (congruence_subgroup_0 N) f
         ==> cusp_form 2 (congruence_subgroup_0 N) (s f)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[HECKEOPS_CUSP; HECKEGEN_HECKEOPS]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [heckegen]) THEN
    STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC hgen THENL
     [MAP_EVERY EXISTS_TAC [`n:num`; `hecke_matrices n`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_HECKE_MATRICES];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC hcocin THEN
        MATCH_MP_TAC HACT_GAMMA0 THEN ASM_REWRITE_TAC[];
        ASM_MESON_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC EPERIOD_HECKE THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      MAP_EVERY EXISTS_TAC [`p:num`; `upmats p`] THEN REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_UPMATS];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC hcocin THEN
        ASM_MESON_TAC[UACT];
        ASM_MESON_TAC[];
        REPEAT STRIP_TAC THEN MATCH_MP_TAC EPERIOD_UOP THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]]);;

(* ----------------------------------------------------------------------- *)
(* The Hecke algebra on the period lattice: gamma0_period_lattice_hecke_end *)
(* and gamma0_period_lattice_module, indexed by the operators t of          *)
(* gamma0_hecke_algebra N {}; the group elements are canonical (0 off the   *)
(* cusp forms).                                                             *)
(* ----------------------------------------------------------------------- *)

(* gamma0_period_lattice N as an additive group *)

let gamma0_period_lattice_group = new_definition
 `gamma0_period_lattice_group N =
    group({x | x IN gamma0_period_lattice N /\
               !f. ~cusp_form 2 (congruence_subgroup_0 N) f ==> x f = Cx(&0)},
          (\f:complex->complex. Cx(&0)),
          (\x:(complex->complex)->complex. \f. --(x f)),
          (\x y:(complex->complex)->complex. \f. x f + y f))`;;

let gamma0_period_lattice_hecke_end = new_definition
 `gamma0_period_lattice_hecke_end N
    (t:(complex->complex)->complex->complex) (x:(complex->complex)->complex) =
    \f. if cusp_form 2 (congruence_subgroup_0 N) f then x (t f) else Cx(&0)`;;

let gamma0_period_lattice_module = new_definition
 `gamma0_period_lattice_module N =
    (gamma0_period_lattice_group N,gamma0_period_lattice_hecke_end N)`;;

let GAMMA0_PERIOD_LATTICE_HECKE_ALGEBRA_STABLE =
  let lat0 = prove
 (`!N. (\f:complex->complex. vec 0:complex) IN gamma0_period_lattice N /\
       (!A. A IN congruence_subgroup_0 N
        ==> (\f. eperiod f A) IN gamma0_period_lattice N) /\
       (!x y. x IN gamma0_period_lattice N /\
              (!f. cusp_form 2 (congruence_subgroup_0 N) f ==> y f = x f)
              ==> y IN gamma0_period_lattice N)`,
  GEN_TAC THEN REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`{}:mat2->bool`; `\A:mat2. &0:int`] THEN
    SIMP_TAC[FINITE_EMPTY; EMPTY_SUBSET; VSUM_CLAUSES];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`{A:mat2}`; `\B:mat2. &1:int`] THEN
    ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; VSUM_SING; int_of_num_th;
                 COMPLEX_MUL_LID];
    MESON_TAC[]]) in
  let ladd = prove
 (`!N x y. x IN gamma0_period_lattice N /\ y IN gamma0_period_lattice N
           ==> (\f. x f + y f) IN gamma0_period_lattice N`,
  REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s1:mat2->bool`
     (X_CHOOSE_THEN `c1:mat2->int` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `s2:mat2->bool`
     (X_CHOOSE_THEN `c2:mat2->int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`s1 UNION s2:mat2->bool`;
    `\A:mat2. (if A IN s1 then (c1:mat2->int) A else &0:int) +
                 (if A IN s2 then (c2:mat2->int) A else &0:int)`] THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[int_add_th; CX_ADD; COMPLEX_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[VSUM_ADD; FINITE_UNION] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; int_of_num_th; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
  BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]) in
  let lcmul = prove
 (`!N k x. x IN gamma0_period_lattice N
           ==> (\f. Cx(real_of_int k) * x f) IN gamma0_period_lattice N`,
  REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool`
    (X_CHOOSE_THEN `c:mat2->int` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`s:mat2->bool`; `\A:mat2. (k:int) * (c:mat2->int) A`] THEN
  ASM_SIMP_TAC[int_mul_th; CX_MUL; GSYM VSUM_COMPLEX_LMUL;
               COMPLEX_MUL_ASSOC]) in
  let lfacts = prove
 (`!N x. x IN gamma0_period_lattice N
         ==>
         (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
          cusp_form 2 (congruence_subgroup_0 N) g /\
                    (!z. z IN upper_halfplane ==> f z = g z)
                    ==> x f = x g) /\
             (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
              cusp_form 2 (congruence_subgroup_0 N) g
                    ==> x (\z. f z + g z) = x f + x g) /\
             (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
              cusp_form 2 (congruence_subgroup_0 N) g
                    ==> x (\z. f z - g z) = x f - x g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[gamma0_period_lattice; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool`
    (X_CHOOSE_THEN `c:mat2->int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!f A. cusp_form 2 (congruence_subgroup_0 N) f /\
       A IN congruence_subgroup_0 N
          ==> f holomorphic_on upper_halfplane /\
              A IN group_carrier modular_group /\
              (!w. w IN upper_halfplane ==> modular_slash (&2) A f w = f w)`
  ASSUME_TAC THENL
   [SMT_TAC[MODULAR_FORM; CUSP_FORM_IMP_MODULAR_FORM; GAMMA0_SUBSET_SL2Z;
              SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CUSP_FORM_ADD; CUSP_FORM_SUB; GSYM VSUM_ADD; GSYM VSUM_SUB] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  BETA_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB; GSYM COMPLEX_SUB_LDISTRIB] THEN
  AP_TERM_TAC THENL
   [MATCH_MP_TAC EPERIOD_UHP_EQ THEN ASM_SMT_TAC[SUBSET];
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                   `Cx(&1)`; `Cx(&1)`; `A:mat2`] EPERIOD_LINEAR) THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET];
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                   `Cx(&1)`; `--Cx(&1)`; `A:mat2`] EPERIOD_LINEAR) THEN
    REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID; GSYM complex_sub] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET]]) in
  let lnegsub = prove
 (`!N x y. x IN gamma0_period_lattice N /\ y IN gamma0_period_lattice N
           ==> (\f. --(y f)) IN gamma0_period_lattice N /\
               (\f. x f - y f) IN gamma0_period_lattice N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `--(&1):int`; `y:(complex->complex)->complex`]
      lcmul) THEN
    ASM_REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; COMPLEX_MUL_LNEG;
                    COMPLEX_MUL_LID];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `x:(complex->complex)->complex`;
                   `\f. --((y:(complex->complex)->complex) f)`] ladd) THEN
    ASM_REWRITE_TAC[GSYM complex_sub]]) in
  prove
 (`!N t x. ~(N = 0) /\ t IN ring_carrier(gamma0_hecke_algebra N {}) /\
          x IN gamma0_period_lattice N
          ==> (\f. x (t f)) IN gamma0_period_lattice N`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!s. gamma0_hecke_algebra_ops N {} s
        ==> heckeops N s /\
            !x. x IN gamma0_period_lattice N
                ==> (\f. x (s f)) IN gamma0_period_lattice N`
   (MP_TAC o SPEC `s:(complex->complex)->complex->complex`) THENL
   [MATCH_MP_TAC gamma0_hecke_algebra_ops_INDUCT THEN
    REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[HECKEOPS_ID]; REWRITE_TAC[ETA_AX];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `heckegen N (hecke l 2)` ASSUME_TAC THENL
       [REWRITE_TAC[heckegen] THEN DISJ1_TAC THEN EXISTS_TAC `l:num` THEN
        ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ];
        ASM_SIMP_TAC[HECKEGEN_HECKEOPS] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC HECKEGEN_PERIOD_LATTICE_STABLE THEN
            ASM_REWRITE_TAC[ETA_AX]];
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `heckegen N (uop q 2)` ASSUME_TAC THENL
       [REWRITE_TAC[heckegen] THEN DISJ2_TAC THEN EXISTS_TAC `q:num` THEN
        ASM_MESON_TAC[PRIME_0];
        ASM_SIMP_TAC[HECKEGEN_HECKEOPS] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC HECKEGEN_PERIOD_LATTICE_STABLE THEN
            ASM_REWRITE_TAC[ETA_AX]];
      MAP_EVERY X_GEN_TAC
       [`s1:(complex->complex)->complex->complex`;
        `s2:(complex->complex)->complex->complex`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_SUB] THEN
      X_GEN_TAC `y:(complex->complex)->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(SPEC `N:num` lat0))) THEN
      EXISTS_TAC `\f. (y:(complex->complex)->complex)
                     ((s1:(complex->complex)->complex->complex) f) - y
                         ((s2:(complex->complex)->complex->complex) f)` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`N:num`;
           `\f. (y:(complex->complex)->complex)
               ((s1:(complex->complex)->complex->complex) f)`;
                       `\f. (y:(complex->complex)->complex)
                           ((s2:(complex->complex)->complex->complex) f)`]
          lnegsub) THEN ASM_SIMP_TAC[];
        X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN BETA_TAC THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP lfacts) THEN
        DISCH_THEN(MP_TAC o SPECL
         [`(s1:(complex->complex)->complex->complex) f`;
          `(s2:(complex->complex)->complex->complex) f`] o
         CONJUNCT2 o CONJUNCT2) THEN
        ASM_SIMP_TAC[HECKEOPS_CUSP]];
      MAP_EVERY X_GEN_TAC
       [`s1:(complex->complex)->complex->complex`;
        `s2:(complex->complex)->complex->complex`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_COMPOSE] THEN
      X_GEN_TAC `y:(complex->complex)->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `\f. (y:(complex->complex)->complex)
              ((s1:(complex->complex)->complex->complex) f)`) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(SPEC `N:num` lat0))) THEN
  EXISTS_TAC `\f. (x:(complex->complex)->complex)
                   ((s:(complex->complex)->complex->complex) f)` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP lfacts) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`heckerest N (s:(complex->complex)->complex->complex) f`;
    `(s:(complex->complex)->complex->complex) f`] o CONJUNCT1) THEN
  ASM_SIMP_TAC[HECKEREST_CUSP; HECKEOPS_CUSP; HECKEREST_UHP]);;

let GAMMA0_PERIOD_LATTICE_GROUP =
  let lat0 = prove
 (`!N. (\f:complex->complex. vec 0:complex) IN gamma0_period_lattice N /\
       (!A. A IN congruence_subgroup_0 N
        ==> (\f. eperiod f A) IN gamma0_period_lattice N) /\
       (!x y. x IN gamma0_period_lattice N /\
              (!f. cusp_form 2 (congruence_subgroup_0 N) f ==> y f = x f)
              ==> y IN gamma0_period_lattice N)`,
  GEN_TAC THEN REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`{}:mat2->bool`; `\A:mat2. &0:int`] THEN
    SIMP_TAC[FINITE_EMPTY; EMPTY_SUBSET; VSUM_CLAUSES];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`{A:mat2}`; `\B:mat2. &1:int`] THEN
    ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; VSUM_SING; int_of_num_th;
                 COMPLEX_MUL_LID];
    MESON_TAC[]]) in
  let ladd = prove
 (`!N x y. x IN gamma0_period_lattice N /\ y IN gamma0_period_lattice N
           ==> (\f. x f + y f) IN gamma0_period_lattice N`,
  REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s1:mat2->bool`
     (X_CHOOSE_THEN `c1:mat2->int` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `s2:mat2->bool`
     (X_CHOOSE_THEN `c2:mat2->int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`s1 UNION s2:mat2->bool`;
    `\A:mat2. (if A IN s1 then (c1:mat2->int) A else &0:int) +
                 (if A IN s2 then (c2:mat2->int) A else &0:int)`] THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[int_add_th; CX_ADD; COMPLEX_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[VSUM_ADD; FINITE_UNION] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; int_of_num_th; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
  BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[]) in
  let lcmul = prove
 (`!N k x. x IN gamma0_period_lattice N
           ==> (\f. Cx(real_of_int k) * x f) IN gamma0_period_lattice N`,
  REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool`
    (X_CHOOSE_THEN `c:mat2->int` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`s:mat2->bool`; `\A:mat2. (k:int) * (c:mat2->int) A`] THEN
  ASM_SIMP_TAC[int_mul_th; CX_MUL; GSYM VSUM_COMPLEX_LMUL;
               COMPLEX_MUL_ASSOC]) in
  let lnegsub = prove
 (`!N x y. x IN gamma0_period_lattice N /\ y IN gamma0_period_lattice N
           ==> (\f. --(y f)) IN gamma0_period_lattice N /\
               (\f. x f - y f) IN gamma0_period_lattice N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `--(&1):int`; `y:(complex->complex)->complex`]
      lcmul) THEN
    ASM_REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; COMPLEX_MUL_LNEG;
                    COMPLEX_MUL_LID];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `x:(complex->complex)->complex`;
                   `\f. --((y:(complex->complex)->complex) f)`] ladd) THEN
    ASM_REWRITE_TAC[GSYM complex_sub]]) in
  prove
 (`!N. abelian_group(gamma0_period_lattice_group N) /\
      group_carrier(gamma0_period_lattice_group N) =
        {x | x IN gamma0_period_lattice N /\
             !f. ~cusp_form 2 (congruence_subgroup_0 N) f ==> x f = Cx(&0)} /\
      group_id(gamma0_period_lattice_group N) = (\f. Cx(&0)) /\
      group_inv(gamma0_period_lattice_group N) = (\x f. --(x f)) /\
      group_mul(gamma0_period_lattice_group N) = (\x y f. x f + y f)`,
  GEN_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl gamma0_period_lattice_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM gamma0_period_lattice_group] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[ladd; REWRITE_RULE[COMPLEX_VEC_0]
              (CONJUNCT1(SPEC `N:num` lat0));
             MESON[lnegsub]
              `!y. y IN gamma0_period_lattice N
                   ==> (\f. --(y f)) IN gamma0_period_lattice N`] THEN
    SIMP_TAC[FUN_EQ_THM; COMPLEX_ADD_ASSOC; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
             COMPLEX_ADD_LINV; COMPLEX_ADD_RINV; COMPLEX_NEG_0];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[abelian_group; group_carrier; group_id; group_inv;
                    group_mul] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[COMPLEX_ADD_SYM]]);;

let GAMMA0_PERIOD_LATTICE_HECKE_END =
  let lat0 = prove
 (`!N. (\f:complex->complex. vec 0:complex) IN gamma0_period_lattice N /\
       (!A. A IN congruence_subgroup_0 N
        ==> (\f. eperiod f A) IN gamma0_period_lattice N) /\
       (!x y. x IN gamma0_period_lattice N /\
              (!f. cusp_form 2 (congruence_subgroup_0 N) f ==> y f = x f)
              ==> y IN gamma0_period_lattice N)`,
  GEN_TAC THEN REWRITE_TAC[gamma0_period_lattice; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`{}:mat2->bool`; `\A:mat2. &0:int`] THEN
    SIMP_TAC[FINITE_EMPTY; EMPTY_SUBSET; VSUM_CLAUSES];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`{A:mat2}`; `\B:mat2. &1:int`] THEN
    ASM_SIMP_TAC[FINITE_SING; SING_SUBSET; VSUM_SING; int_of_num_th;
                 COMPLEX_MUL_LID];
    MESON_TAC[]]) in
  prove
 (`!N t. ~(N = 0) /\ t IN ring_carrier(gamma0_hecke_algebra N {})
        ==> group_homomorphism
              (gamma0_period_lattice_group N,gamma0_period_lattice_group N)
              (gamma0_period_lattice_hecke_end N t) /\
            !x f. cusp_form 2 (congruence_subgroup_0 N) f
                  ==> gamma0_period_lattice_hecke_end N t x f = x (t f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_homomorphism; GAMMA0_PERIOD_LATTICE_GROUP;
              gamma0_period_lattice_hecke_end;
              SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [SIMP_TAC[] THEN NO_TAC;
    REWRITE_TAC[FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_NEG_0; COMPLEX_ADD_LID] THEN
    NO_TAC;
    X_GEN_TAC `x:(complex->complex)->complex` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(SPEC `N:num` lat0))) THEN
    EXISTS_TAC `\f. (x:(complex->complex)->complex)
                     ((t:(complex->complex)->complex->complex) f)` THEN
    ASM_SIMP_TAC[GAMMA0_PERIOD_LATTICE_HECKE_ALGEBRA_STABLE]]);;

let GAMMA0_PERIOD_LATTICE_MODULE =
  let lfacts = prove
 (`!N x. x IN gamma0_period_lattice N
         ==>
         (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
          cusp_form 2 (congruence_subgroup_0 N) g /\
                    (!z. z IN upper_halfplane ==> f z = g z)
                    ==> x f = x g) /\
             (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
              cusp_form 2 (congruence_subgroup_0 N) g
                    ==> x (\z. f z + g z) = x f + x g) /\
             (!f g. cusp_form 2 (congruence_subgroup_0 N) f /\
              cusp_form 2 (congruence_subgroup_0 N) g
                    ==> x (\z. f z - g z) = x f - x g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[gamma0_period_lattice; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:mat2->bool`
    (X_CHOOSE_THEN `c:mat2->int` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!f A. cusp_form 2 (congruence_subgroup_0 N) f /\
       A IN congruence_subgroup_0 N
          ==> f holomorphic_on upper_halfplane /\
              A IN group_carrier modular_group /\
              (!w. w IN upper_halfplane ==> modular_slash (&2) A f w = f w)`
  ASSUME_TAC THENL
   [SMT_TAC[MODULAR_FORM; CUSP_FORM_IMP_MODULAR_FORM; GAMMA0_SUBSET_SL2Z;
              SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CUSP_FORM_ADD; CUSP_FORM_SUB; GSYM VSUM_ADD; GSYM VSUM_SUB] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  BETA_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB; GSYM COMPLEX_SUB_LDISTRIB] THEN
  AP_TERM_TAC THENL
   [MATCH_MP_TAC EPERIOD_UHP_EQ THEN ASM_SMT_TAC[SUBSET];
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                   `Cx(&1)`; `Cx(&1)`; `A:mat2`] EPERIOD_LINEAR) THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET];
    MP_TAC(ISPECL [`f:complex->complex`; `g:complex->complex`;
                   `Cx(&1)`; `--Cx(&1)`; `A:mat2`] EPERIOD_LINEAR) THEN
    REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID; GSYM complex_sub] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET]]) in
  prove
 (`!N. ~(N = 0)
      ==> module (gamma0_hecke_algebra N {}) (gamma0_period_lattice_module N)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a f. a IN ring_carrier(gamma0_hecke_algebra N {})
          ==> cusp_form 2 (congruence_subgroup_0 N) (a f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; IN_ELIM_THM] THEN
    MESON_TAC[HECKEREST_CUSP; GAMMA0_HECKE_ALGEBRA_OPS_HECKEOPS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b f. a IN ring_carrier(gamma0_hecke_algebra N {}) /\
            b IN ring_carrier(gamma0_hecke_algebra N {})
            ==> (a:(complex->complex)->complex->complex) (b f) = b (a f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`gamma0_hecke_algebra N {}`;
                   `a:(complex->complex)->complex->complex`;
                   `b:(complex->complex)->complex->complex`] RING_MUL_SYM) THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES] THEN
    DISCH_THEN(MP_TAC o C AP_THM `f:complex->complex`) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[gamma0_period_lattice_module; module_def] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP];
    ASM_SMT_TAC[GAMMA0_PERIOD_LATTICE_HECKE_END; group_homomorphism; SUBSET;
        FUN_IN_IMAGE];
    ASM_SMT_TAC[GAMMA0_PERIOD_LATTICE_HECKE_END; group_homomorphism];
    ALL_TAC; ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN
  REWRITE_TAC(GAMMA0_PERIOD_LATTICE_GROUP :: gamma0_period_lattice_hecke_end ::
    map (fun i -> el i (CONJUNCTS(SPECL [`N:num`; `{}:num->bool`]
                                     GAMMA0_HECKE_ALGEBRA_CLAUSES)))
        [2; 4; 5]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `f:complex->complex` THEN
  BETA_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[COMPLEX_ADD_LID] THEN
  FIRST
   [FIRST_ASSUM(MP_TAC o MATCH_MP lfacts) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(a:(complex->complex)->complex->complex) f`;
         `(b:(complex->complex)->complex->complex) f`] o CONJUNCT1 o
             CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN NO_TAC;
    FIRST_ASSUM(MP_TAC o MATCH_MP lfacts) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`heckerest N (\f:complex->complex. f) f`; `f:complex->complex`] o
     CONJUNCT1) THEN
    ASM_SIMP_TAC[HECKEREST_CUSP; HECKEOPS_ID; HECKEREST_UHP] THEN NO_TAC;
    SUBGOAL_THEN `(a:(complex->complex)->complex->complex)
        ((b:(complex->complex)->complex->complex) f) = b (a f)` SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN NO_TAC]);;
