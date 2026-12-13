(* ========================================================================= *)
(* Quotients of modular forms by forms with fewer zeros.                     *)
(*                                                                           *)
(* If Phi and Psi are holomorphic on the upper half plane, slash invariant   *)
(* of weights a and b = a - c under a set G of SL2(Z) matrices, Psi is not   *)
(* identically zero, the order of Psi is at most the order of Phi at every   *)
(* point (Phi vanishing near a point stands for infinite order), and |Phi|A| *)
(* <= C |Psi|A| near i infinity for every A in SL2(Z), then Phi = f Psi for  *)
(* a modular form f of weight c (a cusp form when every C > 0 works).        *)
(* Theorems: EXISTS_MODULAR_FORM_MUL_EQ_OF_ANALYTIC_ORDER_LE,                *)
(* EXISTS_CUSP_FORM_MUL_EQ_OF_ANALYTIC_ORDER_LE (Gamma0 N),                  *)
(* EXISTS_CUSP_FORM_MUL_EQ_OF_FORALL_ANALYTIC_ORDER_LE and                   *)
(* EXISTS_MODULAR_FORM_MUL_EQ_OF_ANALYTIC_ORDER_LE_FINITE_INDEX (any G       *)
(* SUBSET group_carrier modular_group; holomorphy and slash invariance       *)
(* assumed, no finite index). Weights are num.                               *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 12 theorems of this file are kept.  *)

needs "FLT/complexorders.ml";;
needs "FLT/mf_hecke.ml";;
needs "FLT/mf_level1.ml";;

let ORDERQUOT_UHP_ZERO = prove
 (`!f z. f holomorphic_on upper_halfplane /\ z IN upper_halfplane /\
         eventually (\w. f w = Cx(&0)) (at z)
         ==> !w. w IN upper_halfplane ==> f w = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EVENTUALLY_AT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC))) THEN
  MP_TAC OPEN_UPPER_HALFPLANE THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
  MAP_EVERY EXISTS_TAC [`ball(z:complex,min d r) DELETE z`; `z:complex`] THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
                  LIMPT_DELETE] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ball(z:complex,r) SUBSET upper_halfplane` THEN
    REWRITE_TAC[SUBSET; IN_DELETE; IN_BALL] THEN
    MESON_TAC[REAL_LT_MIN];
    MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN
    SIMP_TAC[INTERIOR_OPEN; OPEN_BALL; CENTRE_IN_BALL] THEN
    ASM_REWRITE_TAC[REAL_LT_MIN];
    REWRITE_TAC[IN_DELETE; IN_BALL; REAL_LT_MIN] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[DIST_POS_LT; DIST_SYM]]);;

let ORDERQUOT_LOCAL = prove
 (`!Phi Psi z.
        Phi holomorphic_on upper_halfplane /\
            Psi holomorphic_on upper_halfplane /\ z IN upper_halfplane /\
        ~(!w. w IN upper_halfplane ==> Psi w = Cx(&0)) /\
        (eventually (\w. Phi w = Cx(&0)) (at z) \/
         analytic_order Psi z <= analytic_order Phi z)
        ==> ?q r. &0 < r /\ ball(z,r) SUBSET upper_halfplane /\
                  q holomorphic_on ball(z,r) /\
                  (!w. w IN ball(z,r) ==> Phi w = Psi w * q w) /\
                  (!w. w IN ball(z,r) /\ ~(w = z) ==> ~(Psi w = Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!f:complex->complex. f holomorphic_on upper_halfplane
      ==> f analytic_on {z}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(eventually (\w. (Psi:complex->complex) w = Cx(&0)) (at z))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ORDERQUOT_UHP_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Psi:complex->complex`; `z:complex`] ANALYTIC_ORDER_FACTOR)
    THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `g:complex->complex`
    (X_CHOOSE_THEN `r1:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC OPEN_UPPER_HALFPLANE THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!w. w IN ball(z:complex,r1) /\ ~(w = z)
                    ==> ~((Psi:complex->complex) w = Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC `Psi(w:complex) = Cx(&0)` THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; COMPLEX_SUB_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `eventually (\w. (Phi:complex->complex) w = Cx(&0)) (at z)`
  THENL
   [EXISTS_TAC `\w:complex. Cx(&0)` THEN EXISTS_TAC `min (r0:real) r1` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; HOLOMORPHIC_ON_CONST; COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `ball(z:complex,min r0 r1) SUBSET ball(z,r0) /\
                  ball(z:complex,min r0 r1) SUBSET ball(z,r1)` MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC SUBSET_BALL THEN
     REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`Phi:complex->complex`; `z:complex`] ORDERQUOT_UHP_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `analytic_order Psi z <= analytic_order Phi z` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Phi:complex->complex`; `z:complex`] ANALYTIC_ORDER_FACTOR)
    THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
    (X_CHOOSE_THEN `r2:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\w. (w - z) pow (analytic_order Phi z - analytic_order Psi z) *
                  h w / g w` THEN
  EXISTS_TAC `min (r0:real) (min r1 r2)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  SUBGOAL_THEN `ball(z:complex,min r0 (min r1 r2)) SUBSET ball(z,r0) /\
                ball(z:complex,min r0 (min r1 r2)) SUBSET ball(z,r1) /\
                ball(z:complex,min r0 (min r1 r2)) SUBSET ball(z,r2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SUBSET_BALL THEN
   REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET]];
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:complex) IN ball(z,r1) /\ w IN ball(z,r2)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(g(w:complex) = Cx(&0))` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(w - z) pow (analytic_order Phi z) =
                  (w - z) pow (analytic_order Psi z) *
                  (w - z) pow (analytic_order Phi z - analytic_order Psi z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `~(g(w:complex) = Cx(&0))` THEN
    SPEC_TAC(`(w - z) pow (analytic_order Phi z - analytic_order Psi z)`,
             `b:complex`) THEN
    SPEC_TAC(`(w - z) pow (analytic_order Psi z)`, `a:complex`) THEN
    CONV_TAC COMPLEX_FIELD;
    ASM SET_TAC[]]);;

let ORDERQUOT_EXISTS = prove
 (`!Phi Psi.
        Phi holomorphic_on upper_halfplane /\
            Psi holomorphic_on upper_halfplane /\
        ~(!z. z IN upper_halfplane ==> Psi z = Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> eventually (\w. Phi w = Cx(&0)) (at z) \/
                 analytic_order Psi z <= analytic_order Phi z)
        ==> ?f. f holomorphic_on upper_halfplane /\
                !z. z IN upper_halfplane ==> f z * Psi z = Phi z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `f = \w. if (Psi:complex->complex) w = Cx(&0)
                      then lim (at w) (\u. (Phi:complex->complex) u / Psi u)
                      else Phi w / Psi w` THEN
  EXISTS_TAC `f:complex->complex` THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ?q r. &0 < r /\ ball(z,r) SUBSET upper_halfplane /\
                  q holomorphic_on ball(z,r) /\
                  (!w. w IN ball(z,r)
                       ==> (Phi:complex->complex) w = Psi w * q w /\
                           (f:complex->complex) w = q w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Phi:complex->complex`; `Psi:complex->complex`; `z:complex`]
      ORDERQUOT_LOCAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `q:complex->complex`
      (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`q:complex->complex`; `r:real`] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    EXPAND_TAC "f" THEN
    ASM_CASES_TAC `(Psi:complex->complex) w = Cx(&0)` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `w:complex = z` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC TENDSTO_LIM THEN REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
      MATCH_MP_TAC LIM_TRANSFORM_AT THEN
      EXISTS_TAC `q:complex->complex` THEN EXISTS_TAC `r:real` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `u:complex` THEN STRIP_TAC THEN
        SUBGOAL_THEN `(u:complex) IN ball(z,r) /\ ~(u = z)` STRIP_ASSUME_TAC
        THENL
         [REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC `&0 < dist(z:complex,z)` THEN
          REWRITE_TAC[DIST_REFL; REAL_LT_REFL];
          ALL_TAC] THEN
        SUBGOAL_THEN `~((Psi:complex->complex) u = Cx(&0))` MP_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(Phi:complex->complex) u = Psi u * q u` MP_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        CONV_TAC COMPLEX_FIELD;
        REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
        MP_TAC(ISPECL [`q:complex->complex`; `ball(z:complex,r)`]
          CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
        ASM_SIMP_TAC[OPEN_BALL; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL]];
      SUBGOAL_THEN `(Phi:complex->complex) w = Psi w * q w` MP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~((Psi:complex->complex) w = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ANALYTIC_IMP_HOLOMORPHIC THEN REWRITE_TAC[analytic_on] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:complex->complex`
      (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC `q:complex->complex` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:complex->complex`
      (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN CONV_TAC COMPLEX_RING]);;

let ORDERQUOT_ZERO_OFF = prove
 (`!D Psi. D holomorphic_on upper_halfplane /\
  Psi holomorphic_on upper_halfplane /\
           ~(!z. z IN upper_halfplane ==> Psi z = Cx(&0)) /\
           (!w. w IN upper_halfplane /\ ~(Psi w = Cx(&0)) ==> D w = Cx(&0))
           ==> !w. w IN upper_halfplane ==> D w = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  MATCH_MP_TAC ORDERQUOT_UHP_ZERO THEN EXISTS_TAC `z0:complex` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Psi:complex->complex`; `z0:complex`]
    ANALYTIC_AT_EVENTUALLY_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ANALYTIC_ON_SUBSET THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[ANALYTIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC OPEN_UPPER_HALFPLANE THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `eventually (\w:complex. w IN upper_halfplane) (at z0)` MP_TAC
  THENL
   [MATCH_MP_TAC EVENTUALLY_AT_OF_BALL THEN EXISTS_TAC `r:real` THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let ORDERQUOT_SLASH = prove
 (`!a b c A f Phi Psi.
        b + c = a /\ A IN group_carrier modular_group /\
            f holomorphic_on upper_halfplane /\
        Psi holomorphic_on upper_halfplane /\
            ~(!z. z IN upper_halfplane ==> Psi z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> f z * Psi z = Phi z) /\
        (!z. z IN upper_halfplane ==> modular_slash (&a) A Phi z = Phi z) /\
        (!z. z IN upper_halfplane ==> modular_slash (&b) A Psi z = Psi z)
        ==> !z. z IN upper_halfplane ==> modular_slash (&c) A f z = f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL [`\z. modular_slash (&c) A f z - (f:complex->complex) z`;
                 `Psi:complex->complex`] ORDERQUOT_ZERO_OFF) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    ASM_SIMP_TAC[ETA_AX; HOLOMORPHIC_ON_SLASH; SL2Z_DET_POS];
    ALL_TAC] THEN
  X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `fractional_linear A w IN upper_halfplane /\
      ~(automorphy_factor A w = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; JFAC_NONZERO_UHP;
                  SL2Z_DET_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:complex->complex)(fractional_linear A w) * Psi(fractional_linear A w) =
       Phi(fractional_linear A w) /\
    f w * Psi w = Phi w /\
    modular_slash (&a) A Phi w = Phi w /\ modular_slash (&b) A Psi w = Psi w`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor A w pow b = Cx(&0)) /\
      ~(automorphy_factor A w pow c = Cx(&0))`
  MP_TAC THENL [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~((Psi:complex->complex) w = Cx(&0))` THEN
  REWRITE_TAC[SLASH_APPLY] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
    check (fun th -> rand(concl th) = `a:num`)) THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN
  SPEC_TAC(`automorphy_factor A w pow b`, `x:complex`) THEN
  SPEC_TAC(`automorphy_factor A w pow c`, `y:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let ORDERQUOT_SLASH_NONTRIVIAL = prove
 (`!k A Psi. A IN group_carrier modular_group /\
  ~(!z. z IN upper_halfplane ==> Psi z = Cx(&0))
             ==>
             ~(!z. z IN upper_halfplane
               ==> modular_slash (&k) A Psi z = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
  `~(!z. z IN upper_halfplane ==> (Psi:complex->complex) z = Cx(&0))` THEN
  REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num`; `A:mat2`; `Psi:complex->complex`; `z:complex`]
    SLASH_SLASH_ADJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[SLASH_APPLY] THEN
  SUBGOAL_THEN `fractional_linear (mat2_adj A) z IN upper_halfplane`
    (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_RZERO]) THEN
  ASM_MESON_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; SL2Z_DET_POS;
                MAT2_ADJ_IN_SL2Z]);;

let ORDERQUOT_BOUND = prove
 (`!a b c A f Phi Psi C y.
        b + c = a /\ A IN group_carrier modular_group /\
            f holomorphic_on upper_halfplane /\
        Psi holomorphic_on upper_halfplane /\
            ~(!z. z IN upper_halfplane ==> Psi z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> f z * Psi z = Phi z) /\
        (!z. z IN upper_halfplane /\ y <= Im z
             ==> norm(modular_slash (&a) A Phi z) <=
                 C * norm(modular_slash (&b) A Psi z))
        ==> !z. z IN upper_halfplane /\ y < Im z
            ==> norm(modular_slash (&c) A f z) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> modular_slash (&c) A f w * modular_slash (&b) A Psi w =
            modular_slash (&a) A Phi w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `fractional_linear A w IN upper_halfplane /\
        ~(automorphy_factor A w = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; JFAC_NONZERO_UHP;
                    SL2Z_DET_POS]; ALL_TAC] THEN
    REWRITE_TAC[SLASH_APPLY] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> rand(concl th) = `a:num`)) THEN
    SUBGOAL_THEN
     `(Phi:complex->complex)(fractional_linear A w) =
      f(fractional_linear A w) * Psi(fractional_linear A w)`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_INV_MUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_GEN_TAC `z0:complex` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`modular_slash (&b) A (Psi:complex->complex)`;
                 `modular_slash (&b) A (Psi:complex->complex)`; `z0:complex`]
    ORDERQUOT_LOCAL) THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_SLASH; SL2Z_DET_POS;
               ORDERQUOT_SLASH_NONTRIVIAL; LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:complex->complex`
    (X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC(ISPEC `at (z0:complex)` LIM_NORM_UBOUND) THEN
  EXISTS_TAC `modular_slash (&c) A (f:complex->complex)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM CONTINUOUS_AT] THEN
    MP_TAC(ISPECL
           [`modular_slash (&c) A (f:complex->complex)`; `upper_halfplane`]
      CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
    ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
                 HOLOMORPHIC_ON_SLASH; SL2Z_DET_POS];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `min r (Im z0 - y)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_SUB_LT] THEN
  X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:complex) IN ball(z0,r) /\ ~(w = z0)` STRIP_ASSUME_TAC
  THENL
   [REWRITE_TAC[IN_BALL] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0 < dist(z0:complex,z0)` THEN
    REWRITE_TAC[DIST_REFL; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:complex) IN upper_halfplane /\
      y <= Im w` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `w - z0:complex` COMPLEX_NORM_GE_RE_IM) THEN
    UNDISCH_TAC `dist(w:complex,z0) < Im z0 - y` THEN
    REWRITE_TAC[dist; IM_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(modular_slash (&b) A Psi w = Cx(&0))` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(modular_slash (&c) A f w) * norm(modular_slash (&b) A Psi w) <=
    C * norm(modular_slash (&b) A Psi w)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RMUL_EQ; COMPLEX_NORM_NZ]);;

let ORDERQUOT_MAIN = prove
 (`!G a b c Phi Psi.
        G SUBSET group_carrier modular_group /\ b + c = a /\
        Phi holomorphic_on upper_halfplane /\
            Psi holomorphic_on upper_halfplane /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&a) A Phi z = Phi z) /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&b) A Psi z = Psi z) /\
        ~(!z. z IN upper_halfplane ==> Psi z = Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> eventually (\w. Phi w = Cx(&0)) (at z) \/
                 analytic_order Psi z <= analytic_order Phi z)
        ==> ?f. f holomorphic_on upper_halfplane /\
                (!z. z IN upper_halfplane ==> f z * Psi z = Phi z) /\
                (!A z. A IN G /\ z IN upper_halfplane
                 ==> modular_slash (&c) A f z = f z) /\
                (!A C y. A IN group_carrier modular_group /\
                         (!z. z IN upper_halfplane /\ y <= Im z
                              ==> norm(modular_slash (&a) A Phi z) <=
                                  C * norm(modular_slash (&b) A Psi z))
                         ==> !z. z IN upper_halfplane /\ y < Im z
                                 ==> norm(modular_slash (&c) A f z) <= C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Phi:complex->complex`; `Psi:complex->complex`]
    ORDERQUOT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a:num`; `b:num`; `c:num`; `A:mat2`; `f:complex->complex`;
                   `Phi:complex->complex`; `Psi:complex->complex`]
      ORDERQUOT_SLASH) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ORDERQUOT_BOUND THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `Phi:complex->complex`;
                          `Psi:complex->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let EXISTS_MODULAR_FORM_MUL_EQ_OF_ANALYTIC_ORDER_LE_FINITE_INDEX = prove
 (`!G a b c Phi Psi.
        G SUBSET group_carrier modular_group /\ b + c = a /\
        Phi holomorphic_on upper_halfplane /\
            Psi holomorphic_on upper_halfplane /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&a) A Phi z = Phi z) /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&b) A Psi z = Psi z) /\
        ~(!z. z IN upper_halfplane ==> Psi z = Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> eventually (\w. Phi w = Cx(&0)) (at z) \/
                 analytic_order Psi z <= analytic_order Phi z) /\
        (!A. A IN group_carrier modular_group
             ==> ?C y. !z. z IN upper_halfplane /\ y <= Im z
                           ==> norm(modular_slash (&a) A Phi z) <=
                               C * norm(modular_slash (&b) A Psi z))
        ==> ?f. modular_form c G f /\
                !z. z IN upper_halfplane ==> f z * Psi z = Phi z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `a:num`; `b:num`; `c:num`;
                 `Phi:complex->complex`; `Psi:complex->complex`]
    ORDERQUOT_MAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd"))))) THEN
  EXISTS_TAC `f:complex->complex` THEN
  ASM_REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
  X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP
                (ASSUME `(A:mat2) IN group_carrier modular_group`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `y:real`)) THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `max (y:real) (&0) + &1`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:complex) IN upper_halfplane /\
      y < Im z` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "bd" (MP_TAC o SPECL [`A:mat2`; `C:real`; `y:real`]) THEN
  ASM_SIMP_TAC[]);;

let EXISTS_CUSP_FORM_MUL_EQ_OF_FORALL_ANALYTIC_ORDER_LE = prove
 (`!G a b c Phi Psi.
        G SUBSET group_carrier modular_group /\ b + c = a /\
        Phi holomorphic_on upper_halfplane /\
            Psi holomorphic_on upper_halfplane /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&a) A Phi z = Phi z) /\
        (!A z. A IN G /\ z IN upper_halfplane
         ==> modular_slash (&b) A Psi z = Psi z) /\
        ~(!z. z IN upper_halfplane ==> Psi z = Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> eventually (\w. Phi w = Cx(&0)) (at z) \/
                 analytic_order Psi z <= analytic_order Phi z) /\
        (!A e. A IN group_carrier modular_group /\ &0 < e
               ==> ?y. !z. z IN upper_halfplane /\ y <= Im z
                           ==> norm(modular_slash (&a) A Phi z) <=
                               e * norm(modular_slash (&b) A Psi z))
        ==> ?f. cusp_form c G f /\
                !z. z IN upper_halfplane ==> f z * Psi z = Phi z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`; `a:num`; `b:num`; `c:num`;
                 `Phi:complex->complex`; `Psi:complex->complex`]
    ORDERQUOT_MAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd"))))) THEN
  EXISTS_TAC `f:complex->complex` THEN
  ASM_REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
  X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP
    (CONJ (ASSUME `(A:mat2) IN group_carrier modular_group`)
     (ASSUME `&0 < (e:real)`))) THEN
  DISCH_THEN(X_CHOOSE_TAC `y:real`) THEN
  EXISTS_TAC `max (y:real) (&0) + &1` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:complex) IN upper_halfplane /\
      y < Im z` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "bd" (MP_TAC o SPECL [`A:mat2`; `e:real`; `y:real`]) THEN
  ASM_SIMP_TAC[]);;
