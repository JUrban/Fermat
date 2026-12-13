(* ========================================================================= *)
(* The form F0 = h(z) E1(m z) of weight two of the data of Langlands and     *)
(* Tunnell: E1 is the Eisenstein series of weight one for chi_-3, h the      *)
(* cusp form of weight one of the data and m the product of the primes       *)
(* q <> 3 of the level N.                                                    *)
(*                                                                           *)
(*   MG_S_E1_DILATE    z |-> E1(m z) is a modular form of weight one on      *)
(*                     Gamma_1(3 m), with the character chi_-3 on            *)
(*                     Gamma_0(3 m) and the coefficients e1_chi3 (j / m).    *)
(*   MG_S_F0_FORM      F0 is a cusp form of weight two on Gamma_0(N) with    *)
(*                     first coefficient 1 and coefficients in the image of  *)
(*                     iota; at a prime l not dividing 6 N the Hecke         *)
(*                     operator acts on its coefficients as b l modulo 6.    *)
(*   MG_S_F0_TYPE      at a prime q <> 3 of N the function PHI of F0 (level  *)
(*                     N / q^2, pairs of lines modulo q) has its values in   *)
(*                     the type of the newform f1: PHI(h E) = E(z / q)       *)
(*                     PHI(h), and h is a combination of dilations of f1 by  *)
(*                     numbers prime to q.                                   *)
(*   MG_S_F0_TYPE_BOX  over all primes q <> 3 of N at once (level N / m^2)   *)
(*                     the function PHI of F0 has its values in the box of   *)
(*                     the types of f1.                                      *)
(*                                                                           *)
(* mgs_e1 is the q-series of E1; on the upper half-plane it is the form of   *)
(* E1_CHI3_IS_MODULAR (FLT/mf_e1chi3.ml), a modular form on Gamma_1(3)       *)
(* on which Gamma_0(3) acts through chi_-3                                   *)
(* (MODULAR_FORM_GAMMA1_THREE_SLASH_GAMMA0 of FLT/mf_e1lattice.ml).          *)
(* ========================================================================= *)

let mg_s_f0_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_typea.ml";;
type_invention_error := false;;
needs "FLT/mf_e1lattice.ml";;
type_invention_error := mg_s_f0_saved_tie;;

let mg_s_f0_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The series mgs_e1 on the upper half-plane; forms that agree there.        *)
(* ------------------------------------------------------------------------- *)

let MGSF_E1_FORM = prove
 (`?f0. modular_form 1 (congruence_subgroup_1 3) f0 /\
        (!n. qcoefficient (&1) f0 n = Cx(real_of_int(e1_chi3 n))) /\
        (!z. z IN upper_halfplane ==> mgs_e1 z = f0 z)`,
  X_CHOOSE_THEN `f0:complex->complex` STRIP_ASSUME_TAC E1_CHI3_IS_MODULAR THEN
  EXISTS_TAC `f0:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[mgs_e1] THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(ISPECL [`1`; `3`; `f0:complex->complex`] QEXP1_GAMMA1) THEN
  ASM_REWRITE_TAC[qexp1] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[]);;

let MGSF_MODULAR_FORM_GAMMA1_EQ = prove
 (`!k N f g. modular_form k (congruence_subgroup_1 N) f /\
  (!z. z IN upper_halfplane ==> g z = f z)
             ==> modular_form k (congruence_subgroup_1 N) g`,
  REWRITE_TAC[MF_BRIDGE_MODULAR_FORM_GAMMA1] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORMS_EQ THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
  REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1]);;

let MGSF_SLASH_EQ = prove
 (`!k A f g z.
        A IN group_carrier modular_group /\ z IN upper_halfplane /\
            (!z. z IN upper_halfplane ==> g z = f z)
        ==> modular_slash (&k) A g z = modular_slash (&k) A f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
  ASM_SIMP_TAC[SL2Z_DET_POS]);;

(* ------------------------------------------------------------------------- *)
(* The dilations of E1.                                                      *)
(* ------------------------------------------------------------------------- *)

let MG_S_E1_DILATE = prove
 (`!m. ~(m = 0)
    ==> modular_form 1 (congruence_subgroup_1 (3 * m))
        (\z. mgs_e1 (Cx(&m) * z)) /\
        (!s z. s IN congruence_subgroup_0 (3 * m) /\ z IN upper_halfplane
               ==> modular_slash (&1) s (\z. mgs_e1 (Cx(&m) * z)) z =
                   Cx(real_of_int(chi_neg_three(num_of_int(s$2$2 rem &3))))
                     *
                   mgs_e1 (Cx(&m) * z)) /\
        (!j. qcoefficient (&1) (\z. mgs_e1 (Cx(&m) * z)) j =
             if m divides j then Cx(real_of_int(e1_chi3 (j DIV m)))
             else Cx(&0))`,
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `f0:complex->complex` STRIP_ASSUME_TAC MGSF_E1_FORM THEN
  SUBGOAL_THEN `~(3 * m = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
       ==> mgs_e1 (Cx(&m) * z) = (f0:complex->complex)(Cx(&m) * z)`
   (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC UHP_CMUL_NUM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form_char 1 3
      (\n. if coprime(n,3) then Cx(real_of_int(chi_neg_three n)) else Cx(&0))
      f0`
  ASSUME_TAC THENL
   [UNDISCH_TAC `modular_form 1 (congruence_subgroup_1 3) f0` THEN
    DISCH_THEN(fun th ->
      MP_TAC(GEN_REWRITE_RULE I [MODULAR_FORM_ALT] th) THEN ASSUME_TAC th) THEN
    REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`1`; `f0:complex->complex`; `A:mat2`; `z:complex`]
      MODULAR_FORM_GAMMA1_THREE_SLASH_GAMMA0) THEN
    ASM_REWRITE_TAC[COMPLEX_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ZCHAR_CHI_NEG_THREE_MULTIPLE_GAMMA0 THEN
    ASM_REWRITE_TAC[ARITH_EQ; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `3`; `3 * m`; `m:num`;
    `\n. if coprime(n,3) then Cx(real_of_int(chi_neg_three n)) else Cx(&0)`;
    `\n. if coprime(n,3 * m) then Cx(real_of_int(chi_neg_three n))
         else Cx(&0)`;
    `f0:complex->complex`] MODULAR_FORM_CHAR_DILATE_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ; DIVIDES_REFL] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `3` DIRICHLET_CHARACTER_CHI_NEG_THREE_MULTIPLE) THEN
      REWRITE_TAC[DIVIDES_REFL];
      X_GEN_TAC `a:num` THEN REWRITE_TAC[COPRIME_RMUL] THEN SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "dil")] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MGSF_MODULAR_FORM_GAMMA1_EQ THEN
    EXISTS_TAC `\z. (f0:complex->complex)(Cx(&m) * z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_CHAR_GAMMA1 THEN
      EXISTS_TAC `\n. if coprime(n,3 * m)
                      then Cx(real_of_int(chi_neg_three n)) else Cx(&0)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CHI_NEG_THREE_MULTIPLE THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
      BETA_TAC THEN USE_THEN "eq" ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`s:mat2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`1`; `s:mat2`; `\z. (f0:complex->complex)(Cx(&m) * z)`;
      `\z. mgs_e1 (Cx(&m) * z)`; `z:complex`] MGSF_SLASH_EQ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[GAMMA0_IN_SL2Z]; ALL_TAC] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        BETA_TAC THEN USE_THEN "eq" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "eq" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "dil" (MP_TAC o SPECL [`s:mat2`; `z:complex`] o CONJUNCT1 o
      CONJUNCT2 o REWRITE_RULE[MODULAR_FORM_CHAR_MULT; modular_form_mult]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ZCHAR_CHI_NEG_THREE_MULTIPLE_GAMMA0 THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
    REWRITE_TAC[DIVIDES_REFL];
    X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. mgs_e1 (Cx(&m) * z)) =
      qcoefficient (&1) (\z. (f0:complex->complex)(Cx(&m) * z))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN BETA_TAC THEN
      USE_THEN "eq" ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:num`; `f0:complex->complex`] QCOEFF_DILATE_QEXP1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QEXP1_GAMMA1 THEN
      MAP_EVERY EXISTS_TAC [`1`; `3`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The product of a cusp form and a modular form of weight one on Gamma_1(M) *)
(* on which Gamma_0(M) acts through chi_-3 is a cusp form of weight two on   *)
(* Gamma_0(M).                                                               *)
(* ------------------------------------------------------------------------- *)

let MGSF_CUSP_FORM_GAMMA0_MUL = prove
 (`!M g E.
        ~(M = 0) /\ 3 divides M /\ cusp_form 1 (congruence_subgroup_1 M) g /\
        modular_form 1 (congruence_subgroup_1 M) E /\
        (!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> modular_slash (&1) A g z =
                   Cx(real_of_int(chi_neg_three(num_of_int(A$2$2 rem &3))))
                     * g z) /\
        (!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
               ==> modular_slash (&1) A E z =
                   Cx(real_of_int(chi_neg_three(num_of_int(A$2$2 rem &3))))
                     * E z)
        ==> cusp_form 2 (congruence_subgroup_0 M) (\z. g z * E z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `congruence_subgroup_0 M SUBSET congruence_subgroup_0 3 /\
      congruence_subgroup_1 M SUBSET congruence_subgroup_1 3`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `3 divides M` THEN
    REWRITE_TAC[num_divides; SUBSET; CONGRUENCE_SUBGROUP_1_ALT;
                CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM] THEN
    MESON_TAC[INT_DIVIDES_TRANS;
              INTEGER_RULE `!a b m n:int. (a == b) (mod m) /\ n divides m
                                          ==> (a == b) (mod n)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_1 M) (\z. g z * E z)` MP_TAC
  THENL
   [ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    SUBST1_TAC(ARITH_RULE `(2:num) = 1 + 1`) THEN
    MATCH_MP_TAC CUSP_MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN
  MATCH_MP_TAC(TAUT `b' ==> a /\ b /\ c ==> a /\ b' /\ c`) THEN
  MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
  SUBST1_TAC(ARITH_RULE `(2:num) = 1 + 1`) THEN REWRITE_TAC[SLASH_PRODUCT] THEN
  BETA_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(A:mat2) IN congruence_subgroup_0 3` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP GAMMA0_THREE_CASES) THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; CHI_NEG_THREE_VALUES; int_neg_th;
                  int_of_num_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* The Hecke operator at a prime on coefficients, in weight two.             *)
let MGSF_HECKECOEFF_PRIME = prove
 (`!l (c:num->complex) j.
        prime l
        ==> heckecoeff l 2 c j =
            c(l * j) +
            (if l divides j then Cx(&l) * c(j DIV l) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(l = 1) /\ ~(1 = l)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[heckecoeff] THEN
    SUBGOAL_THEN `{a | a divides l /\ a divides j} = {1,l}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      X_GEN_TAC `a:num` THEN EQ_TAC THENL
       [UNDISCH_TAC `prime l` THEN REWRITE_TAC[prime] THEN MESON_TAC[];
        STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_1; DIVIDES_REFL]];
      ALL_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[DIV_1; DIV_REFL; MULT_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_POW_1; COMPLEX_VEC_0; COMPLEX_MUL_LID;
                COMPLEX_ADD_RID];
    REWRITE_TAC[COMPLEX_ADD_RID] THEN MATCH_MP_TAC HECKECOEFF_COPRIME THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ]]);;

(* A prime other than 2 and 3 is congruent to chi_-3 of itself modulo 6.     *)
let MGSF_PRIME_CHI3_MOD6 = prove
 (`!l. prime l /\ ~(l = 2) /\ ~(l = 3)
       ==> ?t:int. &l - chi_neg_three l = &6 * t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `6`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `q = l DIV 6` THEN ABBREV_TAC `r = l MOD 6` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `~(2 divides l) /\ ~(3 divides l)` MP_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[ARITH_RULE
   `r < 6 <=> r = 0 \/ r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5`] THEN
  DISCH_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_conj o concl)) THENL
   [MATCH_MP_TAC(TAUT `a ==> ~a /\ b ==> c`) THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `q * 3` THEN ARITH_TAC;
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `(q * 6 + 1) MOD 3 = 1` ASSUME_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `2 * q` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[chi_neg_three; GSYM INT_OF_NUM_ADD;
                    GSYM INT_OF_NUM_MUL] THEN
    EXISTS_TAC `&q:int` THEN INT_ARITH_TAC;
    MATCH_MP_TAC(TAUT `a ==> ~a /\ b ==> c`) THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `q * 3 + 1` THEN ARITH_TAC;
    MATCH_MP_TAC(TAUT `b ==> a /\ ~b ==> c`) THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `q * 2 + 1` THEN ARITH_TAC;
    MATCH_MP_TAC(TAUT `a ==> ~a /\ b ==> c`) THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `q * 3 + 2` THEN ARITH_TAC;
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `(q * 6 + 5) MOD 3 = 2` ASSUME_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `2 * q + 1` THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[chi_neg_three; GSYM INT_OF_NUM_ADD;
                    GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    EXISTS_TAC `&q + &1:int` THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The image of Z[sqrt -2] in the complex numbers holds the integers and is  *)
(* closed under sums and products; finite sums of 6 times elements of it.    *)
(* ------------------------------------------------------------------------- *)

let MGSF_IOTA_IMAGE = prove
 (`!(iota:int#int->complex).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota
        ==> (!t. ?x. Cx(real_of_int t) = iota x) /\
            (!u v. (?x. u = iota x) /\ (?y. v = iota y)
                   ==> ?x. u + v = iota x) /\
            (!u v. (?x. u = iota x) /\ (?y. v = iota y)
                   ==> ?x. u * v = iota x)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN EXISTS_TAC `(t:int,&0:int)` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LT_IOTA_PAIR_CLAUSES th]);
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_add (zsqrtd_ring(--(&2))) (x:int#int) y` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:int#int`; `y:int#int`] o
      MATCH_MP RING_HOMOMORPHISM_ADD) THEN
    SIMP_TAC[ZSQRTD_RING; IN_UNIV; COMPLEX_RING_CLAUSES];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_mul (zsqrtd_ring(--(&2))) (x:int#int) y` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:int#int`; `y:int#int`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    SIMP_TAC[ZSQRTD_RING; IN_UNIV; COMPLEX_RING_CLAUSES]]);;

let MGSF_IOTA_SIX_VSUM = prove
 (`!(iota:int#int->complex).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota
        ==> !(f:num->complex) s.
              FINITE s /\ (!i. i IN s ==> ?x. f i = Cx(&6) * iota x)
              ==> ?x. vsum s f = Cx(&6) * iota x`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `x0:int#int` MP_TAC o SPEC `&0:int` o
      CONJUNCT1 o MATCH_MP MGSF_IOTA_IMAGE) THEN
    REWRITE_TAC[int_of_num_th] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    EXISTS_TAC `x0:int#int` THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO];
    MAP_EVERY X_GEN_TAC [`j:num`; `s:num->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x1:int#int` ASSUME_TAC) (LABEL_TAC "all")) THEN
    USE_THEN "all" (fun th -> REMOVE_THEN "ih"
     (X_CHOOSE_THEN `x2:int#int` ASSUME_TAC o C MP th)) THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`(iota:int#int->complex) x1`; `(iota:int#int->complex) x2`] o
     CONJUNCT1 o CONJUNCT2 o MATCH_MP MGSF_IOTA_IMAGE) THEN
    ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x3:int#int` (ASSUME_TAC o SYM)) THEN
    EXISTS_TAC `x3:int#int` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

(* The coefficients of a product with a series that is 1 modulo 6.           *)
let MGSF_F0_COEFF = prove
 (`!(iota:int#int->complex) (b:num->int#int) (d:num->complex).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        d 0 = Cx(&1) /\
        (!j. ~(j = 0) ==> ?t:int. d j = Cx(&6) * Cx(real_of_int t))
        ==> !n. ?x. vsum(0..n) (\i. iota(b i) * d(n - i)) =
                    iota(b n) + Cx(&6) * iota x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iota") (CONJUNCTS_THEN2
   (LABEL_TAC "d0") (LABEL_TAC "d6"))) THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `(0..n) = n INSERT {i | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  USE_THEN "d0" (fun th -> REWRITE_TAC[SUB_REFL; th; COMPLEX_MUL_RID]) THEN
  USE_THEN "iota" (MP_TAC o ISPECL
   [`\i. (iota:int#int->complex)(b i) * d(n - i)`; `{i:num | i < n}`] o
   MATCH_MP MGSF_IOTA_SIX_VSUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "d6" (MP_TAC o SPEC `n - i:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:int` SUBST1_TAC) THEN
    USE_THEN "iota" (MP_TAC o SPECL
     [`(iota:int#int->complex)(b(i:num))`; `Cx(real_of_int t)`] o
     CONJUNCT2 o CONJUNCT2 o MATCH_MP MGSF_IOTA_IMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      USE_THEN "iota" (MATCH_ACCEPT_TAC o CONJUNCT1 o
        MATCH_MP MGSF_IOTA_IMAGE);
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int#int` (ASSUME_TAC o SYM)) THEN
    EXISTS_TAC `y:int#int` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int#int` SUBST1_TAC) THEN
  EXISTS_TAC `x:int#int` THEN REFL_TAC);;

let MGSF_VSUM_01 = prove
 (`!f:num->complex. vsum(0..1) f = f 0 + f 1`,
  GEN_TAC THEN REWRITE_TAC[num_CONV `1`; VSUM_CLAUSES_NUMSEG; LE_0]);;

(* The product m of the primes other than 3 of a level N divisible by 3.     *)
let MGSF_LEVEL = prove
 (`!N m. ~(N = 0) /\ 3 divides N /\
         m = nproduct {q | prime q /\ ~(q = 3) /\ q divides N} (\r. r)
         ==> ~(m = 0) /\ 3 * m divides N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {q | prime q /\ ~(q = 3) /\ q divides N}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides (N:num)}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `3 * m =
    nproduct (3 INSERT {q | prime q /\ ~(q = 3) /\ q divides N}) (\r. r)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[NPRODUCT_EQ_0; IN_ELIM_THM] THEN MESON_TAC[PRIME_0];
    MP_TAC(SPEC `3 INSERT {q | prime q /\ ~(q = 3) /\ q divides N}`
      MGSP_NPRODUCT_DIVIDES) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FORALL_IN_INSERT; IN_ELIM_THM;
                    PRIME_3] THEN
    ANTS_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `&N:int`) THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN
    ANTS_TAC THENL [SIMP_TAC[]; REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The form F0 = h(z) E1(m z) of weight two: a cusp form on Gamma_0(N) with  *)
(* first coefficient 1 and coefficients in the image of Z[sqrt -2]; as a     *)
(* q-series it is h modulo 6, and l = chi_-3(l) modulo 6 at the primes l not *)
(* dividing 6, so the Hecke operator at l acts on it as b l modulo 6.        *)
(* ------------------------------------------------------------------------- *)

let MG_S_F0_FORM = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h m.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\ m = nproduct {q | prime q /\
       ~(q = 3) /\ q divides N} (\r. r)
     ==> cusp_form 2 (congruence_subgroup_0 N) (mgs_f0 m h) /\
         qcoefficient (&1) (mgs_f0 m h) 1 = Cx(&1) /\
         (!j. ?x. qcoefficient (&1) (mgs_f0 m h) j = iota x) /\
         (!l j. prime l /\ ~(l divides 6 * N)
                ==> ?x. qcoefficient (&1) (hecke l 2 (mgs_f0 m h)) j -
                        iota(b l) * qcoefficient (&1) (mgs_f0 m h) j =
                        Cx(&6) * iota x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_f0] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mgs_lt_data])
   (LABEL_TAC "mdef")) THEN
  SUBGOAL_THEN `3 divides N` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `N1:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "mdef" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP MGSF_LEVEL
     (CONJ (ASSUME `~(N = 0)`) (CONJ (ASSUME `3 divides N`) th)))) THEN
  MP_TAC(SPEC `m:num` MG_S_E1_DILATE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Em") (CONJUNCTS_THEN2
   (LABEL_TAC "El") (LABEL_TAC "Eq"))) THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 N SUBSET congruence_subgroup_0 (3 * m) /\
       congruence_subgroup_1 N SUBSET congruence_subgroup_1 (3 * m)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `3 * m divides N` THEN
    REWRITE_TAC[num_divides; SUBSET; CONGRUENCE_SUBGROUP_1_ALT;
                CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM] THEN
    MESON_TAC[INT_DIVIDES_TRANS;
              INTEGER_RULE `!a b m n:int. (a == b) (mod m) /\ n divides m
                                          ==> (a == b) (mod n)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form 1 (congruence_subgroup_1 N)
      (\z. mgs_e1 (Cx(&m) * z))`
   (LABEL_TAC "EN") THENL
   [USE_THEN "Em" MP_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MODULAR_FORM_MULT_SUBSET) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `b:num->int#int`; `iota:int#int->complex`;
    `h:complex->complex`] WEIGHT_ONE_CHI3_REALIZED_SLASH_GAMMA0) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "hl")] THEN
  MP_TAC(BETA_RULE(ISPECL [`N:num`; `h:complex->complex`;
    `\z. mgs_e1 (Cx(&m) * z)`] MGSF_CUSP_FORM_GAMMA0_MUL)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    USE_THEN "El" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "cusp")] THEN
  SUBGOAL_THEN
   `qexp1 (h:complex->complex) /\ qexp1 (\z. mgs_e1 (Cx(&m) * z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_GAMMA1 THEN
    MAP_EVERY EXISTS_TAC [`1`; `N:num`] THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`h:complex->complex`; `\z. mgs_e1 (Cx(&m) * z)`]
    QEXP1_MUL)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "Eq" (fun eq ->
    LABEL_TAC "cq" (REWRITE_RULE
     [ASSUME `!j. qcoefficient (&1) (h:complex->complex) j =
                  (iota:int#int->complex)(b j)`; eq] (CONJUNCT2 th)))) THEN
  MP_TAC(BETA_RULE(ISPECL [`iota:int#int->complex`; `b:num->int#int`;
    `\j. if m divides j then Cx(real_of_int(e1_chi3 (j DIV m)))
         else Cx(&0)`] MGSF_F0_COEFF)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[DIVIDES_0; DIV_0; E1_CHI3_0; int_of_num_th]; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `j':num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [divides]) THEN
      EXISTS_TAC `sigma_chi3 j'` THEN
      SUBGOAL_THEN `~(j' = 0)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(m * 0 = 0)` THEN REWRITE_TAC[MULT_CLAUSES];
        ALL_TAC] THEN
      ASM_SIMP_TAC[DIV_MULT; e1_chi3] THEN
      REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL];
      EXISTS_TAC `&0:int` THEN
      REWRITE_TAC[int_of_num_th; COMPLEX_MUL_RZERO]];
    DISCH_THEN(LABEL_TAC "c6")] THEN
  SUBGOAL_THEN
   `!n. ?x. qcoefficient (&1)
       (\z. (h:complex->complex) z * mgs_e1 (Cx(&m) * z)) n =
            (iota:int#int->complex)(b n) + Cx(&6) * iota x`
   (LABEL_TAC "cf6") THENL
   [USE_THEN "cq" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "c6" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. (iota:int#int->complex)(ring_add (zsqrtd_ring(--(&2))) x y) =
           iota x + iota y) /\
    (!x y. iota(ring_mul (zsqrtd_ring(--(&2))) x y) = iota x * iota y) /\
    iota(ring_0 (zsqrtd_ring(--(&2)))) = Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD);
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL);
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0)] THEN
    SIMP_TAC[ZSQRTD_RING; IN_UNIV; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "cusp" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "cq" (fun th -> REWRITE_TAC[th; MGSF_VSUM_01]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIVIDES_0; DIV_0; E1_CHI3_0; int_of_num_th] THEN
    SUBGOAL_THEN
     `(iota:int#int->complex)(b 0) = Cx(&0) /\ iota(b 1) = Cx(&1)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                            COMPLEX_MUL_LID]) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`1`; `N:num`; `h:complex->complex`]
        CUSP_FORM_GAMMA1_QCOEFF_0) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [formal_hecke_eigensystem]) THEN
      REWRITE_TAC[ZSQRTD_RING] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP LT_IOTA_PAIR_CLAUSES th; int_of_num_th])];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN
    USE_THEN "cf6" (X_CHOOSE_THEN `x:int#int` SUBST1_TAC o SPEC `j:num`) THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP MGSF_IOTA_IMAGE) THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      MATCH_MP MGSF_IOTA_IMAGE) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    FIRST_ASSUM(MP_TAC o SPEC `&6:int` o CONJUNCT1 o
      MATCH_MP MGSF_IOTA_IMAGE) THEN
    REWRITE_TAC[int_of_num_th];
    ALL_TAC] THEN
  REMOVE_THEN "cq" (K ALL_TAC) THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(l = 2) /\ ~(l = 3) /\ ~(l divides N)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `prime l` THEN ASM_REWRITE_TAC[PRIME_0];
      UNDISCH_TAC `~(l divides 6 * N)` THEN ASM_REWRITE_TAC[divides] THEN
      EXISTS_TAC `3 * N` THEN ARITH_TAC;
      UNDISCH_TAC `~(l divides 6 * N)` THEN ASM_REWRITE_TAC[divides] THEN
      EXISTS_TAC `2 * N` THEN ARITH_TAC;
      UNDISCH_TAC `~(l divides 6 * N)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `l:num`; `2`;
    `\z. (h:complex->complex) z * mgs_e1 (Cx(&m) * z)`]
    HECKE_QCOEFF_GAMMA0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
    USE_THEN "cusp" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[MGSF_HECKECOEFF_PRIME; ASSUME `prime l`] THEN
  USE_THEN "cf6" (X_CHOOSE_THEN `x1:int#int` SUBST1_TAC o SPEC `l * j:num`)
  THEN
  USE_THEN "cf6" (X_CHOOSE_THEN `x2:int#int` SUBST1_TAC o SPEC `j:num`) THEN
  MP_TAC(SPEC `l:num` MGSF_PRIME_CHI3_MOD6) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int` (MP_TAC o AP_TERM `real_of_int`)) THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN REWRITE_TAC[CX_SUB; CX_MUL] THEN
  DISCH_THEN(LABEL_TAC "S") THEN
  FIRST_ASSUM(MP_TAC o SPECL [`l:num`; `j:num`] o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [formal_hecke_eigensystem]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `iota:int#int->complex`) THEN
  ASM_CASES_TAC `l divides j` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(MATCH_MP LT_IOTA_PAIR_CLAUSES th))]) THEN
  DISCH_THEN(LABEL_TAC "R") THENL
   [USE_THEN "cf6" (X_CHOOSE_THEN `x3:int#int` SUBST1_TAC o
      SPEC `j DIV l`) THEN
    SUBGOAL_THEN
     `?y. Cx(real_of_int t) * (iota:int#int->complex)(b(j DIV l)) +
          iota x1 + Cx(real_of_int(&l)) * iota x3 +
          Cx(real_of_int(-- &1)) * (iota(b l) * iota x2) = iota y`
    MP_TAC THENL
     [FIRST_ASSUM(fun th ->
        let cl = MATCH_MP MGSF_IOTA_IMAGE th in
        let ic = CONJUNCT1 cl and ac = CONJUNCT1(CONJUNCT2 cl)
        and mc = CONJUNCT2(CONJUNCT2 cl) in
        REPEAT((MATCH_MP_TAC ac THEN CONJ_TAC) ORELSE
               (MATCH_MP_TAC mc THEN CONJ_TAC)) THEN
        (MATCH_ACCEPT_TAC ic ORELSE MESON_TAC[]));
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int#int` (ASSUME_TAC o SYM)) THEN
    EXISTS_TAC `y:int#int` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
    USE_THEN "R" MP_TAC THEN USE_THEN "S" MP_TAC THEN
    CONV_TAC COMPLEX_RING;
    SUBGOAL_THEN
     `?y. (iota:int#int->complex) x1 +
          Cx(real_of_int(-- &1)) * (iota(b(l:num)) * iota x2) = iota y`
    MP_TAC THENL
     [FIRST_ASSUM(fun th ->
        let cl = MATCH_MP MGSF_IOTA_IMAGE th in
        let ic = CONJUNCT1 cl and ac = CONJUNCT1(CONJUNCT2 cl)
        and mc = CONJUNCT2(CONJUNCT2 cl) in
        REPEAT((MATCH_MP_TAC ac THEN CONJ_TAC) ORELSE
               (MATCH_MP_TAC mc THEN CONJ_TAC)) THEN
        (MATCH_ACCEPT_TAC ic ORELSE MESON_TAC[]));
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int#int` (ASSUME_TAC o SYM)) THEN
    EXISTS_TAC `y:int#int` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
    USE_THEN "R" MP_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The level at a prime q <> 3 of N: N1 = n1 q^2 with q not dividing n1,     *)
(* N = N1 d with d prime to q, and N / q^2 = n1 d.                           *)
(* ------------------------------------------------------------------------- *)

let MGSF_LEVEL_AT_Q = prove
 (`!N1 N q.
        ~(N = 0) /\ 3 divides N1 /\ N1 divides N /\
        (!p. prime p /\ p divides N DIV N1 ==> p = 3) /\
        (!p. prime p /\ ~(p = 3)
             ==> (p divides N1
                  ==> p EXP 2 divides N1 /\ ~(p EXP 3 divides N1))) /\
        prime q /\ ~(q = 3) /\ q divides N
        ==> ?n1 d. ~(n1 = 0) /\ ~(d = 0) /\ N1 = n1 * q EXP 2 /\
                   N = N1 * d /\ ~(q divides n1) /\ coprime(d,q) /\
                   3 divides n1 /\ N1 DIV q EXP 2 = n1 /\ N DIV N1 = d /\
                   N DIV q EXP 2 = n1 * d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "p3")
   (CONJUNCTS_THEN2 (LABEL_TAC "it2") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `~(N1 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `0 divides N` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  UNDISCH_TAC `N1 divides N` THEN GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(N1 * d) DIV N1 = d` SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(N1 * 0 = 0)` THEN REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(q:num,d)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(q = 3)` THEN REWRITE_TAC[] THEN
    USE_THEN "p3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `q divides N1` ASSUME_TAC THENL
   [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `d:num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "it2" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  UNDISCH_TAC `q EXP 2 divides N1` THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(q EXP 2 = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n1 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(q EXP 2 * 0 = 0)` THEN REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q divides n1)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(q EXP 3 divides q EXP 2 * n1)` THEN
    REWRITE_TAC[ARITH_RULE `q EXP 3 = q EXP 2 * q`] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!a b c:num. b divides c ==> (a * b) divides (a * c)`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `3 divides n1` ASSUME_TAC THENL
   [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `q EXP 2` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COPRIME_EXP THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[PRIME_3];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d:num,q)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n1:num`; `d:num`] THEN
  ASM_SIMP_TAC[DIV_MULT; GSYM MULT_ASSOC] THEN
  MATCH_ACCEPT_TAC MULT_SYM);;

(* The law of chi_-3 on Gamma_0(N) in the terms of the library: for a level  *)
(* n divisible by 3 that divides N the factor is mgs_chi3 n of the lower     *)
(* right entry modulo n.                                                     *)
let MGSF_LAW_LIB = prove
 (`!N n (g:complex->complex).
        ~(n = 0) /\ 3 divides n /\ n divides N /\
        (!A z. A IN congruence_subgroup_0 N /\ z IN upper_halfplane
               ==> modular_slash (&1) A g z =
                   Cx(real_of_int(chi_neg_three(num_of_int(A$2$2 rem &3))))
                     * g z)
        ==> !y t. y IN congruence_subgroup_0 N /\ t IN upper_halfplane
                  ==> modular_slash (&1) y g t =
                      mgs_chi3 n (num_of_int(y$2$2 rem &n)) * g t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN X_GEN_TAC `t:complex` THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`] ZCHAR_CHI_NEG_THREE_MULTIPLE_GAMMA0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `A IN congruence_subgroup_0 N` THEN
    UNDISCH_TAC `n divides N` THEN
    REWRITE_TAC[num_divides; CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM] THEN
    MESON_TAC[INT_DIVIDES_TRANS];
    REWRITE_TAC[mgs_chi3] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* The square of chi_-3 modulo a multiple of 3 is the principal character.   *)
let MGSF_CHI3_SQUARE = prove
 (`!n. 3 divides n ==> (\j. mgs_chi3 n j * mgs_chi3 n j) = chi_0 n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; mgs_chi3; chi_0] THEN
  X_GEN_TAC `j:num` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  SUBGOAL_THEN `~(3 divides j)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `coprime(j:num,n)` THEN
    REWRITE_TAC[coprime] THEN DISCH_THEN(MP_TAC o SPEC `3`) THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `j MOD 3 = 1 \/ j MOD 3 = 2`
   (DISJ_CASES_THEN (fun th -> REWRITE_TAC[chi_neg_three; th])) THENL
   [MP_TAC(SPECL [`j:num`; `3`] DIVISION) THEN
    UNDISCH_TAC `~(3 divides j)` THEN
    REWRITE_TAC[DIVIDES_MOD; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* chi_-3 modulo two levels at the lower right entry of a matrix of the      *)
(* group of the higher level.                                                *)
let MGSF_CHI3_LEVELS = prove
 (`!N n y. ~(N = 0) /\ ~(n = 0) /\ 3 divides n /\ n divides N /\
           y IN congruence_subgroup_0 N
           ==> mgs_chi3 N (num_of_int(y$2$2 rem &N)) =
               mgs_chi3 n (num_of_int(y$2$2 rem &n))`,
  MAP_EVERY X_GEN_TAC [`N:num`; `n:num`; `A:mat2`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:num`; `A:mat2`] ZCHAR_CHI_NEG_THREE_MULTIPLE_GAMMA0) THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`] ZCHAR_CHI_NEG_THREE_MULTIPLE_GAMMA0) THEN
  SUBGOAL_THEN `3 divides N /\
      A IN congruence_subgroup_0 n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `A IN congruence_subgroup_0 N` THEN
      UNDISCH_TAC `n divides N` THEN
      REWRITE_TAC[num_divides; CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM] THEN
      MESON_TAC[INT_DIVIDES_TRANS]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[mgs_chi3] THEN SIMP_TAC[]);;

(* A complex multiple of an element of a type is in the type.                *)
let MGSF_TYPE_SCALAR = prove
 (`!m n k c (xs:P->bool) a x0 f (ph:P->complex) u.
        ph IN mgs_type m n k c xs a x0 f
        ==> RESTRICTION xs (\x. u * ph x) IN mgs_type m n k c xs a x0 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_type; IN_INTERS; IN_ELIM_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `wt:(P->complex)->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `wt:(P->complex)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_submodule])
  THEN
  REWRITE_TAC[product_module; submodule; ring_module; FST; SND;
              COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:complex`; `ph:P->complex`] o CONJUNCT2) THEN
  SIMP_TAC[]);;

(* The factor E1(m z) seen from the level n = N / q^2: z |-> E1(m z / q) is  *)
(* E1 dilated by m / q, and chi_-3 modulo n is its character on the group of *)
(* level n.                                                                  *)
let MGSF_E1_FACTOR = prove
 (`!N q m n.
        ~(n = 0) /\ 3 divides n /\ N = n * q EXP 2 /\ prime q /\ ~(q = 3) /\
        m = nproduct {r | prime r /\ ~(r = 3) /\ r divides N} (\r. r)
        ==> !y t. y IN congruence_subgroup_0 n /\ t IN upper_halfplane
                  ==> modular_slash (&1) y
                        (\r. mgs_e1 (Cx(&m) * r / Cx(&q))) t =
                      mgs_chi3 n (num_of_int(y$2$2 rem &n)) *
                      mgs_e1 (Cx(&m) * t / Cx(&q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_THEN `N = n * q EXP 2` SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `~(q = 0) /\ ~(n * q EXP 2 = 0) /\ q divides n * q EXP 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; MULT_EQ_0; EXP_EQ_0] THEN
    MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[divides] THEN
    EXISTS_TAC `q:num` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {r | prime r /\ ~(r = 3) /\ r divides n * q EXP 2} /\
    q IN {r | prime r /\ ~(r = 3) /\ r divides n * q EXP 2}`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{d | d divides n * q EXP 2}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `sq = {r | prime r /\ ~(r = 3) /\ r divides n * q EXP 2}` THEN
  ABBREV_TAC `m' = nproduct (sq DELETE q) (\r:num. r)` THEN
  SUBGOAL_THEN `m = q * m'` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\r:num. r`; `sq:num->bool`; `q:num`] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `3 * m' divides n` ASSUME_TAC THENL
   [SUBGOAL_THEN `3 * m' = nproduct (3 INSERT (sq DELETE q)) (\r. r)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[NPRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
      EXPAND_TAC "sq" THEN REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(SPEC `3 INSERT (sq DELETE q)` MGSP_NPRODUCT_DIVIDES) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_DELETE; FORALL_IN_INSERT;
                    IN_DELETE; PRIME_3] THEN
    ANTS_TAC THENL
     [EXPAND_TAC "sq" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `&n:int`) THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    X_GEN_TAC `r:num` THEN EXPAND_TAC "sq" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `q EXP 2` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC COPRIME_EXP THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m' = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `3 * 0 divides n` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC `m':num` MG_S_E1_DILATE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "El" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `congruence_subgroup_0 n SUBSET
      congruence_subgroup_0 (3 * m')` ASSUME_TAC THENL
   [UNDISCH_TAC `3 * m' divides n` THEN
    REWRITE_TAC[num_divides; SUBSET; CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM]
    THEN
    MESON_TAC[INT_DIVIDES_TRANS];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`n:num`; `n:num`; `\z. mgs_e1 (Cx(&m') * z)`]
    MGSF_LAW_LIB)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_REFL] THEN
    MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN STRIP_TAC THEN
    USE_THEN "El" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!r. Cx(&m) * r / Cx(&q) = Cx(&m') * r`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN SUBST1_TAC(ASSUME `m = q * m'`) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
  SUBGOAL_THEN `~(Cx(&q) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The PHI of F0 at a prime q <> 3 of N has its values in the type of f1:    *)
(* PHI(h E) = E(z / q) PHI(h), and PHI(h) lies in the type of f1 since h is  *)
(* a combination of dilations of f1 by numbers prime to q.                   *)
(* ------------------------------------------------------------------------- *)

let MG_S_F0_TYPE = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h m q.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\ m = nproduct {q | prime q /\
       ~(q = 3) /\ q divides N} (\r. r) /\
     prime q /\ ~(q = 3) /\ q divides N
     ==> !z. z IN upper_halfplane
             ==> mgs_phi q (N DIV q EXP 2) (&2) (chi_0 (N DIV q EXP 2))
                   (ml_line_pairs q) (mgs_pairs_act q) (ml_line_pairs_base q)
                     (mgs_f0 m h) z IN mgs_w1 q N1 f1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_f0; mgs_w1] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mgs_lt_data])
   (CONJUNCTS_THEN2 (LABEL_TAC "mdef") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `3 divides N` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `N1:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `b:num->int#int`; `iota:int#int->complex`;
    `h:complex->complex`] WEIGHT_ONE_CHI3_REALIZED_SLASH_GAMMA0) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "hl")] THEN
  MP_TAC(SPECL [`N1:num`; `N:num`; `q:num`] MGSF_LEVEL_AT_Q) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "galois_rep_unramified_at")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `d:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eN1") (CONJUNCTS_THEN2 (LABEL_TAC "eN")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dv1")
   (CONJUNCTS_THEN2 (LABEL_TAC "dvd")
     (LABEL_TAC "dvn")))))))))))) THEN
  USE_THEN "dvn" (fun th -> USE_THEN "dv1" (fun th1 ->
    REWRITE_TAC[th; th1])) THEN
  USE_THEN "dvd" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  REMOVE_THEN "eN" SUBST_ALL_TAC THEN REMOVE_THEN "eN1" SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(n1 * q EXP 2) * d = (n1 * d) * q EXP 2` (LABEL_TAC "eq")
  THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(n1 * d = 0) /\ ~(q = 0) /\ 3 divides n1 * d /\ coprime(q,n1 * d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; COPRIME_RMUL; PRIME_IMP_NZ] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(n1 * q EXP 2) * d`; `n1 * d`; `h:complex->complex`]
    MGSF_LAW_LIB) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[divides] THEN EXISTS_TAC `q EXP 2` THEN
    REWRITE_TAC[MULT_AC];
    USE_THEN "eq" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "hlib")] THEN
  MP_TAC(SPECL [`(n1 * q EXP 2) * d`; `q:num`; `m:num`; `n1 * d`]
    MGSF_E1_FACTOR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "elib")] THEN
  SUBGOAL_THEN
   `dirichlet_character (n1 * d) (mgs_chi3 (n1 * d)) /\
    dirichlet_character n1 (mgs_chi3 n1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[mgs_chi3] THEN CONJ_TAC THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CHI_NEG_THREE_MULTIPLE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z x. z IN upper_halfplane /\ x IN ml_line_pairs q
          ==> mgs_phi q (n1 * d) (&2) (chi_0 (n1 * d))
                (ml_line_pairs q) (mgs_pairs_act q) (ml_line_pairs_base q)
                (\z. h z * mgs_e1 (Cx(&m) * z)) z x =
              mgs_e1 (Cx(&m) * z / Cx(&q)) *
              mgs_phi q (n1 * d) (&1) (mgs_chi3 (n1 * d))
                (ml_line_pairs q) (mgs_pairs_act q) (ml_line_pairs_base q)
                h z x`
   (LABEL_TAC "PP") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`z:complex`; `x:(int^2->bool)#(int^2->bool)`]
     (BETA_RULE(ISPECL
       [`q:num`; `n1 * d`; `&1:int`; `&1:int`; `mgs_chi3 (n1 * d)`;
        `mgs_chi3 (n1 * d)`; `ml_line_pairs q`; `mgs_pairs_act q`;
        `ml_line_pairs_base q`; `h:complex->complex`;
        `\z. mgs_e1 (Cx(&m) * z)`] MG_S_PHI_PRODUCT))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC MG_S_PAIRS_TORUS THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[MGSF_CHI3_SQUARE; ASSUME `3 divides n1 * d`;
               INT_ARITH `&1 + &1 = &2:int`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `n1:num`; `&1:int`; `mgs_chi3 n1`;
    `f1:complex->complex`; `d:num`; `cf:num->complex`;
    `h:complex->complex`; `mgs_chi3 (n1 * d)`] MG_S_PROP_A_OLD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[INT_LE_REFL];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`y:int^2^2`; `t:complex`] o
        CONJUNCT2 o GEN_REWRITE_RULE I [IN_CUSP_FORMS_CHARACTER]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC MGSF_CHI3_LEVELS THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[divides] THEN EXISTS_TAC `q EXP 2` THEN REFL_TAC;
      REWRITE_TAC[mgs_chi3; COPRIME_RMUL] THEN SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "PA")] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `mgs_phi q (n1 * d) (&2) (chi_0 (n1 * d))
      (ml_line_pairs q) (mgs_pairs_act q) (ml_line_pairs_base q)
      (\z. h z * mgs_e1 (Cx(&m) * z)) z =
    RESTRICTION (ml_line_pairs q)
     (\x. mgs_e1 (Cx(&m) * z / Cx(&q)) *
          mgs_phi q (n1 * d) (&1) (mgs_chi3 (n1 * d))
            (ml_line_pairs q) (mgs_pairs_act q) (ml_line_pairs_base q)
            h z x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN
    ASM_CASES_TAC `x IN ml_line_pairs q` THENL
     [ASM_SIMP_TAC[RESTRICTION];
      REWRITE_TAC[mgs_phi; RESTRICTION] THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC MGSF_TYPE_SCALAR THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "PA" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The box of the types: the PHI of F0 over all primes q <> 3 of N.          *)
(* ------------------------------------------------------------------------- *)

(* A number that holds exactly the square of each prime of a finite set is   *)
(* the square of the product of the set times a number prime to the set.     *)
let MGSF_SQUARE_PART = prove
 (`!s. FINITE s
       ==> (!r. r IN s ==> prime r)
           ==> !N. ~(N = 0) /\
                   (!r. r IN s
                        ==> r EXP 2 divides N /\ ~(r EXP 3 divides N))
                   ==> ?n. ~(n = 0) /\
                           N = n * (nproduct s (\r. r)) EXP 2 /\
                           !r. r IN s ==> ~(r divides n)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NPRODUCT_CLAUSES; NOT_IN_EMPTY; EXP_ONE; MULT_CLAUSES] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `s:num->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN X_GEN_TAC `N:num` THEN STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `N:num`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES] THEN
  ABBREV_TAC `m' = nproduct s (\r:num. r)` THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eN") (LABEL_TAC "nd")))) THEN
  SUBGOAL_THEN `coprime(q:num,m')` ASSUME_TAC THENL
   [EXPAND_TAC "m'" THEN MATCH_MP_TAC COPRIME_NPRODUCT THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `q EXP 2 divides n'`
   (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC o GEN_REWRITE_RULE I [divides])
  THENL
   [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `m' EXP 2` THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[MULT_SYM] THEN
      USE_THEN "eN" (fun th -> REWRITE_TAC[SYM th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC COPRIME_EXP_IMP THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(q EXP 2 * 0 = 0)` THEN REWRITE_TAC[MULT_CLAUSES];
    USE_THEN "eN" SUBST1_TAC THEN REWRITE_TAC[MULT_EXP; MULT_AC];
    DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    UNDISCH_TAC `~(q EXP 3 divides N)` THEN REWRITE_TAC[divides] THEN
    EXISTS_TAC `t * m' EXP 2` THEN USE_THEN "eN" SUBST1_TAC THEN
    CONV_TAC NUM_RING;
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    REMOVE_THEN "nd" (MP_TAC o SPEC `r:num`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC DIVIDES_LMUL THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The level N is n m^2 with m the product of the primes q <> 3 of N and n   *)
(* prime to m; and N / q^2 = n (m / q)^2 for each such q.                    *)
let MGSF_LEVEL_SQUARES = prove
 (`!N1 N sq m.
        ~(N = 0) /\ 3 divides N1 /\ N1 divides N /\
        (!p. prime p /\ p divides N DIV N1 ==> p = 3) /\
        (!p. prime p /\ ~(p = 3)
             ==> (p divides N1
                  ==> p EXP 2 divides N1 /\ ~(p EXP 3 divides N1))) /\
        sq = {q | prime q /\ ~(q = 3) /\ q divides N} /\
        m = nproduct sq (\r. r)
        ==> FINITE sq /\
            ?n. ~(n = 0) /\ N = n * m EXP 2 /\ N DIV m EXP 2 = n /\
                (!r. r IN sq ==> prime r /\ ~(r divides n)) /\
                (!q. q IN sq
                     ==> N DIV q EXP 2 =
                         n * (nproduct (sq DELETE q) (\r. r)) EXP 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!r. r IN sq <=> prime r /\ ~(r = 3) /\ r divides N`
   (LABEL_TAC "sq") THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(sq:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides N}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  UNDISCH_THEN `sq = {q | prime q /\ ~(q = 3) /\ q divides N}` (K ALL_TAC) THEN
  UNDISCH_THEN `m = nproduct sq (\r. r)` SUBST_ALL_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `sq:num->bool` MGSF_SQUARE_PART) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [USE_THEN "sq" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `N:num`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `r:num` THEN
    USE_THEN "sq" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N1:num`; `N:num`; `r:num`] MGSF_LEVEL_AT_Q) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `d:num`
     (fun th -> let l = CONJUNCTS th in
        SUBST_ALL_TAC(el 3 l) THEN SUBST_ALL_TAC(el 2 l) THEN
        ASSUME_TAC(el 4 l) THEN ASSUME_TAC(el 5 l)))) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[divides] THEN EXISTS_TAC `n1 * d` THEN
      REWRITE_TAC[MULT_AC];
      DISCH_THEN(X_CHOOSE_THEN `t:num` (LABEL_TAC "et") o
        GEN_REWRITE_RULE I [divides]) THEN
      SUBGOAL_THEN `r divides n1 * d` ASSUME_TAC THENL
       [REWRITE_TAC[divides] THEN EXISTS_TAC `t:num` THEN
        REMOVE_THEN "et" MP_TAC THEN
        MP_TAC(MATCH_MP PRIME_IMP_NZ (ASSUME `prime r`)) THEN
        CONV_TAC NUM_RING;
        MP_TAC(SPECL [`r:num`; `n1:num`; `d:num`] PRIME_DIVPROD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `coprime(d:num,r)` THEN REWRITE_TAC[coprime] THEN
        DISCH_THEN(MP_TAC o SPEC `r:num`) THEN
        ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `prime 1` THEN REWRITE_TAC[PRIME_1]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eN") (LABEL_TAC "nd")))) THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "sq" (fun th -> SIMP_TAC[th]);
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  EXISTS_TAC `n:num` THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "eN" ACCEPT_TAC;
    USE_THEN "eN" (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
    THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
    MATCH_MP_TAC DIV_MULT THEN ASM_REWRITE_TAC[EXP_EQ_0];
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    USE_THEN "sq" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "nd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "sq" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [th])) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    MP_TAC(ISPECL [`\r:num. r`; `sq:num->bool`; `q:num`] NPRODUCT_DELETE) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    ABBREV_TAC `m' = nproduct (sq DELETE q) (\r:num. r)` THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; LT_NZ; EXP_EQ_0] THEN
    REWRITE_TAC[MULT_EXP; MULT_AC]]);;

(* The law of a form of trivial character on Gamma_0(N) in the terms of the  *)
(* library, with the principal character modulo a divisor n of N at the      *)
(* lower right entry.                                                        *)
let MGSF_LAW_PRINCIPAL = prove
 (`!N n k (g:complex->complex).
        ~(n = 0) /\ n divides N /\
        (!A z. A IN congruence_subgroup_0 N /\ z IN upper_halfplane
         ==> modular_slash (&k) A g z = Cx(&1) * g z)
        ==> !y t. y IN congruence_subgroup_0 N /\ t IN upper_halfplane
                  ==> modular_slash (&k) y g t =
                      chi_0 n (num_of_int(y$2$2 rem &n)) * g t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN X_GEN_TAC `t:complex` THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[chi_0] THEN
  SUBGOAL_THEN `coprime(num_of_int((A:mat2)$2$2 rem &n),n)`
   (fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT_REM; ASSUME `~(n = 0)`] THEN
  REWRITE_TAC[INT_COPRIME_LREM] THEN
  MP_TAC(SPECL [`N:num`; `A:mat2`] GAMMA0_COPRIME_D) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `n divides N` THEN REWRITE_TAC[num_divides] THEN
  CONV_TAC INTEGER_RULE);;

(* The PHI of F0 over the product of the pairs of lines at all primes q <> 3 *)
(* of N has its values in the box of the types of f1: at each q the          *)
(* evaluation at points of the other factors is the PHI at q alone, of the   *)
(* level N / q^2.                                                            *)
let MG_S_F0_TYPE_BOX = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h m sq.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\ sq = {q | prime q /\ ~(q = 3)
       /\ q divides N} /\ m = nproduct sq (\r. r)
     ==> !z. z IN upper_halfplane
             ==> mgs_phi m (N DIV m EXP 2) (&2) (chi_0 (N DIV m EXP 2))
                   (mgs_pairs sq) (mgs_pairs_acts sq) (mgs_pairs_base sq)
                     (mgs_f0 m h) z IN
                 mgs_box sq (\q. mgs_w1 q N1 f1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "data")
   (CONJUNCTS_THEN2 (LABEL_TAC "sqdef") (LABEL_TAC "mdef"))) THEN
  USE_THEN "sqdef" (fun th -> USE_THEN "mdef"
    (LABEL_TAC "mdef2" o REWRITE_RULE[th])) THEN
  USE_THEN "data" (fun dth -> USE_THEN "mdef2" (fun mth ->
    LABEL_TAC "cf0" (CONJUNCT1(MATCH_MP MG_S_F0_FORM (CONJ dth mth))))) THEN
  SUBGOAL_THEN
   `!q. prime q /\ ~(q = 3) /\ q divides N
        ==> !z. z IN upper_halfplane
                ==> mgs_phi q (N DIV q EXP 2) (&2) (chi_0 (N DIV q EXP 2))
                      (ml_line_pairs q) (mgs_pairs_act q)
                      (ml_line_pairs_base q) (mgs_f0 m h) z IN
                    mgs_w1 q N1 f1`
   (LABEL_TAC "ty") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "data" (fun dth -> USE_THEN "mdef2" (fun mth ->
      MATCH_ACCEPT_TAC(MATCH_MP MG_S_F0_TYPE (CONJ dth (CONJ mth
       (CONJ (ASSUME `prime q`) (CONJ (ASSUME `~(q = 3)`)
         (ASSUME `q divides N`))))))));
    ALL_TAC] THEN
  USE_THEN "data" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mgs_lt_data]) THEN
  SUBGOAL_THEN `!r. r IN sq <=> prime r /\ ~(r = 3) /\ r divides N`
   (LABEL_TAC "sqm") THENL
   [USE_THEN "sqdef" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`N1:num`; `N:num`; `sq:num->bool`; `m:num`]
    MGSF_LEVEL_SQUARES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "galois_rep_unramified_at")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eN")
   (CONJUNCTS_THEN2 (LABEL_TAC "dvn") (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (LABEL_TAC "dvq"))))))) THEN
  USE_THEN "dvn" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[mgs_box; IN_ELIM_THM; MGSA_PHI_IN_CARRIER] THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `x:num->(int^2->bool)#(int^2->bool)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `prime q /\ ~(q = 3) /\ q divides N` STRIP_ASSUME_TAC THENL
   [USE_THEN "sqm" (fun th -> REWRITE_TAC[GSYM th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "dvq" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "dq")] THEN
  USE_THEN "ty" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "dq" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "tyq") THEN
  MP_TAC(ISPECL
   [`sq:num->bool`; `n:num`; `&2:int`; `chi_0 n`;
    `chi_0 (n * nproduct (sq DELETE q) (\r. r) EXP 2)`; `mgs_f0 m h`;
    `q:num`; `mgs_w1 q N1 f1`; `z:complex`;
    `x:num->(int^2->bool)#(int^2->bool)`] MG_S_PHI_FACTOR) THEN
  USE_THEN "mdef" (fun th -> REWRITE_TAC[SYM th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0];
    USE_THEN "eN" (fun th -> REWRITE_TAC[SYM th]) THEN
    MATCH_MP_TAC MGSF_LAW_PRINCIPAL THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[divides] THEN EXISTS_TAC `m EXP 2` THEN
      USE_THEN "eN" ACCEPT_TAC;
      USE_THEN "cf0" (MP_TAC o GEN_REWRITE_RULE I [CUSP_FORM_ALT]) THEN
      REWRITE_TAC[cusp_form_mult] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
    X_GEN_TAC `j:num` THEN REWRITE_TAC[chi_0; COPRIME_RMUL] THEN
    SIMP_TAC[];
    REWRITE_TAC[mgs_w1] THEN MATCH_MP_TAC MGSA_TYPE_SUBMODULE THEN
    MATCH_MP_TAC MG_S_PAIRS_TORUS THEN FIRST_ASSUM ACCEPT_TAC]);;

the_interface := mg_s_f0_saved_interface;;
type_invention_error := mg_s_f0_saved_tie;;
