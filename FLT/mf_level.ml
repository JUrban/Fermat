(* ========================================================================= *)
(* Modular forms on Gamma0(N): level raising, the Fricke involution, the     *)
(* Hecke operators T_n for (n,N) = 1 and U_p for p | N, and E_2 at level N.  *)
(*                                                                           *)
(* Slashing by an integer matrix X of positive determinant preserves         *)
(* boundedness at every cusp, since X A = h R with h in SL2(Z) and R a       *)
(* Hermite form (SLASH_AT_INFINITY_ALL). If X conjugates G' into G then f in *)
(* M_k(G) gives f|X in M_k(G') (MODULAR_FORM_SLASH_CONJ). Hence f(Mz) is in  *)
(* M_k(Gamma0(NM)) (MODULAR_FORM_LEVEL_RAISE), and f|[0 -1; N 0] gives the   *)
(* Fricke involution of M_k(Gamma0(N)) (MODULAR_FORM_FRICKE).                *)
(*                                                                           *)
(* When (n,N) = 1 the right action on Hermite forms has its cofactors in     *)
(* Gamma0(N) (HACT_GAMMA0), so T_n preserves M_k(Gamma0(N)) and              *)
(* S_k(Gamma0(N)), with the q-expansion formula of level one                 *)
(* (HECKE_MODULAR_FORM_GAMMA0, HECKE_QCOEFF_GAMMA0). For p | N the matrices  *)
(* [1 b; 0 p] are permuted by Gamma0(N), so U_p f = p^(k-1) sum_b            *)
(* f|[1 b; 0 p] is in M_k(Gamma0(N)) and a_n(U_p f) = a_{pn}(f)              *)
(* (UOP_MODULAR_FORM, UOP_QCOEFF_GAMMA0).                                    *)
(*                                                                           *)
(* E_2 transforms as e2(Az) = j(A,z)^2 e2(z) - (6i/pi) c j(A,z) for every A  *)
(* in SL2(Z) (E2_TRANSFORM, by induction over the generators S and T), so    *)
(* e2level N z = E_2(z) - N E_2(Nz) is in M_2(Gamma0(N))                     *)
(* (E2LEVEL_MODULAR_FORM). With the Sturm bound, it spans M_2(Gamma0(2)) and *)
(* M_2(Gamma0(3)) (MODULAR_FORM_WEIGHT_TWO_GAMMA0_23).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 44 of the 62 theorems of this file are kept.  *)

needs "FLT/mf_hecke.ml";;
let mf_level_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Slashing by integer matrices of positive determinant.                     *)
(* ------------------------------------------------------------------------- *)

let MAT2_DET_POS_NUM = prove
 (`!(X:mat2). &0 < ring_matrix_det integer_ring X
  ==> ?n. ~(n = 0) /\ ring_matrix_det integer_ring X = &n`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `num_of_int(ring_matrix_det integer_ring (X:mat2))` THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE] THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE] THEN ASM_INT_ARITH_TAC);;

let SLASH_SLASH_HNF = prove
 (`!k X A f.
        &0 < ring_matrix_det integer_ring X /\ A IN group_carrier modular_group
        ==> ?n h R. ~(n = 0) /\ h IN group_carrier modular_group /\
            R IN hecke_matrices n /\
                    !z. z IN upper_halfplane
                        ==> modular_slash (&k) A (modular_slash (&k) X f) z =
                            modular_slash (&k) R (modular_slash (&k) h f) z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o
    MATCH_MP MAT2_DET_POS_NUM) THEN
  MP_TAC(SPECL [`ring_matrix_mul integer_ring (X:mat2) (A:mat2)`; `n:num`]
         HNF_EXISTS) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL] THEN
    UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_MUL_RID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` (X_CHOOSE_THEN `R:mat2`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `h:mat2`; `R:mat2`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2) /\
      &0 < ring_matrix_det integer_ring (h:mat2) /\
          &0 < ring_matrix_det integer_ring (R:mat2)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SL2Z_DET_POS; HNF_DET_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL]);;

let SLASH_AT_INFINITY_ALL = prove
 (`!k X f.
        &0 < ring_matrix_det integer_ring X
        ==>
        ((!A. A IN group_carrier modular_group
          ==> bounded_at_infinity (modular_slash (&k) A f))
             ==> !A. A IN group_carrier modular_group
                     ==> bounded_at_infinity
                         (modular_slash (&k) A (modular_slash (&k) X f))) /\
            ((!A. A IN group_carrier modular_group
              ==> ((modular_slash (&k) A f) --> Cx(&0)) at_im_posinfinity)
             ==> !A. A IN group_carrier modular_group
                     ==>
                     ((modular_slash (&k) A (modular_slash (&k) X f)) -->
                      Cx(&0)) at_im_posinfinity)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:num`; `X:mat2`; `A:mat2`; `f:complex->complex`]
    SLASH_SLASH_HNF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `h:mat2`
    (X_CHOOSE_THEN `R:mat2` STRIP_ASSUME_TAC))) THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[ETA_AX]
      (MATCH_MP BOUNDED_AT_INFINITY_EQ th)]);
    FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[ETA_AX]
      (MATCH_MP VANISHING_AT_INFINITY_EQ th)])]
  THEN
  MP_TAC(SPECL [`n:num`; `k:num`; `R:mat2`; `modular_slash (&k) h f`]
    BOUNDED_VANISHING_SLASH_HNF) THEN
  ASM_SIMP_TAC[]);;

let SLASH_VANISHING_AT_CUSPS = prove
 (`!k (G:mat2->bool) X f.
        &0 < ring_matrix_det integer_ring X /\ cusp_form k G f
        ==> !A. A IN group_carrier modular_group
            ==> ((modular_slash (&k) A (modular_slash (&k) X f)) --> Cx(&0))
                at_im_posinfinity`,
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult] THEN
  MESON_TAC[SLASH_AT_INFINITY_ALL]);;

let SLASH_UHP_EQ = prove
 (`!k X f g z.
        &0 < ring_matrix_det integer_ring X /\ z IN upper_halfplane /\
            (!w. w IN upper_halfplane ==> f w = g w)
        ==> modular_slash (&k) X f z = modular_slash (&k) X g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]);;

let MODULAR_FORM_SLASH_CONJ = prove
 (`!k G G' X f.
        &0 < ring_matrix_det integer_ring X /\
            G SUBSET group_carrier modular_group /\
                G' SUBSET group_carrier modular_group /\
        (!A. A IN G'
         ==> ?B. B IN G /\
             ring_matrix_mul integer_ring X A =
                 ring_matrix_mul integer_ring B X)
        ==> (modular_form k G f ==> modular_form k G' (modular_slash (&k) X f))
            /\
            (cusp_form k G f ==> cusp_form k G' (modular_slash (&k) X f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  REWRITE_TAC[MODULAR_FORM_ALT; CUSP_FORM_ALT; modular_form_mult;
              cusp_form_mult;
              COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN
   `!g.
       (!A z. A IN G /\ z IN upper_halfplane
        ==> modular_slash (&k) A g z = g z)
        ==> !A z. A IN G' /\ z IN upper_halfplane
                  ==> modular_slash (&k) A (modular_slash (&k) X g) z =
                      modular_slash (&k) X g z`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC
     [`A:mat2`; `z:complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?(B:mat2). B IN G /\
        ring_matrix_mul integer_ring X (A:mat2) =
            ring_matrix_mul integer_ring B X`
    (X_CHOOSE_THEN `B:mat2` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (A:mat2) /\
        &0 < ring_matrix_det integer_ring (B:mat2)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SL2Z_DET_POS]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
    MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_SLASH];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`k:num`; `X:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_SLASH];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`k:num`; `X:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Level raising f(z) |-> f(M z), and the Fricke involution.                 *)
(* ------------------------------------------------------------------------- *)

let SLASH_DILATE = prove
 (`!k M f. modular_slash (&k) (ring_mat2 (&M) (&0) (&0) (&1)) f =
  \z. f(Cx(&M) * z)`,
  REWRITE_TAC[FUN_EQ_THM; SLASH_APPLY; AUTOMORPHY_FACTOR_MAT2;
              FRACTIONAL_LINEAR_MAT2; int_of_num_th] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
              COMPLEX_POW_ONE; COMPLEX_INV_1; COMPLEX_DIV_1;
              COMPLEX_MUL_LID]);;

let MODULAR_FORM_LEVEL_RAISE = prove
 (`!k N M f.
        ~(M = 0)
        ==> (modular_form k (congruence_subgroup_0 N) f
             ==> modular_form k (congruence_subgroup_0 (N * M))
                 (\z. f(Cx(&M) * z))) /\
            (cusp_form k (congruence_subgroup_0 N) f
             ==> cusp_form k (congruence_subgroup_0 (N * M))
                 (\z. f(Cx(&M) * z)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM(SPEC `k:num` SLASH_DILATE)] THEN
  MATCH_MP_TAC MODULAR_FORM_SLASH_CONJ THEN
  REWRITE_TAC[GAMMA0_SUBSET_SL2Z; INTEGER_MATRIX_DET_MAT2] THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_MUL_RID; INT_MUL_RZERO; INT_SUB_RZERO; INT_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC) THEN
  EXISTS_TAC `(ring_mat2 a (&M * b) (&N * e) d:mat2)` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ]
  THEN REPEAT CONJ_TAC THENL
   [ASM_INT_ARITH_TAC;
    REWRITE_TAC[int_divides] THEN MESON_TAC[];
    INT_ARITH_TAC; INT_ARITH_TAC; INT_ARITH_TAC; INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The right action on Hermite forms preserves Gamma0(N) when (n,N) = 1.     *)
(* ------------------------------------------------------------------------- *)

let HNF_CONJ_GAMMA0 = prove
 (`!N u v w u' v' w' A h.
        coprime(u',N) /\ A IN congruence_subgroup_0 N /\
        ring_matrix_mul integer_ring (ring_mat2 (&u) (&v) (&0) (&w)) A =
        ring_matrix_mul integer_ring h (ring_mat2 (&u') (&v') (&0) (&w'))
        ==> &N divides h$2$1`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`h:mat2`; `A:mat2`] THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[num_coprime] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!x n c c' w:int. coprime(x,n) /\ n divides c /\ w * c = c' * x
                     ==> n divides c'`) THEN
  MAP_EVERY EXISTS_TAC [`&u':int`; `c:int`; `&w:int`] THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let HACT_GAMMA0 = prove
 (`!N n A M.
        ~(n = 0) /\ coprime(n,N) /\ A IN congruence_subgroup_0 N /\
            M IN hecke_matrices n
        ==> ?h. h IN congruence_subgroup_0 N /\
            ring_matrix_mul integer_ring M A =
                ring_matrix_mul integer_ring h (hact n A M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`; `M:mat2`] HACT) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`hact n A M`,`R:mat2`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `h:mat2` THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM] THEN
  UNDISCH_TAC `R IN hecke_matrices n` THEN
  UNDISCH_TAC `M IN hecke_matrices n` THEN
  REWRITE_TAC[IN_HECKE_MATRICES; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `v:num`; `w:num`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u':num`; `v':num`; `w':num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC HNF_CONJ_GAMMA0 THEN
  MAP_EVERY EXISTS_TAC
   [`u:num`; `v:num`; `w:num`; `u':num`; `v':num`; `w':num`; `A:mat2`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!u w n N:num. u * w = n /\ coprime(n,N) ==> coprime(u,N)`) THEN
    MAP_EVERY EXISTS_TAC [`w':num`; `n:num`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `ring_matrix_mul integer_ring (M:mat2) A =
        ring_matrix_mul integer_ring h (R:mat2)` THEN ASM_REWRITE_TAC[]]);;

let HACT_SLASH_GAMMA0 = prove
 (`!N n k f A M z.
        ~(n = 0) /\ coprime(n,N) /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
         ==> modular_slash (&k) B f w = f w) /\
        A IN congruence_subgroup_0 N /\ M IN hecke_matrices n /\
            z IN upper_halfplane
        ==> modular_slash (&k) A (modular_slash (&k) M f) z =
            modular_slash (&k) (hact n A M) f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `A:mat2`; `M:mat2`] HACT) THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `A:mat2`; `M:mat2`] HACT_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`hact n A M`,`R:mat2`) THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (A:mat2) /\
       &0 < ring_matrix_det integer_ring (M:mat2) /\
           &0 < ring_matrix_det integer_ring (h:mat2) /\
        &0 < ring_matrix_det integer_ring (R:mat2)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SL2Z_DET_POS; HNF_DET_POS; GAMMA0_SUBSET_SL2Z; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
  GEN_REWRITE_TAC LAND_CONV [SLASH_APPLY] THEN
  SUBGOAL_THEN `fractional_linear R z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[SLASH_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* Hecke operators T_n on M_k(Gamma0(N)) and S_k(Gamma0(N)), (n,N) = 1.      *)
(* ------------------------------------------------------------------------- *)

let SLASH_HECKE = prove
 (`!n k A f.
        ~(n = 0)
        ==> modular_slash (&k) A (hecke n k f) =
            \z. Cx(&n) pow (k - 1) *
                vsum (hecke_matrices n)
                    (\M. modular_slash (&k) A (modular_slash (&k) M f) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[SLASH_APPLY; hecke] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_HECKE_MATRICES] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
  CONV_TAC COMPLEX_RING);;

let HECKE_INVARIANT_GAMMA0 = prove
 (`!N n k f A z.
        ~(n = 0) /\ coprime(n,N) /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
         ==> modular_slash (&k) B f w = f w) /\
        A IN congruence_subgroup_0 N /\ z IN upper_halfplane
        ==> modular_slash (&k) A (hecke n k f) z = hecke n k f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[SLASH_HECKE] THEN REWRITE_TAC[hecke] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `vsum (hecke_matrices n)
      ((\M. modular_slash (&k) M f z) o hact n A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN MATCH_MP_TAC HACT_SLASH_GAMMA0 THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
           [`hact n A`; `\M. modular_slash (&k) M f z`; `hecke_matrices n`]
           VSUM_IMAGE) THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES; HACT_PERMUTES] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[HACT_INJ]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[]]);;

let HECKE_MODULAR_FORM_GAMMA0 = prove
 (`!N n k f.
        ~(n = 0) /\ coprime(n,N)
        ==> (modular_form k (congruence_subgroup_0 N) f
             ==> modular_form k (congruence_subgroup_0 N) (hecke n k f)) /\
            (cusp_form k (congruence_subgroup_0 N) f
             ==> cusp_form k (congruence_subgroup_0 N) (hecke n k f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MODULAR_FORM_ALT; CUSP_FORM_ALT; modular_form_mult;
              cusp_form_mult;
              COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN
   `!M. M IN hecke_matrices n ==> &0 < ring_matrix_det integer_ring M`
  ASSUME_TAC THENL [ASM_MESON_TAC[HNF_DET_POS]; ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_HECKE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INVARIANT_GAMMA0 THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[SLASH_HECKE] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_VSUM THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN X_GEN_TAC `M:mat2` THEN
    DISCH_TAC THEN
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL [`k:num`; `M:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_HECKE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INVARIANT_GAMMA0 THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[SLASH_HECKE] THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_VSUM THEN
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES] THEN X_GEN_TAC `M:mat2` THEN
    DISCH_TAC THEN
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL [`k:num`; `M:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of T_n f on Gamma0(N).                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_GAMMA0_QEXPANSION = prove
 (`!k N f. modular_form k (congruence_subgroup_0 N) f
           ==> !z. z IN upper_halfplane
                   ==>
                   ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                       (from 0)`,
  REWRITE_TAC[MODULAR_FORM_ALT] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `N:num`; `\A:mat2. Cx(&1)`; `f:complex->complex`]
    MODULAR_FORM_MULT_QEXPANSION) THEN
  ASM_SIMP_TAC[]);;

let CUSP_FORM_GAMMA0_QCOEFF_LINEAR = prove
 (`!k N f g c n.
      cusp_form k (congruence_subgroup_0 N) f /\
          cusp_form k (congruence_subgroup_0 N) g
      ==> qcoefficient (&1) (\z. f z + g z) n =
          qcoefficient (&1) f n + qcoefficient (&1) g n /\
          qcoefficient (&1) (\z. c * f z) n = c * qcoefficient (&1) f n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULAR_FORM_GAMMA0_QEXPANSION o
         MATCH_MP CUSP_FORM_IMP_MODULAR_FORM)) THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `g:complex->complex`;
                   `qcoefficient (&1) (f:complex->complex)`;
                   `qcoefficient (&1) (g:complex->complex)`] QCOEFF_ADD);
    MP_TAC(ISPECL [`&1:real`; `f:complex->complex`;
                   `qcoefficient (&1) (f:complex->complex)`; `c:complex`]
                  QCOEFF_CMUL)] THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let HECKE_QCOEFF_GAMMA0 = prove
 (`!N n k f.
        ~(n = 0) /\ 1 <= k /\ modular_form k (congruence_subgroup_0 N) f
        ==> qcoefficient (&1) (hecke n k f) =
            heckecoeff n k (qcoefficient (&1) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC HECKE_QEXPANSION_SERIES THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_GAMMA0_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The operator U_p for p dividing the level.                                *)
(* ------------------------------------------------------------------------- *)

let upmats = new_definition
 `(upmats:num->mat2->bool) p =
     IMAGE (\b. ring_mat2 (&1) (&b) (&0) (&p)) {b | b < p}`;;

let IN_UPMATS = prove
 (`!p M. M IN upmats p <=> ?b. b < p /\ M = ring_mat2 (&1) (&b) (&0) (&p)`,
  REWRITE_TAC[upmats; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let UPMATS_SUBSET_HNF = prove
 (`!p. upmats p SUBSET hecke_matrices p`,
  REWRITE_TAC[SUBSET; IN_UPMATS; IN_HECKE_MATRICES] THEN
  MESON_TAC[MULT_CLAUSES]);;

let FINITE_UPMATS = prove
 (`!p. ~(p = 0) ==> FINITE(upmats p)`,
  MESON_TAC[FINITE_SUBSET; FINITE_HECKE_MATRICES; UPMATS_SUBSET_HNF]);;

let uop = new_definition
 `uop p k f z =
     Cx(&p) pow (k - 1) * vsum (upmats p) (\M. modular_slash (&k) M f z)`;;

let HNF_CONJ_UPMATS = prove
 (`!N p b u' v' w' A h.
        p divides N /\ A IN congruence_subgroup_0 N /\
        ring_matrix_mul integer_ring (ring_mat2 (&1) (&b) (&0) (&p)) A =
        ring_matrix_mul integer_ring h (ring_mat2 (&u') (&v') (&0) (&w'))
        ==> u' = 1 /\ &N divides h$2$1`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t)) [`h:mat2`; `A:mat2`] THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; MAT2_EQ; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[num_divides] THEN
  MAP_EVERY X_GEN_TAC [`al:int`; `be:int`; `ga:int`; `de:int`;
                       `p1:int`; `q1:int`; `r1:int`; `s1:int`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `u' = 1` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM DIVIDES_ONE; num_divides] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!u a b c d bb p N:int.
        a * d - b * c = &1 /\ p divides N /\ N divides c /\
        u divides a + bb * c /\ u divides p * c
        ==> u divides &1`) THEN
    MAP_EVERY EXISTS_TAC
     [`al:int`; `be:int`; `ga:int`; `de:int`; `&b:int`; `&p:int`;
      `&N:int`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[int_divides] THEN CONJ_TAC THENL
     [EXISTS_TAC `p1:int`; EXISTS_TAC `r1:int`] THEN
    ASM_INT_ARITH_TAC;
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!N c' c p:int. N divides c /\ c' = p * c ==> N divides c'`) THEN
    MAP_EVERY EXISTS_TAC [`ga:int`; `&p:int`] THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC]);;

let UACT = prove
 (`!N p A M.
        ~(p = 0) /\ p divides N /\ A IN congruence_subgroup_0 N /\
            M IN upmats p
        ==> hact p A M IN upmats p /\
            ?h. h IN congruence_subgroup_0 N /\
                ring_matrix_mul integer_ring M A =
                    ring_matrix_mul integer_ring h (hact p A M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group /\
      M IN hecke_matrices p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; UPMATS_SUBSET_HNF; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `A:mat2`; `M:mat2`] HACT) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`hact p A M`,`R:mat2`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `M IN upmats p` THEN
  REWRITE_TAC[IN_UPMATS; IN_HECKE_MATRICES; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `b:num` THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`u':num`; `v':num`; `w':num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `b:num`; `u':num`; `v':num`; `w':num`;
                `A:mat2`; `h:mat2`] HNF_CONJ_UPMATS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_matrix_mul integer_ring (M:mat2) A =
        ring_matrix_mul integer_ring h (R:mat2)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC `v':num` THEN
    UNDISCH_TAC `u' * w' = p:num` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `h:mat2` THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM]]);;

let UACT_PERMUTES = prove
 (`!N p A. ~(p = 0) /\ p divides N /\ A IN congruence_subgroup_0 N
           ==> IMAGE (hact p A) (upmats p) = upmats p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_SIMP_TAC[FINITE_UPMATS] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[UACT];
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_UPMATS] THEN
    ASM_MESON_TAC[HACT_INJ; UPMATS_SUBSET_HNF; SUBSET]]);;

let UACT_SLASH = prove
 (`!N p k f A M z.
        ~(p = 0) /\ p divides N /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
         ==> modular_slash (&k) B f w = f w) /\
        A IN congruence_subgroup_0 N /\ M IN upmats p /\ z IN upper_halfplane
        ==> modular_slash (&k) A (modular_slash (&k) M f) z =
            modular_slash (&k) (hact p A M) f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group /\
      M IN hecke_matrices p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; UPMATS_SUBSET_HNF; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `A:mat2`; `M:mat2`] UACT) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`hact p A M`,`R:mat2`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `h:mat2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (A:mat2) /\
       &0 < ring_matrix_det integer_ring (M:mat2) /\
           &0 < ring_matrix_det integer_ring (h:mat2) /\
        &0 < ring_matrix_det integer_ring (R:mat2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SL2Z_DET_POS; HNF_DET_POS; GAMMA0_SUBSET_SL2Z;
                  UPMATS_SUBSET_HNF; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL] THEN ASM_SIMP_TAC[SLASH_MUL] THEN
  GEN_REWRITE_TAC LAND_CONV [SLASH_APPLY] THEN
  SUBGOAL_THEN `fractional_linear R z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[SLASH_APPLY]);;

let SLASH_UOP = prove
 (`!p k A f.
        ~(p = 0)
        ==> modular_slash (&k) A (uop p k f) =
            \z. Cx(&p) pow (k - 1) *
                vsum (upmats p)
                    (\M. modular_slash (&k) A (modular_slash (&k) M f) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  REWRITE_TAC[SLASH_APPLY; uop] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_UPMATS] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
  CONV_TAC COMPLEX_RING);;

let UOP_INVARIANT = prove
 (`!N p k f A z.
        ~(p = 0) /\ p divides N /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
         ==> modular_slash (&k) B f w = f w) /\
        A IN congruence_subgroup_0 N /\ z IN upper_halfplane
        ==> modular_slash (&k) A (uop p k f) z = uop p k f z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SLASH_UOP] THEN REWRITE_TAC[uop] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `vsum (upmats p) ((\M. modular_slash (&k) M f z) o hact p A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN MATCH_MP_TAC UACT_SLASH THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`hact p A`; `\M. modular_slash (&k) M f z`; `upmats p`]
      VSUM_IMAGE) THEN
    SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_UPMATS] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[HACT_INJ; UPMATS_SUBSET_HNF; SUBSET];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(SPECL [`N:num`; `p:num`; `A:mat2`] UACT_PERMUTES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let UOP_MODULAR_FORM = prove
 (`!N p k f.
        ~(p = 0) /\ p divides N
        ==> (modular_form k (congruence_subgroup_0 N) f
             ==> modular_form k (congruence_subgroup_0 N) (uop p k f)) /\
            (cusp_form k (congruence_subgroup_0 N) f
             ==> cusp_form k (congruence_subgroup_0 N) (uop p k f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MODULAR_FORM_ALT; CUSP_FORM_ALT; modular_form_mult;
              cusp_form_mult;
              COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN `!M. M IN upmats p
      ==> &0 < ring_matrix_det integer_ring M` ASSUME_TAC THENL
   [ASM_MESON_TAC[HNF_DET_POS; UPMATS_SUBSET_HNF; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f holomorphic_on upper_halfplane
       ==> uop p k f holomorphic_on upper_halfplane`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `uop p k f =
         \z. Cx(&p) pow (k - 1) *
             vsum (upmats p) (\M. modular_slash (&k) M f z)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; uop]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_SIMP_TAC[FINITE_UPMATS] THEN
    X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC UOP_INVARIANT THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[SLASH_UOP] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_VSUM THEN
    ASM_SIMP_TAC[FINITE_UPMATS] THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL [`k:num`; `M:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC UOP_INVARIANT THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN ASM_SIMP_TAC[SLASH_UOP] THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_CMUL THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_VSUM THEN
    ASM_SIMP_TAC[FINITE_UPMATS] THEN X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL [`k:num`; `M:mat2`; `f:complex->complex`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* a_n(U_p f) = a_{pn}(f).                                                   *)
(* ------------------------------------------------------------------------- *)

let UOP_QEXPANSION_SERIES = prove
 (`!p k f c.
        ~(p = 0) /\ 1 <= k /\
        (!w. w IN upper_halfplane
         ==> ((\m. c m * nome (&1) w pow m) sums f w) (from 0))
        ==> !z. z IN upper_halfplane
                ==> ((\j. c(p * j) * nome (&1) z pow j) sums uop p k f z)
                    (from 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `uop p k f z =
    (Cx(&p) pow (k - 1) * inv(Cx(&p) pow k)) *
    vsum {b | b < p} (\b. f((Cx(&1) * z + Cx(&b)) / Cx(&p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[uop; upmats] THEN
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; MAT2_EQ; INT_OF_NUM_EQ] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF; SLASH_HNF_APPLY] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `p:num`; `f:complex->complex`; `c:num->complex`;
                 `z:complex`] QSERIES_HECKE_ROW) THEN
  ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&p) pow (k - 1) * inv(Cx(&p) pow k)` o
             MATCH_MP SERIES_COMPLEX_LMUL) THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ_ALT] SUMS_EQ)) THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `k = (k - 1) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB; COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
  SUBGOAL_THEN
   `~(Cx(&p) = Cx(&0)) /\ ~(Cx(&p) pow (k - 1) = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

let UOP_QCOEFF_GAMMA0 = prove
 (`!N p k f.
        ~(p = 0) /\ 1 <= k /\ modular_form k (congruence_subgroup_0 N) f
        ==> qcoefficient (&1) (uop p k f) = \j. qcoefficient (&1) f (p * j)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01] THEN MATCH_MP_TAC UOP_QEXPANSION_SERIES THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_FORM_GAMMA0_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* E_2: q-expansion, holomorphy and periodicity.                             *)
(* ------------------------------------------------------------------------- *)

let e2coeff = new_definition
 `e2coeff n = if n = 0 then Cx(&1) else --Cx(&24) * Cx(&(divisor_sum 1 n))`;;

let E2_QEXPANSION = prove
 (`!z. z IN upper_halfplane
       ==> ((\n. e2coeff n * nome (&1) z pow n) sums mf_e2 z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `nome (&1) z`] LAMBERT_SERIES) THEN
  ASM_SIMP_TAC[NORM_QNOME_1_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:complex` (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `mf_e2 z = Cx(&1) - Cx(&24) * L` SUBST1_TAC THENL
   [REWRITE_TAC[mf_e2] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. e2coeff n * nome (&1) z pow n) sums (--Cx(&24) * L)) (from 1)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `--Cx(&24)` o MATCH_MP
     SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[e2coeff; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    SUMS_OFFSET_REV)) THEN
  REWRITE_TAC[ARITH; NUMSEG_SING; VSUM_SING; e2coeff; complex_pow;
              COMPLEX_MUL_RID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let QCOEFF_E2 = prove
 (`qcoefficient (&1) mf_e2 = e2coeff`,
  MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01; E2_QEXPANSION]);;

let E2_PERIODIC = prove
 (`!z. mf_e2(z + Cx(&1)) = mf_e2 z`,
  SIMP_TAC[mf_e2; QNOME_ADD_PERIOD; REAL_LT_01]);;

let HOLOMORPHIC_ON_E2 = prove
 (`mf_e2 holomorphic_on upper_halfplane`,
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC
   `\z. complex_derivative modular_discriminant z /
       (Cx(&2) * Cx pi * ii * modular_discriminant z)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DELTA) THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
    MP_TAC(SPEC `z:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
    MP_TAC PI_NZ THEN MP_TAC II_NZ THEN
    REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN
      REWRITE_TAC[OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
      REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC) THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX;
                  HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
      REWRITE_TAC[COMPLEX_ENTIRE; MODULAR_DISCRIMINANT_NONZERO; CX_INJ; PI_NZ;
                  II_NZ;
                  REAL_OF_NUM_EQ; ARITH_EQ]]]);;

(* ------------------------------------------------------------------------- *)
(* The transformation law of E_2 under all of SL2(Z).                        *)
(* ------------------------------------------------------------------------- *)

let MAT2_C_JFAC_COCYCLE = prove
 (`!A B z. ring_matrix_det integer_ring B = &1 /\
  ~(automorphy_factor B z = Cx(&0))
           ==> Cx(real_of_int((ring_matrix_mul integer_ring A B)$2$1)) *
               automorphy_factor A (fractional_linear B z) *
                   automorphy_factor B z =
               Cx(real_of_int(B$2$1)) * automorphy_factor B z *
               automorphy_factor A (fractional_linear B z) pow 2 +
               Cx(real_of_int(A$2$1)) *
                   automorphy_factor A (fractional_linear B z)`,
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_DET_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_COMPONENT; AUTOMORPHY_FACTOR_MAT2;
              FRACTIONAL_LINEAR_MAT2] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_eq; int_sub_th; int_mul_th; int_add_th; int_of_num_th] THEN
  REWRITE_TAC[GSYM CX_INJ; CX_SUB; CX_MUL; CX_ADD] THEN
  CONV_TAC COMPLEX_FIELD);;

let E2_TRANSFORM = prove
 (`!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
         ==> mf_e2(fractional_linear A z) =
             automorphy_factor A z pow 2 * mf_e2 z -
             Cx(&6) * ii * Cx(real_of_int(A$2$1)) *
                 automorphy_factor A z / Cx pi`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC SL2Z_INDUCT THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[FRACTIONAL_LINEAR_S; AUTOMORPHY_FACTOR_S; E2_S] THEN
    REWRITE_TAC[sl2_s; RING_MAT2_COMPONENT; int_of_num_th] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[FRACTIONAL_LINEAR_T; AUTOMORPHY_FACTOR_T; E2_PERIODIC] THEN
    REWRITE_TAC[sl2_t; RING_MAT2_COMPONENT; int_of_num_th] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`A:mat2`; `B:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "A") (LABEL_TAC "B")))) THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 < ring_matrix_det integer_ring (A:mat2) /\
         &0 < ring_matrix_det integer_ring (B:mat2) /\
             ~(ring_matrix_det integer_ring A = &0) /\
      ring_matrix_det integer_ring B = &1`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MODULAR_GROUP_CARRIER; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear B z IN upper_halfplane /\
        ~(automorphy_factor B z = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; JFAC_NONZERO_UHP];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MUL_POS; AUTOMORPHY_FACTOR_MUL_POS] THEN
    REMOVE_THEN "A" (MP_TAC o SPEC `fractional_linear B z`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "B" (MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`A:mat2`; `B:mat2`; `z:complex`] MAT2_C_JFAC_COCYCLE) THEN
    ASM_REWRITE_TAC[complex_div] THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `A:mat2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A")) THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
     [UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
      REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC `w = fractional_linear (mat2_adj A) z` THEN
    SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[MAT2_DET_ADJ; INT_LT_01];
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear A w = z /\
        automorphy_factor A w * automorphy_factor (mat2_adj A) z = Cx(&1)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      MP_TAC(SPECL [`A:mat2`; `mat2_adj A`; `z:complex`]
             FRACTIONAL_LINEAR_MUL_POS) THEN
      MP_TAC(SPECL [`A:mat2`; `mat2_adj A`; `z:complex`]
             AUTOMORPHY_FACTOR_MUL_POS) THEN
      ASM_SIMP_TAC[MAT2_DET_ADJ; MAT2_MUL_ADJ_RIGHT; FRACTIONAL_LINEAR_ID;
                   AUTOMORPHY_FACTOR_ID;
                   INT_LT_01; INT_ARITH `~(&1:int = &0)`] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "A" (MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(mat2_adj A)$2$1 = --(A$2$1)` SUBST1_TAC THENL
     [SPEC_TAC(`A:mat2`,`A:mat2`) THEN REWRITE_TAC[FORALL_MAT2] THEN
      REWRITE_TAC[mat2_adj; RING_MAT2_COMPONENT];
      ALL_TAC] THEN
    REWRITE_TAC[int_neg_th; CX_NEG; complex_div] THEN
    UNDISCH_TAC `automorphy_factor A w * automorphy_factor (mat2_adj A) z =
        Cx(&1)` THEN
    CONV_TAC COMPLEX_RING]);;

let E2_SLASH = prove
 (`!A z. A IN group_carrier modular_group /\ z IN upper_halfplane
         ==> modular_slash (&2) A mf_e2 z =
             mf_e2 z - (Cx(&6) * ii * Cx(real_of_int(A$2$1)) / Cx pi) *
                    inv(automorphy_factor A z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SLASH_APPLY; E2_TRANSFORM] THEN
  SUBGOAL_THEN `~(automorphy_factor A z = Cx(&0))` MP_TAC THENL
   [ASM_MESON_TAC[JFAC_NONZERO_UHP; SL2Z_DET_POS]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

let INT_ABS_GE_1 = prove
 (`!x. ~(x = &0) ==> &1 <= abs(real_of_int x)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(INT_ARITH `~(x:int = &0) ==> &1 <= abs x`) THEN
  ASM_REWRITE_TAC[int_le; int_abs_th; int_of_num_th]);;

let NORM_JFAC_GE_1 = prove
 (`!A z. A IN group_carrier modular_group /\ &1 <= Im z
  ==> &1 <= norm(automorphy_factor A z)`,
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; AUTOMORPHY_FACTOR_MAT2] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `c:int = &0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID;
                COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC INT_ABS_GE_1 THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN INT_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(Im(Cx(real_of_int c) * z + Cx(real_of_int d)))` THEN
    REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
    REWRITE_TAC[IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID; REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[INT_ABS_GE_1] THEN
    ASM_REAL_ARITH_TAC]);;

let E2_SLASH_BOUNDED = prove
 (`!A. A IN group_carrier modular_group
  ==> bounded_at_infinity (modular_slash (&2) A mf_e2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`modular_slash (&2) A mf_e2`;
    `\z. mf_e2 z - (Cx(&6) * ii * Cx(real_of_int(A$2$1)) / Cx pi) *
                inv(automorphy_factor A z)`] BOUNDED_AT_INFINITY_EQ) THEN
  ASM_SIMP_TAC[E2_SLASH] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`&1`; `mf_e2`; `e2coeff`] QEXPANSION_BOUNDED) THEN
  REWRITE_TAC[REAL_LT_01; E2_QEXPANSION; BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `c:real`)) THEN
  EXISTS_TAC `B +
      norm(Cx(&6) * ii * Cx(real_of_int((A:mat2)$2$1)) / Cx pi)` THEN
  EXISTS_TAC `max c (&1)` THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:complex) <= b /\ norm(y) <= e ==> norm(x - y) <= b + e`) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_NORM_MUL; NORM_POS_LE];
    MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC NORM_JFAC_GE_1 THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* E_2(z) - N E_2(N z) is a modular form of weight 2 on Gamma0(N).          *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_AT_INFINITY_SUB = prove
 (`!f g. bounded_at_infinity f /\ bounded_at_infinity g
         ==> bounded_at_infinity (\z. f z - g z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z:complex. f z - g z) =
    (\z. f z + --Cx(&1) * g z)` SUBST1_TAC
  THENL [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_ADD THEN
  ASM_SIMP_TAC[BOUNDED_AT_INFINITY_CMUL; ETA_AX]);;

let e2level = new_definition
 `e2level N z = mf_e2 z - Cx(&N) * mf_e2(Cx(&N) * z)`;;

let MOEBIUS_DILATE_CONJ = prove
 (`!N a b e d z.
        ~(automorphy_factor (ring_mat2 a b (&N * e) d) z = Cx(&0))
        ==> Cx(&N) * fractional_linear (ring_mat2 a b (&N * e) d) z =
            fractional_linear (ring_mat2 a (&N * b) e d) (Cx(&N) * z) /\
            automorphy_factor (ring_mat2 a (&N * b) e d) (Cx(&N) * z) =
            automorphy_factor (ring_mat2 a b (&N * e) d) z`,
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2; int_mul_th;
              int_of_num_th; CX_MUL] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

let E2LEVEL_INVARIANT = prove
 (`!N A z. ~(N = 0) /\ A IN congruence_subgroup_0 N /\ z IN upper_halfplane
           ==> modular_slash (&2) A (e2level N) z = e2level N z`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`N:num`; `a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `(ring_mat2 a b (&N * e) d:mat2) IN group_carrier modular_group /\
       (ring_mat2 a (&N * b) e d:mat2) IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN CONJ_TAC THEN
    ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&N) * z IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC UHP_CMUL_NUM THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
  `~(automorphy_factor (ring_mat2 a b (&N * e) d:mat2) z = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[JFAC_NONZERO_UHP; SL2Z_DET_POS]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `a:int`; `b:int`; `e:int`; `d:int`; `z:complex`]
    MOEBIUS_DILATE_CONJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[SLASH_APPLY; e2level] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[E2_TRANSFORM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; int_mul_th; int_of_num_th; CX_MUL;
              complex_div] THEN
  UNDISCH_TAC `~(automorphy_factor (ring_mat2 a b (&N * e) d:mat2) z = Cx(&0))`
  THEN
  CONV_TAC COMPLEX_FIELD);;

let SLASH_E2LEVEL = prove
 (`!N A. modular_slash (&2) A (e2level N) =
         \z. modular_slash (&2) A mf_e2 z -
             Cx(&N) *
                 modular_slash (&2) A
                     (modular_slash (&2) (ring_mat2 (&N) (&0) (&0) (&1)) mf_e2)
                         z`,
  REWRITE_TAC[SLASH_DILATE] THEN
  REWRITE_TAC[FUN_EQ_THM; SLASH_APPLY; e2level] THEN
  REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let E2LEVEL_MODULAR_FORM = prove
 (`!N. ~(N = 0) ==> modular_form 2 (congruence_subgroup_0 N) (e2level N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <
      ring_matrix_det integer_ring (ring_mat2 (&N) (&0) (&0) (&1):mat2)`
      ASSUME_TAC
      THENL
   [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_RZERO;
                INT_SUB_RZERO;
                INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `e2level N =
      \z. mf_e2 z -
          Cx(&N) *
              modular_slash (&2) (ring_mat2 (&N) (&0) (&0) (&1):mat2) mf_e2 z`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; e2level; SLASH_DILATE]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN REWRITE_TAC[ETA_AX] THEN
    REWRITE_TAC[HOLOMORPHIC_ON_E2] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_E2];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC E2LEVEL_INVARIANT THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN REWRITE_TAC[SLASH_E2LEVEL] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_SUB THEN
    ASM_SIMP_TAC[E2_SLASH_BOUNDED; ETA_AX] THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`2`; `(ring_mat2 (&N) (&0) (&0) (&1):mat2)`; `mf_e2`]
      SLASH_AT_INFINITY_ALL) THEN
    ASM_SIMP_TAC[E2_SLASH_BOUNDED]]);;

(* ------------------------------------------------------------------------- *)
(* M_2(Gamma0(2)) and M_2(Gamma0(3)) are one-dimensional.                    *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_level_saved_interface;;
