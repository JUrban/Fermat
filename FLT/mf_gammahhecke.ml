(* ========================================================================= *)
(* Forms and Hecke operators for Gamma_H(N).                                 *)
(* Gamma_H(N) (mf_gammah.ml) lies between Gamma1(N) and Gamma0(N); its forms *)
(* are the forms for Gamma1(N) fixed by the diamonds of H.                   *)
(*                                                                           *)
(*   GAMMAH_MODULAR_FORM_IFF_DIAMOND, GAMMAH_CUSP_FORM_IFF_DIAMOND: f is a   *)
(*   form for Gamma_H(N) iff it is a form for Gamma1(N) with <h> f = f on    *)
(*   the upper half plane for every h in H (GAMMAH_SLASH_DIAMOND: f | A =    *)
(*   <h> f for A in Gamma_H(N) with lower right entry h mod N).              *)
(*                                                                           *)
(*   GAMMAH_MODULAR_FORM_CHAR, GAMMAH_CUSP_FORM_CHAR: the forms with a       *)
(*   character trivial on H are forms for Gamma_H(N); GAMMAH_CHARPROJ_ZERO:  *)
(*   the other components of a form for Gamma_H(N) vanish, so it is the sum  *)
(*   of its components over the characters trivial on H                      *)
(*   (GAMMAH_CHAR_DECOMPOSITION).                                            *)
(*                                                                           *)
(*   GAMMAH_HECKE_MODULAR_FORM, GAMMAH_HECKE_CUSP_FORM: T_n with (n,N) = 1   *)
(*   preserves the forms for Gamma_H(N); GAMMAH_UOP_CUSP_FORM and            *)
(*   GAMMAH_DIAMOND_CUSP_FORM: so do U_p with p | N and the diamonds on      *)
(*   cusp forms. GAMMA1_HECKE_CUSP_FORM: T_n preserves S_k(Gamma1(N)).       *)
(*                                                                           *)
(* Proofs. f | A depends only on the lower right entry of A in Gamma0(N) mod *)
(* N for f invariant under Gamma1(N) (SLASH_GAMMA0_CONG), and gamma0d N h    *)
(* lies in Gamma_H(N). T_n commutes with the diamonds (DIAMOND_HECKEG1); U_p *)
(* and the diamonds act on the components through the characters             *)
(* (UOP_CUSP_FORM_CHAR, DIAMOND_CHAR), and the components outside the        *)
(* characters trivial on H vanish.                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 22 theorems of this file are kept.  *)

needs "FLT/mf_gammah.ml";;
needs "FLT/mf_nebentypus.ml";;

(* ------------------------------------------------------------------------- *)
(* The diamond criterion: for A in Gamma_H(N) with lower right entry h mod   *)
(* N, f | A = <h> f for f invariant under Gamma1(N), so the forms for        *)
(* Gamma_H(N) are the forms for Gamma1(N) fixed by the diamonds <h>, h in H. *)
(* ------------------------------------------------------------------------- *)

let ZMOD_UNIT_SUBGROUP_COPRIME = prove
 (`!N H h. zmod_unit_subgroup N H /\ h IN H ==> coprime(h,N)`,
  REWRITE_TAC[zmod_unit_subgroup] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num` (MP_TAC o CONJUNCT2)) THEN
  REWRITE_TAC[num_coprime] THEN CONV_TAC INTEGER_RULE);;

let GAMMA0D_IN_GAMMAH = prove
 (`!N H h. zmod_unit_subgroup N H /\ h IN H ==> gamma0d N (&h) IN gammaH N H`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `&h:int`] GAMMA0D) THEN
  REWRITE_TAC[GSYM num_coprime] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ZMOD_UNIT_SUBGROUP_COPRIME]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[gammaH; IN_ELIM_THM] THEN
  EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[]);;

let GAMMAH_SLASH_DIAMOND = prove
 (`!N H k f A h z.
        zmod_unit_subgroup N H /\ modular_form k (congruence_subgroup_1 N) f /\
        A IN congruence_subgroup_0 N /\ h IN H /\ (A$2$2 == &h) (mod &N) /\
            z IN upper_halfplane
        ==> modular_slash (&k) A f z = diamond N k (&h) f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond] THEN
  MP_TAC(SPECL [`N:num`; `&h:int`] GAMMA0D) THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN
    ASM_MESON_TAC[ZMOD_UNIT_SUBGROUP_COPRIME];
    STRIP_TAC] THEN
  MATCH_MP_TAC SLASH_GAMMA0_CONG THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_INVARIANT THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    MAP_EVERY UNDISCH_TAC
     [`((A:mat2)$2$2 == &h) (mod &N)`;
      `((gamma0d N (&h))$2$2 == &h) (mod &N)`] THEN
    CONV_TAC INTEGER_RULE]);;

let GAMMAH_INVARIANT_IFF_DIAMOND = prove
 (`!N H k f.
        zmod_unit_subgroup N H /\ modular_form k (congruence_subgroup_1 N) f
        ==>
        ((!A z. A IN gammaH N H /\ z IN upper_halfplane
          ==> modular_slash (&k) A f z = f z) <=>
             (!h z. h IN H /\ z IN upper_halfplane
              ==> diamond N k (&h) f z = f z))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[diamond] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[GAMMA0D_IN_GAMMAH];
    UNDISCH_TAC `A IN gammaH N H` THEN REWRITE_TAC[gammaH; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC)) THEN
    TRANS_TAC EQ_TRANS `diamond N k (&h) f z` THEN CONJ_TAC THENL
     [MATCH_MP_TAC GAMMAH_SLASH_DIAMOND THEN EXISTS_TAC `H:num->bool` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let GAMMAH_MODULAR_FORM_IFF_DIAMOND = prove
 (`!N H k f.
        zmod_unit_subgroup N H
        ==> (modular_form k (gammaH N H) f <=>
             modular_form k (congruence_subgroup_1 N) f /\
             !h z. h IN H /\ z IN upper_halfplane
                 ==> diamond N k (&h) f z = f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `congruence_subgroup_1 N SUBSET gammaH N H` ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA1_SUBSET_GAMMAH THEN
    ASM_MESON_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `modular_form k (congruence_subgroup_1 N) f` ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_FORM_ALT] THEN
      MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
      EXISTS_TAC `gammaH N H` THEN ASM_REWRITE_TAC[GSYM MODULAR_FORM_ALT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `H:num->bool`; `k:num`; `f:complex->complex`]
           GAMMAH_INVARIANT_IFF_DIAMOND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `modular_form k (gammaH N H) f` THEN
    SIMP_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID];
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `H:num->bool`; `k:num`; `f:complex->complex`]
           GAMMAH_INVARIANT_IFF_DIAMOND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `modular_form k (congruence_subgroup_1 N) f` THEN
    REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
    ASM_MESON_TAC[]]);;

let GAMMAH_CUSP_FORM_IFF_DIAMOND = prove
 (`!N H k f.
        zmod_unit_subgroup N H
        ==> (cusp_form k (gammaH N H) f <=>
             cusp_form k (congruence_subgroup_1 N) f /\
             !h z. h IN H /\ z IN upper_halfplane
                 ==> diamond N k (&h) f z = f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `congruence_subgroup_1 N SUBSET gammaH N H` ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA1_SUBSET_GAMMAH THEN
    ASM_MESON_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `cusp_form k (congruence_subgroup_1 N) f` ASSUME_TAC THENL
     [REWRITE_TAC[CUSP_FORM_ALT] THEN MATCH_MP_TAC CUSP_FORM_MULT_SUBSET THEN
      EXISTS_TAC `gammaH N H` THEN ASM_REWRITE_TAC[GSYM CUSP_FORM_ALT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `H:num->bool`; `k:num`; `f:complex->complex`]
           GAMMAH_INVARIANT_IFF_DIAMOND) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `cusp_form k (gammaH N H) f` THEN
    SIMP_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID];
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `H:num->bool`; `k:num`; `f:complex->complex`]
           GAMMAH_INVARIANT_IFF_DIAMOND) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN DISCH_TAC THEN
    UNDISCH_TAC `cusp_form k (congruence_subgroup_1 N) f` THEN
    REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Characters trivial on H: their forms are forms for Gamma_H(N), the other  *)
(* components of a form for Gamma_H(N) vanish, and the form is the sum of    *)
(* its components over the characters trivial on H.                          *)
(* ------------------------------------------------------------------------- *)

let GAMMAH_CUSP_FORM_CHAR = prove
 (`!N H k chi f.
        ~(N = 0) /\ zmod_unit_subgroup N H /\ dirichlet_character N chi /\
        (!h. h IN H ==> chi h = Cx(&1)) /\ cusp_form_char k N chi f
        ==> cusp_form k (gammaH N H) f`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GAMMAH_CUSP_FORM_IFF_DIAMOND] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[CUSP_FORM_CHAR_GAMMA1]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`;
                `h:num`; `z:complex`] DIAMOND_CHAR) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LID; CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[ZMOD_UNIT_SUBGROUP_COPRIME]);;

let CHARPROJ_UHP_EQ = prove
 (`!N k chi f g z.
        (!w. w IN upper_halfplane ==> f w = g w) /\ z IN upper_halfplane
        ==> charproj N k chi f z = charproj N k chi g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[charproj; diamond] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SL2Z_DET_POS THEN MATCH_MP_TAC GAMMA0D_SL2Z THEN
  ASM_REWRITE_TAC[GSYM num_coprime]);;

let GAMMAH_CHARPROJ_ZERO = prove
 (`!N H k chi f h.
        ~(N = 0) /\ zmod_unit_subgroup N H /\ dirichlet_character N chi /\
        h IN H /\ ~(chi h = Cx(&1)) /\ modular_form k (gammaH N H) f
        ==> !z. z IN upper_halfplane ==> charproj N k chi f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `H:num->bool`; `k:num`; `f:complex->complex`]
         GAMMAH_MODULAR_FORM_IFF_DIAMOND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`;
                `h:num`; `z:complex`] CHARPROJ_DIAMOND) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ZMOD_UNIT_SUBGROUP_COPRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `charproj N k chi (diamond N k (&h) f) z = charproj N k chi f z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CHARPROJ_UHP_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~((chi:num->complex) h = Cx(&1))` THEN
  CONV_TAC COMPLEX_FIELD);;

let GAMMAH_CHAR_DECOMPOSITION = prove
 (`!N H k f.
        ~(N = 0) /\ zmod_unit_subgroup N H /\ modular_form k (gammaH N H) f
        ==> !z. z IN upper_halfplane
                ==> f z = vsum {chi | dirichlet_character N chi /\
                                      !h. h IN H ==> chi h = Cx(&1)}
                               (\chi. charproj N k chi f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`]
         MODULAR_FORM_GAMMA1_CHAR_DECOMPOSITION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GAMMAH_MODULAR_FORM_IFF_DIAMOND]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC VSUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
  X_GEN_TAC `chi:num->complex` THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?h. h IN H /\ ~((chi:num->complex) h = Cx(&1))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `H:num->bool`; `k:num`; `chi:num->complex`;
                `f:complex->complex`; `h:num`] GAMMAH_CHARPROJ_ZERO) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* U_p with p | N and the diamond operators preserve S_k(Gamma_H(N)),        *)
(* through the components with characters trivial on H.                      *)
(* ------------------------------------------------------------------------- *)

let GAMMAH_DIAMOND_CUSP_FORM = prove
 (`!N H k f d.
        ~(N = 0) /\ zmod_unit_subgroup N H /\ coprime(d,N) /\
        cusp_form k (gammaH N H) f
        ==> cusp_form k (gammaH N H) (diamond N k (&d) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `X = {chi | dirichlet_character N chi /\
              !h. h IN H ==> chi h = Cx(&1)}` THEN
  SUBGOAL_THEN `FINITE(X:(num->complex)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{chi | dirichlet_character N chi}` THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form k (congruence_subgroup_1 N) f` ASSUME_TAC THENL
   [ASM_SMT_TAC[GAMMAH_CUSP_FORM_IFF_DIAMOND]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:num`; `gammaH N H`; `diamond N k (&d) f`;
    `\z. vsum X (\chi. (chi:num->complex) d * charproj N k chi f z)`]
   CUSP_FORM_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `diamond N k (&d) (\w. vsum X (\chi. charproj N k chi f w)) z` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[diamond] THEN MATCH_MP_TAC SLASH_UHP_EQ THEN
      ASM_SIMP_TAC[SL2Z_DET_POS; GAMMA0D_SL2Z; GSYM num_coprime] THEN
      EXPAND_TAC "X" THEN MATCH_MP_TAC GAMMAH_CHAR_DECOMPOSITION THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
      REWRITE_TAC[diamond] THEN ASM_SIMP_TAC[SLASH_VSUM; ETA_AX] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `chi:num->complex` THEN
      EXPAND_TAC "X" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM diamond] THEN MATCH_MP_TAC DIAMOND_CHAR THEN
      ASM_SIMP_TAC[CHARPROJ_MODULAR_FORM; CUSP_FORM_IMP_MODULAR_FORM]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CUSP_FORM_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `chi:num->complex` THEN EXPAND_TAC "X" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC GAMMAH_CUSP_FORM_CHAR THEN
  EXISTS_TAC `chi:num->complex` THEN
  ASM_SIMP_TAC[CHARPROJ_CUSP_FORM; ETA_AX]);;

let MODULAR_FORM_GAMMAH_OF_SLASH_EQ = prove
 (`!k N H f. modular_form k (congruence_subgroup_1 N) f /\
            (!A z. A IN gammaH N H /\ z IN upper_halfplane
             ==> modular_slash (&k) A f z = f z)
            ==> modular_form k (gammaH N H) f`,
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
  MESON_TAC[]);;

let GAMMAH_FAMILY_VSUM_SLASH_GAMMA0 = prove
 (`!M H k (h:num->complex->complex).
        ~(M = 0) /\ zmod_unit_subgroup M H /\ (!j. j IN H ==> j < M) /\
        (!t. modular_form k (congruence_subgroup_1 M) (h t)) /\
        (!t A z.
           A IN congruence_subgroup_0 M /\ z IN upper_halfplane
           ==> modular_slash (&k) A (h t) z =
               h ((t * num_of_int(A$2$2 rem &M)) MOD M) z)
        ==> ?V. (!t. modular_form k (gammaH M H) (V t)) /\
                (!t. V t = (\z. vsum H (\j. h ((t * j) MOD M) z))) /\
                (!t A z.
                   A IN congruence_subgroup_0 M /\ z IN upper_halfplane
                   ==> modular_slash (&k) A (V t) z =
                       V ((t * num_of_int(A$2$2 rem &M)) MOD M) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (H:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{j:num | j < M}` THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
            ==> modular_slash (&k) A (\z. vsum H (\j. h ((t * j) MOD M) z)) z =
                vsum H (\j. h (((t * num_of_int(A$2$2 rem &M)) MOD M * j)
                               MOD M) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `A:mat2`; `Cx(&1)`; `H:num->bool`;
                   `\j:num. Cx(&1)`;
                   `\j:num. (h:num->complex->complex) ((t * j) MOD M)`;
                   `z:complex`] SLASH_CMUL_VSUM) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[MOD_MULT_LMOD] THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. modular_form k (congruence_subgroup_1 M)
       (\z. vsum H (\j. h ((t * j) MOD M) z))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:num`; `congruence_subgroup_1 M`;
                   `\j:num. (h:num->complex->complex) ((t * j) MOD M)`;
                   `\j:num. Cx(&1)`; `H:num->bool`] MODULAR_FORM_VSUM) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  EXISTS_TAC
   `\t z. vsum H (\j. (h:num->complex->complex) ((t * j) MOD M) z)` THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:num` THEN
  MATCH_MP_TAC MODULAR_FORM_GAMMAH_OF_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`A:mat2`; `z:complex`] THEN
  REWRITE_TAC[gammaH; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `h0:num` STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `num_of_int((A:mat2)$2$2 rem &M) = h0` SUBST1_TAC THENL
   [MP_TAC(SPECL [`M:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `M:num` THEN
    ASM_SIMP_TAC[num_congruent] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&(num_of_int((A:mat2)$2$2 rem &M)) == A$2$2) (mod &M)`;
      `((A:mat2)$2$2 == &h0) (mod &M)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  UNDISCH_TAC `zmod_unit_subgroup M H` THEN REWRITE_TAC[zmod_unit_subgroup] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?b0. b0 IN H /\ (h0 * b0 == 1) (mod M)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. a IN H /\ b IN H ==> (a * b) MOD M IN H` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?c. c IN H /\ c MOD M = (a * b) MOD M` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM CONG; num_congruent; GSYM INT_OF_NUM_MUL] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `c MOD M = c` (fun th -> ASM_SMT_TAC[th]) THEN
    MATCH_MP_TAC MOD_LT THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\j:num. (h:num->complex->complex) ((t * j) MOD M) z`;
                 `\j:num. (h0 * j) MOD M`; `H:num->bool`] VSUM_BIJECTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:num` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `(b0 * y) MOD M` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[MOD_MULT_RMOD] THEN
      SUBGOAL_THEN `y MOD M = y` (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th])
      THENL [MATCH_MP_TAC MOD_LT THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM CONG] THEN UNDISCH_TAC `(h0 * b0 == 1) (mod M)` THEN
      CONV_TAC NUMBER_RULE;
      MAP_EVERY X_GEN_TAC [`x1:num`; `x2:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `!x. x IN H ==> (b0 * (h0 * x) MOD M) MOD M = x` MP_TAC
      THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[MOD_MULT_RMOD] THEN
        SUBGOAL_THEN `x MOD M = x`
         (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th])
        THENL [MATCH_MP_TAC MOD_LT THEN ASM_SMT_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[GSYM CONG] THEN UNDISCH_TAC `(h0 * b0 == 1) (mod M)` THEN
        CONV_TAC NUMBER_RULE;
        DISCH_THEN(fun th -> MP_TAC(SPEC `x1:num` th) THEN
                             MP_TAC(SPEC `x2:num` th)) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[MOD_MULT_LMOD; MOD_MULT_RMOD] THEN REWRITE_TAC[MULT_AC]]);;
