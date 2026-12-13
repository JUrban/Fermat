(* ========================================================================= *)
(* Nebentypus on Gamma1(N): the cusp forms for Gamma1(N) on which the        *)
(* diamond operators act by a character chi (gamma1_has_nebentypus N k chi   *)
(* f).                                                                       *)
(*                                                                           *)
(*   GAMMA1_HAS_NEBENTYPUS_IFF_CHAR: for a Dirichlet character chi mod N     *)
(*   these are the cusp forms with character chi (cusp_form_char), and the   *)
(*   diamond <d> acts as chi(d) (GAMMA1_NEBENTYPUS_DIAMOND).                 *)
(*                                                                           *)
(*   GAMMA1_NEBENTYPUS_QCOEFF_HECKE: for (n,N) = 1 the q-coefficients of     *)
(*   T_n f (heckeg1) are those of the Hecke operator with character chi      *)
(*   (heckewcoeff), and T_n preserves the nebentypus                         *)
(*   (GAMMA1_NEBENTYPUS_HECKE).                                              *)
(*                                                                           *)
(*   GAMMA1_NEBENTYPUS_DEGENERACY: for M d | N, f(d z) has the nebentypus    *)
(*   chi extended to level N.                                                *)
(*                                                                           *)
(*   GAMMA1_UOP_CUSP_FORM: U_p with p | N preserves S_k(Gamma1(N)), with     *)
(*   the q-coefficients a_(p n) (GAMMA1_UOP_QCOEFF), and the nebentypus      *)
(*   (GAMMA1_NEBENTYPUS_UOP).                                                *)
(*                                                                           *)
(*   GAMMA1_DEPLETION: for m /= 0 and f in S_k(Gamma1(N)) there is g in      *)
(*   S_k(Gamma1(N m^2)) with the coefficients a_n of f for n prime to m and  *)
(*   0 for the others (with nebentypus: GAMMA1_NEBENTYPUS_DEPLETION).        *)
(*                                                                           *)
(* Proofs. The character projection of a form with nebentypus chi is the     *)
(* form itself (CHARPROJ_SELF_DIAMOND, since |chi(d)| = 1 on the units); T_n *)
(* comes from HECKEG1_CHAR and HECKEW_QCOEFF_CHAR, the degeneracy maps from  *)
(* MODULAR_FORM_CHAR_DILATE_LIFT and the vanishing at infinity of f | A for  *)
(* every A in SL2(Z) (CUSP_FORM_CHAR_DILATE_LIFT). U_p and the depletion go  *)
(* through the character decomposition of S_k(Gamma1(N))                     *)
(* (MODULAR_FORM_GAMMA1_CHAR_DECOMPOSITION): UOP_CUSP_FORM_CHAR on each      *)
(* component, and the twist of each component by the principal character mod *)
(* m (TWIST_ANY).                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 12 of the 20 theorems of this file are kept.  *)

needs "FLT/mf_arith.ml";;
let mf_nebentypus_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Nebentypus on Gamma1(N): cusp forms on which the diamond operators act by *)
(* a character chi, which for a Dirichlet character mod N are the cusp forms *)
(* with character chi.                                                       *)
(* ------------------------------------------------------------------------- *)

let gamma1_has_nebentypus = new_definition
 `gamma1_has_nebentypus N k (chi:num->complex) f <=>
    cusp_form k (congruence_subgroup_1 N) f /\
    !d z. coprime(d,N) /\ z IN upper_halfplane
        ==> diamond N k (&d) f z = chi d * f z`;;

let CHARPROJ_SELF_DIAMOND = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\
        (!d z. coprime(d,N) /\ z IN upper_halfplane
         ==> diamond N k (&d) f z = chi d * f z)
        ==> !z. z IN upper_halfplane ==> charproj N k chi f z = f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[charproj] THEN
  SUBGOAL_THEN
   `vsum {d | d < N /\ coprime(d,N)}
         (\d. cnj(chi d) * diamond N k (&d) f z) =
    vsum {d | d < N /\ coprime(d,N)} (\d. (f:complex->complex) z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_NORM th]) THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID] THEN
    ASM_MESON_TAC[COPRIME_SYM];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CONST; FINITE_UNITS_MOD; CARD_UNITS_MOD; COMPLEX_CMUL] THEN
  SUBGOAL_THEN `~(Cx(&(phi N)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; PHI_EQ_0] THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_FIELD]);;

let GAMMA1_HAS_NEBENTYPUS_IFF_CHAR = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi
        ==> (gamma1_has_nebentypus N k chi f <=> cusp_form_char k N chi f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma1_has_nebentypus] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
           CHARPROJ_SELF_DIAMOND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:num`; `N:num`; `chi:num->complex`;
                   `charproj N k chi f`; `f:complex->complex`]
           CUSP_FORM_CHAR_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CHARPROJ_CUSP_FORM THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_CHAR_GAMMA1 THEN ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_CHAR THEN
      ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR]]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators T_n with (n,N) = 1 on forms with nebentypus: their    *)
(* q-coefficients, and the space is preserved.                               *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_NEBENTYPUS_QCOEFF_HECKE = prove
 (`!N k chi f n.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ coprime(n,N) /\
        1 <= k /\ gamma1_has_nebentypus N k chi f
        ==> qcoefficient (&1) (heckeg1 N n k f) =
            heckewcoeff chi n k (qcoefficient (&1) f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `modular_form_char k N chi f` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR;
                  CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `qcoefficient (&1) (heckew chi n k f)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKEG1_CHAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HECKEW_QCOEFF_CHAR THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[]]);;

let GAMMA1_NEBENTYPUS_HECKE = prove
 (`!N k chi f n.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ coprime(n,N) /\
        gamma1_has_nebentypus N k chi f
        ==> gamma1_has_nebentypus N k chi (heckeg1 N n k f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form_char k N chi f` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR] THEN
  MP_TAC(ISPECL [`k:num`; `N:num`; `chi:num->complex`;
                 `heckeg1 N n k f`; `heckew chi n k f`] CUSP_FORM_CHAR_EQ) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKEG1_CHAR THEN
    ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `chi:num->complex`; `n:num`; `k:num`;
                 `f:complex->complex`] HECKEW_MODULAR_FORM_CHAR) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Degeneracy maps: for M d | N, f(d z) has the nebentypus chi extended to   *)
(* level N.                                                                  *)
(* ------------------------------------------------------------------------- *)

let CUSP_FORM_CHAR_ALT = prove
 (`!k N chi f.
        cusp_form_char k N chi f <=>
        modular_form_char k N chi f /\
        !A. A IN group_carrier modular_group
            ==> ((modular_slash (&k) A f) --> Cx(&0)) at_im_posinfinity`,
  REWRITE_TAC[CUSP_FORM_CHAR_MULT; MODULAR_FORM_CHAR_MULT; cusp_form_mult;
              modular_form_mult] THEN
  SMT_TAC[VANISHING_IMP_BOUNDED_AT_INFINITY]);;

let CUSP_FORM_CHAR_DILATE_LIFT = prove
 (`!k N0 N d chi0 chi f.
        ~(N0 = 0) /\ ~(N = 0) /\ ~(d = 0) /\ (N0 * d) divides N /\
        dirichlet_character N0 chi0 /\
        (!a. coprime(a,N) ==> chi a = chi0 a) /\
        cusp_form_char k N0 chi0 f
        ==> cusp_form_char k N chi (\z. f(Cx(&d) * z))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CUSP_FORM_CHAR_ALT] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_CHAR_DILATE_LIFT THEN
    MAP_EVERY EXISTS_TAC [`N0:num`; `chi0:num->complex`] THEN
    ASM_SIMP_TAC[CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR];
    REWRITE_TAC[GSYM(SPEC `k:num` SLASH_DILATE)] THEN
    MP_TAC(SPECL
           [`k:num`; `(ring_mat2 (&d) (&0) (&0) (&1):int^2^2)`;
            `f:complex->complex`]
           SLASH_AT_INFINITY_ALL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INT_MUL_RID; INT_MUL_RZERO;
                  INT_SUB_RZERO;
                  INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
    UNDISCH_TAC `cusp_form_char k N0 chi0 f` THEN
    SIMP_TAC[CUSP_FORM_CHAR_ALT]]);;

let GAMMA1_NEBENTYPUS_DEGENERACY = prove
 (`!N M d k chi f.
        ~(N = 0) /\ ~(d = 0) /\ (M * d) divides N /\
        dirichlet_character M chi /\ gamma1_has_nebentypus M k chi f
        ==> gamma1_has_nebentypus N k
              (\a. if coprime(a,N) then chi a else Cx(&0))
              (\z. f(fractional_linear (ring_mat2 (&d) (&0) (&0) (&1)) z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(M = 0) /\ M divides N` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(M * d) divides N` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO];
      UNDISCH_TAC `(M * d) divides N` THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_character N (\a. if coprime(a,N) then chi a else Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR; MOEBIUS_HECKE_DIAG_MATRIX] THEN
  MATCH_MP_TAC CUSP_FORM_CHAR_DILATE_LIFT THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `chi:num->complex`] THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR]);;

(* ------------------------------------------------------------------------- *)
(* U_p on S_k(Gamma1(N)) for p | N, through the character decomposition, and *)
(* its q-coefficients.                                                       *)
(* ------------------------------------------------------------------------- *)

let QEXP1_GAMMA1 = prove
 (`!k N f. modular_form k (congruence_subgroup_1 N) f ==> qexp1 f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[qexp1] THEN
  MATCH_MP_TAC MODULAR_FORM_QEXPANSION_WIDTH THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 N`] THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION; LE_REFL]);;

let GAMMA1_UOP_QCOEFF = prove
 (`!N p k f.
        ~(p = 0) /\ 1 <= k /\ modular_form k (congruence_subgroup_1 N) f
        ==> qcoefficient (&1) (uop p k f) = \n. qcoefficient (&1) f (p * n)`,
  MESON_TAC[UOP_QCOEFF_QEXP1; QEXP1_GAMMA1]);;

let GAMMA1_NEBENTYPUS_UOP = prove
 (`!N p k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(p = 0) /\ p divides N /\
        gamma1_has_nebentypus N k chi f
        ==> gamma1_has_nebentypus N k chi (uop p k f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `uop p k f`]
         GAMMA1_HAS_NEBENTYPUS_IFF_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC UOP_CUSP_FORM_CHAR THEN
  ASM_MESON_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR]);;

(* ------------------------------------------------------------------------- *)
(* Depletion: the twist by the principal character mod m keeps the           *)
(* coefficients a_n with n prime to m and kills the others, at level N m^2.  *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_DEPLETION = prove
 (`!N m k f.
        1 <= k /\ ~(N = 0) /\ ~(m = 0) /\
            cusp_form k (congruence_subgroup_1 N) f
        ==> ?g. cusp_form k (congruence_subgroup_1 (N * m EXP 2)) g /\
                !n. qcoefficient (&1) g n =
                    if coprime(n,m) then qcoefficient (&1) f n else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(N * m EXP 2 = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!chi. dirichlet_character N chi
          ==> ?g. cusp_form_char k (N * m EXP 2)
                    (\n. chi n * chi_0 m n pow 2) g /\
                  !n. qcoefficient (&1) g n =
                      chi_0 m n * qcoefficient (&1) (charproj N k chi f) n`
  (X_CHOOSE_TAC `G:(num->complex)->complex->complex` o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `chi:num->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC TWIST_ANY THEN
    ASM_SIMP_TAC[ETA_AX; DIRICHLET_CHARACTER_CHI_0; CHARPROJ_CUSP_FORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!chi. dirichlet_character N chi
          ==> dirichlet_character (N * m EXP 2)
                (\n. (chi:num->complex) n * chi_0 m n pow 2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DIRICHLET_CHARACTER_TWIST THEN
    ASM_REWRITE_TAC[ETA_AX; DIRICHLET_CHARACTER_CHI_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. qcoefficient (&1) f n =
        vsum {chi | dirichlet_character N chi}
             (\chi. qcoefficient (&1) (charproj N k chi f) n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\chi:num->complex. charproj N k chi f`;
                   `{chi | dirichlet_character N chi}`]
           QCOEFF_VSUM1_QEXP1) THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `chi:num->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
      ASM_SIMP_TAC[CHARPROJ_CUSP_FORM];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    SUBGOAL_THEN
     `qcoefficient (&1) f =
      qcoefficient (&1) (\z. vsum {chi | dirichlet_character N chi}
                            (\chi. charproj N k chi f z))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULAR_FORM_GAMMA1_CHAR_DECOMPOSITION THEN
      ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\z. vsum {chi | dirichlet_character N chi}
                       (\chi. (G:(num->complex)->complex->complex) chi z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_VSUM1 THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN
    X_GEN_TAC `chi:num->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC CUSP_FORM_CHAR_GAMMA1 THEN
    EXISTS_TAC `\n. (chi:num->complex) n * chi_0 m n pow 2` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`G:(num->complex)->complex->complex`;
                 `{chi | dirichlet_character N chi}`] QCOEFF_VSUM1_QEXP1) THEN
  REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `chi:num->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N * m EXP 2`;
                          `\n. (chi:num->complex) n * chi_0 m n pow 2`] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `vsum {chi | dirichlet_character N chi}
         (\chi. chi_0 m n * qcoefficient (&1) (charproj N k chi f) n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_DIRICHLET_CHARACTERS] THEN
    REWRITE_TAC[chi_0] THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]]);;

let GAMMA1_NEBENTYPUS_DEPLETION = prove
 (`!N m k chi f.
        1 <= k /\ ~(N = 0) /\ ~(m = 0) /\ dirichlet_character N chi /\
        gamma1_has_nebentypus N k chi f
        ==> ?g. gamma1_has_nebentypus (N * m EXP 2) k
                  (\a. if coprime(a,N * m EXP 2) then chi a else Cx(&0)) g /\
                !n. qcoefficient (&1) g n =
                    if coprime(n,m) then qcoefficient (&1) f n else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form_char k N chi f` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\a. if coprime(a,N * m EXP 2) then chi a else Cx(&0)) =
    (\n. (chi:num->complex) n * chi_0 m n pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; chi_0; COPRIME_RMUL; COPRIME_REXP; ARITH_EQ] THEN
    X_GEN_TAC `a:num` THEN ASM_CASES_TAC `coprime(a:num,m)` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_2; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                    COMPLEX_MUL_LID; COMPLEX_MUL_RID] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(N * m EXP 2 = 0) /\
    dirichlet_character (N * m EXP 2)
      (\n. (chi:num->complex) n * chi_0 m n pow 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_TWIST THEN
    ASM_REWRITE_TAC[ETA_AX; DIRICHLET_CHARACTER_CHI_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR] THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `chi:num->complex`; `chi_0 m`;
                `k:num`; `f:complex->complex`] TWIST_ANY) THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[chi_0] THEN X_GEN_TAC `n:num` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]);;
the_interface := mf_nebentypus_saved_interface;;
