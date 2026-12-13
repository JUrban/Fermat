(* ========================================================================= *)
(* Modular forms with character: the Sturm bound for M_k(Gamma0(N),chi),     *)
(* diamond operators, and the decomposition of M_k(Gamma1(N)) into the       *)
(* spaces M_k(N,chi).                                                        *)
(*                                                                           *)
(* For a Dirichlet character chi mod N, chi(d)^phi(N) = 1 for every          *)
(* lower-right entry d of a matrix in Gamma0(N) (ZCHAR_GAMMA0_ROOT). So      *)
(* f^phi(N) is in M_(phi(N) k)(Gamma0(N)) whenever f is in M_k(N,chi)        *)
(* (MODULAR_FORM_CHAR_POW_PHI), and f^r vanishes to order r s at infinity if *)
(* f vanishes to order s (QSERIES_POW_VANISH). The Sturm bound for Gamma0(N) *)
(* then gives the same bound for M_k(N,chi) (STURM_GAMMA0_CHAR,              *)
(* STURM_GAMMA0_CHAR_EQ).                                                    *)
(*                                                                           *)
(* Every unit d mod N is the lower-right entry of some gamma0d N d in        *)
(* Gamma0(N) (GAMMA0D). Two such matrices differ by an element of Gamma1(N)  *)
(* (GAMMA0_MUL_ADJ_GAMMA1), so on M_k(Gamma1(N)) the diamond operator <d> f  *)
(* = f|gamma0d N d depends only on d mod N (DIAMOND_CONG), with <1> = id     *)
(* (DIAMOND_ONE) and <d> f | A = <d a_22(A)> f for A in Gamma0(N)            *)
(* (DIAMOND_SLASH).                                                          *)
(*                                                                           *)
(* The projection                                                            *)
(*   charproj N k chi f = phi(N)^(-1) sum_{d unit mod N} cnj(chi d) <d> f    *)
(* transforms by chi under Gamma0(N) (CHARPROJ_SLASH), by reindexing the     *)
(* units (VSUM_UNITS_REINDEX), so it lies in M_k(N,chi)                      *)
(* (CHARPROJ_MODULAR_FORM). By the orthogonality of characters, f is the sum *)
(* of its projections (MODULAR_FORM_GAMMA1_CHAR_DECOMPOSITION). Spaces for   *)
(* distinct characters meet only in 0 (CHAR_SPACES_DISJOINT), and the        *)
(* projections are idempotent and orthogonal (CHARPROJ_SELF,                 *)
(* CHARPROJ_OTHER), so M_k(Gamma1(N)) is the direct sum of the M_k(N,chi).   *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 36 theorems of this file are kept.  *)

needs "FLT/mf_level.ml";;
let mf_character_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Sturm bound for M_k(Gamma0(N), chi): f^phi(N) has trivial character.  *)
(* ------------------------------------------------------------------------- *)

let ZCHAR_NUM = prove
 (`!N chi n. ~(N = 0) /\ dirichlet_character N chi
             ==> chi (num_of_int ((&n) rem &N)) = chi n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[num_congruent] THEN
  SUBGOAL_THEN `&(num_of_int(&n rem &N)) = &n rem &N` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    REWRITE_TAC[INT_REM_MOD_SELF]]);;

let ZCHAR_GAMMA0_ROOT = prove
 (`!N chi A. ~(N = 0) /\ dirichlet_character N chi /\
  A IN congruence_subgroup_0 N
             ==> chi (num_of_int ((A$2$2) rem &N)) pow phi N = Cx(&1)`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_ROOT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[num_coprime] THEN
  SUBGOAL_THEN `&(num_of_int(d rem &N)) = d rem &N` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:int`; `&N:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(&N:int) divides c` THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN
  SPEC_TAC(`d rem &N`,`r:int`) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let ZCHAR_MAT2_T = prove
 (`!N chi. ~(N = 0) /\ dirichlet_character N chi
           ==> chi (num_of_int ((sl2_t$2$2) rem &N)) = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sl2_t; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[ZCHAR_NUM] THEN ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]);;

let MODULAR_FORM_CHAR_QEXPANSION = prove
 (`!k N chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ modular_form_char k N chi f
        ==> !z. z IN upper_halfplane
                ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
                    (from 0)`,
  REWRITE_TAC[MODULAR_FORM_CHAR_MULT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULAR_FORM_MULT_QEXPANSION THEN
  MAP_EVERY EXISTS_TAC
   [`k:num`; `N:num`; `\(A:mat2). (chi:num->complex)
    (num_of_int ((A$2$2) rem &N))`] THEN
  ASM_SIMP_TAC[ZCHAR_MAT2_T]);;

(* ------------------------------------------------------------------------- *)
(* Lifts of units mod N to Gamma0(N), and Gamma0(N) modulo Gamma1(N).        *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_EXISTS_D = prove
 (`!N d. coprime(d,&N) ==> ?A. A IN congruence_subgroup_0 N /\ A$2$2 = d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_coprime] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_TAC `y:int`)) THEN
  EXISTS_TAC `(ring_mat2 x (--y) (&N) d:mat2)` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT; INTEGER_RULE
              `!n:int. n
              divides n`] THEN
  UNDISCH_TAC `d * x + &N * y:int = &1` THEN CONV_TAC INT_RING);;

let gamma0d = new_definition
 `gamma0d N d = @A. A IN congruence_subgroup_0 N /\ (A$2$2 == d) (mod &N)`;;

let GAMMA0D = prove
 (`!N d. coprime(d,&N)
         ==> gamma0d N d IN congruence_subgroup_0 N /\
             ((gamma0d N d)$2$2 == d) (mod &N)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[gamma0d] THEN
  CONV_TAC SELECT_CONV THEN
  FIRST_ASSUM(X_CHOOSE_TAC `A:mat2` o MATCH_MP GAMMA0_EXISTS_D) THEN
  EXISTS_TAC `A:mat2` THEN
  ASM_REWRITE_TAC[INTEGER_RULE `!x n:int. (x == x) (mod n)`]);;

let GAMMA0_MUL_ADJ_GAMMA1 = prove
 (`!N A B. A IN congruence_subgroup_0 N /\ B IN congruence_subgroup_0 N /\
  (A$2$2 == B$2$2) (mod &N)
           ==> ring_matrix_mul integer_ring A (mat2_adj B) IN
               congruence_subgroup_1 N`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_GAMMA1;
              INTEGER_MATRIX_MUL_MAT2; mat2_adj;
              RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &1` THEN
    UNDISCH_TAC `a' * d' - b' * c':int = &1` THEN CONV_TAC INT_RING;
    UNDISCH_TAC `(&N:int) divides c` THEN UNDISCH_TAC `(&N:int)
      divides c'` THEN
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `a * d - b * c:int = &1` THEN
    UNDISCH_TAC `(&N:int) divides c` THEN UNDISCH_TAC `(&N:int)
      divides c'` THEN
    UNDISCH_TAC `(d:int == d') (mod &N)` THEN CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `a' * d' - b' * c':int = &1` THEN
    UNDISCH_TAC `(&N:int) divides c` THEN UNDISCH_TAC `(&N:int)
      divides c'` THEN
    UNDISCH_TAC `(d:int == d') (mod &N)` THEN CONV_TAC INTEGER_RULE]);;

let SLASH_GAMMA0_CONG = prove
 (`!N k f A B z.
        (!C w. C IN congruence_subgroup_1 N /\ w IN upper_halfplane
         ==> modular_slash (&k) C f w = f w) /\
        A IN congruence_subgroup_0 N /\ B IN congruence_subgroup_0 N /\
            (A$2$2 == B$2$2) (mod &N) /\
        z IN upper_halfplane
        ==> modular_slash (&k) A f z = modular_slash (&k) B f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `A IN group_carrier modular_group /\
      B IN group_carrier modular_group /\
          ring_matrix_mul integer_ring A (mat2_adj B) IN
              group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET; GAMMA0_MUL_ADJ_GAMMA1;
                  GAMMA1_SUBSET_GAMMA0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A:mat2) =
      ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring A (mat2_adj B)) B` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    SUBGOAL_THEN `ring_matrix_det integer_ring (B:mat2) = &1` (fun th ->
      REWRITE_TAC[MATCH_MP MAT2_MUL_ADJ_LEFT th; INTEGER_MATRIX_MUL_RID]) THEN
    UNDISCH_TAC `(B:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SLASH_MUL_SL2Z] THEN MATCH_MP_TAC SLASH_UHP_EQ THEN
  ASM_SIMP_TAC[SL2Z_DET_POS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GAMMA0_MUL_ADJ_GAMMA1]);;

(* ------------------------------------------------------------------------- *)
(* Diamond operators <d> on M_k(Gamma1(N)).                                  *)
(* ------------------------------------------------------------------------- *)

let diamond = new_definition
 `diamond N k d f = modular_slash (&k) (gamma0d N d) f`;;

let GAMMA0_COPRIME_D = prove
 (`!N A. A IN congruence_subgroup_0 N ==> coprime(A$2$2,&N)`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT]
  THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN
  UNDISCH_TAC `(&N:int) divides c` THEN CONV_TAC INTEGER_RULE);;

let MAT2_D_MUL_GAMMA0 = prove
 (`!N A (B:mat2). A IN congruence_subgroup_0 N
           ==> ((ring_matrix_mul integer_ring A B)$2$2 == A$2$2 * B$2$2)
               (mod &N)`,
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
              INTEGER_MATRIX_MUL_MAT2] THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `(&N:int) divides c` THEN
  CONV_TAC INTEGER_RULE);;

let GAMMA1_INVARIANT = prove
 (`!k N f C w. modular_form k (congruence_subgroup_1 N) f /\
  C IN congruence_subgroup_1 N /\ w IN upper_halfplane
               ==> modular_slash (&k) C f w = f w`,
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult; COMPLEX_MUL_LID] THEN
  MESON_TAC[]);;

let DIAMOND_CONG = prove
 (`!N k f d e z.
        modular_form k (congruence_subgroup_1 N) f /\ coprime(d,&N) /\
            (d == e) (mod &N) /\
        z IN upper_halfplane
        ==> diamond N k d f z = diamond N k e f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond] THEN
  SUBGOAL_THEN `coprime(e,&N)` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:int == e) (mod &N)` THEN
    UNDISCH_TAC `coprime(d:int,&N)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC SLASH_GAMMA0_CONG THEN EXISTS_TAC `N:num` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_INVARIANT THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMA0D] THEN
  MP_TAC(SPECL [`N:num`; `d:int`] GAMMA0D) THEN
  MP_TAC(SPECL [`N:num`; `e:int`] GAMMA0D) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(d:int == e) (mod &N)` THEN
  CONV_TAC INTEGER_RULE);;

let DIAMOND_ONE = prove
 (`!N k f z. modular_form k (congruence_subgroup_1 N) f /\ z IN upper_halfplane
             ==> diamond N k (&1) f z = f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond] THEN
  MATCH_MP_TAC GAMMA1_INVARIANT THEN EXISTS_TAC `N:num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `&1:int`] GAMMA0D) THEN
  REWRITE_TAC[INTEGER_RULE `!n:int. coprime(&1,n)`] THEN
  SPEC_TAC(`gamma0d N (&1)`,`A:mat2`) THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_GAMMA1;
              RING_MAT2_COMPONENT]
  THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(d:int == &1) (mod &N)` THEN
  UNDISCH_TAC `(&N:int) divides c` THEN
  UNDISCH_TAC `a * d - b * c:int = &1` THEN CONV_TAC INTEGER_RULE);;

let DIAMOND_SLASH = prove
 (`!N k f d A z.
        modular_form k (congruence_subgroup_1 N) f /\ coprime(d,&N) /\
            A IN congruence_subgroup_0 N /\
        z IN upper_halfplane
        ==> modular_slash (&k) A (diamond N k d f) z =
            diamond N k (d * A$2$2) f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond] THEN
  SUBGOAL_THEN `coprime(d * (A:mat2)$2$2,&N)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GAMMA0_COPRIME_D) THEN
    UNDISCH_TAC `coprime(d:int,&N)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `d:int`] GAMMA0D) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `gamma0d N d IN group_carrier modular_group /\
      (A:mat2) IN group_carrier modular_group` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SLASH_MUL_SL2Z] THEN
  MATCH_MP_TAC SLASH_GAMMA0_CONG THEN EXISTS_TAC `N:num` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA1_INVARIANT THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GAMMA0D] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `N:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_0) THEN
    REWRITE_TAC[subgroup_of; SL2Z_GROUP] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `d * (A:mat2)$2$2`] GAMMA0D) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `gamma0d N d`; `A:mat2`] MAT2_D_MUL_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `((gamma0d N d)$2$2 == d) (mod &N)` THEN
  UNDISCH_TAC
   `((gamma0d N (d * (A:mat2)$2$2))$2$2 == d * A$2$2) (mod &N)` THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The projection of M_k(Gamma1(N)) onto M_k(N,chi).                         *)
(* ------------------------------------------------------------------------- *)

let COPRIME_MOD_EQ = prove
 (`!a n. coprime(a MOD n,n) <=> coprime(a,n)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:num`; `a:num`; `n:num`] CONG_LMOD) THEN
  REWRITE_TAC[CONG_REFL] THEN CONV_TAC NUMBER_RULE);;

let VSUM_UNITS_REINDEX = prove
 (`!N r r' (g:num->complex).
        ~(N = 0) /\ (r * r' == 1) (mod N)
        ==> vsum {d | d < N /\ coprime(d,N)} (\d. g((d * r) MOD N)) =
            vsum {d | d < N /\ coprime(d,N)} g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(r,N) /\ coprime(r',N)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(r * r' == 1) (mod N)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\d. (d * r) MOD N` THEN EXISTS_TAC `\d. (d * r') MOD N` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; MOD_MULT_LMOD; COPRIME_MOD_EQ; COPRIME_LMUL] THEN
  CONJ_TAC THEN X_GEN_TAC `d:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `d MOD N` THEN
  (CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[MOD_LT]]) THEN
  REWRITE_TAC[GSYM CONG] THEN
  UNDISCH_TAC `(r * r' == 1) (mod N)` THEN CONV_TAC NUMBER_RULE);;

let GAMMA0_D_RESIDUE = prove
 (`!N A. ~(N = 0) /\ A IN congruence_subgroup_0 N
         ==> num_of_int(A$2$2 rem &N) < N /\
             coprime(num_of_int(A$2$2 rem &N),N) /\
             (&(num_of_int(A$2$2 rem &N)) == A$2$2) (mod &N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(num_of_int((A:mat2)$2$2 rem &N)) = A$2$2 rem &N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; num_coprime] THEN
  ASM_REWRITE_TAC[INT_REM_MOD_SELF] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_LT_REM THEN ASM_SIMP_TAC[INT_OF_NUM_LT; LE_1];
    MP_TAC(SPECL [`(A:mat2)$2$2`; `&N:int`] INT_REM_MOD_SELF) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GAMMA0_COPRIME_D) THEN
    CONV_TAC INTEGER_RULE]);;

let SLASH_CMUL_VSUM = prove
 (`!k A c s (a:num->complex) g z.
        FINITE s
        ==> modular_slash (&k) A (\w. c * vsum s (\d. a d * g d w)) z =
            c * vsum s (\d. a d * modular_slash (&k) A (g d) z)`,
  SIMP_TAC[SLASH_APPLY; GSYM VSUM_COMPLEX_LMUL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let charproj = new_definition
 `charproj N k chi f z =
    inv(Cx(&(phi N))) *
    vsum {d | d < N /\ coprime(d,N)} (\d. cnj(chi d) * diamond N k (&d) f z)`;;

let FINITE_UNITS_MOD = prove
 (`!N. FINITE {d | d < N /\ coprime(d,N)}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
    `{d:num | d < N}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]);;

let CHARPROJ_TERM = prove
 (`!N k (chi:num->complex) f (A:mat2) z r d.
        ~(N = 0) /\ dirichlet_character N chi /\
            modular_form k (congruence_subgroup_1 N) f /\
        z IN upper_halfplane /\ coprime(r,N) /\ (&r == A$2$2) (mod &N) /\
        cnj(chi r) * chi r = Cx(&1) /\ coprime(d,N)
        ==> cnj(chi d) * diamond N k (&d * A$2$2) f z =
            chi r * (cnj(chi((d * r) MOD N)) *
                     diamond N k (&((d * r) MOD N)) f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `diamond N k (&((d * r) MOD N)) f z = diamond N k (&d * (A:mat2)$2$2) f z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIAMOND_CONG THEN ASM_REWRITE_TAC[GSYM num_coprime] THEN
    ASM_REWRITE_TAC[COPRIME_MOD_EQ; COPRIME_LMUL] THEN
    SUBGOAL_THEN `((d * r) MOD N == d * r) (mod N)` MP_TAC THENL
     [REWRITE_TAC[CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `(&r == (A:mat2)$2$2) (mod &N)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `chi((d * r) MOD N) = chi d * chi r` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `chi:num->complex`; `d:num`; `r:num`]
      DIRICHLET_CHARACTER_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[CNJ_MUL] THEN
  UNDISCH_TAC `cnj((chi:num->complex) r) * chi r = Cx(&1)` THEN
  CONV_TAC COMPLEX_RING);;

let CHARPROJ_SLASH = prove
 (`!N k chi f A z.
        ~(N = 0) /\ dirichlet_character N chi /\
            modular_form k (congruence_subgroup_1 N) f /\
        A IN congruence_subgroup_0 N /\ z IN upper_halfplane
        ==> modular_slash (&k) A (charproj N k chi f) z =
            chi (num_of_int ((A$2$2) rem &N)) * charproj N k chi f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `charproj N k chi f =
    \w. inv(Cx(&(phi N))) *
        vsum {d | d < N /\ coprime(d,N)}
             (\d. cnj(chi d) * diamond N k (&d) f w)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; charproj]; ALL_TAC] THEN
  SIMP_TAC[SLASH_CMUL_VSUM; FINITE_UNITS_MOD; ETA_AX] THEN
  SUBGOAL_THEN
   `vsum {d | d < N /\ coprime(d,N)}
         (\d. cnj(chi d) * modular_slash (&k) A (diamond N k (&d) f) z) =
    vsum {d | d < N /\ coprime(d,N)}
         (\d. cnj(chi d) * diamond N k (&d * A$2$2) f z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC DIAMOND_SLASH THEN
    ASM_REWRITE_TAC[GSYM num_coprime];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `A:mat2`] GAMMA0_D_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`num_of_int((A:mat2)$2$2 rem &N)`,`r:num`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `r':num` o SPEC `1` o MATCH_MP CONG_SOLVE) THEN
  SUBGOAL_THEN `cnj((chi:num->complex) r) * chi r = Cx(&1)` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_CNJ] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_NORM th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_POW_ONE] THEN
    ASM_MESON_TAC[COPRIME_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum {d | d < N /\ coprime(d,N)}
         (\d. cnj(chi d) * diamond N k (&d * (A:mat2)$2$2) f z) =
    vsum {d | d < N /\ coprime(d,N)}
         (\d. (\d. (chi:num->complex) r * (cnj(chi d) * diamond N k (&d) f z))
              ((d * r) MOD N))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CHARPROJ_TERM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `r:num`; `r':num`;
                 `\d. (chi:num->complex) r *
                      (cnj(chi d) * diamond N k (&d) f z)`]
    VSUM_UNITS_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_UNITS_MOD] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let GAMMA0D_SL2Z = prove
 (`!N d. coprime(d,&N) ==> gamma0d N d IN group_carrier modular_group`,
  MESON_TAC[GAMMA0D; GAMMA0_SUBSET_SL2Z; SUBSET]);;

let CHARPROJ_MODULAR_FORM = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\
            modular_form k (congruence_subgroup_1 N) f
        ==> modular_form_char k N chi (charproj N k chi f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN
  ASM_SIMP_TAC[CHARPROJ_SLASH] THEN
  SUBGOAL_THEN
   `charproj N k chi f =
    \w. inv(Cx(&(phi N))) *
        vsum {d | d < N /\ coprime(d,N)}
             (\d. cnj(chi d) * diamond N k (&d) f w)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; charproj]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN {d | d < N /\ coprime(d,N)}
                    ==> gamma0d N (&d) IN group_carrier modular_group`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0D_SL2Z THEN ASM_REWRITE_TAC[GSYM num_coprime];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[MODULAR_FORM_ALT; modular_form_mult]
   (ASSUME `modular_form k (congruence_subgroup_1 N) f`)) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC[FINITE_UNITS_MOD] THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    REWRITE_TAC[diamond; ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN
    ASM_SIMP_TAC[SL2Z_DET_POS];
    ALL_TAC] THEN
  X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`modular_slash (&k) A (\w. inv(Cx(&(phi N))) *
                               vsum {d | d < N /\ coprime(d,N)}
                                    (\d. cnj(chi d) * diamond N k (&d) f w))`;
    `\z. inv(Cx(&(phi N))) *
         vsum {d | d < N /\ coprime(d,N)}
              (\d. cnj((chi:num->complex) d) *
                   modular_slash (&k)
                       (ring_matrix_mul integer_ring (gamma0d N (&d)) A) f z)`]
    BOUNDED_AT_INFINITY_EQ) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SIMP_TAC[SLASH_CMUL_VSUM; FINITE_UNITS_MOD; ETA_AX] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    DISCH_TAC THEN REWRITE_TAC[diamond] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SLASH_MUL_SL2Z THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_VSUM THEN REWRITE_TAC[FINITE_UNITS_MOD] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_CMUL THEN REWRITE_TAC[ETA_AX] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC MAT2_MUL_IN_SL2Z THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* M_k(Gamma1(N)) is the sum of the spaces M_k(N,chi), which meet in zero.   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_GAMMA1_CHAR_DECOMPOSITION = prove
 (`!N k f.
        ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f
        ==> !z. z IN upper_halfplane
                ==> f z = vsum {chi | dirichlet_character N chi}
                               (\chi. charproj N k chi f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[charproj] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_DIRICHLET_CHARACTERS] THEN
  SUBGOAL_THEN
   `vsum {chi | dirichlet_character N chi}
      (\chi. vsum {d | d < N /\ coprime(d,N)}
                  (\d. cnj(chi d) * diamond N k (&d) f z)) =
    vsum {d | d < N /\ coprime(d,N)}
      (\d. cnj(vsum {chi | dirichlet_character N chi} (\chi. chi d)) *
           diamond N k (&d) f z)`
  SUBST1_TAC THENL
   [SIMP_TAC[CNJ_VSUM; FINITE_DIRICHLET_CHARACTERS] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_DIRICHLET_CHARACTERS] THEN
    MP_TAC(ISPECL
     [`\chi d. cnj((chi:num->complex) d) * diamond N k (&d) f z`;
      `{chi | dirichlet_character N chi}`; `{d | d < N /\ coprime(d,N)}`]
     VSUM_SWAP) THEN
    REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; FINITE_UNITS_MOD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS; LE_1] THEN
  SUBGOAL_THEN
   `vsum {d | d < N /\ coprime(d,N)}
      (\d. cnj(if (d == 1) (mod N) then Cx(&(phi N)) else Cx(&0)) *
           diamond N k (&d) f z) =
    vsum {d | d < N /\ coprime(d,N)}
      (\d. if d = 1 MOD N then Cx(&(phi N)) * diamond N k (&(1 MOD N)) f z
           else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(d == 1) (mod N) <=> d = 1 MOD N` SUBST1_TAC THENL
     [ASM_SIMP_TAC[CONG; MOD_LT]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_CX; COMPLEX_VEC_0] THEN
    REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MOD_LT_EQ; COPRIME_MOD_EQ; COPRIME_1] THEN
  SUBGOAL_THEN `diamond N k (&(1 MOD N)) f z = diamond N k (&1) f z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIAMOND_CONG THEN ASM_REWRITE_TAC[GSYM num_coprime] THEN
    ASM_REWRITE_TAC[COPRIME_MOD_EQ; COPRIME_1] THEN
    SUBGOAL_THEN `(1 MOD N == 1) (mod N)` MP_TAC THENL
     [REWRITE_TAC[CONG_LMOD; CONG_REFL]; ALL_TAC] THEN
    REWRITE_TAC[num_congruent];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIAMOND_ONE] THEN
  SUBGOAL_THEN `~(Cx(&(phi N)) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; PHI_EQ_0] THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_FIELD]);;

let CHAR_SPACES_DISJOINT = prove
 (`!N k chi chr f.
        ~(N = 0) /\ dirichlet_character N chi /\ dirichlet_character N chr /\
        ~(chi = chr) /\
        modular_form_char k N chi f /\ modular_form_char k N chr f
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "chi") (LABEL_TAC "chr")))))) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?n. coprime(n,N) /\ ~((chi:num->complex) n = chr n)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((chi:num->complex) = chr)` THEN
    REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    ASM_CASES_TAC `coprime(n,N)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `dirichlet_character N chr` THEN
    UNDISCH_TAC `dirichlet_character N chi` THEN
    REWRITE_TAC[dirichlet_character] THEN
    DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o SPEC `n:num` o
      CONJUNCT1 o CONJUNCT2) THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `&n:int`] GAMMA0D) THEN
  ASM_REWRITE_TAC[GSYM num_coprime] THEN STRIP_TAC THEN
  REMOVE_THEN "chi" (MP_TAC o SPECL [`gamma0d N (&n)`; `z:complex`] o
    CONJUNCT1 o CONJUNCT2) THEN
  REMOVE_THEN "chr" (MP_TAC o SPECL [`gamma0d N (&n)`; `z:complex`] o
    CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_NUM_OF_INT_REM; COMPLEX_EQ_MUL_RCANCEL] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The projections are idempotent and orthogonal.                            *)
(* ------------------------------------------------------------------------- *)

let CARD_UNITS_MOD = prove
 (`!N. CARD {d | d < N /\ coprime(d,N)} = phi N`,
  GEN_TAC THEN REWRITE_TAC[PHI_ALT] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; CONJ_SYM]);;

let CHARPROJ_SELF = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ modular_form_char k N chi f
        ==> !z. z IN upper_halfplane ==> charproj N k chi f z = f z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[charproj] THEN
  SUBGOAL_THEN
   `vsum {d | d < N /\ coprime(d,N)}
         (\d. cnj(chi d) * diamond N k (&d) f z) =
    vsum {d | d < N /\ coprime(d,N)} (\d. (f:complex->complex) z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[diamond] THEN
    MP_TAC(SPECL [`N:num`; `&d:int`] GAMMA0D) THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN STRIP_TAC THEN
    UNDISCH_TAC `modular_form_char k N chi f` THEN
    REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`gamma0d N (&d)`; `z:complex`] o
      CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`N:num`; `chi:num->complex`; `(gamma0d N (&d))$2$2`;
                  `d:num`] DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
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

let MODULAR_FORM_CHAR_GAMMA1 = prove
 (`!N k chi f.
        ~(N = 0) /\ dirichlet_character N chi /\ modular_form_char k N chi f
        ==> modular_form k (congruence_subgroup_1 N) f`,
  REWRITE_TAC[MODULAR_FORM_CHAR_MULT; MODULAR_FORM_ALT; modular_form_mult] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_MAT2] THEN MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_mat2 a b c d IN congruence_subgroup_0 N` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MAT2_COMPONENT] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `d:int`; `1`]
         DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_mat2 a b c d IN congruence_subgroup_1 N` THEN
    SIMP_TAC[IN_GAMMA1];
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]]);;

let CHARPROJ_OTHER = prove
 (`!N k chi chr f.
        ~(N = 0) /\ dirichlet_character N chi /\ dirichlet_character N chr /\
        ~(chi = chr) /\ modular_form_char k N chi f
        ==> !z. z IN upper_halfplane ==> charproj N k chr f z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((chr:num->complex) = chi)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CHAR_SPACES_DISJOINT THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `k:num`; `chr:num->complex`;
                        `chi:num->complex`] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN `modular_form k (congruence_subgroup_1 N) f` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_CHAR_GAMMA1 THEN
    EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CHARPROJ_MODULAR_FORM] THEN
  ABBREV_TAC
   `w = inv(Cx(&(phi N))) *
        vsum {d | d < N /\ coprime(d,N)}
             (\d. cnj(chr d) * (chi:num->complex) d)` THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> charproj N k chr f z = w * f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[charproj] THEN EXPAND_TAC "w" THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_UNITS_MOD] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[diamond; GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`N:num`; `&d:int`] GAMMA0D) THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN STRIP_TAC THEN
    UNDISCH_TAC `modular_form_char k N chi f` THEN
    REWRITE_TAC[MODULAR_FORM_CHAR_MULT; modular_form_mult] THEN
    DISCH_THEN(MP_TAC o SPECL [`gamma0d N (&d)`; `z:complex`] o
      CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`N:num`; `chi:num->complex`; `(gamma0d N (&d))$2$2`;
                  `d:num`] DIRICHLET_CHARACTER_NUM_OF_INT_REM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`k:num`; `congruence_subgroup_0 N`; `\(A:mat2). (chi:num->complex)
          (num_of_int ((A$2$2) rem &N))`;
                 `charproj N k chr f`; `\z. w * (f:complex->complex) z`]
    MODULAR_FORM_MULT_EQ) THEN
  ASM_SIMP_TAC[GAMMA0_SUBSET_SL2Z; MODULAR_FORM_CHAR_MULT] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC MODULAR_FORM_MULT_CMUL THEN
  UNDISCH_TAC `modular_form_char k N chi f` THEN
  SIMP_TAC[MODULAR_FORM_CHAR_MULT; ETA_AX]);;
the_interface := mf_character_saved_interface;;
