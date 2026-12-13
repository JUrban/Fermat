(* ========================================================================= *)
(* The notions of classical modular forms of FLT/mf_*.ml that the            *)
(* library Modular/ has in another phrasing, first part: the theorems        *)
(* MF_BRIDGE_x for the matrices and the library's modular_group, the         *)
(* forms as predicates and as elements of the library's sets, without and    *)
(* with a character, the q-expansions, the Hecke operators and the diamond   *)
(* operators. FLT/mf_modular_bridge.ml describes the whole and holds         *)
(* the second part (functions with a q-expansion on the upper half-plane,    *)
(* the Hecke relations, normalized eigenforms).                              *)
(*                                                                           *)
(* The matrices, the congruence subgroups, the upper half-plane, the action  *)
(* and the slash operator of FLT are the library's own, so the theorems      *)
(* MF_BRIDGE_x on matrices and on sets of matrices are stated with the       *)
(* identity map I (IMAGE I s for a set s) and hold by rewriting; they keep   *)
(* their names for the files that use them.                                  *)
(*                                                                           *)
(* Of FLT/mf_*.ml this part needs the files up to                            *)
(* FLT/mf_heckechar.ml only. That heckew (chi_0 N) n is T_n for n            *)
(* coprime to N and U_n for n dividing N is proved here                      *)
(* (MF_BRIDGE_HECKEW_CHI_0_COPRIME, MF_BRIDGE_HECKEW_CHI_0_DIVIDES, with     *)
(* MF_BRIDGE_HECKEW_WT_EQ); FLT has these lemmas later, in                   *)
(* FLT/mf_heckealgeigen.ml and FLT/mf_eishecke.ml.                           *)
(*                                                                           *)
(* The numeral priorities num, real, complex are pinned after the needs      *)
(* lines and the interface is restored at the end of the file.               *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 32 theorems of this file are kept.  *)

needs "FLT/mf_heckechar.ml";;
needs "Modular/congruence_forms.ml";;
needs "Modular/hecke_level.ml";;

let mf_bridge_base_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Modular forms and cusp forms: with a multiplier (the library has no       *)
(* such notion, so only the pieces are translated), and without, for every   *)
(* set G of matrices.                                                        *)
(* ------------------------------------------------------------------------- *)

let MF_BRIDGE_MODULAR_FORM_GAMMA1 = prove
 (`!k N f. modular_form k (congruence_subgroup_1 N) f <=>
           f IN modular_forms (&k) (congruence_subgroup_1 N)`,
  REWRITE_TAC[modular_form]);;

let MF_BRIDGE_CUSP_FORM_GAMMA0 = prove
 (`!k N f. cusp_form k (congruence_subgroup_0 N) f <=>
           f IN cusp_forms (&k) (congruence_subgroup_0 N)`,
  REWRITE_TAC[cusp_form]);;

let MF_BRIDGE_CUSP_FORM_GAMMA1 = prove
 (`!k N f. cusp_form k (congruence_subgroup_1 N) f <=>
           f IN cusp_forms (&k) (congruence_subgroup_1 N)`,
  REWRITE_TAC[cusp_form]);;

(* ------------------------------------------------------------------------- *)
(* Hecke operators of level N. heckew wt n k has a weight on the upper left  *)
(* entry; with wt a Dirichlet character chi mod N it is, on the forms with   *)
(* character chi, the library's hecke_operator_level N n (&k) (for N and n   *)
(* other than 0, 1 <= k, on the upper half-plane). For the forms for         *)
(* Gamma_0(N) the character is chi_0 N, and hecke n k (n coprime to N) and   *)
(* uop p k (p dividing N) are instances.                                     *)
(* ------------------------------------------------------------------------- *)

let MF_BRIDGE_HECKEW = prove
 (`!wt n k f.
        1 <= k
        ==> heckew wt n k f =
            \z. complex_zpow (Cx(&n)) (&k - &1) *
                vsum (hecke_matrices n)
                     (\g. wt(num_of_int(g$1$1)) * modular_slash (&k) g f z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; heckew] THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; COMPLEX_ZPOW_NUM]);;

let MF_BRIDGE_HECKEW_MODULAR_FORMS_CHARACTER = prove
 (`!N n k chi f z.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ 1 <= k /\
        f IN modular_forms_character (&k) N chi /\ z IN upper_halfplane
        ==> heckew chi n k f z = hecke_operator_level N n (&k) f z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MF_BRIDGE_HECKEW] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CHARACTER THEN
  ASM_REWRITE_TAC[]);;

let MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR = prove
 (`!N n k chi f z.
        ~(N = 0) /\ dirichlet_character N chi /\ ~(n = 0) /\ 1 <= k /\
        modular_form_char k N chi f /\ z IN upper_halfplane
        ==> heckew chi n k f z = hecke_operator_level N n (&k) f z`,
  REWRITE_TAC[modular_form_char; 
              MF_BRIDGE_HECKEW_MODULAR_FORMS_CHARACTER]);;

let MF_BRIDGE_HECKEW_CHI_0 = prove
 (`!N n k f z.
        ~(N = 0) /\ ~(n = 0) /\ 1 <= k /\
        f IN modular_forms (&k) (congruence_subgroup_0 N) /\
        z IN upper_halfplane
        ==> heckew (chi_0 N) n k f z = hecke_operator_level N n (&k) f z`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORMS_CHARACTER THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MODULAR_FORMS_CHARACTER_CHI_0]);;

let MF_BRIDGE_HECKEW_WT_EQ = prove
 (`!wt wt' n k f z.
        (!a. a divides n ==> wt a = wt' a)
        ==> heckew wt n k f z = heckew wt' n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckew] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_HECKE_MATRICES] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `a * d:num = n` THEN CONV_TAC NUMBER_RULE);;

let MF_BRIDGE_HECKEW_CHI_0_COPRIME = prove
 (`!N n k f z.
        coprime(n,N) ==> heckew (chi_0 N) n k f z = hecke n k f z`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `heckew (\a. Cx(&1)) n k f z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MF_BRIDGE_HECKEW_WT_EQ THEN X_GEN_TAC `a:num` THEN
   DISCH_TAC THEN
    REWRITE_TAC[chi_0] THEN
    SUBGOAL_THEN `coprime(a,N)` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `coprime(n,N)` THEN UNDISCH_TAC `a divides n` THEN
    CONV_TAC NUMBER_RULE;
    REWRITE_TAC[HECKEW_ONE]]);;

let MF_BRIDGE_HECKEW_CHI_0_DIVIDES = prove
 (`!N n k f z.
        ~(n = 0) /\ n divides N
        ==> heckew (chi_0 N) n k f z = uop n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckew; uop] THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (upmats n)
         (\M. chi_0 N (num_of_int(M$1$1)) * modular_slash (&k) M f z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[UPMATS_SUBSET_HNF; IN_HECKE_MATRICES; IN_UPMATS] THEN
    X_GEN_TAC `M:mat2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; chi_0] THEN
    SUBGOAL_THEN `~(a = 1)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `1 * d:num = n` THEN REWRITE_TAC[MULT_CLAUSES] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~coprime(a,N)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
    DISCH_TAC THEN UNDISCH_TAC `~(a = 1)` THEN
    REWRITE_TAC[GSYM DIVIDES_ONE] THEN
    UNDISCH_TAC `coprime(a,N)` THEN UNDISCH_TAC `a * d:num = n` THEN
    UNDISCH_TAC `(n:num) divides N` THEN CONV_TAC NUMBER_RULE;
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_UPMATS] THEN
    X_GEN_TAC `M:mat2` THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; chi_0; COPRIME_1;
                COMPLEX_MUL_LID]]);;

let MF_BRIDGE_HECKE_GAMMA0 = prove
 (`!N n k f z.
        ~(N = 0) /\ ~(n = 0) /\ coprime(n,N) /\ 1 <= k /\
        f IN modular_forms (&k) (congruence_subgroup_0 N) /\
        z IN upper_halfplane
        ==> hecke n k f z = hecke_operator_level N n (&k) f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `f:complex->complex`;
                `z:complex`] MF_BRIDGE_HECKEW_CHI_0_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MF_BRIDGE_HECKEW_CHI_0 THEN ASM_REWRITE_TAC[]);;

let MF_BRIDGE_UOP = prove
 (`!N p k f z.
        ~(N = 0) /\ ~(p = 0) /\ p divides N /\ 1 <= k /\
        f IN modular_forms (&k) (congruence_subgroup_0 N) /\
        z IN upper_halfplane
        ==> uop p k f z = hecke_operator_level N p (&k) f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `k:num`; `f:complex->complex`;
                `z:complex`] MF_BRIDGE_HECKEW_CHI_0_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MF_BRIDGE_HECKEW_CHI_0 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Diamond operators and the projections on the characters. Both sides take  *)
(* the slash by a matrix of Gamma_0(N) picked by the choice operator, so     *)
(* they agree on the functions that are invariant under Gamma_1(N), on the   *)
(* upper half-plane.                                                         *)
(* ------------------------------------------------------------------------- *)

let MF_BRIDGE_DIAMOND = prove
 (`!N k d f z.
        (!g w. g IN congruence_subgroup_1 N /\ w IN upper_halfplane
               ==> modular_slash (&k) g f w = f w) /\
        coprime(d,N) /\ z IN upper_halfplane
        ==> diamond N k (&d) f z = diamond_operator N (&k) d f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIAMOND_OPERATOR_MODULAR_SLASH THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GAMMA0D THEN ASM_REWRITE_TAC[GSYM num_coprime]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operators on the forms for Gamma_1(N): heckeg1 is the sum over  *)
(* the characters of the operators with character applied to the             *)
(* projections; the library's operator has the diamond operators inside.     *)
(* They agree for every n other than 0 (the properties of heckeg1 are proved *)
(* for n coprime to N).                                                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mf_bridge_base_saved_interface;;
