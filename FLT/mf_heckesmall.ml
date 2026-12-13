(* ========================================================================= *)
(* CUSP_FORM_GAMMA0_GAMMA1_CHI_0, placed after CUSP_FORM_GAMMA0_CHI_0: a     *)
(* cusp form for Gamma0(N), N /= 0, is a cusp form for Gamma1(N) with the    *)
(* trivial nebentypus chi_0 N.                                               *)
(* ========================================================================= *)
(* Lemmas for the converse theorem of Hecke for Gamma0(N) with N = 2, 3 or   *)
(* 4. The trivial character chi_0 N is 1 on the lower right entries of       *)
(* Gamma0(N) (ZCHAR_CHI_0_GAMMA0, CUSP_FORM_GAMMA0_CHI_0).                   *)
(* ========================================================================= *)

needs "FLT/mf_eulerconv.ml";;
let mf_heckesmall_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Lemmas for Hecke's converse theorem for Gamma0(N), N = 2, 3, 4.           *)
(* ------------------------------------------------------------------------- *)

let ZCHAR_CHI_0_GAMMA0 = prove
 (`!N A. ~(N = 0) /\ A IN congruence_subgroup_0 N
  ==> (chi_0 N) (num_of_int ((A$2$2) rem &N)) = Cx(&1)`,
  SIMP_TAC[chi_0; GAMMA0_D_RESIDUE]);;

let CUSP_FORM_GAMMA0_CHI_0 = prove
 (`!k N f.
        ~(N = 0)
        ==>
        (cusp_form k (congruence_subgroup_0 N) f
         <=> cusp_form_char k N (chi_0 N) f)`,
  SIMP_TAC[CUSP_FORM_ALT; CUSP_FORM_CHAR_MULT; cusp_form_mult;
           ZCHAR_CHI_0_GAMMA0]);;

let CUSP_FORM_GAMMA0_GAMMA1_CHI_0 = prove
 (`!k N f. ~(N = 0) /\ cusp_form k (congruence_subgroup_0 N) f
           ==> cusp_form k (congruence_subgroup_1 N) f /\
               cusp_form_char k N (chi_0 N) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `cusp_form k (congruence_subgroup_0 N) f` THEN
    REWRITE_TAC[CUSP_FORM_ALT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] CUSP_FORM_MULT_SUBSET) THEN
    REWRITE_TAC[GAMMA1_SUBSET_GAMMA0];
    ASM_MESON_TAC[CUSP_FORM_GAMMA0_CHI_0]]);;
the_interface := mf_heckesmall_saved_interface;;
