(* ========================================================================= *)
(* Level lowering for the Frey curve, from the step of the descent of the    *)
(* level at a prime other than p (ML_LL_Q, FLT/ml_q_llq.ml) and the          *)
(* step at p for the Frey model at the level 2 p (MG_SPF,                    *)
(* FLT/mg_g8_close.ml).                                                      *)
(*                                                                           *)
(* The text (R): for k with qbar_setting k, a Frey package (a,b,c,p) whose   *)
(* model frey_curve_int (a,b,c,p) has irreducible p-torsion, and a level N   *)
(* that is squarefree with all its primes dividing a b c                     *)
(* (frey_conductor_level) at which the model is residually modular           *)
(* (frey_modular_rep_of_level): there is a nonzero cusp form of weight 2 on  *)
(* Gamma_0(2).                                                               *)
(*                                                                           *)
(* The statements, in the order of the file.                                 *)
(*   MG_RIBET_STRIP  (arithmetic) a property Rm of levels that passes from a *)
(*      squarefree M to M DIV q at every prime q of M other than 2 and p     *)
(*      passes from a squarefree M to a divisor of M that divides 2 p.       *)
(*   MG_FREY_MODULAR_REP  frey_modular_rep_of_level (a,b,c,p) N is           *)
(*      ec_residually_modular_of_level for the model frey_curve_int.         *)
(*   MG_RIBET_MAIN  the text (R) for k on any type, with prime p and         *)
(*      ~(p = 2) written out.                                                *)
(*   MG_H_RIBET  the text (R) for k on the type real#num.                    *)
(*                                                                           *)
(* How the proof goes. The p-torsion of the Frey curve is unramified at      *)
(* every prime q other than 2 and p (FREY_GALOIS_UNRAMIFIED,                 *)
(* Elliptic/ecmultred.ml), the model is semistable with nonzero              *)
(* discriminant, so ML_LL_Q removes every prime other than 2 and p from the  *)
(* level: by MG_RIBET_STRIP the model is residually modular of a level N'    *)
(* that divides N and 2 p. If p divides N', it divides N and so a b c; the   *)
(* model is residually modular of level 2 p                                  *)
(* (EC_RESIDUALLY_MODULAR_OF_LEVEL_DIVIDES, FLT/ecmodlevel.ml) and the       *)
(* step at p gives the level 2. If not, N' divides 2. An eigenform of        *)
(* level 2 is a nonzero cusp form (GAMMA0_NORMALIZED_EIGENFORM_NONZERO).     *)
(*                                                                           *)
(* ML_LL_Q is taken at the coefficients of the Frey model by the functions   *)
(* mltop2_open and mltop2_close of FLT/ml_frame_top2.ml, which pass on       *)
(* what stands between the binders and the hypotheses of a theorem: here     *)
(* nothing. The step at p is the theorem MG_SPF.                             *)
(*                                                                           *)
(* The needs lines, with a name that needs each (the first and the last read *)
(* files; the others stand for what is cited):                               *)
(*   FLT/ml_q_llq.ml          ML_LL_Q                                        *)
(*   FLT/fermat_reduction.ml  nothing: it stands for the order               *)
(*                                 in which the files are read               *)
(*   Elliptic/ecmultred.ml         FREY_GALOIS_UNRAMIFIED                    *)
(*   Elliptic/freypkg.ml           FREY_CURVE_INT_DISC,                      *)
(*                                 FREY_CURVE_INT_SEMISTABLE                 *)
(*   FLT/mfnotions.ml         frey_modular_rep_of_level                      *)
(*   FLT/ecmodlevel.ml        EC_RESIDUALLY_MODULAR_OF_LEVEL_DIVIDES         *)
(*   FLT/mf_heckealgeigen.ml  GAMMA0_NORMALIZED_EIGENFORM_NONZERO            *)
(*   FLT/mg_ribet_defs.ml     nothing: it stands for the order               *)
(*                                 in which the files are read               *)
(*   FLT/ml_frame_top2.ml     mltop2_open, mltop2_close, mltop2_h_tac        *)
(*   FLT/mg_g8_close.ml       MG_SPF                                         *)
(* The file pins the numeral priorities after its needs lines (the natural   *)
(* numbers on top) and restores the interface and the type invention flag    *)
(* at its end.                                                               *)
(* ========================================================================= *)

let mg_ribet_join_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain_data.ml";;
needs "FLT/ml_rt_chain_min.ml";;
needs "FLT/ml_p_sqsub.ml";;
needs "FLT/ml_p_split_ord.ml";;
needs "FLT/ml_p_refine_upper.ml";;
needs "FLT/ml_p_refine_occ.ml";;
needs "FLT/ml_rt_chain_strict.ml";;
needs "FLT/ml_frame_lift_new.ml";;
needs "FLT/ml_frame_resdata.ml";;
needs "FLT/ml_rt_chain_flat_top.ml";;
needs "FLT/ml_frame_lift_good.ml";;
needs "FLT/ml_q_llq.ml";;
(* Priorities and flag as the file ml_q_sqstep.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/ml_aut_coeff.ml";;
(* Priorities and flag as the file ml_q_sqstep.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/ml_aut_coeffquot.ml";;
(* Priorities and flag as the file ml_q_sqstep.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/ml_aut_shapiro.ml";;
(* Priorities and flag as ml_q_sqstep.ml and 1 more file set them here. *)
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/gl2_projective_line.ml";;
(* Priorities and flag as ml_q_g7descent.ml and 1 more file set them here. *)
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/ml_p_ecfrob.ml";;
(* Priorities and flag as the file ml_q_sqstep.ml set them at this place. *)
type_invention_error := false;;
needs "FLT/flt_regular.ml";;
needs "FLT/fermat_reduction.ml";;
needs "FLT/ml_frame_exact.ml";;
needs "FLT/ml_frame_atpgood.ml";;
needs "FLT/ml_p_level3_join.ml";;
type_invention_error := false;;
needs "FLT/ml_q_llq.ml";;
type_invention_error := false;;
needs "FLT/fermat_reduction.ml";;
type_invention_error := false;;
needs "Elliptic/ecmultred.ml";;
type_invention_error := false;;
needs "Elliptic/freypkg.ml";;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/ecmodlevel.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgeigen.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/ml_frame_top2.ml";;
type_invention_error := false;;
needs "FLT/mg_g8_close.ml";;
type_invention_error := mg_ribet_join_saved_tie;;

let mg_ribet_join_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The descent on a squarefree level that removes the primes other than 2    *)
(* and p (arithmetic; no constant of curves or forms). By induction on the   *)
(* level: a squarefree level whose primes are among 2 and p divides 2 p      *)
(* (SQUAREFREE_DIVIDES); otherwise a prime q other than 2 and p is removed,  *)
(* and M DIV q is a squarefree divisor of M below M.                         *)
(* ------------------------------------------------------------------------- *)

let MG_RIBET_STRIP = prove
 (`!p (Rm:num->bool).
     (!M q. squarefree M /\ prime q /\ ~(q = 2) /\ ~(q = p) /\
            q divides M /\ Rm M
            ==> Rm(M DIV q))
     ==> !M. squarefree M /\ Rm M
             ==> ?M'. M' divides M /\ M' divides 2 * p /\ Rm M'`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "st") THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `M:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN STRIP_TAC THEN
  ASM_CASES_TAC `!q. prime q /\ q divides M ==> q = 2 \/ q = p` THENL
   [EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[DIVIDES_REFL] THEN
    ASM_SIMP_TAC[SQUAREFREE_DIVIDES] THEN X_GEN_TAC `r:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `r:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  USE_THEN "st" (MP_TAC o SPECL [`M:num`; `q:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `M DIV q < M /\ squarefree(M DIV q) /\ (M DIV q) divides M`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(q:num) divides M` THEN
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(q = 0) /\ 2 <= q` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_GE_2]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `squarefree((q:num) * 0)` THEN
      REWRITE_TAC[MULT_CLAUSES; SQUAREFREE_0];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(d:num) = 1 * d`] THEN
      REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      MATCH_MP_TAC SQUAREFREE_DIVISOR THEN EXISTS_TAC `(q:num) * d` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `M DIV q`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M':num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `M':num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M DIV q` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two notions of the text: frey_modular_rep_of_level is                 *)
(* ec_residually_modular_of_level at the model frey_curve_int (the two       *)
(* definitions of FLT/mfnotions.ml have the same body).                      *)
(* ------------------------------------------------------------------------- *)

let MG_FREY_MODULAR_REP = prove
 (`!(a:int) (b:int) (c:int) (p:num) (N:num).
     frey_modular_rep_of_level (a,b,c,p) N <=>
     ec_residually_modular_of_level (frey_curve_int (a,b,c,p)) p N`,
  REWRITE_TAC[frey_modular_rep_of_level; ec_residually_modular_of_level]);;

(* ------------------------------------------------------------------------- *)
(* The step at a prime other than p for the Frey model: ML_LL_Q at the       *)
(* coefficients of frey_curve_int (a,b,c,p) (the right side of its           *)
(* definition), with its inputs as hypotheses (mltop2_open); and the step at *)
(* p, the theorem MG_SPF, at the same coefficients.                          *)
(* ------------------------------------------------------------------------- *)

let mgr_frey_tm = rand(concl(SPEC_ALL frey_curve_int));;

let mgr_frey_coeffs = striplist dest_pair mgr_frey_tm;;

let mgr_ins,mgr_llq =
  mltop2_open ML_LL_Q
   ([`k:A ring`; `h:real->A`; `p:num`] @ mgr_frey_coeffs);;

let mgr_spf =
  REWRITE_RULE[frey_curve_int]
   (SPEC_ALL MG_SPF);;

let mgr_rm_tm =
  list_mk_comb(`ec_residually_modular_of_level`,[mgr_frey_tm; `p:num`]);;

(* ------------------------------------------------------------------------- *)
(* MG_RIBET_MAIN: the text (R) for a field on any type (mltop2_close binds   *)
(* the variables).                                                           *)
(* ------------------------------------------------------------------------- *)

let MG_RIBET_MAIN =
  mltop2_close [`k:A ring`; `a:int`; `b:int`; `c:int`; `p:num`; `N:num`]
   mgr_ins
   (TAC_PROOF(([],
     `qbar_setting (k:A ring) /\ prime p /\ ~(p = 2) /\
      frey_package (a,b,c,p) /\
      ec_mod_rep_irreducible k (frey_curve_int (a,b,c,p)) p /\
      frey_conductor_level (a,b,c,p) N /\
      frey_modular_rep_of_level (a,b,c,p) N
      ==> ?f. cusp_form 2 (congruence_subgroup_0 2) f /\
              ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`),
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [frey_conductor_level]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "cond"))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MG_FREY_MODULAR_REP; frey_curve_int]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
    MP_TAC(SPECL ([`a:int`; `b:int`; `c:int`; `p:num`] @ mgr_frey_coeffs)
      FREY_CURVE_INT_DISC) THEN
    ASM_REWRITE_TAC[frey_curve_int] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN (mk_comb(`ec_semistable_model`,mgr_frey_tm))
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_semistable_model] THEN
      MATCH_MP_TAC FREY_CURVE_INT_SEMISTABLE THEN
      MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`; `p:num`] THEN
      ASM_REWRITE_TAC[frey_curve_int];
      ALL_TAC] THEN
    mltop2_h_tac THEN
    MP_TAC(ISPECL [`p:num`; mgr_rm_tm] MG_RIBET_STRIP) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`M1:num`; `q:num`] THEN STRIP_TAC THEN
      MP_TAC mgr_llq THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`M1:num`; `q:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o
          GEN_REWRITE_RULE I [SQUAREFREE_PRIME]) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC FREY_GALOIS_UNRAMIFIED THEN
        MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`] THEN
        ASM_REWRITE_TAC[frey_curve_int]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `N:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M':num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN (mk_comb(mgr_rm_tm,`2`)) MP_TAC THENL
     [ASM_CASES_TAC `(p:num) divides M'` THENL
       [MATCH_MP_TAC mgr_spf THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [USE_THEN "cond" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M':num` THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC EC_RESIDUALLY_MODULAR_OF_LEVEL_DIVIDES THEN
          EXISTS_TAC `M':num` THEN
          ASM_SIMP_TAC[MULT_EQ_0; ARITH_EQ; PRIME_IMP_NZ]];
        MATCH_MP_TAC EC_RESIDUALLY_MODULAR_OF_LEVEL_DIVIDES THEN
        EXISTS_TAC `M':num` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
        MATCH_MP_TAC(NUMBER_RULE
         `!m p. coprime(p,m) /\ m divides 2 * p ==> m divides 2`) THEN
        EXISTS_TAC `p:num` THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
      ALL_TAC] THEN
    REWRITE_TAC[ec_residually_modular_of_level] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
      (X_CHOOSE_THEN `mi:complex->bool` (ASSUME_TAC o CONJUNCT1))) THEN
    EXISTS_TAC `f:complex->complex` THEN CONJ_TAC THENL
     [POP_ASSUM(fun th ->
        REWRITE_TAC[REWRITE_RULE[gamma0_normalized_eigenform] th]);
      POP_ASSUM(ACCEPT_TAC o MATCH_MP GAMMA0_NORMALIZED_EIGENFORM_NONZERO)]));;

(* ========================================================================= *)
(* The top: the text (R) for k on the type real#num, from MG_RIBET_MAIN at   *)
(* that type. A Frey package has p prime and 5 <= p.                         *)
(* ========================================================================= *)

let MG_H_RIBET = prove
 (`!(k:(real#num)ring) a b c p N.
      qbar_setting k /\ frey_package(a,b,c,p) /\
      ec_mod_rep_irreducible k (frey_curve_int(a,b,c,p)) p /\
      frey_conductor_level (a,b,c,p) N /\
      frey_modular_rep_of_level (a,b,c,p) N
      ==> ?f. cusp_form 2 (congruence_subgroup_0 2) f /\
              ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:(real#num)ring`; `a:int`; `b:int`; `c:int`; `p:num`;
                `N:num`]
    (INST_TYPE [`:real#num`,`:A`] MG_RIBET_MAIN)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `frey_package (a,b,c,p)` THEN
  REWRITE_TAC[frey_package] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `5 <= p` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ribet_join_saved_interface;;
type_invention_error := mg_ribet_join_saved_tie;;
