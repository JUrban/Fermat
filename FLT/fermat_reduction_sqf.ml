(* ========================================================================= *)
(* The reduction of Fermat's Last Theorem to the Frey curve, with levels     *)
(* that are not divisible by the square of a prime (other than the residue   *)
(* prime).                                                                   *)
(*                                                                           *)
(* The theorems, for a field k on the type real#num with qbar_setting k (an  *)
(* algebraic closure of the rationals):                                      *)
(*   EC_SEMISTABLE_MODULAR_SQF     a semistable curve with a_3 = 0 at a good *)
(*                                 3 and a_5 = 2 or -2 at a good 5 is        *)
(*                                 modular of its exact conductor;           *)
(*   FREY_CURVE_MODULAR_REP_SQF    the Frey curve has a modular              *)
(*                                 representation of its conductor level;    *)
(*   FREY_PACKAGE_IMPOSSIBLE_SQF   there is no Frey curve;                   *)
(*   FERMAT_PRIME_EXPONENT_SQF     a^p + b^p = c^p has no solution in        *)
(*                                 nonzero integers for a prime p >= 5.      *)
(* They rest on five theorems: the residual modularity at 3, of a level      *)
(* without squares away from 3, of a semistable curve with irreducible       *)
(* 3-torsion (ML_H_LT_SQF_JOIN, FLT/ml_q_rmtype.ml); modularity lifting      *)
(* at 3 and at 3 or 5 (ML_H_ML3_SQF, ML_H_ML_SQF,                            *)
(* FLT/ml_frame_top2.ml);                                                    *)
(* the irreducibility of the p-torsion of the Frey curve for 13 < p          *)
(* (MAZUR_FREY_OF_STEP_THREE, FLT/mg_mazur_of_step_three.ml); level          *)
(* lowering to level 2 (MG_H_RIBET, FLT/mg_ribet_join.ml).                   *)
(*                                                                           *)
(* How the proofs go. The lifting theorem at 3 is applied to the level that  *)
(* the first theorem gives; the lifting theorem at 5 is applied to the level *)
(* of the curve that shares its 5-torsion with the given one, which is       *)
(* squarefree, so that no square of a prime divides it                       *)
(* (SQUAREFREE_PRIME_POWERS). The Frey curve is such a semistable curve, so  *)
(* it is modular; its p-torsion is irreducible (for p <= 13:                 *)
(* MAZUR_FREY_SMALL), level lowering gives a nonzero cusp form of weight 2   *)
(* on gamma0 2, and there is none (S2_GAMMA0_2).                             *)
(*                                                                           *)
(* No new definitions. The needs lines. The last six bring the files of the  *)
(* five theorems, FLT/fermat_reduction.ml (the lemmas                        *)
(* SQUAREFREE_PRIME_POWERS, EC_RESIDUALLY_MODULAR_OF_SWITCH and the theorems *)
(* that the proofs cite) and ANT/complex_embeddings_lemmas.ml                *)
(* (RING_OF_INTEGERS_COMPLEX_INT): with them every file of the proof of      *)
(* Fermat's Last Theorem is read. The lines in front of them name files of   *)
(* their closure and set the numeral priorities between them, so that every  *)
(* file is read under the priorities under which its text was written: two   *)
(* files first that use as a variable a name that a later file defines as a  *)
(* constant; then the files of the five theorems and of their lemmas, in the *)
(* order in which they are to be read. The terms of this file carry their    *)
(* types, so its text does not depend on the numeral priorities; it is read  *)
(* with the natural numbers on top and with type_invention_error on, and the *)
(* interface and the flag are put back at the end.                           *)
(* ========================================================================= *)

let fermat_reduction_sqf_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* For the order: two files that use as a variable a name that a later file  *)
(* defines as a constant: gamma0 (FLT/mf_group.ml) and places                *)
(* (ANT/number_field_places.ml).                                             *)
type_invention_error := false;;
needs "Library/szemeredi.ml";;
type_invention_error := false;;
needs "FLT/curvemultidegree.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* For the order: the file of ML_H_ML3_SQF and ML_H_ML_SQF.                  *)
needs "FLT/ml_frame_top2.ml";;
type_invention_error := false;;
(* For the order: the file of MAZUR_FREY_OF_STEP_THREE.                      *)
needs "FLT/mg_mazur_of_step_three.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
(* For the order: lemmas of MG_G8 (FLT/mg_g8_close.ml).                      *)
needs "FLT/mg_g8_join.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* For the order: a file of the next line, read here as in its fresh load.   *)
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
(* For the order: lemmas of MG_SPF (FLT/mg_g8_close.ml).                     *)
needs "FLT/mg_ribet_stepp.ml";;
type_invention_error := false;;
(* For the order: the file of MG_ES0_OF_G1_TYPED.                            *)
needs "FLT/mg_es0_of_g1.ml";;
type_invention_error := false;;
(* For the order: the file of ML_H_LT_SQF_JOIN.                              *)
needs "FLT/ml_q_rmtype.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
(* For the order: the semistable specialization at q (read by MG_TORIC),     *)
(* with the files that it reads first.                                       *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_cover_swap_unit.ml";;
prioritize_num();;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_jzero_heckefg.ml";;
needs "FLT/mg_x0inst_ssfrob.ml";;
type_invention_error := false;;
(* For the order: the file of MG_ES4_UNIPOTENT_ON_INERTIA_AT_TOP.            *)
needs "FLT/mg_es4_unipotent.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* For the order: the file of MG_G5_ORDQ_SELF, with the files that           *)
(* it reads first.                                                           *)
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_heckespanzero.ml";;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_heckespandual.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_g5_ordq.ml";;
type_invention_error := false;;
(* For the order: the file of MG_G3_ODD_SELF, with the files that            *)
(* it reads first.                                                           *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jqnmonic.ml";;
prioritize_real();;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_phitwoeq.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_phitwoeval.ml";;
needs "FLT/mg_ip_g3line.ml";;
type_invention_error := false;;
(* For the order: the Neron data at the level 2 p (read by MG_SPF).          *)
needs "FLT/mg_ip_core2.ml";;
type_invention_error := false;;
(* For the order: the file of JONE_EIGENFORM_GALOIS_REP, with the files that *)
(* it reads first.                                                           *)
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_top_tatefg.ml";;
needs "FLT/mg_top_g1.ml";;
type_invention_error := false;;
(* For the order: the file of MG_PA_FLAT, with the files that                *)
(* it reads first.                                                           *)
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_acl_qexp.ml";;
needs "FLT/mg_pa_flat.ml";;
type_invention_error := false;;
(* For the order: the file of MG_PA_G4.                                      *)
needs "FLT/mg_pa_g4.ml";;
type_invention_error := false;;
(* For the order: the inputs of the Hecke correspondences.                   *)
needs "FLT/mg_ip_inputs.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
(* For the order: the file of MG_RB_REAL.                                    *)
needs "FLT/mg_rb_real.ml";;
type_invention_error := false;;
(* For the order: the file of MG_RB_BACK.                                    *)
needs "FLT/mg_rb_back.ml";;
type_invention_error := false;;
(* For the order: the file of MG_RB_BACK_GOOD.                               *)
needs "FLT/mg_rb_backgood.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* For the order: the file of MG_G8.                                         *)
needs "FLT/mg_g8_close.ml";;
type_invention_error := false;;
(* For the order: the file of MG_H_RIBET.                                    *)
needs "FLT/mg_ribet_join.ml";;
type_invention_error := false;;
(* For the order: the file of ML_G6, with the files that                     *)
(* it reads first.                                                           *)
prioritize_complex();;
prioritize_num();;
prioritize_int();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_torsion_growth.ml";;
needs "FLT/mg_g6.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* For the order: the file of MG_S_RM.                                       *)
needs "FLT/mg_s_rmjoin.ml";;
type_invention_error := false;;
(* The files of the five theorems and of the lemmas.                         *)
needs "FLT/ml_frame_top2.ml";;
type_invention_error := false;;
needs "FLT/mg_mazur_of_step_three.ml";;
type_invention_error := false;;
needs "FLT/fermat_reduction.ml";;
type_invention_error := false;;
needs "FLT/ml_q_rmtype.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_join.ml";;
needs "ANT/complex_embeddings_lemmas.ml";;
type_invention_error := fermat_reduction_sqf_saved_tie;;

let fermat_reduction_sqf_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A semistable curve with a_3 = 0 at a good 3 and a_5 = 2 or -2 at a good 5 *)
(* is modular of its exact conductor: at 3 by ML_H_LT_SQF_JOIN and           *)
(* ML_H_ML3_SQF; otherwise at 5 (ML_H_ML_SQF), through the curve with the    *)
(* same 5-torsion, whose level is squarefree.                                *)
(* ------------------------------------------------------------------------- *)
let EC_SEMISTABLE_MODULAR_SQF = prove
 (`!(k:(real#num)ring) w.
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\
        (ec_good_prime_for w 3 ==> ec_ap w 3 = &0) /\
        (ec_good_prime_for w 5 ==> ec_ap w 5 = &2 \/ ec_ap w 5 = --(&2))
        ==> ec_modular_exact_conductor w`,
  MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
   (zip ["lt"; "ml3"; "ml"]
     [INST_TYPE [`:real#num`,`:A`] ML_H_LT_SQF_JOIN; ML_H_ML3_SQF;
      ML_H_ML_SQF]) THEN
  LABEL_TAC "irr35"
   (INST_TYPE [`:real#num`,`:A`] EC_MOD_THREE_OR_FIVE_IRREDUCIBLE) THEN
  SUBGOAL_THEN
   `!(k:(real#num)ring) w.
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\ ec_mod_rep_irreducible k w 3 /\
        (ec_good_prime_for w 3 ==> ec_ap w 3 = &0)
        ==> ec_modular_exact_conductor w`
  (LABEL_TAC "c3") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "lt" (MP_TAC o SPECL
     [`k:(real#num)ring`; `w:int#int#int#int#int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `~(ec_good_prime_for (w:int#int#int#int#int) 3 /\
        ((&3:int) divides (ec_ap w 3 - &1) \/
         (&3:int) divides (ec_ap w 3 + &1)) /\
        3 divides M)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EC_AP_THREE_NOT_PLUS_MINUS_ONE THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ml3" (MATCH_MP_TAC o SPECL
     [`k:(real#num)ring`; `w:int#int#int#int#int`; `M:num`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:(real#num)ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `ec_mod_rep_irreducible (k:(real#num)ring) (A1,A2,A3,A4,A6) 3` THENL
   [USE_THEN "c3" (MATCH_MP_TAC o SPEC `k:(real#num)ring`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_mod_rep_irreducible (k:(real#num)ring) (A1,A2,A3,A4,A6) 5`
  ASSUME_TAC THENL
   [USE_THEN "irr35" (MP_TAC o SPECL
     [`k:(real#num)ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
      `A6:int`]) THEN
    UNDISCH_TAC
     `~ec_mod_rep_irreducible (k:(real#num)ring) (A1,A2,A3,A4,A6) 3` THEN
    UNDISCH_TAC `qbar_setting (k:(real#num)ring)` THEN
    UNDISCH_TAC `ec_semistable_model (A1,A2,A3,A4,A6)` THEN
    UNDISCH_TAC `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)` THEN
    REWRITE_TAC[qbar_setting; ec_semistable_model; ec_mod_rep_irreducible] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:real#num`,`:A`] EC_THREE_FIVE_SWITCH_SEMISTABLE) THEN
  DISCH_THEN(MP_TAC o SPECL [`k:(real#num)ring`;
                             `(A1,A2,A3,A4,A6):int#int#int#int#int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':int#int#int#int#int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_good_prime_for (w':int#int#int#int#int) 3 ==> ec_ap w' 3 = &0`
  ASSUME_TAC THENL
   [MP_TAC EC_SWITCH_AP_THREE THEN
    DISCH_THEN(MATCH_MP_TAC o SPECL
      [`(A1,A2,A3,A4,A6):int#int#int#int#int`; `w':int#int#int#int#int`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "c3" (MP_TAC o SPECL
   [`k:(real#num)ring`; `w':int#int#int#int#int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ec_modular_exact_conductor]) THEN
  MP_TAC(SPECL [`(A1,A2,A3,A4,A6):int#int#int#int#int`;
                `w':int#int#int#int#int`; `N:num`]
         EC_RESIDUALLY_MODULAR_OF_SWITCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[EC_GOOD_PRIME_FOR_DISC] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `~(ec_good_prime_for (A1,A2,A3,A4,A6) 5 /\
      ((&5:int) divides (ec_ap (A1,A2,A3,A4,A6) 5 - &1) \/
       (&5:int) divides (ec_ap (A1,A2,A3,A4,A6) 5 + &1)) /\
      5 divides N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_AP_FIVE_NOT_PLUS_MINUS_ONE THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "ml" (MATCH_MP_TAC o SPECL [`k:(real#num)ring`; `5`;
                                       `(A1,A2,A3,A4,A6):int#int#int#int#int`;
                                       `N:num`]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `5`] SQUAREFREE_PRIME_POWERS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    SIMP_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `q:num`] SQUAREFREE_PRIME_POWERS) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve has a modular representation of its conductor level.       *)
(* ------------------------------------------------------------------------- *)
let FREY_CURVE_MODULAR_REP_SQF = prove
 (`!(k:(real#num)ring) a b c p.
        qbar_setting k /\ frey_package(a,b,c,p)
        ==> ?N. frey_conductor_level (a,b,c,p) N /\
                frey_modular_rep_of_level (a,b,c,p) N`,
  LABEL_TAC "mod" EC_SEMISTABLE_MODULAR_SQF THEN
  LABEL_TAC "disc" FREY_CURVE_INT_DISC THEN
  LABEL_TAC "divs" FREY_CURVE_INT_DISC_DIVIDES THEN
  LABEL_TAC "semi" FREY_CURVE_INT_SEMISTABLE THEN
  LABEL_TAC "ap3" FREY_AP_THREE THEN LABEL_TAC "ap5" FREY_AP_FIVE THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?A1 A2 A3 A4 A6. frey_curve_int(a,b,c,p) = (A1,A2,A3,A4,A6)`
  STRIP_ASSUME_TAC THENL [MESON_TAC[PAIR]; ALL_TAC] THEN
  USE_THEN "disc" (MP_TAC o SPECL
   [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "semi" (MP_TAC o SPECL
   [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(ec_good_prime_for (A1,A2,A3,A4,A6) 3
     ==> ec_ap (A1,A2,A3,A4,A6) 3 = &0) /\
    (ec_good_prime_for (A1,A2,A3,A4,A6) 5
     ==> ec_ap (A1,A2,A3,A4,A6) 5 = &2 \/
         ec_ap (A1,A2,A3,A4,A6) 5 = --(&2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "ap3" (MP_TAC o SPECL [`a:int`; `b:int`; `c:int`; `p:num`]);
      USE_THEN "ap5"
       (MP_TAC o SPECL [`a:int`; `b:int`; `c:int`; `p:num`])] THEN
    REWRITE_TAC[ASSUME `frey_package(a,b,c,p)`;
                ASSUME `frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)`];
    ALL_TAC] THEN
  USE_THEN "mod" (MP_TAC o SPECL [`k:(real#num)ring`;
                                  `(A1,A2,A3,A4,A6):int#int#int#int#int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ec_semistable_model]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ec_modular_exact_conductor]) THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [ASM_SMT_TAC[frey_package]; ALL_TAC] THEN
  MP_TAC(SPEC `p:num` COMPLEX_RING_OF_INTEGERS_MAXIMAL_IDEAL_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:complex->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN
  REWRITE_TAC[frey_conductor_level; frey_modular_rep_of_level] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "divs" (MP_TAC o SPECL [`a:int`; `b:int`; `c:int`; `p:num`;
                                     `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                                     `A6:int`; `q:num`]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ec_modular_model_of_level]) THEN
  MAP_EVERY EXISTS_TAC [`f:complex->complex`; `m:complex->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o check (fun th ->
    can (find_term ((=) `qcoefficient (&1) (f:complex->complex)`)) (concl th)
    &&
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_OF_INTEGERS_COMPLEX_INT] THEN
  SIMP_TAC[RING_SUB_REFL; RING_OF_INTEGERS_COMPLEX_INT] THEN
  ASM_SMT_TAC[IN_RING_IDEAL_0; MAXIMAL_IMP_RING_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* There is no Frey curve: its representation is irreducible, level lowering *)
(* gives a nonzero cusp form of weight 2 on gamma0 2, and there is none.     *)
(* ------------------------------------------------------------------------- *)
let FREY_PACKAGE_IMPOSSIBLE_SQF = prove
 (`!(k:(real#num)ring) a b c p. qbar_setting k ==> ~frey_package(a,b,c,p)`,
  LABEL_TAC "rep" FREY_CURVE_MODULAR_REP_SQF THEN
  LABEL_TAC "mazur" MAZUR_FREY_OF_STEP_THREE THEN
  LABEL_TAC "ribet" MG_H_RIBET THEN
  LABEL_TAC "s2" S2_GAMMA0_2 THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  USE_THEN "rep" (MP_TAC o SPECL
   [`k:(real#num)ring`; `a:int`; `b:int`; `c:int`; `p:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_mod_rep_irreducible (k:(real#num)ring) (frey_curve_int(a,b,c,p)) p`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `(p:num) <= 13` THENL
     [MATCH_MP_TAC MAZUR_FREY_SMALL THEN ASM_REWRITE_TAC[];
      USE_THEN "mazur" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LE]];
    ALL_TAC] THEN
  USE_THEN "ribet" (MP_TAC o SPECL
   [`k:(real#num)ring`; `a:int`; `b:int`; `c:int`; `p:num`; `N:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  USE_THEN "s2" (MP_TAC o SPEC `f:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The prime exponents from 5 on.                                            *)
(* ------------------------------------------------------------------------- *)
let FERMAT_PRIME_EXPONENT_SQF = prove
 (`!p. prime p /\ 5 <= p
        ==> !a b c:int. a pow p + b pow p = c pow p
                        ==> a = &0 \/ b = &0 \/ c = &0`,
  LABEL_TAC "frey" FREY_PACKAGE_OF_COUNTEREXAMPLE THEN
  LABEL_TAC "nofrey" FREY_PACKAGE_IMPOSSIBLE_SQF THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `a:int = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `b:int = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `c:int = &0` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "frey" (MP_TAC o SPECL [`a:int`; `b:int`; `c:int`; `p:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `b':int`
    (X_CHOOSE_TAC `c':int`))) THEN
  X_CHOOSE_TAC `k:(real#num)ring` QBAR_SETTING_EXISTS THEN
  USE_THEN "nofrey" (MP_TAC o SPECL [`k:(real#num)ring`; `a':int`; `b':int`;
                                     `c':int`; `p:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

the_interface := fermat_reduction_sqf_saved_interface;;
type_invention_error := fermat_reduction_sqf_saved_tie;;
