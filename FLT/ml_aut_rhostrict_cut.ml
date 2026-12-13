(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE CLAUSES AT p OF THE STRICT  *)
(* CHAIN FOR A CURVE WITHOUT RESIDUAL MODULARITY AT SQUAREFREE LEVELS.       *)
(*                                                                           *)
(*   ML_T1_NOLOW_OF_RM_SQF  ML_T1_NOLOW_OF_RM of FLT/                        *)
(*        ml_aut_rhostrict.ml with "squarefree X" for each of its two        *)
(*        clauses "no cube of a prime divides X" (the levels N' of the       *)
(*        hypothesis on the curve, and the level Lv): the curve              *)
(*        (A1,A2,A3,A4,A6), with irreducible representation modulo p, is     *)
(*        not residually modular of any squarefree level prime to p; Lv is   *)
(*        squarefree. Then no normalized newform f0 of a level M0 dividing   *)
(*        Lv prime to p has a homomorphism e0 of its coefficients into a     *)
(*        complete discrete valuation ring Ap over l with e0(a_l1(f0))       *)
(*        congruent to thetabar at every prime l1 outside spv.               *)
(*                                                                           *)
(* The proof is the proof of ML_T1_NOLOW_OF_RM, line for line, up to its     *)
(* last step: there the level M0 is squarefree as a divisor of Lv            *)
(* (SQUAREFREE_DIVISOR of Library/pocklington.ml). The hypothesis of the     *)
(* new statement on the curve is weaker than the old one (fewer levels are   *)
(* excluded), so the new statement is not an instance of the old one.        *)
(*                                                                           *)
(* No new constant; nothing is assumed. The file pins the numeral priorities *)
(* after its needs line (those of FLT/ml_aut_rhostrict.ml, whose proof       *)
(* text it repeats) and restores the interface and the type invention flag   *)
(* at its end.                                                               *)
(* ========================================================================= *)

let ml_aut_rhostrict_cut_saved_tie = !type_invention_error;;
(* ml_aut_rhostrict.ml: MLJS_LOCAL_RING_QUOTIENT, MLJS_NOLOW_SYSTEM,         *)
(* ML_AUT_RM_OF_IA; its closure holds ml_rt_chain_base.ml                    *)
(* (ML_T1_BASE_MODULAR), ml_aut_dict.ml (ML_AUT_NE), ml_frame_resrep.ml      *)
(* (ML_RM_EXC, QUOTIENT_RING_CHAR_PRIME), mf_newformnotions.ml               *)
(* (NORMNEW_GAMMA0_NORMALIZED_EIGENFORM).                                    *)
type_invention_error := false;;
needs "FLT/ml_aut_rhostrict.ml";;

let ml_aut_rhostrict_cut_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let ML_T1_NOLOW_OF_RM_SQF = prove
 (`!(qb:A ring) p A1 A2 A3 A4 A6 Lv (spv:num->bool) (l:L ring) (k:K ring)
    (pl:L->K) (thetabar:num+int->K).
         qbar_setting qb /\ prime p /\ ~(p = 2) /\
         ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
         ec_semistable_model (A1,A2,A3,A4,A6) /\
         ec_mod_rep_irreducible qb (A1,A2,A3,A4,A6) p /\
         ~(?N'. ~(N' = 0) /\ ~(p divides N') /\ squarefree N' /\
                ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N') /\
         ~(Lv = 0) /\ squarefree Lv /\
         FINITE spv /\ p IN spv /\
         (!q. prime q /\ q divides Lv ==> q IN spv) /\
         (!q. prime q /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q
              ==> q IN spv) /\
         DVR l /\ residue_map (l,k) pl /\
         ~ring_unit l (ring_of_num l p) /\
         (!l1. prime l1 /\ ~(l1 IN spv)
               ==> thetabar (INL l1) =
                   ring_of_int k (ec_ap (A1,A2,A3,A4,A6) l1))
         ==> !(Ap:P ring) (hAp:L->P) M0 (f0:complex->complex)
              (e0:complex->P).
               M0 divides Lv /\ ~(p divides M0) /\ newform M0 2 f0 /\
               qcoefficient (&1) f0 1 = Cx(&1) /\ DVR Ap /\
               (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
                     FINITE(ring_carrier(quotient_ring Ap mp))) /\
               ring_char Ap = 0 /\ ring_homomorphism (l,Ap) hAp /\
               finite_algebra (l,Ap) hAp /\
               (!c. c IN ring_carrier l /\ ring_unit Ap (hAp c)
                    ==> ring_unit l c) /\
               ring_homomorphism
                (subring_generated complex_ring
                  {qcoefficient (&1) f0 l1 | l1 |
                   prime l1 /\ ~(l1 divides M0) /\ ~(l1 IN spv)},Ap) e0
               ==> ?l1 c. prime l1 /\ ~(l1 IN spv) /\
                          c IN ring_carrier l /\
                          pl c = thetabar (INL l1) /\
                          ring_unit Ap
                           (ring_sub Ap (e0 (qcoefficient (&1) f0 l1))
                            (hAp c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `mp:P->bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  SUBGOAL_THEN `local_ring (Ap:P ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (Ap:P ring)` THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Ap:P ring`; `mp:P->bool`] MLJS_LOCAL_RING_QUOTIENT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "nonunit"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN `ring_homomorphism (l:L ring,k:K ring) pl` ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (l:L ring,k:K ring) pl` THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(M0:num) divides Lv` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides M0 ==> q IN (spv:num->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    UNDISCH_TAC `!q. prime q /\ q divides Lv ==> q IN (spv:num->bool)` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* p lies in the maximal ideal of Ap: the residue field has               *)
  (* characteristic p                                                       *)
  SUBGOAL_THEN `ring_of_num (Ap:P ring) p IN mp` ASSUME_TAC THENL
   [USE_THEN "nonunit" MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~ring_unit (l:L ring) (ring_of_num l p)` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC
     `!c. c IN ring_carrier (l:L ring) /\ ring_unit (Ap:P ring) (hAp c)
          ==> ring_unit l c` THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(ISPECL [`l:L ring`; `Ap:P ring`; `hAp:L->P`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (quotient_ring (Ap:P ring) mp) = p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QUOTIENT_RING_CHAR_PRIME THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* by contradiction: every coefficient is congruent to the curve's        *)
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "neg" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!l1. prime l1 /\ ~(l1 IN spv)
         ==> ring_coset (Ap:P ring) mp
              ((e0:complex->P) (qcoefficient (&1) f0 l1)) =
             ring_of_int (quotient_ring Ap mp)
              (ec_ap (A1,A2,A3,A4,A6) l1)`
  (LABEL_TAC "cong") THENL
   [X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(e0:complex->P) (qcoefficient (&1) f0 l1) IN ring_carrier Ap`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
      EXISTS_TAC `l1:num` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(l1 IN (spv:num->bool))` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `!q. prime q /\ q divides M0 ==> q IN (spv:num->bool)` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(pl:L->K) (ring_of_int l (ec_ap (A1,A2,A3,A4,A6) l1)) =
      (thetabar:num+int->K) (INL l1)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`]
        RING_HOMOMORPHISM_RING_OF_INT) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~ring_unit (Ap:P ring)
        (ring_sub Ap ((e0:complex->P) (qcoefficient (&1) f0 l1))
           ((hAp:L->P) (ring_of_int l (ec_ap (A1,A2,A3,A4,A6) l1))))`
    MP_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "neg" (MP_TAC o SPECL
       [`l1:num`; `ring_of_int (l:L ring) (ec_ap (A1,A2,A3,A4,A6) l1)`]) THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM ACCEPT_TAC) THEN REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `Ap:P ring`; `hAp:L->P`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub (Ap:P ring) ((e0:complex->P) (qcoefficient (&1) f0 l1))
        (ring_of_int Ap (ec_ap (A1,A2,A3,A4,A6) l1)) IN mp`
    ASSUME_TAC THENL
     [USE_THEN "nonunit" MATCH_MP_TAC THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`Ap:P ring`; `mp:P->bool`; `(e0:complex->P) (qcoefficient (&1) f0 l1)`;
      `ring_of_int (Ap:P ring) (ec_ap (A1,A2,A3,A4,A6) l1)`]
     RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`Ap:P ring`; `quotient_ring (Ap:P ring) mp`;
      `ring_coset (Ap:P ring) mp`] RING_HOMOMORPHISM_RING_OF_INT) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  (* the system th of the residues of the eigenvalues of f0 *)
  MP_TAC(BETA_RULE(ISPECL
   [`quotient_ring (Ap:P ring) mp`; `M0:num`; `spv:num->bool`;
    `f0:complex->complex`;
    `\l1:num. ring_coset (Ap:P ring) mp
               ((e0:complex->P) (qcoefficient (&1) f0 l1))`]
   MLJS_NOLOW_SYSTEM)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "cong" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:num+int->P->bool` (fun t ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["t1"; "t2"; "t3"; "t4"; "t5"; "t6"] (CONJUNCTS t)))) THEN
  SUBGOAL_THEN `gamma0_normalized_eigenform M0 2 f0` ASSUME_TAC THENL
   [MATCH_MP_TAC NORMNEW_GAMMA0_NORMALIZED_EIGENFORM THEN
    ASM_REWRITE_TAC[normnew; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M0:num`; `spv:num->bool`; `Ap:P ring`; `quotient_ring (Ap:P ring) mp`;
    `ring_coset (Ap:P ring) mp`; `f0:complex->complex`; `e0:complex->P`;
    `th:num+int->P->bool`] ML_T1_BASE_MODULAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `(A1:int,A2:int,A3:int,A4:int,A6:int)`; `p:num`;
    `quotient_ring (Ap:P ring) mp`; `spv:num->bool`] ML_AUT_NE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the curve is residually modular of level M0 outside spv *)
  MP_TAC(ISPECL
   [`Ap:P ring`; `M0:num`; `spv:num->bool`; `quotient_ring (Ap:P ring) mp`;
    `ring_coset (Ap:P ring) mp`; `th:num+int->P->bool`; `p:num`;
    `(A1:int,A2:int,A3:int,A4:int,A6:int)`] ML_AUT_RM_OF_IA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "t2" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cong" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [ml_res_modular]) THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:complex->complex`
   (X_CHOOSE_THEN `mi:complex->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rm")))))) THEN
  (* in the sense of ec_residually_modular_of_level: ML_RM_EXC *)
  MP_TAC(ISPECL
   [`qb:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `M0:num`; `fm:complex->complex`; `mi:complex->bool`; `spv:num->bool`]
   ML_RM_EXC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `l1:num` THEN STRIP_TAC THEN
    USE_THEN "rm" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  (* against the hypothesis on the curve *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_exists(rand(concl th)))) THEN
  REWRITE_TAC[] THEN EXISTS_TAC `M0:num` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC SQUAREFREE_DIVISOR THEN EXISTS_TAC `Lv:num` THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

the_interface := ml_aut_rhostrict_cut_saved_interface;;
type_invention_error := ml_aut_rhostrict_cut_saved_tie;;
