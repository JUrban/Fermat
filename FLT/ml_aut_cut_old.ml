(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE PART OF THE POINT LIES IN   *)
(* THE CUT.                                                                  *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut.ml: the corner realization of       *)
(* a level N = N0 m^2, the image ring (Ti, sT, eI) with its point piTi over  *)
(* O, a family bs with the skew block; X the operator of the central element *)
(* on Mo, Xs its adjoint for the pairing bS of bs, S = Xs o X, and the cut   *)
(* A = module_stable_image Mo S.                                             *)
(*                                                                           *)
(* ML_CUT_OLD_EIGENSPACE: an element x of Mo that the kernel of the point    *)
(* piTi kills lies in A.                                                     *)
(*                                                                           *)
(* How the proof goes. Let u be the number of ML_XI_LEVEL_OLD (the product   *)
(* of the CARD (ml_xi_units p q) * (q + 1), q in INs), a unit of O.          *)
(* (1) X = u on the part P of Mo killed by the kernel of piTi                *)
(* (MLXP_SCALAR_ON_PART, carried to Mo along e).                             *)
(* (2) Take a1 in the annihilator of the kernel with piTi a1 <> 0. For x in  *)
(* P the element a1 acts on x as the scalar c1 = piTi a1 (a1 - c1 lies in    *)
(* the kernel), so bS x (a1 w) = bS (a1 x) w = c1 bS x w for all w, a1 being *)
(* self-adjoint. For every y the element a1 y lies in P, so a1 (X y) =       *)
(* X (a1 y) = u a1 y = a1 (u y), X being linear over the image ring. Hence   *)
(* c1 bS x (X y) = bS x (a1 (X y)) = bS x (a1 (u y)) = c1 bS x (u y), and    *)
(* bS x (X y) = bS x (u y) since O is an integral domain.                    *)
(* (3) So bS (Xs x) y = bS x (X y) = bS (u x) y for all y: Xs x = u x by     *)
(* nondegeneracy, S x = Xs (X x) = u^2 x, and an eigenvector of S for a unit *)
(* lies in the stable image (MLCUT_UNIT_EIGENVECTOR).                        *)
(*                                                                           *)
(* The first section holds a general lemma on the annihilator of the kernel  *)
(* of a point (for FLT/ml_aut_xi_positive.ml, beside MLXP_ANNIHILATOR_       *)
(* NONZERO). The second section holds MLXP_PART_UQ_CUT and                   *)
(* MLXP_SCALAR_ON_PART_CUT: the statements MLXP_PART_UQ and                  *)
(* MLXP_SCALAR_ON_PART of FLT/ml_aut_xi_positive.ml without their            *)
(* hypothesis that Mo has a finite basis over the image ring, which their    *)
(* proofs do not read (the proofs are repeated with that hypothesis left     *)
(* out). The theorem of this file asks a point of the image ring and no      *)
(* basis. No new constant. The file pins its numeral priorities after its    *)
(* needs line and restores the interface at its end.                         *)
(* ========================================================================= *)

let ml_aut_cut_old_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut.ml";;

let ml_aut_cut_old_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. A point whose kernel has an annihilator with nonzero image: some       *)
(* element of the annihilator has a nonzero value at the point.              *)
(* ========================================================================= *)

let MLCO_ANNIHILATOR_POINT_NONZERO = prove
 (`!(Tr:A ring) (O:B ring) pt.
        ring_homomorphism (Tr,O) pt /\
        ~(IMAGE pt {a | a IN ring_carrier Tr /\
                        !b. b IN ring_kernel (Tr,O) pt
                            ==> ring_mul Tr a b = ring_0 Tr} =
          {ring_0 O})
        ==> ?a. a IN ring_carrier Tr /\ ~(pt a = ring_0 O) /\
                !b. b IN ring_kernel (Tr,O) pt
                    ==> ring_mul Tr a b = ring_0 Tr`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ph") (LABEL_TAC "ne")) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "no" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  USE_THEN "ne" MP_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:B` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "no" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `ring_0 Tr:A` THEN
    USE_THEN "ph" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th; RING_0]) THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN SIMP_TAC[RING_MUL_LZERO]]);;

(* ========================================================================= *)
(* 2. ON THE PART OF THE POINT THE OPERATOR IS A SCALAR, without a basis of  *)
(* Mo over the image ring: the hypotheses are those of the corner, of INs,   *)
(* of the image ring and of its point (mlco_fhyps, 51 of them), with a field *)
(* of fractions of O. MLXP_PART_UQ_CUT: for x in the part of Mo killed by    *)
(* the kernel of the point, the class e x over the fractions is parabolic,   *)
(* an eigenclass of the T_l, l outside sp, with the values of the point, and *)
(* killed by the U_q, q in INs. MLXP_SCALAR_ON_PART_CUT: on e x the operator *)
(* ml_xi_level O p N0 INs is the scalar u.                                   *)
(* ========================================================================= *)

let mlco_fhyps =
  mlcl_core_ln @ mlxp_inset @ mlcl_img @ mlcl_pti @ [mlxp_ann; mlxp_newp];;
let mlco_flabs = mlct_labs0 @ ["pthom"; "ptstr"; "ann"; "newp"];;
let mlco_partuq_tm =
  let vs,bod = strip_forall mlxp_partuq_tm in
  list_mk_forall(vs,
    mk_imp(list_mk_conj(mlco_fhyps @ [mlxp_fof]),rand bod));;
let mlco_scalar_tm =
  let vs,bod = strip_forall mlxp_scalar_tm in
  list_mk_forall(vs,
    mk_imp(list_mk_conj(mlco_fhyps @ [mlxp_lev; mlxp_fof]),rand bod));;

let MLXP_PART_UQ_CUT = mlxp_prove
 (mlco_partuq_tm,
  mlxp_frac_tac (mlco_flabs @ ["fof"]) THEN mlxp_x_tac THEN
  CONJ_TAC THENL
   [MLCM_USE ["cpar2"; "exh"; "cpar"; "exc"] (fun ths ->
      let iff = MATCH_MP (el 0 ths) (el 1 ths) in
      let ino = MATCH_MP (REWRITE_RULE[SUBSET] (el 2 ths)) (el 3 ths) in
      ACCEPT_TAC(EQ_MP (SYM iff) ino));
    ALL_TAC] THEN
  MLCM_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> cohcarrier_hecke_t N " ^ mlcm_s_top ^
    " l (ring_module Fr) (" ^ mlxp_s_cast ^ " (e x)) = SND " ^
    mlcm_s_h1 "Fr" ^ " (jf " ^ mlxp_s_cl ^ ") (" ^ mlxp_s_cast ^ " (e x))"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "eig")) THENL
   [X_GEN_TAC `l:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lp") (LABEL_TAC "ls")) THEN
    MLCM_USE ["ctl"; "lp"; "exh"] (fun ths ->
      SUBST1_TAC(SYM(MATCH_MP (el 0 ths)
        (CONJ (MATCH_MP PRIME_IMP_NZ (el 1 ths)) (el 2 ths))))) THEN
    MLCM_CTX_TAC ["LT"; "Ti"; "sT"; "eI"; "piTi"] (fun ts ->
      MP_TAC(SPECL (mlcm_v17 @ ts) MLXP_PART_EIGEN)) THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MLCM_USE ["xin"; "xk"; "lp"; "ls"] (fun ths ->
      SUBST1_TAC(MATCH_MP th (end_itlist CONJ ths)))) THEN
    MLCM_USE ["csm"; "exh"; "pthom"; "shom"; "tlc"; "lp"; "ls"] (fun ths ->
      let tlin = MATCH_MP (el 4 ths) (CONJ (el 5 ths) (el 6 ths)) in
      let stin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                  (CONJ (el 3 ths) tlin) in
      let clin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                  (CONJ (el 2 ths) stin) in
      ACCEPT_TAC(MATCH_MP (el 0 ths) (CONJ clin (el 1 ths))));
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "eig" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "newp" (fun th ->
    let vs = fst(strip_exists(concl th)) in
    EVERY_TCL (map X_CHOOSE_THEN vs)
     (MLCM_LABELS ["nm0"; "ncop"; "nnf"; "nq1"; "nne"; "nmono"; "nec"])
     th) THEN
  X_GEN_TAC `q:num` THEN DISCH_THEN(LABEL_TAC "qs") THEN
  MLCM_USE ["insp"; "qs"] (fun ths ->
    MLCM_LABELS ["qp"; "qsq"; "q1p"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["L1"; "qp"; "qsq"] (fun ths ->
    MLCM_LABELS ["qcu"; "qnp"; "qb0"]
     (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLCM_CTX_TAC
   ["ring_homomorphism (O,O) (\\c:R. c)";
    "finite_algebra (O,O) (\\c:R. c)"] (fun ts ->
    SUBGOAL_THEN (el 0 ts) ASSUME_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_ID]; ALL_TAC] THEN
    SUBGOAL_THEN (el 1 ts) ASSUME_TAC THENL
     [REWRITE_TAC[finite_algebra; RING_HOMOMORPHISM_ID; ALGEBRA_MODULE_ID;
                  FINITELY_GENERATED_RING_MODULE];
      ALL_TAC]) THEN
  MLCM_CTX_TAC
   ["N"; "sp"; "O"; "k"; "pl"; "thetabar"; "p"; "n"; "es"; "ms"; "i0";
    "pik"; "O"; "\\c:R. c"; "Fr"; "jf"; "\\l. " ^ mlxp_s_cl; "M0"; "f0";
    "e0"; "q"] (fun ts ->
    MP_TAC(BETA_RULE(ISPECL ts MLHK_UQ_ZERO_AT_POINT))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[MLCM_CAST]) THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "eig" ACCEPT_TAC] THEN
  MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    MLCM_USE ["cgh"; "csubs"] (fun ths ->
      MATCH_MP_TAC(CONJUNCT1(REWRITE_RULE
        [group_homomorphism; SUBSET; FORALL_IN_IMAGE] (el 0 ths))) THEN
      MATCH_MP_TAC(el 1 ths)) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "exc" ACCEPT_TAC]);;

let MLXP_SCALAR_ON_PART_CUT = mlxp_prove
 (mlco_scalar_tm,
  mlxp_frac_tac (mlco_flabs @ ["lev"; "fof"]) THEN mlxp_x_tac THEN
  MLCM_CTX_TAC ["Fr"; "jf"] (fun ts ->
    MP_TAC(SPECL (mlxp_vars @ ts) MLXP_PART_UQ_CUT)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MLCM_USE ["xin"; "xk"] (fun ths ->
    MLCM_LABELS ["zpar"; "zeig"; "zuq"]
     (MATCH_MP th (end_itlist CONJ ths)))) THEN
  mlxp_level_tac THEN mlxp_newform_tac THEN
  MLCM_CTX_TAC
   ["Fr"; "p"; "N0"; "INs"; "N"; "sp"; "\\l. jf " ^ mlxp_s_cl; "M0"; "f0";
    "jf o e0"; mlxp_s_cast ^ " (e x)"] (fun ts ->
    MP_TAC(ISPECL ts ML_XI_LEVEL_OLD)) THEN
  ANTS_TAC THENL
   [MLCM_USE ["lev"; "sys"; "m0n0"; "insf"; "ipr"; "zuq"] (fun ths ->
      REWRITE_TAC ths) THEN
    REWRITE_TAC[ml_xi_part; IN_ELIM_THM] THEN
    MLCM_USE ["zpar"; "zeig"] (fun ths -> REWRITE_TAC ths);
    DISCH_THEN(LABEL_TAC "old")] THEN
  MLCM_CTX_TAC ["O"; "Fr"; "jf"; "p"; "N0"; "INs"; "e x"] (fun ts ->
    MP_TAC(ISPECL ts ML_XI_LEVEL_COEFF_MAP)) THEN
  USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [MLCM_USE ["jhom"; "n00"; "insf"; "ipr"; "exh"] (fun ths ->
      REWRITE_TAC ths);
    DISCH_THEN(LABEL_TAC "bc")] THEN
  MLCM_CTX_TAC ["N0"; "INs"; "O"; "p"] (fun ts ->
    MP_TAC(ISPECL ts ML_XI_LEVEL)) THEN
  USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [MLCM_USE ["n00"; "insf"; "ipr"] (fun ths -> REWRITE_TAC ths);
    DISCH_THEN(LABEL_TAC "xiO" o CONJUNCT1 o CONJUNCT2)] THEN
  MLCM_CTX_TAC ["O"; mlxp_s_u] (fun ts ->
    LABEL_TAC "uin" (ISPECL ts RING_OF_NUM)) THEN
  MLCM_CTX_TAC
   ["O"; "N"; mlcm_s_top; "ring_module O"; "jf";
    mlxp_s_xi "O" ^ " (e x)";
    "SND " ^ mlcm_s_h1 "O" ^ " (ring_of_num O " ^ mlxp_s_u ^ ") (e x)"]
   (fun ts -> MP_TAC(ISPECL ts MLLIFT_COEFF_MAP_INJECTIVE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "tsub" ACCEPT_TAC;
    REWRITE_TAC[MODULE_RING_MODULE];
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
    USE_THEN "jmono" (fun th ->
      MESON_TAC[REWRITE_RULE[ring_monomorphism] th]);
    MLCM_USE ["xiO"; "exh"] (fun ths -> ACCEPT_TAC
     (MATCH_MP (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths))
               (el 1 ths)));
    MLCM_USE ["h1mO"; "uin"; "exh"] (fun ths -> ACCEPT_TAC
     (MATCH_MP (MATCH_MP MODULE_SMUL_GEN (el 0 ths))
               (CONJ (el 1 ths) (el 2 ths))));
    USE_THEN "bc" SUBST1_TAC THEN USE_THEN "old" SUBST1_TAC THEN
    MLCM_USE ["csm"; "uin"; "exh"; "jhom"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))) THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (el 3 ths)])]);;

(* ========================================================================= *)
(* 3. THE STATEMENT: texts of the scalar u as an element of O and of its     *)
(* action on Mo.                                                             *)
(* ========================================================================= *)

let mlco_s_u = "(ring_of_num O " ^ mlxp_s_u ^ ")";;
let mlco_s_ux x = "(eT (" ^ mlcm_s_ht ^ " " ^ mlco_s_u ^ ") " ^ x ^ ")";;
let mlco_old_tm =
  list_mk_forall(mlct_pvars,
    mk_imp(list_mk_conj mlct_phyps,
      mlct_pparse
       ("!x. " ^ mlct_s_in "x" ^ " /\\ " ^ mlxp_s_kill "x" ^ " ==> x IN " ^
        mlct_s_a)));;

(* ========================================================================= *)
(* 4. THE PROOF.                                                             *)
(* ========================================================================= *)

(* On the part of Mo that the kernel of the point kills the operator over O  *)
(* is the scalar u on H^1 ("sc0"), so X is the scalar u there ("xu"); an     *)
(* element a1 of the annihilator of the kernel with piTi a1 <> 0 ("a1in",    *)
(* "a1nz", "a1k").                                                           *)
let mlco_scalar_tac : tactic =
  MLCM_CTX_TAC
   ["N0"; "fraction_ring O"; "ring_fractionate O {a | ring_regular O a}"]
   (fun ts -> MP_TAC(ISPECL (mlxp_vars @ ts) MLXP_SCALAR_ON_PART_CUT)) THEN
  ANTS_TAC THENL
   [MLCM_USE ["odom"] (fun ths -> ASSUME_TAC(EQ_MP
      (SYM(ISPEC (rand(concl(hd ths))) FIELD_OF_FRACTIONS_FRACTION_RING))
      (hd ths))) THEN
    MLCM_HYPS_TAC;
    DISCH_THEN(LABEL_TAC "sc0")] THEN
  MLCM_CTX_TAC
   ["!z. " ^ mlct_s_in "z" ^ " /\\ " ^ mlxp_s_kill "z" ^ " ==> " ^
    mlct_s_x ^ " z = " ^ mlco_s_ux "z"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "xu")) THENL
   [MLCM_CTX_TAC [mlct_s_in "z"]
     (fun us -> X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zin") (LABEL_TAC "zk")) THEN
    USE_THEN "einj" MATCH_MP_TAC THEN
    MLCM_USE ["xc"; "cmod"; "hthom"; "uin"; "zin"] (fun ths ->
      let hu = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (el 2 ths) (el 3 ths)) in
      CONJ_TAC THENL
       [ACCEPT_TAC(MATCH_MP (el 0 ths) (el 4 ths)); ALL_TAC] THEN
      CONJ_TAC THENL
       [ACCEPT_TAC(MATCH_MP (MATCH_MP MODULE_SMUL (el 1 ths))
                            (CONJ hu (el 4 ths)));
        ALL_TAC]) THEN
    MLCM_USE ["xe"; "zin"] (fun ths ->
      SUBST1_TAC(CONJUNCT2(MATCH_MP (el 0 ths) (el 1 ths)))) THEN
    MLCM_USE ["sc0"; "zin"; "zk"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
    MLCM_USE ["ein"; "zin"] (fun ths ->
      LABEL_TAC "ezc" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLCM_USE ["csubs"; "ezc"] (fun ths ->
      LABEL_TAC "ezh" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLCM_USE ["eshom"; "uin"; "ezh"] (fun ths ->
      SUBST1_TAC(MATCH_MP (CONJUNCT2(GEN_REWRITE_RULE I
        [MODULE_HOMOMORPHISM_GEN] (el 0 ths)))
        (CONJ (el 1 ths) (el 2 ths)))) THEN
    MLCM_USE ["esfix"; "ezc"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLCM_USE ["elin"; "uin"; "zin"] (fun ths ->
      ACCEPT_TAC(SYM(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))));
    ALL_TAC] THEN
  MLCM_USE ["pthom"; "ann"] (fun ths ->
    MP_TAC(MATCH_MP MLCO_ANNIHILATOR_POINT_NONZERO
      (end_itlist CONJ ths))) THEN
  DISCH_THEN(fun th ->
    let v = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN (mk_var("a1",type_of v))
     (MLCM_LABELS ["a1in"; "a1nz"; "a1k"]) th);;

(* For x in the part of the point ("xin", "xk"): c1 = piTi a1 lies in O      *)
(* ("c1in") and a1 acts on x as the scalar c1 ("a1x"): a1 - c1 lies in the   *)
(* kernel of the point.                                                      *)
let mlco_part_tac : tactic =
  MLCM_USE ["pthom"; "a1in"] (fun ths ->
    LABEL_TAC "c1in" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
      (CONJ (el 0 ths) (el 1 ths)))) THEN
  MLCM_CTX_TAC ["eI a1 x = eT (" ^ mlcm_s_ht ^ " (piTi a1)) x"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "a1x")) THENL
   [MLCM_USE
     ["hthom"; "shom"; "c1in"; "a1in"; "pthom"; "ptstr"; "imod"; "xin";
      "xk"; "seI"] (fun ths ->
      let hc = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (el 0 ths) (el 2 ths)) in
      let s1 = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (el 1 ths) hc) in
      let din = MATCH_MP RING_SUB (CONJ (el 3 ths) s1) in
      let pd = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (el 4 ths))
                        (CONJ (el 3 ths) s1) in
      let ps = MATCH_MP (el 5 ths) (el 2 ths) in
      let pz = TRANS (SUBS[ps] pd) (MATCH_MP RING_SUB_REFL (el 2 ths)) in
      let inst = SPEC (rand(rator(concl din))) (el 8 ths) in
      let dk = EQ_MP (SYM(REWRITE_CONV[ring_kernel; IN_ELIM_THM]
                 (lhand(concl inst)))) (CONJ din pz) in
      let k0 = MP inst dk in
      let sub = MATCH_MP (MATCH_MP MODULE_SUB_SMUL (el 6 ths))
                  (CONJ (el 3 ths) (CONJ s1 (el 7 ths))) in
      let dv = TRANS (SYM sub) k0 in
      let sm = MATCH_MP MODULE_SMUL (el 6 ths) in
      let m1 = MATCH_MP sm (CONJ (el 3 ths) (el 7 ths))
      and m2 = MATCH_MP sm (CONJ s1 (el 7 ths)) in
      let eq = EQ_MP (MATCH_MP GROUP_DIV_EQ_ID (CONJ m1 m2)) dv in
      ACCEPT_TAC(TRANS eq (MATCH_MP (el 9 ths) (CONJ hc (el 7 ths)))));
    ALL_TAC];;

(* The pairing against x passes a1 as the scalar c1 ("cw"): a1 is            *)
(* self-adjoint.                                                             *)
let mlco_cw_tac : tactic =
  MLCM_CTX_TAC
   ["!w. " ^ mlct_s_in "w" ^ " ==> " ^ mlct_s_b "x" "(eI a1 w)" ^
    " = ring_mul O (piTi a1) " ^ mlct_s_b "x" "w"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "cw")) THENL
   [MLCM_CTX_TAC [mlct_s_in "w"]
     (fun us -> X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(LABEL_TAC "win") THEN
    MLCM_USE ["sai"; "a1in"; "xin"; "win"; "a1x"; "bm1"; "c1in"] (fun ths ->
      let sa = MATCH_MP (el 0 ths)
                (CONJ (el 1 ths) (CONJ (el 2 ths) (el 3 ths))) in
      let m = MATCH_MP (el 5 ths)
                (CONJ (el 6 ths) (CONJ (el 2 ths) (el 3 ths))) in
      ACCEPT_TAC(TRANS (SYM(SUBS[el 4 ths] sa)) m));
    ALL_TAC];;

(* For every y of Mo the element a1 y lies in the part of the point, so      *)
(* a1 (X y) = a1 (u y) ("dy").                                               *)
let mlco_dy_tac : tactic =
  MLCM_CTX_TAC
   ["!y. " ^ mlct_s_in "y" ^ " ==> eI a1 (" ^ mlct_s_x ^ " y) = eI a1 " ^
    mlco_s_ux "y"] (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "dy")) THENL
   [MLCM_CTX_TAC [mlct_s_in "y"]
     (fun us -> X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(LABEL_TAC "yin") THEN
    MLCM_USE ["imod"; "a1in"; "yin"] (fun ths ->
      LABEL_TAC "zyin" (MATCH_MP (MATCH_MP MODULE_SMUL (el 0 ths))
        (CONJ (el 1 ths) (el 2 ths)))) THEN
    MLCM_CTX_TAC [mlxp_s_kill "(eI a1 y)"] (fun ts ->
      SUBGOAL_THEN (hd ts) (LABEL_TAC "zyk")) THENL
     [MLCM_CTX_TAC ["b IN ring_kernel (Ti,O) piTi"]
       (fun us -> X_GEN_TAC (rand(rator(hd us)))) THEN
      DISCH_THEN(LABEL_TAC "bk") THEN
      MLCM_USE ["bk"; "a1k"; "imod"; "a1in"; "yin"] (fun ths ->
        let bin = CONJUNCT1(REWRITE_RULE[ring_kernel; IN_ELIM_THM]
                    (el 0 ths)) in
        let ab = MATCH_MP (el 1 ths) (el 0 ths) in
        let sym = MATCH_MP (MATCH_MP MODULE_SMUL_SMUL_SYM (el 2 ths))
                    (CONJ bin (CONJ (el 3 ths) (el 4 ths))) in
        let mul = MATCH_MP (MATCH_MP MODULE_MUL_SMUL (el 2 ths))
                    (CONJ (el 3 ths) (CONJ bin (el 4 ths))) in
        let z0 = MATCH_MP (MATCH_MP MODULE_0_SMUL (el 2 ths)) (el 4 ths) in
        ACCEPT_TAC(TRANS sym (TRANS (SUBS[ab] (SYM mul)) z0)));
      ALL_TAC] THEN
    MLCM_USE
     ["xu"; "zyin"; "zyk"; "xci"; "a1in"; "yin"; "seI"; "hthom"; "shom";
      "uin"; "imod"] (fun ths ->
      let x1 = MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)) in
      let x2 = MATCH_MP (el 3 ths) (CONJ (el 4 ths) (el 5 ths)) in
      let hu = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (el 7 ths) (el 9 ths)) in
      let su = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (el 8 ths) hu) in
      let s1 = MATCH_MP (el 6 ths) (CONJ hu (el 1 ths)) in
      let s2 = MATCH_MP (el 6 ths) (CONJ hu (el 5 ths)) in
      let cm = MATCH_MP (MATCH_MP MODULE_SMUL_SMUL_SYM (el 10 ths))
                 (CONJ su (CONJ (el 4 ths) (el 5 ths))) in
      ACCEPT_TAC(TRANS (SYM x2) (TRANS x1 (TRANS (SYM s1)
        (TRANS cm (AP_TERM (rator(rand(concl cm))) s2))))));
    ALL_TAC];;

(* The pairing against x does not see the difference of X and u ("bx"); so   *)
(* the adjoint is u at x ("xsu").                                            *)
let mlco_adjoint_tac : tactic =
  MLCM_CTX_TAC
   ["!y. " ^ mlct_s_in "y" ^ " ==> " ^
    mlct_s_b "x" ("(" ^ mlct_s_x ^ " y)") ^ " = " ^
    mlct_s_b "x" (mlco_s_ux "y")] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "bx")) THENL
   [MLCM_CTX_TAC [mlct_s_in "y"]
     (fun us -> X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(LABEL_TAC "yin") THEN
    MLCM_USE
     ["odom"; "c1in"; "a1nz"; "bv"; "xin"; "yin"; "xc"; "cmod"; "hthom";
      "uin"; "cw"; "dy"] (fun ths ->
      let xy = MATCH_MP (el 6 ths) (el 5 ths) in
      let hu = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (el 8 ths) (el 9 ths)) in
      let uy = MATCH_MP (MATCH_MP MODULE_SMUL (el 7 ths))
                        (CONJ hu (el 5 ths)) in
      let v1 = MATCH_MP (el 3 ths) (CONJ (el 4 ths) xy)
      and v2 = MATCH_MP (el 3 ths) (CONJ (el 4 ths) uy) in
      let c1 = MATCH_MP (el 10 ths) xy and c2 = MATCH_MP (el 10 ths) uy in
      let d = MATCH_MP (el 11 ths) (el 5 ths) in
      let l = lhand(concl c1) in
      let mid = AP_TERM (rator l) (AP_TERM (rator(rand l)) d) in
      let eq = TRANS (SYM c1) (TRANS mid c2) in
      ACCEPT_TAC(MATCH_MP INTEGRAL_DOMAIN_MUL_LCANCEL (end_itlist CONJ
       [el 0 ths; el 1 ths; el 2 ths; v1; v2; eq])));
    ALL_TAC] THEN
  MLCM_CTX_TAC [mlct_s_xs ^ " x = " ^ mlco_s_ux "x"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "xsu")) THENL
   [MLCM_CTX_TAC ["O"; mlcm_s_mo; mlct_s_eo; mlct_s_bl] (fun ts ->
      MLCM_USE ["p1"; "p2"; "p3"] (fun ths ->
        MATCH_MP_TAC(MP (BETA_RULE(ISPECL ts MLCF_NONDEGENERATE_EQ))
                        (end_itlist CONJ ths)))) THEN
    MLCM_USE ["xsc"; "xin"; "cmod"; "hthom"; "uin"] (fun ths ->
      let hu = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                (CONJ (el 3 ths) (el 4 ths)) in
      CONJ_TAC THENL
       [ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)); ALL_TAC] THEN
      CONJ_TAC THENL
       [ACCEPT_TAC(MATCH_MP (MATCH_MP MODULE_SMUL (el 2 ths))
                            (CONJ hu (el 1 ths)));
        ALL_TAC]) THEN
    MLCM_CTX_TAC [mlct_s_in "y"]
     (fun us -> X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(LABEL_TAC "yin") THEN
    MLCM_USE ["xsa"; "bx"; "bm2"; "bm1"; "xin"; "yin"; "uin"] (fun ths ->
      let xy = CONJ (el 4 ths) (el 5 ths) in
      let uxy = CONJ (el 6 ths) xy in
      ACCEPT_TAC(TRANS (MATCH_MP (el 0 ths) xy)
       (TRANS (MATCH_MP (el 1 ths) (el 5 ths))
        (TRANS (MATCH_MP (el 2 ths) uxy) (SYM(MATCH_MP (el 3 ths) uxy))))));
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_OLD_EIGENSPACE: the part of Mo that the kernel of the point piTi   *)
(* kills lies in the cut A: there S is the scalar u^2, a unit. (The tactic   *)
(* that shows that u is a unit of O comes before the tactics of the pairing: *)
(* it reads the hypothesis ~(p = 2) under the label "p2", which the pairing  *)
(* tactic gives to the second clause of the pairing.)                        *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_OLD_EIGENSPACE = mlxp_prove
 (mlco_old_tm,
  mlxp_corner_tac mlct_plabs THEN mlxp_onto_tac_2 THEN mlct_block_tac THEN
  mlct_pairing_tac THEN mlct_selfadj_tac THEN mlct_operator_tac THEN
  mlct_cut_tac THEN mlct_gens_tac THEN mlct_xgen_tac THEN mlct_ti_tac THEN
  mlco_scalar_tac THEN
  MLCM_CTX_TAC [mlct_s_in "x"]
   (fun us -> X_GEN_TAC (rand(rator(hd us)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xk")) THEN
  mlco_part_tac THEN mlco_cw_tac THEN mlco_dy_tac THEN mlco_adjoint_tac THEN
  MLCM_CTX_TAC
   ["O"; mlcm_s_mo; mlct_s_eo; mlct_s_s;
    "ring_mul O " ^ mlco_s_u ^ " " ^ mlco_s_u; "x"] (fun ts ->
    MP_TAC(BETA_RULE(ISPECL ts MLCUT_UNIT_EIGENVECTOR))) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MLCM_USE ["momod"; "sh"; "uO"; "xin"; "xu"; "xk"; "xsh"; "xsu"; "uin"]
   (fun ths ->
    let uu = MATCH_MP RING_UNIT_MUL (CONJ (el 2 ths) (el 2 ths)) in
    let x1 = MATCH_MP (el 4 ths) (CONJ (el 3 ths) (el 5 ths)) in
    let lin = CONJUNCT2(BETA_RULE(GEN_REWRITE_RULE I [module_homomorphism]
                (el 6 ths))) in
    let l1 = MATCH_MP lin (CONJ (el 8 ths) (el 3 ths)) in
    let mm = BETA_RULE(MATCH_MP MODULE_MUL_SMUL (el 0 ths)) in
    let m1 = MATCH_MP mm (CONJ (el 8 ths) (CONJ (el 8 ths) (el 3 ths))) in
    let e1 = AP_TERM (rator(lhand(concl l1))) x1 in
    let e2 = AP_TERM (rator(rand(concl l1))) (el 7 ths) in
    ACCEPT_TAC(end_itlist CONJ
     [el 0 ths; el 1 ths; uu; el 3 ths;
      TRANS e1 (TRANS l1 (TRANS e2 (SYM m1)))])));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_old_saved_interface;;
type_invention_error := ml_aut_cut_old_saved_tie;;
