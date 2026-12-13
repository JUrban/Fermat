(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE NEWFORMS OF THE POINTS OF   *)
(* THE IMAGE RING OF THE CUT ARE NEW AT p, for a curve without residual      *)
(* modularity at squarefree levels prime to p: no lower level on the cut.    *)
(*                                                                           *)
(* The front F0 of the cut of the strict chain (FLT/ml_aut_cut.ml: 24        *)
(* variables, 49 hypotheses), a family (np, pa, ha, chi) of points of the    *)
(* local Hecke algebra Th, and a point chi i of the family that kills the    *)
(* annihilator J of the cut (a point of the image ring TA = Th / J).         *)
(*                                                                           *)
(*   ML_CUT_NOLOW   let p be in LT (p divides the level N once), N0          *)
(*        squarefree, thetabar the system of a curve with semistable model   *)
(*        and irreducible representation modulo p that is residually modular *)
(*        of no squarefree level prime to p. Then p divides the level M0 of  *)
(*        every normalized newform f0 whose eigenvalues at the primes        *)
(*        outside sp are the values of the point chi i at the T_l.           *)
(*   MLCN_POINT_CONG  at a point (Ap, hAp, chp) of Th and a prime l outside  *)
(*        sp: chp (T_l) is congruent modulo the maximal ideal of Ap to       *)
(*        hAp a for every lift a of thetabar (INL l).                        *)
(*                                                                           *)
(* How the proof of ML_CUT_NOLOW goes, by contradiction: assume that p       *)
(* does not divide M0. ML_CUT_OCC_NONZERO (FLT/ml_aut_cut_occ.ml) gives      *)
(* a class z0 <> 0 of the system of the point in the span over a field of    *)
(* fractions Fr of pa i of the classes of the cut; ML_CUT_XI_INJECTIVE       *)
(* (FLT/ml_aut_cut_positive.ml): the operator of the central elements        *)
(* does not kill z0. ML_DPART_OLD (FLT/ml_aut_dpart_old.ml): z0 =            *)
(* i_1 x + i_p y with x, y of the level N DIV p; the operator passes i_1,    *)
(* i_p (ML_XI_IDEG of FLT/ml_aut_xi_levels.ml), so it does not kill x        *)
(* or y. ML_XI_CLASS_RM (FLT/ml_aut_xi_rm.ml) at that class: the curve       *)
(* is residually modular of a squarefree level prime to p. Contradiction.    *)
(*                                                                           *)
(* Nothing is assumed. No new constant. The file pins the numeral priorities *)
(* after its needs lines and restores the interface and the type invention   *)
(* flag at its end.                                                          *)
(* ========================================================================= *)

let ml_aut_cut_nolow_saved_tie = !type_invention_error;;
(* ml_aut_cut_occ.ml: ML_CUT_OCC_NONZERO, the front (mlct_vars, mlct_hyps,   *)
(* mlct_labs, MLCM_INTRO_TAC); in its closure ml_aut_cut_positive.ml         *)
(* (ML_CUT_XI_INJECTIVE), ml_aut_t1.ml (ML_T1_RING, MLT1_TTL,                *)
(* MLT1_TTL_CARRIER).                                                        *)
type_invention_error := false;;
needs "FLT/ml_aut_cut_occ.ml";;
(* ml_aut_xi_rm.ml: ML_XI_CLASS_RM; in its closure ml_aut_rhostrict.ml       *)
(* (MLJS_LOCAL_RING_QUOTIENT, ML_T1_NOLOW_OF_RM).                            *)
type_invention_error := false;;
needs "FLT/ml_aut_xi_rm.ml";;
(* ml_aut_dpart_old.ml: ML_DPART_OLD. *)
type_invention_error := false;;
needs "FLT/ml_aut_dpart_old.ml";;
(* ml_aut_xi_levels.ml: ML_XI_IDEG. *)
type_invention_error := false;;
needs "FLT/ml_aut_xi_levels.ml";;

let ml_aut_cut_nolow_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE CONGRUENCE AT A POINT. Under the fourteen hypotheses of ML_T1_RING *)
(* (the hypotheses 3 to 16 of the front): the difference of chp (T_l) and    *)
(* hAp a, a a lift of thetabar (INL l), is the image of an element of Th     *)
(* with residue 0; the point reflects units; so the difference is no unit.   *)
(* (The computation of MLSGP_POINT_LEVEL of FLT/ml_aut_cornersignp.ml.)      *)
(* ========================================================================= *)

let MLCN_POINT_CONG = prove
 (`!N (sp:num->bool) (O:R ring) (k:K ring) (pl:R->K)
    (theta:((complex->complex)->complex->complex)->K)
    (thetabar:num+int->K) l0 (Ap:P ring) (hAp:R->P) chp mp l a.
     ~(N = 0) /\ (!q. prime q /\ q divides N ==> q IN sp) /\
     DVR O /\ ring_char O = 0 /\ residue_map (O,k) pl /\
     adically_complete O (ring_kernel (O,k) pl) /\
     ring_homomorphism (gamma0_hecke_algebra N sp,k) theta /\
     (!i. i IN cohcarrier_gens N sp ==> thetabar i IN ring_carrier k) /\
     (!l. prime l /\ ~(l IN sp)
          ==> theta(heckerest N (hecke l 2)) = thetabar(INL l)) /\
     prime l0 /\ ~(l0 IN sp) /\
     (!t. (t * t) divides N ==> (l0 == 1) (mod t)) /\
     ~(thetabar(INL l0) = ring_of_num k (l0 + 1)) /\
     ia_modular_level O N sp k pl thetabar /\
     local_ring Ap /\ maximal_ideal Ap mp /\
     ring_homomorphism (O,Ap) hAp /\
     ring_homomorphism
      (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta,Ap) chp /\
     (!c. c IN ring_carrier O
          ==> chp (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
                     theta c) = hAp c) /\
     (!x. x IN ring_carrier
                (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
                   theta) /\
          ring_unit Ap (chp x)
          ==> ring_unit (hecke_local_algebra O (gamma0_hecke_algebra N sp)
                           k pl theta) x) /\
     prime l /\ ~(l IN sp) /\ a IN ring_carrier O /\
     pl a = thetabar (INL l)
     ==> ring_coset Ap mp
           (chp (hecke_local_projection O (gamma0_hecke_algebra N sp) k pl
                   theta (heckerest N (hecke l 2)))) =
         ring_coset Ap mp (hAp a)`,
  let x_t =
   `hecke_local_projection (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring)
      pl theta (heckerest N (hecke l 2))`
  and y_t =
   `hecke_local_structure (O:R ring) (gamma0_hecke_algebra N sp) (k:K ring)
      pl theta a`
  and thc =
   `ring_carrier (hecke_local_algebra (O:R ring) (gamma0_hecke_algebra N sp)
                   (k:K ring) pl theta)` in
  let inc h = MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) in
  let cx_t = mk_comb(mk_var("chp",mk_fun_ty (type_of x_t) `:P`),x_t) in
  let use (labs:string list) (f:thm list->tactic) : tactic =
    fun (asl,w) -> f (map (fun l -> assoc l asl) labs) (asl,w) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let r14,rest = chop_list 14 (CONJUNCTS th) in
    let rs = CONJUNCTS(MATCH_MP ML_T1_RING (end_itlist CONJ r14)) in
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["loc"; "max"; "hA"; "chp"; "chpO"; "chpun"; "lpr"; "lsp"; "ain";
           "aeq"] rest) THEN
    LABEL_TAC "primes" (el 1 r14) THEN LABEL_TAC "res" (el 4 r14) THEN
    LABEL_TAC "tT" (el 8 r14) THEN
    LABEL_TAC "resT" (el 0 rs) THEN LABEL_TAC "homHT" (el 1 rs) THEN
    LABEL_TAC "resHT" (el 2 rs) THEN LABEL_TAC "homPJ" (el 6 rs) THEN
    LABEL_TAC "resPJ" (el 7 rs)) THEN
  SUBGOAL_THEN
   `heckerest N (hecke l 2) IN ring_carrier(gamma0_hecke_algebra N sp)`
  (LABEL_TAC "tin") THENL
   [MP_TAC(SPECL [`N:num`; `sp:num->bool`; `l:num`] MLT1_TTL_CARRIER) THEN
    MP_TAC(SPECL [`N:num`; `sp:num->bool`; `l:num`] MLT1_TTL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_conj(list_mk_icomb "IN" [x_t; thc],list_mk_icomb "IN" [y_t; thc]))
  (CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "yin")) THENL
   [CONJ_TAC THENL
     [USE_THEN "homPJ" (inc ()) THEN USE_THEN "tin" ACCEPT_TAC;
      USE_THEN "homHT" (inc ()) THEN USE_THEN "ain" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "max" (LABEL_TAC "idl" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  USE_THEN "chp" (fun th -> USE_THEN "xin" (LABEL_TAC "cx" o
    MATCH_MP (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER) th))) THEN
  USE_THEN "hA" (fun th -> USE_THEN "ain" (LABEL_TAC "ca" o
    MATCH_MP (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER) th))) THEN
  (* the cosets are equal iff the difference lies in mp, and mp holds the    *)
  (* nonunits                                                                *)
  MP_TAC(ISPECL [`Ap:P ring`; `mp:P->bool`; cx_t; `(hAp:R->P) a`]
    RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`Ap:P ring`; `mp:P->bool`] MLJS_LOCAL_RING_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "aun") THEN
  (* a unit difference is the image of a unit x - y of Th, whose residue is  *)
  (* theta (T_l) - pl a = 0                                                  *)
  use ["chp"; "xin"; "yin"; "chpO"; "ain"; "chpun"; "resT"; "res"; "resPJ";
       "tin"; "tT"; "lpr"; "lsp"; "resHT"; "aeq"; "aun"]
   (fun ths ->
     let th i = el i ths in
     let xy = CONJ (th 1) (th 2) in
     let dth = SUBS [MATCH_MP (th 3) (th 4)]
       (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB (th 0)) xy) in
     let uth = MATCH_MP (th 5)
       (CONJ (MATCH_MP RING_SUB xy) (SUBS [SYM dth] (th 15))) in
     let homres = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
       (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] (th 6)))
     and hompl = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM
       (CONJUNCT1(GEN_REWRITE_RULE I [residue_map] (th 7))) in
     let uk = MATCH_MP RING_UNIT_HOMOMORPHIC_IMAGE (CONJ homres uth) in
     let rsub = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB homres) xy in
     let rx = TRANS (MATCH_MP (th 8) (th 9))
                    (MATCH_MP (th 10) (CONJ (th 11) (th 12)))
     and ry = TRANS (MATCH_MP (th 13) (th 4)) (th 14) in
     let kin = SUBS [th 14]
       (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ hompl (th 4))) in
     let zth = TRANS (SUBS [rx; ry] rsub) (MATCH_MP RING_SUB_REFL kin) in
     MP_TAC(SUBS [zth] uk) THEN
     REWRITE_TAC[MATCH_MP FIELD_UNIT (MATCH_MP RESIDUE_MAP_FIELD (th 7))]));;

(* ========================================================================= *)
(* 2. THE STATEMENT, built from the statements of the files needed: the 49   *)
(* hypotheses of the front; the hypotheses 50 to 53 and 55 of                *)
(* ML_CUT_OCC_NONZERO (the family, i < np, the point i kills J); the clauses *)
(* on the curve of ML_T1_NOLOW_OF_RM, with "squarefree" in                   *)
(* its hypothesis on the levels of the curve; the last six antecedents of    *)
(* the clause of the front on the newforms of the points (its hypothesis 22) *)
(* at Ap := pa i, chp := chi i.                                              *)
(* ========================================================================= *)

let mlcn_occ_vars,mlcn_occ_hyps =
  let vs,b = strip_forall(concl ML_CUT_OCC_NONZERO) in
  vs,conjuncts(lhand b);;
let mlcn_v (nm:string) =
  find (fun v -> fst(dest_var v) = nm) mlcn_occ_vars;;
let mlcn_i = mlcn_v "i" and mlcn_pa = mlcn_v "pa"
and mlcn_ha = mlcn_v "ha" and mlcn_chi = mlcn_v "chi"
and mlcn_fr = mlcn_v "Fr" and mlcn_jf = mlcn_v "jf";;

let mlcn_rm_hyps =
  let vs,b1 = strip_forall(concl ML_T1_NOLOW_OF_RM) in conjuncts(lhand b1);;
let mlcn_ns =
 `~(?N'. ~(N' = 0) /\ ~((p:num) divides N') /\ squarefree N' /\
         ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N')`;;
let mlcn_extra =
  [`qbar_setting (qb:A ring)`; `(p:num) IN LT`] @
  map (fun j -> el j mlcn_rm_hyps) [3; 4; 5] @
  [mlcn_ns; `squarefree (N0:num)`;
   `!q. prime q /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) q
        ==> q IN (sp:num->bool)`;
   `!l1. prime l1 /\ ~(l1 IN (sp:num->bool))
         ==> (thetabar:num+int->K) (INL l1) =
             ring_of_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6) l1)`];;

let mlcn_l3_vars,mlcn_l3_ants =
  let vs,b = strip_forall(el 21 mlct_hyps) in vs,conjuncts(lhand b);;
let mlcn_l3v (nm:string) =
  find (fun v -> fst(dest_var v) = nm) mlcn_l3_vars;;
let mlcn_new =
  let sub = vsubst [mk_comb(mlcn_pa,mlcn_i),mlcn_l3v "Ap";
                    mk_comb(mlcn_chi,mlcn_i),mlcn_l3v "chp"] in
  map (fun j -> sub (el j mlcn_l3_ants)) [13; 14; 15; 16; 17; 18];;
let mlcn_m0 = mlcn_l3v "M0" and mlcn_f0 = mlcn_l3v "f0"
and mlcn_e0 = mlcn_l3v "e0";;

let mlcn_hyps =
  mlct_hyps @ map (fun j -> el j mlcn_occ_hyps) [49; 50; 51; 52; 54] @
  mlcn_extra @ mlcn_new;;
let mlcn_vars =
  mlct_vars @ [mlhk_np; mlhk_pa; mlhk_ha; mlhk_chi; mlcn_i] @
  [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
   mlcn_m0; mlcn_f0; mlcn_e0];;
if not(length mlcn_hyps = 69 && length mlcn_vars = 38 &&
       length mlcn_l3_ants = 19 &&
       type_of(mlcn_l3v "Ap") = type_of(mk_comb(mlcn_pa,mlcn_i)))
then failwith "ml_aut_cut_nolow: the shape of the statements" else ();;
let mlcn_nolow_tm =
  list_mk_forall(mlcn_vars,
    mk_imp(list_mk_conj mlcn_hyps,
      mk_binary "num_divides" (`p:num`,mlcn_m0)));;

(* The labels of the hypotheses 50 to 69. *)
let mlcn_labs =
  ["pts1"; "pts2"; "pts3"; "ilt"; "kill"; "qbs"; "plt"; "disc"; "semi";
   "irr"; "ns"; "sqf"; "bad"; "tbar"; "m0n"; "nf"; "a1"; "ne"; "mono";
   "eval"];;

(* ========================================================================= *)
(* 3. THE ARITHMETIC OF THE LEVELS: p divides N = N0 m^2 once and does not   *)
(* divide M0 | N. Then p divides N0, and with N1 = N0 DIV p: N =             *)
(* (N1 m^2) p = (N1 p) m^2, p does not divide N1 m^2, M0 divides N1 m^2.     *)
(* ========================================================================= *)

let MLCN_LEVEL_ARITH = prove
 (`!N N0 m p M0.
        ~(N = 0) /\ prime p /\ p divides N /\ ~(p EXP 2 divides N) /\
        N0 * m EXP 2 = N /\ M0 divides N /\ ~(p divides M0)
        ==> p divides N0 /\
            (N0 DIV p) * p = N0 /\
            ((N0 DIV p) * m EXP 2) * p = N /\
            ((N0 DIV p) * p) * m EXP 2 = N /\
            ~((N0 DIV p) * m EXP 2 = 0) /\
            ~(p divides (N0 DIV p) * m EXP 2) /\
            M0 divides (N0 DIV p) * m EXP 2 /\
            (N0 DIV p) divides N0 /\
            (N0 DIV p) * m EXP 2 divides N`,
  REPEAT GEN_TAC THEN INTRO_TAC "n0 pp pdn psq lev m0 pnd" THEN
  SUBGOAL_THEN `p divides N0` (LABEL_TAC "pn0") THENL
   [MP_TAC(SPECL [`p:num`; `N0:num`; `m EXP 2`] PRIME_DIVPROD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC ASSUME_TAC) THEN
    USE_THEN "psq" MP_TAC THEN USE_THEN "lev" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(TAUT `a ==> ~a ==> b`) THEN
    SUBGOAL_THEN `p divides m` MP_TAC THENL
     [MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `2` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  USE_THEN "pn0" (X_CHOOSE_THEN `d:num` (LABEL_TAC "nd") o
    GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `N0 DIV p = d` SUBST1_TAC THENL
   [USE_THEN "nd" SUBST1_TAC THEN MATCH_MP_TAC DIV_MULT THEN
    USE_THEN "pp" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  USE_THEN "nd" SUBST_ALL_TAC THEN
  USE_THEN "lev" (SUBST_ALL_TAC o SYM) THEN
  REPEAT CONJ_TAC THENL
   [CONV_TAC NUMBER_RULE;
    REWRITE_TAC[MULT_AC];
    REWRITE_TAC[MULT_AC];
    REWRITE_TAC[MULT_AC];
    USE_THEN "n0" MP_TAC THEN REWRITE_TAC[MULT_EQ_0] THEN CONV_TAC TAUT;
    USE_THEN "psq" MP_TAC THEN REWRITE_TAC[EXP_2; CONTRAPOS_THM] THEN
    CONV_TAC NUMBER_RULE;
    MP_TAC(SPECL [`p:num`; `M0:num`] PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "m0" MP_TAC THEN
    SPEC_TAC(`m EXP 2`,`x:num`) THEN GEN_TAC THEN CONV_TAC NUMBER_RULE;
    CONV_TAC NUMBER_RULE;
    CONV_TAC NUMBER_RULE]);;

(* ========================================================================= *)
(* 4. THE THEOREM. The steps: the levels (MLCN_LEVEL_ARITH); a               *)
(* field of fractions of pa i and the class z0 (ML_CUT_OCC_NONZERO); the     *)
(* operator does not kill z0 (ML_CUT_XI_INJECTIVE, with a free basis of pa i *)
(* over O); z0 is a parabolic class of H^1(N, Fr); z0 = i_1 x1 + i_p y1      *)
(* (ML_DPART_OLD); the operator passes i_1 and i_p (ML_XI_IDEG), so it does  *)
(* not kill a class c1 of the part of the level (N0 DIV p) m^2; the residue  *)
(* field of pa i has characteristic p and the values of the point at the T_l *)
(* reduce to the a_l of the curve (MLCN_POINT_CONG); ML_XI_CLASS_RM at c1    *)
(* contradicts the hypothesis on the curve.                                  *)
(* ========================================================================= *)

let ML_CUT_NOLOW = mlxp_prove
 (mlcn_nolow_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLCM_LABELS (mlct_labs @ mlcn_labs)) THEN
  MATCH_MP_TAC(TAUT `(~q ==> F) ==> q`) THEN DISCH_THEN(LABEL_TAC "pnd") THEN
  MLCM_SETUP_TAC THEN mlxp_level_tac THEN
  (* p divides N once; the point *)
  MLCM_USE ["LT"; "plt"] (fun ths ->
    MLCM_LABELS ["ppr"; "pdn"; "psq"; "tp0"; "tpx"]
     (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["pts1"; "ilt"] (fun ths ->
    MLCM_LABELS
     ["adv"; "amx"; "ach0"; "ahom"; "afin"; "aun"; "chom"; "cstr"; "cun"]
     (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  (* the levels: N1 = N0 DIV p *)
  MLCM_USE ["n0"; "ppr"; "pdn"; "psq"; "lev"; "m0n"; "pnd"] (fun ths ->
    MLCM_LABELS
     ["pn0"; "e3"; "e1"; "e2"; "n1z"; "pn1"; "m0n1"; "n1d"; "n1n"]
     (MATCH_MP MLCN_LEVEL_ARITH (end_itlist CONJ ths))) THEN
  MLCM_USE ["sqf"; "n1d"] (fun ths -> LABEL_TAC "sq1"
    (MATCH_MP SQUAREFREE_DIVISOR (end_itlist CONJ ths))) THEN
  SUBGOAL_THEN `!r. r IN INs ==> prime r /\ ~(r divides N0 DIV p)`
  (LABEL_TAC "ipr1") THENL
   [X_GEN_TAC `r:num` THEN DISCH_THEN(LABEL_TAC "rin") THEN
    MLCM_USE ["ipr"; "rin"; "n1d"] (fun ths ->
      let th = MATCH_MP (el 0 ths) (el 1 ths) in
      REWRITE_TAC[CONJUNCT1 th] THEN MP_TAC(CONJUNCT2 th) THEN
      MP_TAC(el 2 ths)) THEN
    MATCH_MP_TAC(TAUT `(a ==> c ==> b) ==> a ==> ~b ==> ~c`) THEN
    SPEC_TAC(`N0 DIV p`,`n1:num`) THEN GEN_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides (N0 DIV p) * nproduct INs (\r. r) EXP 2
        ==> q IN (sp:num->bool)`
  (LABEL_TAC "prs1") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "prS" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "n1n" MP_TAC THEN POP_ASSUM MP_TAC THEN
    SPEC_TAC(`(N0 DIV p) * nproduct INs (\r:num. r) EXP 2`,`n1:num`) THEN
    GEN_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MLCM_USE ["prS"; "ppr"; "pdn"] (fun ths -> LABEL_TAC "psp"
    (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  (* a field of fractions of pa i; the class z0 of the occupancy *)
  USE_THEN "adv" (fun th ->
    let ex = MATCH_MP MLRK_FRACTION_FIELD
      (MATCH_MP PID_IMP_INTEGRAL_DOMAIN
        (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th))) in
    let v1,b = dest_exists(concl ex) in
    let v2 = fst(dest_exists b) in
    X_CHOOSE_THEN (mk_var("Fr",type_of v1))
     (X_CHOOSE_THEN (mk_var("jf",type_of v2)) (LABEL_TAC "fof")) ex) THEN
  MLCM_USE ["dvr"; "res"; "pp"; "pnu"; "adv"; "ach0"; "ahom"; "fof"]
   (fun ths ->
     MLCM_LABELS
      ["apid"; "adom"; "ffld"; "fch0"; "jmono"; "jhom"; "hinj"; "jhg"]
      (MATCH_MP MLCM_POINT_FACTS (end_itlist CONJ ths))) THEN
  MLCM_CTX_TAC ["Fr"; "jf"] (fun ts ->
    MP_TAC(ISPECL (butlast(butlast mlcn_occ_vars) @ ts)
      ML_CUT_OCC_NONZERO)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(fun th ->
    let v = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN (mk_var("z0",type_of v))
     (MLCM_LABELS ["zspan"; "zeig"; "znz"]) th) THEN
  (* the operator of the central elements does not kill z0 *)
  MLCM_USE ["opid"; "adom"; "afin"; "hinj"] (fun ths ->
    let ex = MATCH_MP MLDP_FINITE_ALGEBRA_FREE_BASIS
               (end_itlist CONJ ths) in
    let v2 = fst(dest_exists(snd(dest_exists(concl ex)))) in
    X_CHOOSE_THEN `nb:num`
     (X_CHOOSE_THEN (mk_var("wb",type_of v2))
       (LABEL_TAC "afb" o CONJUNCT1)) ex) THEN
  MLCM_CTX_TAC ["pa i"; "ha i"; "nb"; "wb"; "Fr"; "jf"] (fun ts ->
    MP_TAC(ISPECL (mlct_vars @ ts) ML_CUT_XI_INJECTIVE)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  MLCM_CTX_TAC ["z0"] (fun ts -> DISCH_THEN(MP_TAC o SPEC (hd ts))) THEN
  MLCM_USE ["zspan"; "znz"] (fun ths -> REWRITE_TAC ths) THEN
  MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN
  DISCH_THEN(LABEL_TAC "xinz") THEN
  (* z0 is a class of H^1 over Fr, and parabolic *)
  USE_THEN "zspan" (fun th ->
    let sp_tm = rand(concl th) in
    let hh = rand(rator sp_tm) and ss = rand sp_tm in
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
      [rand(rator(rator sp_tm)); list_mk_icomb "FST" [hh];
       list_mk_icomb "SND" [hh]; ss] MODULE_SPAN_SUBSET))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE];
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th ->
      USE_THEN "zspan" (LABEL_TAC "zin" o MATCH_MP th))] THEN
  MP_TAC(SPECL mlct_vars ML_CUT_RING) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "acsub" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET o CONJUNCT1) THEN
  MLCM_CTX_TAC
   ["IMAGE e " ^ mlct_s_a ^ " SUBSET period_parabolic_homs " ^
    "(cohcarrier_gamma_h N " ^ mlcm_s_top ^ ") (ring_module O)"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "spar")) THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "yin") THEN
    USE_THEN "cpar" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "ein" MATCH_MP_TAC THEN
    MLCM_USE ["acsub"; "yin"] (fun ths ->
      ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)));
    ALL_TAC] THEN
  MLCM_CTX_TAC
   ["N"; mlcm_s_top; "O"; "Fr"; "\\c. jf (ha i c)"; "IMAGE e " ^ mlct_s_a;
    "z0"]
   (fun ts -> MP_TAC(BETA_RULE(ISPECL ts MLHK_SPAN_PARABOLIC))) THEN
  ANTS_TAC THENL
   [MLCM_USE ["tsub"; "spar"; "zspan"] (fun ths -> REWRITE_TAC ths) THEN
    MLCM_USE ["ahom"; "jhom"] (fun ths -> ACCEPT_TAC(REWRITE_RULE[o_DEF]
      (MATCH_MP RING_HOMOMORPHISM_COMPOSE (end_itlist CONJ ths))));
    DISCH_THEN(LABEL_TAC "zpar")] THEN
  (* z0 = i_1 x1 + i_p y1 with x1, y1 in the part of the level N1 m^2 *)
  MLCM_CTX_TAC
   ["(N0 DIV p) * nproduct INs (\\r. r) EXP 2"; "sp"; "Fr";
    "\\l. jf (chi i (hecke_local_projection O (gamma0_hecke_algebra N sp) " ^
    "k pl theta (heckerest N (hecke l 2))))";
    "M0"; "f0"; "jf o e0"; "p"; "z0"]
   (fun ts -> MLCM_USE ["e1"] (fun ths ->
      MP_TAC(REWRITE_RULE[el 0 ths; o_THM]
        (BETA_RULE(ISPECL ts ML_DPART_OLD))))) THEN
  ANTS_TAC THENL
   [MLCM_USE
     ["n1z"; "fS"; "prS"; "ffld"; "fch0"; "m0n1"; "nf"; "a1"; "ne"; "ppr";
      "pn1"; "zpar"; "zeig"] (fun ths -> REWRITE_TAC ths) THEN
    CONJ_TAC THENL
     [MLCM_USE ["mono"; "jmono"] (fun ths -> ACCEPT_TAC
       (MATCH_MP RING_MONOMORPHISM_COMPOSE (end_itlist CONJ ths)));
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "eval" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let v1,b = dest_exists(concl th) in
    let v2 = fst(dest_exists b) in
    X_CHOOSE_THEN (mk_var("x1",type_of v1))
     (X_CHOOSE_THEN (mk_var("y1",type_of v2))
       (MLCM_LABELS ["xp"; "xe"; "yp"; "ye"; "zxy"])) th) THEN
  (* the operator of the central elements passes i_1 and i_p *)
  SUBGOAL_THEN `~(N0 DIV p = 0) /\ ~(nproduct INs (\r. r) = 0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "n1nz") (LABEL_TAC "mnz")) THENL
   [USE_THEN "n1z" MP_TAC THEN
    REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  USE_THEN "ppr" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `coprime(nproduct INs (\r. r),N0)` (LABEL_TAC "copm") THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN REWRITE_TAC[num_coprime] THEN
    MATCH_MP_TAC MLXQ_INT_COPRIME_NPRODUCT THEN
    CONJ_TAC THENL [USE_THEN "insf" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `r:num` THEN DISCH_THEN(LABEL_TAC "rin") THEN
    REWRITE_TAC[GSYM num_coprime] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    MLCM_USE ["ipr"; "rin"] (fun ths ->
      let th = MATCH_MP (el 0 ths) (el 1 ths) in
      REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ (CONJUNCT1 th); CONJUNCT2 th]);
    ALL_TAC] THEN
  MLCM_USE ["insf"; "ipr"] (fun ths ->
    let pr = GEN `q:num` (DISCH `(q:num) IN INs`
      (CONJUNCT1(UNDISCH(SPEC `q:num` (el 1 ths))))) in
    LABEL_TAC "tor" (MATCH_MP MG_S_PRODUCT_TORUS (CONJ (el 0 ths) pr))) THEN
  MLCM_CTX_TAC ["N0"; "INs"; "Fr"; "p"] (fun ts ->
    MLCM_USE ["n00"; "insf"; "ipr"; "lev"] (fun ths ->
      let th = MP (ISPECL ts ML_XI_LEVEL)
                  (end_itlist CONJ (butlast ths)) in
      LABEL_TAC "gmh" (CONJUNCT1 th) THEN
      LABEL_TAC "xih" (REWRITE_RULE[last ths] (CONJUNCT1(CONJUNCT2 th)))))
  THEN
  MLCM_CTX_TAC
   ["unit_group(integer_mod_ring " ^
    "((N0 DIV p) * nproduct INs (\\r. r) EXP 2))"] (fun ts ->
    MLCM_USE ["xp"; "yp"] (fun ths ->
      let inh z = MATCH_MP MLHK_PARABOLIC_IN_H1
        (CONJ (ISPEC (hd ts) CARRIER_SUBGROUP_OF) z) in
      LABEL_TAC "x1c" (inh (el 0 ths)) THEN
      LABEL_TAC "y1c" (inh (el 1 ths)))) THEN
  MLCM_CTX_TAC
   ["N0 DIV p"; "p"; "nproduct INs (\\r. r)"; "mgs_pairs INs";
    "mgs_pairs_acts INs"; "mgs_pairs_base INs"; "Fr";
    "ml_xi_elts Fr p INs"; "x1"; "y1"] (fun ts ->
    MLCM_USE
     ["e2"; "e3"; "lev"; "n1nz"; "p0"; "mnz"; "copm"; "tor"; "gmh"; "x1c";
      "y1c"] (fun ths ->
      let inst d z zc =
        let th1 = REWRITE_RULE
          [el 0 ths; el 1 ths; el 2 ths; GSYM ml_xi_level; DIVIDES_1;
           DIVIDES_REFL]
          (ISPECL [el 0 ts; el 1 ts; el 2 ts; d; el 3 ts; el 4 ts; el 5 ts;
                   el 6 ts; el 7 ts; z] ML_XI_IDEG) in
        MP th1 (mlcm_prove_conj
          [el 3 ths; el 4 ths; el 5 ths; el 6 ths; el 7 ths; el 8 ths; zc]
          (lhand(concl th1))) in
      LABEL_TAC "id1" (inst `1` (el 8 ts) (el 9 ths)) THEN
      LABEL_TAC "idp" (inst (el 1 ts) (el 9 ts) (el 10 ths)))) THEN
  (* i_1 and i_p as homomorphisms of the classes of N1 m^2 into those of N *)
  MLCM_CTX_TAC
   ["Fr"; "(N0 DIV p) * nproduct INs (\\r. r) EXP 2"; "p"] (fun ts ->
    MLCM_USE ["n1z"; "ppr"; "e1"] (fun ths ->
      let fact d = last(CONJUNCTS(REWRITE_RULE ths
        (ISPECL (ts @ [d]) MLDL_TWO_LEVEL_FACTS))) in
      LABEL_TAC "ih1" (fact `1`) THEN LABEL_TAC "ihp" (fact (el 2 ts))))
  THEN
  (* a class c1 of the part of N1 m^2 that the operator does not kill:     *)
  (* otherwise it kills x1 and y1, hence z0 = i_1 x1 + i_p y1               *)
  MLCM_USE ["xp"; "xe"; "x1c"; "id1"] (fun ths ->
    let x1 = lhand(concl(el 0 ths)) in
    let cv = mk_var("c1",type_of x1) in
    let sb = subst [cv,x1] in
    let xi1 = rand(lhand(concl(el 3 ths))) in
    let id1 = list_mk_icomb "group_id" [rand(rand(concl(el 2 ths)))] in
    SUBGOAL_THEN (mk_exists(cv,list_mk_conj
      [sb(concl(el 0 ths)); sb(concl(el 1 ths));
       mk_neg(mk_eq(sb xi1,id1))]))
     (X_CHOOSE_THEN cv (MLCM_LABELS ["cp"; "ce"; "cx"]))) THENL
   [MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN
    DISCH_THEN(fun th ->
      let th' = REWRITE_RULE[NOT_EXISTS_THM] th in
      MLCM_USE ["xp"; "xe"; "yp"; "ye"] (fun ths ->
        let at z a b = REWRITE_RULE[a; b] (SPEC (lhand(concl a)) th') in
        LABEL_TAC "kx" (at () (el 0 ths) (el 1 ths)) THEN
        LABEL_TAC "ky" (at () (el 2 ths) (el 3 ths)))) THEN
    USE_THEN "xinz" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "zxy" SUBST1_TAC THEN
    MLCM_USE
     ["xih"; "ih1"; "ihp"; "x1c"; "y1c"; "id1"; "idp"; "kx"; "ky"]
     (fun ths ->
       let gh = MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN in
       let a_in = MATCH_MP
         (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 1 ths)) (el 3 ths)
       and b_in = MATCH_MP
         (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 2 ths)) (el 4 ths) in
       let add = MATCH_MP
         (MATCH_MP GROUP_HOMOMORPHISM_MUL (gh (el 0 ths)))
         (CONJ a_in b_in) in
       let i10 = MATCH_MP GROUP_HOMOMORPHISM_OF_ID (gh (el 1 ths))
       and ip0 = MATCH_MP GROUP_HOMOMORPHISM_OF_ID (gh (el 2 ths)) in
       REWRITE_TAC[add; SYM(el 5 ths); SYM(el 6 ths); el 7 ths; el 8 ths;
                   i10; ip0]) THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  (* the residue field of pa i: a field of characteristic p *)
  USE_THEN "amx" (fun th ->
    let v = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN (mk_var("mp",type_of v))
     (MLCM_LABELS ["amax"; "acpl"; "afq"]) th) THEN
  USE_THEN "adv" (LABEL_TAC "aloc" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [DVR]) THEN
  MLCM_USE ["aloc"; "amax"] (fun ths ->
    MLCM_LABELS ["ares"; "afld"; "anon"]
     (MATCH_MP MLJS_LOCAL_RING_QUOTIENT (end_itlist CONJ ths))) THEN
  MLCM_CTX_TAC ["ring_of_num (pa i) p IN mp"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "pmp")) THENL
   [USE_THEN "anon" MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM] THEN
    DISCH_TAC THEN USE_THEN "pnu" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "aun" MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM] THEN
    USE_THEN "ahom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MLCM_USE ["amax"; "ppr"; "pmp"] (fun ths -> LABEL_TAC "chq"
    (MATCH_MP QUOTIENT_RING_CHAR_PRIME (end_itlist CONJ ths))) THEN
  MLCM_CTX_TAC
   ["unit_group(integer_mod_ring " ^
    "((N0 DIV p) * nproduct INs (\\r. r) EXP 2))"] (fun ts ->
    USE_THEN "cp" (fun cp -> LABEL_TAC "c1c"
      (MATCH_MP MLHK_PARABOLIC_IN_H1
        (CONJ (ISPEC (hd ts) CARRIER_SUBGROUP_OF) cp)))) THEN
  (* ML_XI_CLASS_RM at c1: the curve is residually modular of a squarefree *)
  (* level prime to p, against the hypothesis on the curve                  *)
  MLCM_CTX_TAC
   ["qb"; "p"; "A1"; "A2"; "A3"; "A4"; "A6";
    "(N0 DIV p) * nproduct INs (\\r. r) EXP 2"; "N0 DIV p"; "INs"; "sp";
    "pa i"; "quotient_ring (pa i) mp"; "ring_coset (pa i) mp"; "Fr"; "jf";
    "\\l. chi i (hecke_local_projection O (gamma0_hecke_algebra N sp) k " ^
    "pl theta (heckerest N (hecke l 2)))"; "c1"]
   (fun ts ->
     let inst = BETA_RULE(ISPECL ts ML_XI_CLASS_RM) in
     let hyps = conjuncts(lhand(concl inst)) in
     LABEL_TAC "lev1" (REFL (el 7 ts)) THEN
     SUBGOAL_THEN (el 21 hyps) (LABEL_TAC "pcl") THENL
      [ALL_TAC;
       MP_TAC inst THEN
       ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
       USE_THEN "ns" (fun th -> REWRITE_TAC[th])]) THEN
  (* at a prime l outside sp: the value of the point at T_l, its residue,   *)
  (* the equation of c1                                                     *)
  X_GEN_TAC `l:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lp") (LABEL_TAC "ls")) THEN
  MLCM_CTX_TAC
   ["N"; "sp"; "O"; "k"; "pl"; "theta"; "thetabar"; "l0"; "pa i"; "ha i";
    "chi i"; "mp"; "l"; "ring_of_int O (ec_ap (A1,A2,A3,A4,A6) l)"]
   (fun ts ->
     MLCM_USE
      ["n0"; "prS"; "dvr"; "ch0"; "res"; "cpl"; "thom"; "tbc"; "tT"; "l0p";
       "l0s"; "l0c"; "neis"; "iam"; "aloc"; "amax"; "ahom"; "chom"; "cstr";
       "cun"; "lp"; "ls"; "plhom"; "tbar"] (fun ths ->
       let hs,rest = chop_list 22 ths in
       let lo = CONJ (el 20 ths) (el 21 ths) in
       let n_t = rand(el 13 ts) in
       let ain = ISPECL [el 2 ts; n_t] RING_OF_INT in
       let aeq = TRANS
         (SPEC n_t (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (el 0 rest)))
         (SYM(MATCH_MP (el 1 rest) lo)) in
       LABEL_TAC "cong" (MP (ISPECL ts MLCN_POINT_CONG)
         (end_itlist CONJ (hs @ [ain; aeq]))))) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "chom" (MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    USE_THEN "pjhom" (MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    MP_TAC(SPECL [`N:num`; `sp:num->bool`; `l:num`] MLT1_TTL_CARRIER) THEN
    MP_TAC(SPECL [`N:num`; `sp:num->bool`; `l:num`] MLT1_TTL) THEN
    MLCM_USE ["lp"; "ls"; "prS"] (fun ths -> REWRITE_TAC ths) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    USE_THEN "cong" SUBST1_TAC THEN
    MLCM_USE ["ahom"; "amax"] (fun ths -> REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (el 0 ths);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (MATCH_MP RING_HOMOMORPHISM_RING_COSET
         (MATCH_MP MAXIMAL_IMP_RING_IDEAL (el 1 ths)))]);
    USE_THEN "ce" MATCH_MP_TAC THEN
    MLCM_USE ["lp"; "ls"] (fun ths -> REWRITE_TAC ths)]);;

the_interface := ml_aut_cut_nolow_saved_interface;;
type_invention_error := ml_aut_cut_nolow_saved_tie;;
