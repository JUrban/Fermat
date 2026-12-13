(* ========================================================================= *)
(* Modularity lifting: THE UPPER LEVEL OF A RUNG OF LINE TYPE IS MODULAR,    *)
(* and two general statements for the rung at the residue characteristic.    *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_rungln.ml: a corner realization         *)
(* (eT, bT, n, es, ms, i0, pik, e) of the level N at the system thetabar, a  *)
(* prime q of sp that does not divide N, and elements a, tq of the local     *)
(* Hecke algebra Th of the level N: tq acts on the localized module Mo as    *)
(* T_q, a a + q = tq a on Mo, and the residue of a is thetabar' (INL q).     *)
(*                                                                           *)
(* MAIN STATEMENTS                                                           *)
(*  MLRLN_MODULAR_LEVEL_LN: the localized module of the level N q at the     *)
(*    system thetabar' (thetabar away from q, the residue of a at U_q) is    *)
(*    not zero: ia_modular_level O (N * q) sp k pl thetabar'.                *)
(*  ML_RUNG_LN_TSIDE_LEVEL: the theorem ML_RUNG_LN_TSIDE of                  *)
(*    FLT/ml_aut_rungln_tside.ml without its antecedent                      *)
(*    ia_modular_level l (N * tl jx) sp k pl thetabar'.                      *)
(*  MLRLN_POINTS_ORDINARY_AT: a representation over a local ring that        *)
(*    receives the Hecke algebra of a level N p is ordinary at p when its    *)
(*    residual representation is, from finitely many jointly injective       *)
(*    points.                                                                *)
(*  MLRLN_UPPER_LINE: two adic lifts of an absolutely irreducible residual   *)
(*    representation with the same Frobenius traces have the same traces,    *)
(*    and a line of the first at a place over p gives a line of the second.  *)
(*                                                                           *)
(* HOW THE FIRST PROOF GOES. Let A be the operator of a on the classes of    *)
(* the level N (MLRLN_OPERATOR_OF_HECKE) and w = up o es i0 with up = i_1 o  *)
(* A - i_q (mlrln_up). Along w every generator of the operator algebra of    *)
(* the level N q has a partner in the operator algebra of the level N whose  *)
(* residue is the value of thetabar' (U_q -> A, T_l -> T_l, a diamond -> 1), *)
(* and every generator of the level N has a partner at the level N q         *)
(* (MLRLV_UP_PARTNERS). By Ihara's lemma w is injective on the corner of     *)
(* es i0 (MLRLN_UP_CORNER_IHARA). So the level N q has an idempotent         *)
(* splitting with a corner of character thetabar' (COHCARRIER_HECKEDATA_     *)
(* EXISTS_CORNER_OF_INTERTWINING_INJECTIVE), up maps the corner of es i0     *)
(* into that corner (MLRCOMB_CORNER_INTERTWINING), a nonzero class of Mo     *)
(* gives a nonzero class there, and a nonzero class of a corner is not zero  *)
(* in the localization (MLRSQ_CORNER_FRACTIONATE).                           *)
(*                                                                           *)
(* The file defines no constant, pins the numeral priorities after its needs *)
(* lines and restores the interface at its end; one type abbreviation is     *)
(* used inside the file only.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

let ml_aut_rungln_level_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_RUNG_LN_TSIDE with the tools of its derivation; in its closure the     *)
(* maps of the rung (FLT/ml_aut_rungln.ml: MLRLN_OPERATOR_OF_HECKE,          *)
(* MLRLN_UP_FACTS, MLRLN_UP_CORNER_IHARA, MLRLN_LEVEL_TAC), the insert rung  *)
(* (FLT/ml_aut_rungsq.ml: MLRSQ_CORNER_FRACTIONATE), the corner along        *)
(* an intertwining map (FLT/ml_aut_raisecomb.ml, FLT/                        *)
(* cohcornerlevel.ml).                                                       *)
needs "FLT/ml_aut_rungln_tside.ml";;
(* LIFTS_SAME_TRACES_ORDINARY_LINE *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ordinaryline_lemmas.ml";;
(* ML_ATP_SPLIT_ORD *)
type_invention_error := false;;
needs "FLT/ml_p_split_ord.ml";;
(* MG_ES0_OF_G1_LEVEL: the Galois representations at the points of the Hecke *)
(* algebras, on which ML_T1_HECKE_AT_Q rests.                                *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;
(* MG_PA_FLAT *)
type_invention_error := false;;
needs "FLT/mg_pa_flat.ml";;

let ml_aut_rungln_level_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* The type of the elements of the localized modules, for the quotations of *)
(* the proofs.                                                               *)

new_type_abbrev("mlrlv_xt",
  hd(snd(dest_type(type_of
   `FST(cohcarrier_ml_at (O:R ring) N
         (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
         thetabar)`))));;

(* ========================================================================= *)
(* Section 1. THE PARTNERS ALONG w = up o es i0. For a corner realization of *)
(* the level N, a prime q of sp that does not divide N, the system thetabar' *)
(* of the level N q and an element A of the operator algebra of the level N  *)
(* with T_q A y - q y = A A y on the corner and with the residue             *)
(* thetabar' (INL q):                                                        *)
(*   w is a module map of the classes of the level N to those of N q;        *)
(*   every generator g of the level N q has a partner t in the operator      *)
(*   algebra of the level N: op' g o w = w o t, and the residue of t is      *)
(*   thetabar' g (U_q -> A; T_l -> T_l for l other than q; a diamond -> 1);  *)
(*   every generator g of the level N has a partner t' in the operator       *)
(*   algebra of the level N q: w o op g = t' o w.                            *)
(* ========================================================================= *)

(* The first eight of the ten clauses that tie the two systems (no clause   *)
(* on a character theta' of the Hecke algebra of the level N q).            *)

let mlrlv_link = map (fun i -> el i mlrln_link) (0--7);;
let mlrlv_lab_link =
  ["pq"; "qn"; "qsp"; "tbk'"; "tbo"; "tbn"; "tbd'"; "l0c'"];;

let mlrlv_s_w = "mlrln_up N q (ring_module O) A (es i0 ";;

let mlrlv_partners_vs =
  mlrln_v17 @ [mlrln_var "q"; mlrln_var "thetabar'"; mlrln_Av];;

let mlrlv_partners_hyps =
  let vs = mlrlv_partners_vs in
  let x1 = mlrk_parse_ctx vs ("A IN ring_carrier " ^ mlrln_s_tb "N")
  and x2 = mlrk_parse_ctx vs
   ("!x. x IN " ^ mlrln_s_cor "N" "es i0" ^
    " ==> group_div (FST " ^ mlrln_s_h1 "N" ^ ") (" ^ mlrln_s_tn "N" "q" ^
    " (A x)) (SND " ^ mlrln_s_h1 "N" ^ " (ring_of_num O q) x) = A (A x)")
  and x3 = mlrk_parse_ctx vs
   ("pik (ring_mul " ^ mlrln_s_tb "N" ^ " (es i0) A) = thetabar' (INL q)") in
  mlrln_ant0 @ mlrlv_link @ mlrln_corner @ [x1; x2; x3];;

let mlrlv_partners_tm =
  let vs = mlrlv_partners_vs in
  let h1 = "group_carrier (FST " ^ mlrln_s_h1 "N" ^ ")" in
  let c1 = mlrk_parse_ctx vs
   ("module_homomorphism O (" ^ mlrln_s_h1 "N" ^ "," ^
    mlrln_s_h1 "(N * q)" ^ ") (\\z. " ^ mlrlv_s_w ^ "z))")
  and c2 = mlrk_parse_ctx vs
   ("!gn. gn IN cohcarrier_gens (N * q) sp ==> ?t. t IN ring_carrier " ^
    mlrln_s_tb "N" ^ " /\\ (!x. x IN " ^ h1 ^
    " ==> cohcarrier_op_family (N * q) " ^ mlrln_s_top "(N * q)" ^
    " (ring_module O) gn (" ^ mlrlv_s_w ^ "x)) = " ^ mlrlv_s_w ^
    "(t x))) /\\ pik (ring_mul " ^ mlrln_s_tb "N" ^
    " (es i0) t) = thetabar' gn")
  and c3 = mlrk_parse_ctx vs
   ("!gn. gn IN cohcarrier_gens N sp ==> ?t'. t' IN ring_carrier " ^
    mlrln_s_tb "(N * q)" ^ " /\\ (!x. x IN " ^ h1 ^ " ==> " ^ mlrlv_s_w ^
    "(cohcarrier_op_family N " ^ mlrln_s_top "N" ^
    " (ring_module O) gn x)) = t' (" ^ mlrlv_s_w ^ "x)))") in
  list_mk_forall(vs,mk_imp(list_mk_conj mlrlv_partners_hyps,
    list_mk_conj [c1; c2; c3]));;

(* ------------------------------------------------------------------------- *)
(* The facts of the two levels as labelled assumptions, from the labelled    *)
(* hypotheses (the seventeen on the level N, the first eight link clauses,   *)
(* the corner of the level N): the level N by MLRLN_LEVEL_TAC; of the level  *)
(* N q only the operator family (labels with a prime: mh1', oph', opc',      *)
(* dia', o1', in', hm', gnt'); the residue field (fk, plh, pls); O is        *)
(* noetherian with maximal ideal the kernel of pl (noe, maxk); the elements  *)
(* of the operator algebra of the level N commute with each other and with   *)
(* the generators (comm, gcomm).                                             *)
(* ------------------------------------------------------------------------- *)

let MLRLV_LEVELS_TAC : tactic =
  let ty = `:(int^2^2->R)->(int^2^2->R)` in
  let bv = mk_var("b",ty) and cv = mk_var("c",ty)
  and xv = `x:int^2^2->R` and gv = `gn:num+int` in
  let h1 = "group_carrier (FST " ^ mlrln_s_h1 "N" ^ ")"
  and tb = "ring_carrier " ^ mlrln_s_tb "N"
  and op = "cohcarrier_op_family N " ^ mlrln_s_top "N" ^ " (ring_module O)" in
  SUBGOAL_THEN `~(N * q = 0) /\ ~(q = 0)`
   (CONJUNCTS_THEN2 (LABEL_TAC "n0'") (LABEL_TAC "q0")) THENL
   [MLRK_USE ["n0"; "pq"] (fun ths -> MP_TAC(end_itlist CONJ ths)) THEN
    REWRITE_TAC[MULT_EQ_0] THEN MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MLRLN_LEVEL_TAC "" "N" THEN
  MLRK_CTX_TAC ["O"; "(N * q)"; "sp"] (fun tms -> USE_THEN "n0'" (fun th ->
    let cs = CONJUNCTS(MATCH_MP (ISPECL tms MLRSQ_LEVEL_FACTS) th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["mh1'",0; "oph'",1; "opc'",2; "dia'",3; "o1'",5; "in'",10; "hm'",11;
      "gnt'",13])) THEN
  USE_THEN "res" (fun th ->
    let ep = REWRITE_RULE[ring_epimorphism]
              (CONJUNCT1(REWRITE_RULE[residue_map] th)) in
    LABEL_TAC "fk" (MATCH_MP RESIDUE_MAP_FIELD th) THEN
    LABEL_TAC "maxk" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th) THEN
    LABEL_TAC "plh" (CONJUNCT1 ep) THEN LABEL_TAC "pls" (CONJUNCT2 ep)) THEN
  SUBGOAL_THEN `noetherian_ring (O:R ring)` (LABEL_TAC "noe") THENL
   [USE_THEN "dvro" MP_TAC THEN MESON_TAC[DVR; PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["!b c x. b IN " ^ tb ^ " /\\ c IN " ^ tb ^ " /\\ x IN " ^ h1 ^
    " ==> b (c x) = c (b x)"; mlrln_s_tb "N"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "comm") THENL
     [MAP_EVERY X_GEN_TAC [bv; cv; xv] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [el 1 tms; bv; cv] RING_MUL_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM xv) THEN
      USE_THEN "ml" (fun th -> MLRK_SAFE_SIMP_TAC[th]);
      ALL_TAC]) THEN
  MLRK_CTX_TAC
   ["!gn b x. gn IN cohcarrier_gens N sp /\\ b IN " ^ tb ^ " /\\ x IN " ^
    h1 ^ " ==> b (" ^ op ^ " gn x) = " ^ op ^ " gn (b x)";
    "RESTRICTION (" ^ h1 ^ ") (" ^ op ^ " gn)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "gcomm") THENL
     [MAP_EVERY X_GEN_TAC [gv; bv; xv] THEN STRIP_TAC THEN
      USE_THEN "comm" (MP_TAC o SPECL [bv; el 1 tms; xv]) THEN
      USE_THEN "gnt" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
      USE_THEN "in" (fun th -> MLRK_SAFE_SIMP_TAC[RESTRICTION; th]);
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The partners of the generators of the level N q. Asked: the labels of     *)
(* MLRLV_LEVELS_TAC, Ain, rel, ares, and the facts of up: uph (a module      *)
(* map), uptl (T_l o up = up o T_l where T_l commutes with A), upq (U_q o up *)
(* = up o A where the quadratic relation holds).                             *)
(* ------------------------------------------------------------------------- *)

let mlrlv_s_h1c = "group_carrier (FST " ^ mlrln_s_h1 "N" ^ ")";;
let mlrlv_hecke_fold = GSYM(CONJUNCT1(SPEC_ALL COHCARRIER_OP_FAMILY));;

(* U_q: the partner is A (the goal has the assumption l = q on top). *)

let MLRLV_PUP_Q_TAC : tactic =
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  EXISTS_TAC `A:(int^2^2->R)->(int^2^2->R)` THEN
  USE_THEN "Ain" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ares" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
  REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
  MLRK_CTX_TAC
   ["es i0 x IN " ^ mlrln_s_cor "N" "es i0" ^ " /\\ es i0 x IN " ^
    mlrlv_s_h1c ^ " /\\ es i0 (A x) = A (es i0 x)"]
   (fun tms -> SUBGOAL_THEN (hd tms) STRIP_ASSUME_TAC) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "upq" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "rel" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[];;

(* T_l, l other than q: the partner is T_l (the goal has the assumption     *)
(* ~(l = q) on top).                                                         *)

let MLRLV_PUP_L_TAC : tactic =
  POP_ASSUM(LABEL_TAC "lq") THEN
  SUBGOAL_THEN
   `INL l IN cohcarrier_gens N sp /\
    (thetabar':num+int->K) (INL l) = (thetabar:num+int->K) (INL l)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum";
                distinctness "sum"; UNWIND_THM1] THEN
    MLRK_USE ["primes"; "pq"; "tbo"; "tbn"; "lp"; "ldj"; "lq"]
     (fun ths -> MP_TAC(end_itlist CONJ ths)) THEN
    MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; DIVIDES_RMUL];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["RESTRICTION (" ^ mlrlv_s_h1c ^ ") (cohcarrier_op_family N " ^
    mlrln_s_top "N" ^ " (ring_module O) (INL l))"]
   (fun tms -> EXISTS_TAC (hd tms)) THEN
  USE_THEN "gnt" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
  USE_THEN "pikg" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
  X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
  MLRK_SAFE_SIMP_TAC[RESTRICTION] THEN
  MLRK_CTX_TAC ["es i0 x IN " ^ mlrlv_s_h1c]
   (fun tms -> SUBGOAL_THEN (hd tms) ASSUME_TAC) THENL
   [USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "gcomm" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
  REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN
  USE_THEN "uptl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[mlrlv_hecke_fold] THEN CONV_TAC SYM_CONV THEN
  USE_THEN "gcomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* A diamond: the partner is 1 (the goal has the assumption that d is a     *)
(* unit modulo N q on top).                                                  *)

let MLRLV_PUP_D_TAC : tactic =
  MLRK_CTX_TAC ["ring_1 " ^ mlrln_s_tb "N"]
   (fun tms -> EXISTS_TAC (hd tms)) THEN
  REWRITE_TAC[RING_1] THEN
  USE_THEN "chi" (fun th ->
    REWRITE_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
  USE_THEN "tbd'" (fun td -> MLRK_SAFE_SIMP_TAC[td]) THEN
  X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
  USE_THEN "o1" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
  USE_THEN "dia'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "uph" (fun th -> MATCH_MP_TAC(el 0 (mlrln_homfacts th))) THEN
  USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* The partners of the generators of the level N: T_l -> T_l (l is not q,    *)
(* as q is in sp and does not divide N), a diamond -> 1.                     *)

let MLRLV_PDN_L_TAC : tactic =
  SUBGOAL_THEN `~(l:num = q) /\ INL l IN cohcarrier_gens (N * q) sp`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MLRCOMB_GENS_CASES; injectivity "sum";
                distinctness "sum"; UNWIND_THM1] THEN
    MLRK_USE ["pq"; "qn"; "qsp"; "lp"; "ldj"]
     (fun ths -> MP_TAC(end_itlist CONJ ths)) THEN
    MESON_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; DIVIDES_RMUL];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["RESTRICTION (group_carrier (FST " ^ mlrln_s_h1 "(N * q)" ^
    ")) (cohcarrier_op_family (N * q) " ^ mlrln_s_top "(N * q)" ^
    " (ring_module O) (INL l))"] (fun tms -> EXISTS_TAC (hd tms)) THEN
  USE_THEN "gnt'" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
  X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
  MLRK_CTX_TAC ["es i0 x IN " ^ mlrlv_s_h1c]
   (fun tms -> SUBGOAL_THEN (hd tms) ASSUME_TAC) THENL
   [USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MLRK_CTX_TAC
   [mlrlv_s_w ^ "x) IN group_carrier (FST " ^ mlrln_s_h1 "(N * q)" ^ ")"]
   (fun tms -> SUBGOAL_THEN (hd tms) ASSUME_TAC) THENL
   [USE_THEN "uph" (fun th -> MATCH_MP_TAC(el 0 (mlrln_homfacts th))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MLRK_SAFE_SIMP_TAC[RESTRICTION] THEN
  USE_THEN "gcomm" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
  REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN CONV_TAC SYM_CONV THEN
  USE_THEN "uptl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[mlrlv_hecke_fold] THEN CONV_TAC SYM_CONV THEN
  USE_THEN "gcomm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

let MLRLV_PDN_D_TAC : tactic =
  MLRK_CTX_TAC ["ring_1 " ^ mlrln_s_tb "(N * q)"]
   (fun tms -> EXISTS_TAC (hd tms)) THEN
  REWRITE_TAC[RING_1] THEN
  X_GEN_TAC `x:int^2^2->R` THEN DISCH_TAC THEN
  USE_THEN "dia" (fun th -> MLRK_SAFE_SIMP_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN USE_THEN "o1'" MATCH_MP_TAC THEN
  USE_THEN "uph" (fun th -> MATCH_MP_TAC(el 0 (mlrln_homfacts th))) THEN
  USE_THEN "in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* The cases of a generator: T_l (labels lp, ldj) or a diamond. *)

let MLRLV_GENS_CASES_TAC (tac_l:tactic) (tac_d:tactic) : tactic =
  X_GEN_TAC `gn:num+int` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[MLRCOMB_GENS_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lp") (LABEL_TAC "ldj"))))
   (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
  THENL [tac_l; tac_d];;

let MLRLV_UP_PARTNERS = prove
 (mlrlv_partners_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_ant0 @ mlrlv_lab_link @ mlhk_lab_corner @
    ["Ain"; "rel"; "ares"])) THEN
  MLRLV_LEVELS_TAC THEN
  USE_THEN "Ain" (fun ai -> USE_THEN "hm" (fun hm ->
    LABEL_TAC "Ah" (MATCH_MP hm ai))) THEN
  MLRK_CTX_TAC
   ["O"; "FST(ring_module O)"; "SND(ring_module O)"; "N"; "q";
    "A:(int^2^2->R)->(int^2^2->R)"; mlrln_s_top "N"; mlrln_s_top "(N * q)"]
   (fun tms -> MLRLN_USE_TAC [] (REWRITE_RULE[PAIR; MODULE_RING_MODULE]
     (ISPECL tms MLRLN_UP_FACTS))) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["uph",0; "uptl",2; "upq",3]) THEN
  REPEAT CONJ_TAC THENL
   [MLRK_CTX_TAC
     ["(\\z. " ^ mlrlv_s_w ^ "z)) = mlrln_up N q (ring_module O) A o es i0";
      mlrln_s_h1 "N"]
     (fun tms -> SUBGOAL_THEN (hd tms) SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC (el 1 tms))
    THEN USE_THEN "uph" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hm" MATCH_MP_TAC THEN USE_THEN "esin" ACCEPT_TAC;
    MLRLV_GENS_CASES_TAC
     (ASM_CASES_TAC `l:num = q` THENL [MLRLV_PUP_Q_TAC; MLRLV_PUP_L_TAC])
     MLRLV_PUP_D_TAC;
    MLRLV_GENS_CASES_TAC MLRLV_PDN_L_TAC MLRLV_PDN_D_TAC]);;

(* ========================================================================= *)
(* Section 2. THE UPPER LEVEL IS MODULAR. The statement: the seventeen       *)
(* hypotheses on the level N, the first eight clauses that tie the system    *)
(* thetabar' of the level N q to thetabar, the corner realization of the     *)
(* level N, and the five clauses on a and tq of MLRLN_RUNG_MAPS; no          *)
(* character of the Hecke algebra of the level N q, no corner of that level. *)
(* ========================================================================= *)

let mlrlv_modlevel_tm =
  let drop = ["theta'"; "eT'"; "bT'"; "n'"; "es'"; "ms'"; "i0'"; "pik'";
              "e'"] in
  list_mk_forall
   (filter (fun v -> not(mem (fst(dest_var v)) drop)) mlrln_maps_vs,
    mk_imp(list_mk_conj
            (mlrln_ant0 @ mlrlv_link @ mlrln_corner @ mlrln_maps_extra),
           `ia_modular_level (O:R ring) (N * q) sp (k:K ring) pl
              (thetabar':num+int->K)`));;

(* The operator A of a (Ain, Ae, Ares, Ah), its residue (ares) and the       *)
(* quadratic relation T_q A y - q y = A A y on the corner (rel): the text of *)
(* the setup of MLRLN_RUNG_MAPS_UP. Asked: the labels of MLRLV_LEVELS_TAC    *)
(* and ain, tqin, tqe, quad, ares0.                                          *)

let MLRLV_OPERATOR_TAC : tactic =
  MLRK_USE (mlhk_lab_ant0 @ mlhk_lab_corner) (fun ths ->
    USE_THEN "ain" (fun ai -> MP_TAC(MATCH_MP
      (MATCH_MP MLRLN_OPERATOR_OF_HECKE (end_itlist CONJ ths)) ai))) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:(int^2^2->R)->(int^2^2->R)` (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "Ain" (el 0 cs) THEN LABEL_TAC "Ae" (el 1 cs) THEN
    LABEL_TAC "Ares" (el 2 cs))) THEN
  USE_THEN "Ain" (fun ai -> USE_THEN "hm" (fun hm ->
    LABEL_TAC "Ah" (MATCH_MP hm ai))) THEN
  USE_THEN "Ares" (fun th -> USE_THEN "ares0" (fun th0 ->
    LABEL_TAC "ares" (TRANS th th0))) THEN
  USE_THEN "homHT" (fun th ->
    LABEL_TAC "hTn" (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)) THEN
  MLRK_CTX_TAC
   ["!x. x IN " ^ mlrln_s_cor "N" "es i0" ^
    " ==> group_div (FST " ^ mlrln_s_h1 "N" ^ ") (" ^ mlrln_s_tn "N" "q" ^
    " (A x)) (SND " ^ mlrln_s_h1 "N" ^ " (ring_of_num O q) x) = A (A x)"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "rel")) THENL
   [X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "e0sur" (fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(MLRK_X_CHOOSE_THEN "x"
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    MLRK_CTX_TAC
     [mlrln_s_th "N" "theta"; mlrln_s_mo "N" "thetabar"; "eT"; "a"; "tq";
      "ring_of_num " ^ mlrln_s_th "N" "theta" ^ " q"; "x"]
     (fun tms -> MP_TAC(ISPECL tms MLRLN_QUAD_MODULE)) THEN
    MLRK_USE ["quad"; "modT"; "ain"; "tqin"] (fun ths ->
      MLRK_SAFE_SIMP_TAC(RING_OF_NUM :: ths)) THEN
    DISCH_THEN(MP_TAC o AP_TERM `e:mlrlv_xt->int^2^2->R`) THEN
    USE_THEN "hTn" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MLRK_USE ["modT"; "homHT"; "e0div"; "tqe"; "Ae"; "e0lin"] (fun ths ->
      MLRK_SAFE_SIMP_TAC([MATCH_MP MODULE_SMUL (el 0 ths);
                          MATCH_MP MLRLN_HOM_IN (el 1 ths); RING_OF_NUM] @
                         tl(tl ths)));
    ALL_TAC];;

(* A nonzero element x0 of Mo (x0in, x0ne); e x0 lies in the corner and is   *)
(* not zero (ex0, ex0ne), es i0 fixes it (ex0fix), and up (e x0) is not zero *)
(* (upne). Asked: ial, e0in, e0id, e0inj, fix, and inj (up is injective on   *)
(* the corner).                                                              *)

let MLRLV_NONZERO_TAC : tactic =
  let mo = mlrln_s_mo "N" "thetabar" in
  MLRK_CTX_TAC
   ["?x. x IN group_carrier " ^ mo ^ " /\\ ~(x = group_id " ^ mo ^ ")"]
   (fun tms -> SUBGOAL_THEN (hd tms) (MLRK_X_CHOOSE_THEN "x0"
      (CONJUNCTS_THEN2 (LABEL_TAC "x0in") (LABEL_TAC "x0ne")))) THENL
   [USE_THEN "ial" MP_TAC THEN REWRITE_TAC[ia_modular_level] THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    DISCH_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_SING] THEN MLRK_X_GEN_TAC "y" THEN EQ_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID]];
    ALL_TAC] THEN
  MLRK_CTX_TAC
   ["e x0 IN " ^ mlrln_s_cor "N" "es i0" ^
    " /\\ ~(e x0 = group_id (FST " ^ mlrln_s_h1 "N" ^ "))"]
   (fun tms -> SUBGOAL_THEN (hd tms)
      (CONJUNCTS_THEN2 (LABEL_TAC "ex0") (LABEL_TAC "ex0ne"))) THENL
   [CONJ_TAC THENL
     [USE_THEN "e0in" MATCH_MP_TAC THEN USE_THEN "x0in" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "e0id" (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    USE_THEN "x0ne" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "e0inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  USE_THEN "fix" (fun fx -> USE_THEN "ex0" (fun th ->
    LABEL_TAC "ex0fix" (CONJUNCT2(MATCH_MP fx th)))) THEN
  MLRK_CTX_TAC
   ["~(mlrln_up N q (ring_module O) A (e x0) = group_id (FST " ^
    mlrln_s_h1 "(N * q)" ^ "))"]
   (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "upne")) THENL
   [DISCH_TAC THEN USE_THEN "ex0ne" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* The splitting of the level N q with a corner of character thetabar'       *)
(* (split', i0n', pikh', pikc', pikg'), from the partners of the generators  *)
(* of N q (pup, made a function tw), the module map w (wh) and inj.          *)

let mlrlv_two_levels_strings =
  ["FST " ^ mlrln_s_h1 "N"; "SND " ^ mlrln_s_h1 "N"; "cohcarrier_gens N sp";
   "cohcarrier_op_family N " ^ mlrln_s_top "N" ^ " (ring_module O)";
   "FST " ^ mlrln_s_h1 "(N * q)"; "SND " ^ mlrln_s_h1 "(N * q)";
   "cohcarrier_gens (N * q) sp";
   "cohcarrier_op_family (N * q) " ^ mlrln_s_top "(N * q)" ^
   " (ring_module O)"; "k"; "pl"];;

let MLRLV_SPLITTING_TAC : tactic =
  let twty = `:num+int->(int^2^2->R)->(int^2^2->R)` in
  MLRK_CTX_TAC
   ["O"; "N * q"; mlrln_s_top "(N * q)"; "FST(ring_module O)";
    "SND(ring_module O)"]
   (fun tms -> MLRLN_USE_TAC []
     (REWRITE_RULE[PAIR; MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE;
                   CARRIER_SUBGROUP_OF]
       (ISPECL tms COHCARRIER_H1_FINITELY_GENERATED))) THEN
  DISCH_THEN(LABEL_TAC "fg'") THEN
  USE_THEN "pup" (X_CHOOSE_THEN (mk_var("tw",twty)) (LABEL_TAC "tw") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MLRK_CTX_TAC
   (["O"; "ring_kernel (O,k) pl"] @ mlrlv_two_levels_strings @
    ["thetabar'"; "n"; "es"; "ms"; "i0"; "pik"; "\\z. " ^ mlrlv_s_w ^ "z)";
     "tw:num+int->(int^2^2->R)->(int^2^2->R)"])
   (fun tms ->
      let th = REWRITE_RULE[PAIR; ihara_corner_submodule; I_THM]
       (ISPECL tms
         COHCARRIER_HECKEDATA_EXISTS_CORNER_OF_INTERTWINING_INJECTIVE) in
      let hy i = el i (conjuncts(lhand(concl th))) in
      SUBGOAL_THEN (hy 19) ASSUME_TAC THENL
       [X_GEN_TAC `v:int^2^2->R` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        USE_THEN "fix" (fun fx -> FIRST_ASSUM(fun vin ->
          REWRITE_TAC[CONJUNCT2(MATCH_MP fx vin)])) THEN
        DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MLRLN_USE_TAC [] th) THEN
  DISCH_THEN(X_CHOOSE_THEN `n':num`
   (X_CHOOSE_THEN `es':num->(int^2^2->R)->int^2^2->R`
     (X_CHOOSE_THEN `ms':num->((int^2^2->R)->int^2^2->R)->bool`
       (X_CHOOSE_THEN `i0':num`
         (X_CHOOSE_THEN `pik':((int^2^2->R)->int^2^2->R)->K`
           (MLHK_LABELS ["split'"; "i0n'"; "pikh'"; "pikc'"; "pikg'"]))))));;

(* up (e x0) lies in the new corner (upin): MLRCOMB_CORNER_INTERTWINING for  *)
(* w at the new splitting, the residues of the partners by pikg'.            *)

let MLRLV_MEMBER_TAC : tactic =
  MLRK_CTX_TAC
   (["O"] @ mlrlv_two_levels_strings @
    ["\\z. " ^ mlrlv_s_w ^ "z)"; "n"; "es"; "ms"; "i0"; "pik"; "n'"; "es'";
     "ms'"; "i0'"; "pik'"])
   (fun tms ->
      let th = REWRITE_RULE[PAIR] (ISPECL tms MLRCOMB_CORNER_INTERTWINING) in
      let hy i = el i (conjuncts(lhand(concl th))) in
      SUBGOAL_THEN (hy 18) ASSUME_TAC THENL
       [X_GEN_TAC `gn:num+int` THEN DISCH_TAC THEN
        USE_THEN "pikg'" (fun pg -> FIRST_ASSUM(fun g ->
          REWRITE_TAC[MATCH_MP pg g])) THEN
        USE_THEN "pup" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      MLRLN_USE_TAC [] th) THEN
  DISCH_THEN(fun th -> USE_THEN "ex0" (fun ex -> USE_THEN "ex0fix" (fun fx ->
    LABEL_TAC "upin" (REWRITE_RULE[fx] (MATCH_MP th ex)))));;

let MLRLN_MODULAR_LEVEL_LN = prove
 (mlrlv_modlevel_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_ant0 @ mlrlv_lab_link @ mlhk_lab_corner @
    ["ain"; "tqin"; "tqe"; "quad"; "ares0"])) THEN
  MLRLV_LEVELS_TAC THEN MLRLV_OPERATOR_TAC THEN
  MLRK_USE
   (mlhk_lab_ant0 @ mlrlv_lab_link @ mlhk_lab_corner @
    ["Ain"; "rel"; "ares"])
   (fun ths ->
      let cs = CONJUNCTS(MATCH_MP MLRLV_UP_PARTNERS (end_itlist CONJ ths)) in
      LABEL_TAC "wh" (el 0 cs) THEN LABEL_TAC "pup" (el 1 cs) THEN
      LABEL_TAC "pdn" (el 2 cs)) THEN
  MLRK_USE
   (mlhk_lab_ant0 @ ["pq"; "qn"; "qsp"] @ mlhk_lab_corner @ ["Ain"])
   (fun ths -> LABEL_TAC "inj"
     (CONJUNCT2(MATCH_MP MLRLN_UP_CORNER_IHARA (end_itlist CONJ ths)))) THEN
  MLRLV_NONZERO_TAC THEN MLRLV_SPLITTING_TAC THEN MLRLV_MEMBER_TAC THEN
  MLRK_CTX_TAC
   ["O"; "k"; "pl"; "N * q"; "sp"; "thetabar'"; "n'"; "es'"; "ms'"; "i0'";
    "pik'"; "mlrln_up N q (ring_module O) A (e x0)"]
   (fun tms -> MLRLN_USE_TAC [] (ISPECL tms MLRSQ_CORNER_FRACTIONATE)) THEN
  DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* Section 4. Two general statements for the rung at the residue             *)
(* characteristic p.                                                         *)
(* ========================================================================= *)

(* Tools: the conjuncts of a theorem, each labelled (in the order of the     *)
(* labels); a constant occurs in a term; label the assumption picked by a    *)
(* test.                                                                     *)

let mlrlv_label_tac (labs:string list) (th:thm) : tactic =
  MAP_EVERY (fun (s,c) -> LABEL_TAC s c) (zip labs (CONJUNCTS th));;

let mlrlv_has c tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = c)) tm;;

let mlrlv_label s p =
  FIRST_X_ASSUM(LABEL_TAC s o check (fun th -> p (concl th)));;

(* ------------------------------------------------------------------------- *)
(* MLRLN_POINTS_ORDINARY_AT. Tr is a local ring with residue map pT onto kf, *)
(* p = 0 in kf, pr a homomorphism of the Hecke algebra of the level N * p    *)
(* (away from sp) to Tr, rT adic over Tr with cyclotomic determinant,        *)
(* residual representation rbar (absolutely irreducible, ordinary at p) and  *)
(* the traces pr (T_q) at the Frobenius elements outside sp; chi i : Tr ->   *)
(* R i (i < n) are jointly injective points into complete discrete valuation *)
(* rings of characteristic 0 with finite residue fields that reflect units.  *)
(* Then rT is ordinary at p.                                                 *)
(* The flat schema at the level N is MG_PA_FLAT (FLT/mg_pa_flat.ml).         *)
(* Proof: ML_ATP_SPLIT_ORD at the points. At a point, chi i o pr is a        *)
(* character of the Hecke algebra of the level N * p; MLPT_POINT_OLD_OR_NEW  *)
(* gives its newform (M0, f0, e): if p divides M0 (exactly once) the point   *)
(* is new at p; if not, the system is a character xc of the Hecke algebra of *)
(* the level N, the flat schema applies to chi i o rT, and the residual      *)
(* representation of the point is ordinary at p because rbar is.             *)
(* ------------------------------------------------------------------------- *)

let MLRLN_POINTS_ORDINARY_AT = prove
 (`!(k:A ring) (Tr:E ring) (kf:K ring) (pT:E->K)
    (pr:((complex->complex)->complex->complex)->E) N sp
    (rbar:(A->A)->K^2^2) p (rT:(A->A)->E^2^2) n (R:num->X ring)
    (chi:num->E->X).
   qbar_setting k /\ prime p /\ ~(p = 2) /\ FINITE sp /\ p IN sp /\
   ~(N = 0) /\ ~(p divides N) /\
   (!q. prime q /\ q divides N * p ==> q IN sp) /\
   residue_map (Tr,kf) pT /\ ring_of_num kf p = ring_0 kf /\
   ring_homomorphism(gamma0_hecke_algebra (N * p) sp,Tr) pr /\
   group_homomorphism
    (galois_group(subfield_generated k {},k) I,general_linear_group kf)
    rbar /\
   galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
     rbar /\
   galois_rep_ordinary_at (subfield_generated k {},k) I kf rbar p /\
   galois_rep_adic (subfield_generated k {},k) I Tr
     (ring_kernel (Tr,kf) pT) rT /\
   galois_rep_det_cyclotomic (subfield_generated k {},k) I Tr
     (ring_kernel (Tr,kf) pT) rT p /\
   (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
         ==> ring_matrix_map pT (rT sg) = rbar sg) /\
   (!q v m sg.
        prime q /\ ~(q IN sp) /\ valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
        ==> ring_matrix_trace Tr (rT sg) =
            pr(heckerest (N * p) (hecke q 2)) /\
            ring_matrix_det Tr (rT sg) = ring_of_num Tr q) /\
   (!i. i < n
        ==> DVR(R i) /\
            (?J. maximal_ideal (R i) J /\ adically_complete (R i) J /\
                 FINITE(ring_carrier(quotient_ring (R i) J))) /\
            ring_char(R i) = 0 /\
            ring_homomorphism(Tr,R i) (chi i) /\
            (!x. x IN ring_carrier Tr /\ ring_unit (R i) (chi i x)
                 ==> ring_unit Tr x)) /\
   (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
        ==> x = ring_0 Tr)
   ==> galois_rep_ordinary_at (subfield_generated k {},k) I Tr rT p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    mlrlv_label_tac
     ["qs"; "pp"; "p2"; "fsp"; "psp"; "n0"; "ndiv"; "prsp"; "resT"; "pk0";
      "prh"; "rbh"; "rbi"; "rbo"; "adic"; "detc"; "resid"; "frob"; "pts0";
      "inj"; "es3"]
     (CONJ th (mlt1_point_from MG_PA_FLAT (CONJUNCTS th)
       `!(a:X ring) j al cha.
          DVR a /\ maximal_ideal a j /\ adically_complete a j /\
          FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
          ring_of_num a p IN j /\
          ring_homomorphism(gamma0_hecke_algebra N sp,a) cha /\
          (!q. al q = cha(mlt1_ttl N sp q))
          ==> !(rho:(A->A)->X^2^2).
                galois_rep_adic (subfield_generated (k:A ring) {},k) I a j
                  rho /\
                galois_rep_absolutely_irreducible
                  (subfield_generated k {},k) I (quotient_ring a j)
                  (\sg. ring_matrix_map (ring_coset a j) (rho sg)) /\
                (!q v m sg.
                    prime q /\ ~(q divides N) /\ ~(q IN sp) /\
                    valuation_lies_over k (v,m) q /\
                    is_frobenius_at (subfield_generated k {},k) I (v,m) q
                      sg
                    ==> ring_matrix_trace a (rho sg) = al q /\
                        ring_matrix_det a (rho sg) = ring_of_num a q)
                ==> ~(p divides N)
                    ==> galois_rep_flat_at (subfield_generated k {},k) I
                          a j rho p`))) THEN
  (* the local ring Tr: its maximal ideal, the integers in it *)
  USE_THEN "resT" (fun th ->
    LABEL_TAC "locT" (MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING th) THEN
    LABEL_TAC "maxT" (MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL th)) THEN
  USE_THEN "maxT" (LABEL_TAC "idT" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  USE_THEN "adic" (LABEL_TAC "rTh" o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN `~((N:num) * p = 0)` (LABEL_TAC "np0") THENL
   [REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN CONJ_TAC THENL
     [USE_THEN "n0" ACCEPT_TAC;
      USE_THEN "pp" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `kf:K ring`; `pT:E->K`; `p:num`]
    RESIDUE_MAP_RING_OF_NUM_KERNEL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "iff")] THEN
  (* the residual representation of rT, in quotient form *)
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `Tr:E ring`;
    `kf:K ring`; `pT:E->K`; `rT:(A->A)->E^2^2`; `rbar:(A->A)->K^2^2`]
   GALOIS_REP_RESIDUE_MAP_QUOTIENT_ABSOLUTELY_IRREDUCIBLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "irrT")] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `Tr:E ring`;
    `kf:K ring`; `pT:E->K`; `rT:(A->A)->E^2^2`; `rbar:(A->A)->K^2^2`;
    `p:num`] GALOIS_REP_RESIDUE_MAP_QUOTIENT_ORDINARY_AT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "ordT")] THEN
  (* the maximal ideals of the rings of the points *)
  USE_THEN "pts0" (X_CHOOSE_THEN `J:num->X->bool` (LABEL_TAC "pts") o
    REWRITE_RULE[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM;
                 RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  (* the split at p in its ordinary form *)
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`;
    `R:num->X ring`; `J:num->X->bool`; `chi:num->E->X`; `n:num`;
    `rT:(A->A)->E^2^2`; `p:num`; `sp:num->bool`]
   ML_ATP_SPLIT_ORD) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "pts" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(mlrlv_label_tac
   ["dvrR"; "maxR"; "cplR"; "finR"; "chR"; "chih"; "chiu"]) THEN
  USE_THEN "maxR" (LABEL_TAC "idR" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `local_ring ((R:num->X ring) i) /\ integral_domain (R i)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "dvrR" MP_TAC THEN SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  (* the point maps the maximal ideal into the maximal ideal *)
  SUBGOAL_THEN
   `IMAGE ((chi:num->E->X) i) (ring_kernel (Tr:E ring,kf:K ring) pT)
    SUBSET J i`
  (LABEL_TAC "img") THENL
   [MATCH_MP_TAC MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC [`Tr:E ring`; `(R:num->X ring) i`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "img" (LABEL_TAC "imgx" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN `ring_of_num ((R:num->X ring) i) p IN (J i:X->bool)`
  (LABEL_TAC "pJ") THENL
   [SUBGOAL_THEN
     `ring_of_num ((R:num->X ring) i) p:X =
      chi i (ring_of_num (Tr:E ring) p)`
    SUBST1_TAC THENL
     [USE_THEN "chih" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
      USE_THEN "imgx" MATCH_MP_TAC THEN
      USE_THEN "iff" (fun th -> REWRITE_TAC[th; DIVIDES_REFL])];
    ALL_TAC] THEN
  (* the residual representation of the point *)
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated (k:A ring) {},k) I
      (quotient_ring ((R:num->X ring) i) (J i))
      (\sg. ring_matrix_map (ring_coset (R i) (J i))
              (ring_matrix_map ((chi:num->E->X) i)
                               ((rT:(A->A)->E^2^2) sg)))`
  (LABEL_TAC "irrR") THENL
   [MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`;
      `(R:num->X ring) i`; `(J:num->X->bool) i`; `(chi:num->E->X) i`;
      `rT:(A->A)->E^2^2`]
     GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_ordinary_at (subfield_generated (k:A ring) {},k) I
      (quotient_ring ((R:num->X ring) i) (J i))
      (\sg. ring_matrix_map (ring_coset (R i) (J i))
              (ring_matrix_map ((chi:num->E->X) i)
                               ((rT:(A->A)->E^2^2) sg))) p`
  (LABEL_TAC "ordR") THENL
   [MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`;
      `(R:num->X ring) i`; `(J:num->X->bool) i`; `(chi:num->E->X) i`;
      `rT:(A->A)->E^2^2`; `p:num`]
     GALOIS_REP_RESIDUAL_ORDINARY_AT_BASE_CHANGE) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the traces and determinants of the point at the Frobenius elements *)
  SUBGOAL_THEN
   `!q v m sg.
        prime q /\ ~(q IN sp) /\ valuation_lies_over (k:A ring) (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
        ==> ring_matrix_trace ((R:num->X ring) i)
              (ring_matrix_map ((chi:num->E->X) i)
                               ((rT:(A->A)->E^2^2) sg)) =
            chi i ((pr:((complex->complex)->complex->complex)->E)
                     (heckerest (N * p) (hecke q 2))) /\
            ring_matrix_det (R i) (ring_matrix_map (chi i) (rT sg)) =
            ring_of_num (R i) q`
  (LABEL_TAC "frobR") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (Tr:E ring) ((rT:(A->A)->E^2^2) sg)`
    (LABEL_TAC "mat") THENL
     [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group (subfield_generated (k:A ring) {},k) I` THEN
      CONJ_TAC THENL [USE_THEN "rTh" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MLRF_FROBENIUS_IN_GALOIS_GROUP THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`; `q:num`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "chih" (fun th -> USE_THEN "mat" (fun mth ->
      REWRITE_TAC[MATCH_MP RING_MATRIX_TRACE_MAP (CONJ th mth);
                  MATCH_MP RING_MATRIX_DET_MAP (CONJ th mth)])) THEN
    USE_THEN "frob" (MP_TAC o SPECL
     [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    USE_THEN "chih" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  (* the newform of the point: new at p, or of a level dividing N *)
  MP_TAC(ISPECL
   [`N:num`; `p:num`; `sp:num->bool`; `(R:num->X ring) i`;
    `(chi:num->E->X) i o
     (pr:((complex->complex)->complex->complex)->E)`]
   MLPT_POINT_OLD_OR_NEW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `Tr:E ring` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `e:complex->X` (mlrlv_label_tac
     ["m0d"; "newf"; "a1"; "eig"; "emono"; "eval"; "cases"])))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REMOVE_THEN "cases" (DISJ_CASES_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "pm0") (LABEL_TAC "p2m0"))
   (CONJUNCTS_THEN2 (LABEL_TAC "npm0") (CONJUNCTS_THEN2 (LABEL_TAC "m0n")
     (X_CHOOSE_THEN `xc:((complex->complex)->complex->complex)->X`
       (CONJUNCTS_THEN2 (LABEL_TAC "xch") (LABEL_TAC "xcv")))))) THENL
   [(* p divides M0 exactly once: the point is new at p *)
    DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`M0:num`; `f0:complex->complex`; `e:complex->X`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "m0d" MP_TAC THEN
      REWRITE_TAC[DIVIDES_ZERO] THEN USE_THEN "np0" ACCEPT_TAC;
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      USE_THEN "prsp" MATCH_MP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      (* the ring of the coefficients: p divides M0, so the primes not    *)
      (* dividing M0 are outside sp DIFF {p} exactly when outside sp      *)
      SUBGOAL_THEN
       `!q. prime q /\ ~(q divides M0) /\ ~(q IN sp DIFF {p}) <=>
            prime q /\ ~(q divides M0) /\ ~(q IN sp)`
      (fun th -> REWRITE_TAC[th]) THENL
       [X_GEN_TAC `q:num` THEN REWRITE_TAC[IN_DIFF; IN_SING] THEN
        ASM_CASES_TAC `q:num = p` THEN ASM_REWRITE_TAC[];
        USE_THEN "emono"
         (ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)];
      MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
      STRIP_TAC THEN
      USE_THEN "frobR" (MP_TAC o SPECL
       [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "eval" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* M0 divides N: the system is a character xc of the level N; the     *)
    (* point is flat at p by the flat schema and residually ordinary      *)
    DISJ2_TAC THEN CONJ_TAC THENL
     [ALL_TAC; USE_THEN "ordR" ACCEPT_TAC] THEN
    USE_THEN "es3" (MP_TAC o SPECL
     [`(R:num->X ring) i`; `(J:num->X->bool) i`;
      `\q:num. (xc:((complex->complex)->complex->complex)->X)
               (mlt1_ttl N sp q)`;
      `xc:((complex->complex)->complex->complex)->X`]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\sg:A->A. ring_matrix_map ((chi:num->E->X) i)
                                ((rT:(A->A)->E^2^2) sg)`) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "ndiv" ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
      MAP_EVERY EXISTS_TAC
       [`Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "irrR" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
      STRIP_TAC THEN
      USE_THEN "frobR" (MP_TAC o SPECL
       [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `mlt1_ttl N sp q = heckerest N (hecke q 2)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MLT1_TTL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "xcv" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* MLRLN_UPPER_LINE. Two adic representations rho', rho1 over the complete   *)
(* discrete valuation ring l, both reducing to the absolutely irreducible    *)
(* rbar, with traces t0 q, t1 q and determinant q at the Frobenius elements  *)
(* at the primes q outside the finite set Sx (which holds p and the primes   *)
(* of N), and t1 q = t0 q there. Then they have the same trace on the whole  *)
(* Galois group, and a line of rho' at the place (v,m) over p (the first     *)
(* column of P0: stable under the decomposition group, inertia trivial and   *)
(* every Frobenius element acting by alpha modulo it) gives a line of rho1   *)
(* at (v,m) with a Frobenius element sg acting by the same alpha.            *)
(* ------------------------------------------------------------------------- *)

let MLRLN_UPPER_LINE = prove
 (`!(k:Q ring) (l:B ring) (kf:K ring) (pl:B->K) (rbar:(Q->Q)->K^2^2)
    (rho':(Q->Q)->B^2^2) (rho1:(Q->Q)->B^2^2) N p Sx (t0:num->B)
    (t1:num->B) v m (P0:B^2^2) alpha.
     qbar_setting k /\
     DVR l /\ residue_map (l,kf) pl /\
     residual_galois_rep (subfield_generated k {},k) I kf rbar /\
     galois_rep_absolutely_irreducible (subfield_generated k {},k) I
       kf rbar /\
     prime p /\ FINITE Sx /\ p IN Sx /\
     (!q. prime q /\ q divides N ==> q IN Sx) /\
     galois_rep_adic (subfield_generated k {},k) I l
       (ring_kernel (l,kf) pl) rho' /\
     (!q v' m' s.
         prime q /\ ~(q divides N) /\ ~(q IN Sx) /\
         valuation_lies_over k (v',m') q /\
         is_frobenius_at (subfield_generated k {},k) I (v',m') q s
         ==> ring_matrix_trace l (rho' s) = t0 q /\
             ring_matrix_det l (rho' s) = ring_of_num l q) /\
     (!s. s IN group_carrier(galois_group(subfield_generated k {},k) I)
          ==> ring_matrix_map pl (rho' s) = rbar s) /\
     galois_rep_adic (subfield_generated k {},k) I l
       (ring_kernel (l,kf) pl) rho1 /\
     (!s. s IN group_carrier(galois_group(subfield_generated k {},k) I)
          ==> ring_matrix_map pl (rho1 s) = rbar s) /\
     (!q v' m' s.
         prime q /\ ~(q divides N * p) /\ ~(q IN Sx) /\
         valuation_lies_over k (v',m') q /\
         is_frobenius_at (subfield_generated k {},k) I (v',m') q s
         ==> ring_matrix_trace l (rho1 s) = t1 q /\
             ring_matrix_det l (rho1 s) = ring_of_num l q) /\
     (!q. prime q /\ ~(q IN Sx) /\ ~(q divides N * p) /\ ~(q divides N)
          ==> t1 q = t0 q) /\
     valuation_lies_over k (v,m) p /\
     ring_matrix l P0 /\ ring_unit l (ring_matrix_det l P0) /\
     alpha IN ring_carrier l /\
     (!s. s IN group_carrier
                (decomposition_group
                   (subfield_generated k {},k) I
                   (m INTER ring_carrier(ring_of_integers k)))
          ==> ring_matrix_vector_mul l (rho' s) (lambda i. P0$i$1) IN
              ring_vector_line l (lambda i. P0$i$1)) /\
     (!s x. s IN group_carrier
                  (inertia_group
                     (subfield_generated k {},k) I
                     (ring_of_integers k)
                     (m INTER ring_carrier(ring_of_integers k))) /\
            ring_vector l x
            ==> ((lambda i. ring_sub l
                    (ring_matrix_vector_mul l (rho' s) x$i)
                    (x$i)):B^2) IN
                ring_vector_line l (lambda i. P0$i$1)) /\
     (!s x. is_frobenius_at (subfield_generated k {},k) I (v,m) p s /\
            ring_vector l x
            ==> ((lambda i. ring_sub l
                    (ring_matrix_vector_mul l (rho' s) x$i)
                    (ring_mul l alpha (x$i))):B^2) IN
                ring_vector_line l (lambda i. P0$i$1))
     ==> (!s. s IN group_carrier(galois_group(subfield_generated k {},k) I)
              ==> ring_matrix_trace l (rho1 s) =
                  ring_matrix_trace l (rho' s)) /\
         (?(P1:B^2^2) (sg:Q->Q).
             ring_matrix l P1 /\ ring_unit l (ring_matrix_det l P1) /\
             (!s. s IN group_carrier
                        (decomposition_group
                           (subfield_generated k {},k) I
                           (m INTER ring_carrier(ring_of_integers k)))
                  ==> ring_matrix_vector_mul l (rho1 s) (lambda i. P1$i$1) IN
                      ring_vector_line l (lambda i. P1$i$1)) /\
             (!s x. s IN group_carrier
                          (inertia_group
                             (subfield_generated k {},k) I
                             (ring_of_integers k)
                             (m INTER ring_carrier(ring_of_integers k))) /\
                    ring_vector l x
                    ==> ((lambda i. ring_sub l
                            (ring_matrix_vector_mul l (rho1 s) x$i)
                            (x$i)):B^2) IN
                        ring_vector_line l (lambda i. P1$i$1)) /\
             is_frobenius_at (subfield_generated k {},k) I (v,m) p sg /\
             sg IN group_carrier
                     (decomposition_group
                        (subfield_generated k {},k) I
                        (m INTER ring_carrier(ring_of_integers k))) /\
             (!x. ring_vector l x
                  ==> ((lambda i. ring_sub l
                          (ring_matrix_vector_mul l (rho1 sg) x$i)
                          (ring_mul l alpha (x$i))):B^2) IN
                      ring_vector_line l (lambda i. P1$i$1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  mlrlv_label "t0" (fun t -> is_forall t && mlrlv_has "ring_matrix_trace" t &&
    not(can (find_term ((=) `t1:num->B`)) t)) THEN
  mlrlv_label "t1" (fun t -> is_forall t && mlrlv_has "ring_matrix_trace" t &&
    can (find_term ((=) `t1:num->B`)) t) THEN
  mlrlv_label "t10" (fun t -> is_forall t &&
    not(mlrlv_has "ring_matrix_trace" t) &&
    can (find_term ((=) `t1:num->B`)) t) THEN
  mlrlv_label "dec" (mlrlv_has "decomposition_group") THEN
  mlrlv_label "ine" (mlrlv_has "inertia_group") THEN
  mlrlv_label "fro" (fun t -> is_forall t &&
    mlrlv_has "ring_vector_line" t && mlrlv_has "is_frobenius_at" t) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  (* 1 the ring l, the two homomorphisms *)
  SUBGOAL_THEN `PID (l:B ring) /\ local_ring l` STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (l:B ring)`) THEN REWRITE_TAC[DVR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `noetherian_ring (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `proper_ideal (l:B ring) (ring_kernel (l,kf:K ring) pl)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_PROPER_IDEAL THEN
    MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:Q->Q),
      general_linear_group (l:B ring)) (rho':(Q->Q)->B^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated k {},k) (I:Q->Q) (l:B ring)
        (ring_kernel (l,kf:K ring) pl) (rho':(Q->Q)->B^2^2)` THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:Q->Q),
      general_linear_group (l:B ring)) (rho1:(Q->Q)->B^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated k {},k) (I:Q->Q) (l:B ring)
        (ring_kernel (l,kf:K ring) pl) (rho1:(Q->Q)->B^2^2)` THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  (* 2 equal traces and determinants at the Frobenius elements outside Sx *)
  SUBGOAL_THEN
   `!q v' m' f.
        prime q /\ ~(q IN Sx) /\ valuation_lies_over (k:Q ring) (v',m') q /\
        is_frobenius_at (subfield_generated k {},k) I (v',m') q f
        ==> ring_matrix_trace l ((rho1:(Q->Q)->B^2^2) f) =
            ring_matrix_trace l ((rho':(Q->Q)->B^2^2) f) /\
            ring_matrix_det l (rho1 f) = ring_matrix_det l (rho' f)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v':Q->bool`; `m':Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(q divides N)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(q IN (Sx:num->bool))` THEN
      REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(q divides N * p)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`q:num`; `N:num`; `p:num`] PRIME_DIVPROD) THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p IN (Sx:num->bool))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "t0" (MP_TAC o SPECL
     [`q:num`; `v':Q->bool`; `m':Q->bool`; `f:Q->Q`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "t1" (MP_TAC o SPECL
     [`q:num`; `v':Q->bool`; `m':Q->bool`; `f:Q->Q`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    REWRITE_TAC[] THEN USE_THEN "t10" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 3 hence on the whole Galois group *)
  MP_TAC(ISPECL
   [`k:Q ring`; `l:B ring`; `ring_kernel (l:B ring,kf:K ring) pl`;
    `rho1:(Q->Q)->B^2^2`; `rho':(Q->Q)->B^2^2`; `Sx:num->bool`]
   GALOIS_REP_ADIC_TRACE_DET_EQ_OF_FROBENIUS_UNCOND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tre")] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(subfield_generated k {},k) (I:Q->Q))
        ==> ring_matrix_trace l ((rho':(Q->Q)->B^2^2) s) =
            ring_matrix_trace l ((rho1:(Q->Q)->B^2^2) s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:Q->Q` THEN DISCH_TAC THEN
    USE_THEN "tre" (MP_TAC o SPEC `s:Q->Q`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  (* 4 a Frobenius element sg at (v,m); it lies in the decomposition group *)
  MP_TAC(ISPECL [`k:Q ring`; `p:num`; `v:Q->bool`; `m:Q->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `sg:Q->Q`) THEN
  SUBGOAL_THEN
   `(sg:Q->Q) IN
    group_carrier
     (decomposition_group (subfield_generated k {},k) I
        (m INTER ring_carrier(ring_of_integers k))) /\
    sg IN group_carrier(galois_group(subfield_generated k {},k) I)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:Q ring`; `p:num`; `v:Q->bool`; `m:Q->bool`; `p:num`; `sg:Q->Q`]
       IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`k:Q ring`; `v:Q->bool`; `m:Q->bool`]
        MLPT_GALOIS_SUBSETS) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* 5 what the conjugation lemma asks: the residual module, the two groups
       at m inside the Galois group, the scalar of sg *)
  FIRST_ASSUM(ASSUME_TAC o
    REWRITE_RULE[galois_rep_absolutely_irreducible; DIMINDEX_2] o
    check (mlrlv_has "galois_rep_absolutely_irreducible" o concl)) THEN
  SUBGOAL_THEN
   `group_carrier
     (decomposition_group (subfield_generated k {},k) (I:Q->Q)
        (m INTER ring_carrier(ring_of_integers k))) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN
    MATCH_ACCEPT_TAC(CONJUNCT1(CONJUNCT2(ISPECL
     [`k:Q ring`; `v:Q->bool`; `m:Q->bool`] MLPT_GALOIS_SUBSETS)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (inertia_group (subfield_generated k {},k) (I:Q->Q)
        (ring_of_integers k)
        (m INTER ring_carrier(ring_of_integers k))) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:Q ring`; `v:Q->bool`; `m:Q->bool`]
      QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
      UNDISCH_TAC `valuation_lies_over (k:Q ring) (v,m) p` THEN
      SIMP_TAC[valuation_lies_over];
      DISCH_THEN(fun th -> REWRITE_TAC[th; SUBSET])] THEN
    MATCH_ACCEPT_TAC(CONJUNCT1(ISPECL
     [`k:Q ring`; `v:Q->bool`; `m:Q->bool`] MLPT_GALOIS_SUBSETS));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ring_vector l x
        ==> ((lambda i. ring_sub l
                (ring_matrix_vector_mul l ((rho':(Q->Q)->B^2^2) sg) x$i)
                (ring_mul l alpha (x$i))):B^2) IN
            ring_vector_line l (lambda i. (P0:B^2^2)$i$1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "fro" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 6 rho1 is conjugate to rho' over l: its line and the scalar of sg *)
  MP_TAC(BETA_RULE(ISPECL
   [`galois_group(subfield_generated (k:Q ring) {},k) (I:Q->Q)`;
    `galois_group(subfield_generated (k:Q ring) {},k) (I:Q->Q)`;
    `\s:Q->Q. s`; `kf:K ring`; `rbar:(Q->Q)->K^2^2`; `l:B ring`;
    `pl:B->K`; `rho':(Q->Q)->B^2^2`; `rho1:(Q->Q)->B^2^2`;
    `group_carrier
      (decomposition_group (subfield_generated (k:Q ring) {},k) (I:Q->Q)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group (subfield_generated (k:Q ring) {},k) (I:Q->Q)
         (ring_of_integers k)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `P0:B^2^2`; `sg:Q->Q`; `alpha:B`]
   LIFTS_SAME_TRACES_ORDINARY_LINE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:B^2^2` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:Q->Q` THEN DISCH_TAC THEN
    USE_THEN "tre" (MP_TAC o SPEC `s:Q->Q`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    MAP_EVERY EXISTS_TAC [`P1:B^2^2`; `sg:Q->Q`] THEN ASM_REWRITE_TAC[]]);;

remove_type_abbrev "mlrlv_xt";;

the_interface := ml_aut_rungln_level_saved_interface;;
type_invention_error := ml_aut_rungln_level_saved_tie;;
