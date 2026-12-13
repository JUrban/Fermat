(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE POINTS OF THE IMAGE RING OF *)
(* THE CUT OCCUR IN THE SPAN OF THE CLASSES OF THE CUT.                      *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut.ml: the corner realization e        *)
(* of the localized cohomology Mo of a level N = N0 m^2 with the local Hecke *)
(* algebra Th acting by eT, a family bs with the skew block, and THE CUT A   *)
(* of Mo by the operator of the central element and its adjoint. A point of  *)
(* the image ring of Th on A is a point of Th that kills the annihilator of  *)
(* A (FLT/ml_aut_cut_ring.ml).                                               *)
(*                                                                           *)
(* The first section is general and does not mention the cut. For a          *)
(* SUBMODULE sa of Mo over Th, on the hypotheses of a corner realization:    *)
(*                                                                           *)
(* ML_T1_SUBMODULE_PASSAGE: an element tq of Th acts on sa as the Hecke      *)
(* operator T_q if, at every point of a family of points of Th with the      *)
(* three clauses of GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS, every class of the    *)
(* system of the point in the span of the casts of the classes e x, x in sa, *)
(* has T_q zc = chi i tq zc. (ML_T1_CORNER_PASSAGE of FLT/                   *)
(* ml_aut_cornerhecke.ml is the case sa = Mo.)                               *)
(*                                                                           *)
(* ML_T1_SUBMODULE_OCC_NONZERO: a point i of such a family that kills the    *)
(* annihilator of sa in Th has a nonzero class of its system in the span,    *)
(* over a field of fractions Fr of its ring, of the casts of the classes     *)
(* e x, x in sa. (ML_T1_CORNER_OCC_NONZERO of FLT/                           *)
(* ml_aut_cornermult_ln.ml is the case sa = Mo.)                             *)
(*                                                                           *)
(* How the proofs go: as for Mo. The passage is MLHK_PASSAGE_SPAN at the     *)
(* module sa and the set of the classes e x, x in sa. For the second: were   *)
(* there no such class at the point i, every class over the ring of the      *)
(* point in the span would be 0 (the cast to Fr is injective); the conductor *)
(* gives an xc of Th with chi i xc = ha i a0, a0 not 0, and chi j xc = 0 at  *)
(* the other points; then T_l0 + xc satisfies the hypothesis of the passage  *)
(* at q = l0, so it acts on sa as T_l0 does and xc kills sa; but the point i *)
(* kills the annihilator of sa and chi i xc is not 0. If sa = {0} the        *)
(* hypothesis on the point is contradictory (the point would kill 1).        *)
(*                                                                           *)
(* ML_CUT_OCC_NONZERO: the second statement at sa = the cut A, on the        *)
(* hypotheses of FLT/ml_aut_cut.ml without a point of the image ring:        *)
(* a point of a family that kills the annihilator of A in Th has a nonzero   *)
(* class of its system in the span over Fr of the casts of the classes of    *)
(* the cut. Its conclusion is the hypothesis on a class of ML_CUT_POSITIVE   *)
(* (FLT/ml_aut_cut_positive.ml).                                             *)
(*                                                                           *)
(* ML_CUT_POSITIVE_POINT: so the conclusion of ML_CUT_POSITIVE holds at      *)
(* every such point: a nonzero class of Hom(Gamma_hn(N DIV m), pa i), hn the *)
(* units of order prime to p modulo the primes of INs, with <d> T_l z =      *)
(* chi i (T_l) z for the primes l outside sp and the unit classes d with     *)
(* d d l in hn.                                                              *)
(*                                                                           *)
(* The file pins its numeral priorities after its needs lines and restores   *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_occ_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_positive.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_cut_ring.ml";;

let ml_aut_cut_occ_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. SUBMODULES OF THE MODULE OF A CORNER REALIZATION.                      *)
(* The terms are those of FLT/ml_aut_cornerhecke.ml and of FLT/              *)
(* ml_aut_cornermult_ln.ml, with the set of the classes e x, x in sa, in the *)
(* place of the corner inside the spans.                                     *)
(* ========================================================================= *)

let mlcc_tymo = hd(snd(dest_type(type_of(mlhk_var "e"))));;
let mlcc_sa = mk_var("sa",mk_fun_ty mlcc_tymo bool_ty);;
let mlcc_cor = mlrk_parse_ctx mlhk_v17 mlhk_s_cor;;
let mlcc_img = mlrk_parse_ctx (mlhk_v17 @ [mlcc_sa]) "IMAGE e sa";;
let mlcc_on_sub (tm:term) =
  if find_terms (fun t -> t = mlcc_cor) tm = []
  then failwith "mlcc_on_sub: no corner in the term"
  else subst [mlcc_img,mlcc_cor] tm;;
let mlcc_ssub = mlrk_parse_ctx (mlhk_v17 @ [mlcc_sa])
 ("submodule " ^ mlhk_s_th ^ " (FST " ^ mlhk_s_mo ^ ",eT) sa");;

(* The passage for a submodule: the statement of ML_T1_CORNER_PASSAGE with   *)
(* the submodule sa.                                                         *)
let mlcc_pass_pt = mlcc_on_sub mlhk_pass_pt;;
let mlcc_pass_concl = mlrk_parse_ctx (mlhk_qvars @ [mlcc_sa])
 ("!x. x IN sa ==> e (eT tq x) = " ^ mlhk_s_tn ^
  " q (ring_module O) (e x)");;
let mlcc_pass_tm =
  list_mk_forall(mlhk_v17 @ [mlhk_q; mlhk_tq; mlhk_np; mlhk_pa; mlhk_ha;
                             mlhk_chi; mlcc_sa],
    mk_imp(list_mk_conj
     (mlhk_fin @ mlhk_ant0 @ mlhk_corner @
      [el 21 mlhk_a_ant; mlhk_tq_in; mlhk_pts; mlcc_ssub; mlcc_pass_pt]),
     mlcc_pass_concl));;

(* The occupancy for a submodule: the statement of ML_T1_CORNER_OCC_NONZERO  *)
(* with the submodule sa (the point i kills the annihilator of sa in Th).    *)
let mlcc_occ_sub_tm =
  let iv = `i:num` in
  let at t =
    vsubst [mk_comb(mlhk_pa,iv),mlcl_mv "Ap";
            mk_comb(mlhk_ha,iv),mlcl_mv "hAp";
            mk_comb(mlhk_chi,iv),mlcl_mv "chp"] t in
  let _,a,_ = mlcl_mult_parts in
  let occ = mlrk_parse_ctx
    (butlast mlcl_cvs @ [mlcl_mv "Ap"; mlcl_mv "chp"; mlcc_sa])
    ("!a. a IN ring_carrier " ^ mlhk_s_th ^ " /\\ (!x. x IN sa ==> " ^
     "eT a x = group_id (FST " ^ mlhk_s_mo ^ ")) ==> chp a = ring_0 Ap") in
  list_mk_forall
   (butlast mlcl_cvs @
    [mlhk_np; mlhk_pa; mlhk_ha; mlhk_chi; iv; mlcl_mv "Fr"; mlcl_mv "jf";
     mlcc_sa],
    mk_imp(list_mk_conj
      (map (fun i -> el i mlcl_cants) (0--18) @
       map (fun i -> el i mlcl_cants) (22--40) @
       [mlhk_pts; mk_binary "<" (iv,mlhk_np); at (el 50 a); mlcc_ssub;
        at occ]),
      at (mlcc_on_sub mlcl_nz)));;
if not(frees mlcc_pass_tm = [] && frees mlcc_occ_sub_tm = [] &&
       length(conjuncts(lhand(snd(strip_forall mlcc_pass_tm)))) = 45 &&
       length(conjuncts(lhand(snd(strip_forall mlcc_occ_sub_tm)))) = 45)
then failwith "mlcc: the shape of the statements" else ();;

(* The setting of ML_T1_CORNER_PASSAGE: the hypotheses and the context of    *)
(* the corner; the conductor a0; the clauses of the points in the form of    *)
(* the passage ("p3", "p4"). Then the submodule: sa as a module over Th      *)
(* ("samod"), the carrier of its group ("sacar"), sa lies in Mo ("samo").    *)
let mlcc_pass_tac_1 : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS
   (mlhk_lab_fin @ mlhk_lab_ant0 @ mlhk_lab_corner @
    ["pq"; "tqin"; "pts1"; "pts2"; "pts3"; "ssub"; "pw"])) THEN
  MLHK_CORNER_SETUP_TAC THEN
  USE_THEN "pq" (LABEL_TAC "qnz" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "pp" (LABEL_TAC "pnz" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "pts3" (X_CHOOSE_THEN `a0:R` (CONJUNCTS_THEN2 (LABEL_TAC "a0in")
   (CONJUNCTS_THEN2 (LABEL_TAC "a0nz") (LABEL_TAC "cond")))) THEN
  MLRK_CTX_TAC
   ["!j. j < np ==> ring_homomorphism (O,pa j) (ha j) /\\ \
     ring_homomorphism (hecke_local_algebra O (gamma0_hecke_algebra N sp) k \
     pl theta,pa j) (chi j) /\\ (!c. c IN ring_carrier O ==> chi j \
     (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta c) = \
     ha j c)";
    "!j. j < np ==> DVR (pa j) /\\ finite_algebra (O,pa j) (ha j) /\\ \
     (!c. c IN ring_carrier O /\\ ha j c = ring_0 (pa j) ==> c = ring_0 O) \
     /\\ (!c. c IN ring_carrier O /\\ ring_unit (pa j) (ha j c) ==> \
     ring_unit O c)"]
   (fun tms -> SUBGOAL_THEN (list_mk_conj tms)
     (CONJUNCTS_THEN2 (LABEL_TAC "p3") (LABEL_TAC "p4"))) THENL
   [CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pts1" (fun th -> FIRST_ASSUM(fun a ->
      STRIP_ASSUME_TAC(MATCH_MP th a))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:R` THEN STRIP_TAC THEN
    MLRK_CTX_TAC ["O"; "pa j"; "ring_kernel (O,k) pl"; "p"; "ha j"; "c"]
     (fun tms -> MATCH_MP_TAC(ISPECL tms
       DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MLRK_USE ["modT"; "ssub"] (fun ths ->
    LABEL_TAC "samod" (MATCH_MP MODULE_SUBMODULE (end_itlist CONJ ths))) THEN
  USE_THEN "ssub" (fun th ->
    LABEL_TAC "sacar" (MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
      (MATCH_MP SUBMODULE_IMP_SUBGROUP th)) THEN
    LABEL_TAC "samo" (REWRITE_RULE[SUBSET]
      (MATCH_MP SUBMODULE_IMP_SUBSET th)));;

(* The passage at the module sa and the set of the classes e x, x in sa      *)
(* ("main"): the five clauses on e of MLHK_PASSAGE_SPAN hold on sa because   *)
(* they hold on Mo ("smpS", "esmS", "eaddS", "elinS", "etlS").               *)
let mlcc_pass_tac_2 : tactic =
  MLRK_CTX_TAC
   ["N"; "sp"; "O";
    "hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl theta";
    "hecke_local_structure O (gamma0_hecke_algebra N sp) k pl theta";
    "np"; "pa"; "ha"; "chi"; "a0";
    "subgroup_generated (FST (cohcarrier_ml_at O N \
      (group_carrier(unit_group(integer_mod_ring N))) sp k pl thetabar)) sa";
    "eT"; "e";
    "hecke_local_projection O (gamma0_hecke_algebra N sp) k pl theta";
    "IMAGE e sa"; "q"; "tq"]
   (fun tms ->
     let inst = ISPECL tms MLHK_PASSAGE_SPAN in
     let cs = conjuncts(lhand(concl inst)) in
     let sub j lab tac =
       SUBGOAL_THEN (el j cs) (LABEL_TAC lab) THENL [tac; ALL_TAC] in
     let mo l v = MLRK_USE ["samo"; l] (fun ths ->
       v (MATCH_MP (el 0 ths) (el 1 ths))) in
     sub 9 "smpS"
      (REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
       MLRK_X_GEN_TAC "y" THEN DISCH_THEN(LABEL_TAC "yin") THEN
       USE_THEN "cpar" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
       USE_THEN "esm" MATCH_MP_TAC THEN mo "yin" ACCEPT_TAC) THEN
     sub 10 "esmS"
      (USE_THEN "sacar" (fun th -> REWRITE_TAC[th]) THEN
       MLRK_X_GEN_TAC "y" THEN DISCH_TAC THEN
       MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC) THEN
     sub 11 "eaddS"
      (USE_THEN "sacar" (fun th ->
         REWRITE_TAC[th; CONJUNCT2 SUBGROUP_GENERATED]) THEN
       MLRK_X_GEN_TAC "y" THEN MLRK_X_GEN_TAC "z" THEN
       DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "zin")) THEN
       mo "yin" (fun ym -> mo "zin" (fun zm ->
         USE_THEN "eadd" (fun th ->
           ACCEPT_TAC(MATCH_MP th (CONJ ym zm)))))) THEN
     sub 12 "elinS"
      (USE_THEN "sacar" (fun th -> REWRITE_TAC[th]) THEN
       MLRK_X_GEN_TAC "a" THEN MLRK_X_GEN_TAC "y" THEN
       DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ain") (LABEL_TAC "yin")) THEN
       mo "yin" (fun ym -> MLRK_USE ["elin"; "ain"] (fun ths ->
         ACCEPT_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) ym))))) THEN
     sub 13 "etlS"
      (USE_THEN "sacar" (fun th -> REWRITE_TAC[th]) THEN
       X_GEN_TAC `l:num` THEN MLRK_X_GEN_TAC "y" THEN
       DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lp") (CONJUNCTS_THEN2
        (LABEL_TAC "ls") (LABEL_TAC "yin"))) THEN
       mo "yin" (fun ym -> MLRK_USE ["etl"; "lp"; "ls"] (fun ths ->
         ACCEPT_TAC(MATCH_MP (el 0 ths)
           (CONJ (el 1 ths) (CONJ (el 2 ths) ym)))))) THEN
     MLRK_USE
      ["dvro"; "homHT"; "p3"; "pts2"; "a0in"; "a0nz"; "cond"; "p4"; "samod";
       "smpS"; "esmS"; "eaddS"; "elinS"; "etlS"; "pjin"; "qnz"; "tqin"; "pw"]
      (fun ths -> LABEL_TAC "main" (MP inst (end_itlist CONJ ths))));;

(* ------------------------------------------------------------------------- *)
(* The passage for a submodule: an element tq of Th acts on the submodule sa *)
(* of Mo as T_q if, at every point of the family, every class of the system  *)
(* of the point in the span of the casts of the classes e x, x in sa, has    *)
(* T_q zc = chi i tq zc. The two classes e (eT tq x) and T_q (e x) are       *)
(* parabolic and agree on the group.                                         *)
(* ------------------------------------------------------------------------- *)

let ML_T1_SUBMODULE_PASSAGE = prove
 (mlcc_pass_tm,
  mlcc_pass_tac_1 THEN mlcc_pass_tac_2 THEN
  MLRK_X_GEN_TAC "x" THEN DISCH_THEN(LABEL_TAC "xsa") THEN
  MLRK_USE ["samo"; "xsa"] (fun ths ->
    LABEL_TAC "xin" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLRK_USE ["modT"; "tqin"; "xin"] (fun ths -> LABEL_TAC "txin"
   (MATCH_MP (MATCH_MP MODULE_SMUL (el 0 ths))
     (CONJ (el 1 ths) (el 2 ths)))) THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC
   `cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N)))`
  THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLPT_PARABOLIC_HOMS_EXTENSIONAL THEN
    EXISTS_TAC `O:R ring` THEN
    USE_THEN "cpar" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "esm" MATCH_MP_TAC THEN USE_THEN "txin" ACCEPT_TAC;
    REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION_IN_EXTENSIONAL];
    X_GEN_TAC `gm:int^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "main" MATCH_MP_TAC THEN
    MLRK_USE ["sacar"; "xsa"] (fun ths -> REWRITE_TAC ths) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The occupancy for a submodule. The proof is that of                       *)
(* ML_T1_CORNER_OCC_NONZERO with the classes of sa in the place of the       *)
(* corner and the passage for sa.                                            *)
(* ------------------------------------------------------------------------- *)

let mlcc_lab_occ =
  mlhk_lab_fin @ mlhk_lab_ant0 @ mlhk_lab_corner @
  ["pts1"; "pts2"; "pts3"; "ilt"; "frac"; "ssub"; "occ"];;
let mlcc_occ_zero =
  mk_forall(mlhk_zc,mk_imp(mk_conj(mlcl_occ_at (mlcc_on_sub mlhk_zin),
                                   mlcl_occ_at mlhk_zeig),
                           mlcl_occ_at (dest_neg mlhk_zne)));;

(* The setting; the point at i; sa lies in Mo ("samo") and its classes are   *)
(* parabolic ("spar"); no nonzero class of the system over Fr in the span    *)
(* ("none").                                                                 *)
let mlcc_occ_tac_1 : tactic =
  REPEAT GEN_TAC THEN DISCH_THEN(MLHK_LABELS mlcc_lab_occ) THEN
  MLHK_CORNER_SETUP_TAC THEN
  MLRK_USE ["pts1"; "ilt"] (fun ths ->
    MLHK_LABELS mlhk_lab_point (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  USE_THEN "frac" (fun th ->
    let cs = CONJUNCTS(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th) in
    LABEL_TAC "monoF" (el 2 cs) THEN LABEL_TAC "homF" (el 3 cs)) THEN
  USE_THEN "monoF" (fun th ->
    LABEL_TAC "ghom" (MATCH_MP GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP
      (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th)) THEN
    LABEL_TAC "inj" (CONJUNCT2(GEN_REWRITE_RULE I [ring_monomorphism] th)))
  THEN
  USE_THEN "ssub" (LABEL_TAC "samo" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  USE_THEN "cpar" (fun th ->
    SUBGOAL_THEN (mlcc_on_sub (concl th)) (LABEL_TAC "spar")) THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MLRK_X_GEN_TAC "y" THEN DISCH_THEN(LABEL_TAC "yin") THEN
    USE_THEN "cpar" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    USE_THEN "esm" MATCH_MP_TAC THEN
    MLRK_USE ["samo"; "yin"] (fun ths ->
      ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)));
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "none" o REWRITE_RULE
   [NOT_EXISTS_THM; IN_ELIM_THM; TAUT `~(a /\ ~b) <=> a ==> b`]);;

(* Every class over pa i of the system of the point in the span of the casts *)
(* of the classes of sa is 0 ("zero"): its cast to Fr is such a class over   *)
(* Fr, and the cast is injective.                                            *)
let mlcc_occ_tac_2 : tactic =
  SUBGOAL_THEN mlcc_occ_zero (LABEL_TAC "zero") THENL
   [MLRK_X_GEN_TAC "zc" THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zin") (LABEL_TAC "zeig")) THEN
    MLRK_USE ["hA"; "spar"; "zin"; "homF"] (fun ths ->
      let hsub = ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF in
      let zpar = MATCH_MP MLHK_SPAN_PARABOLIC
        (end_itlist CONJ [hsub; el 0 ths; el 1 ths; el 2 ths]) in
      LABEL_TAC "zh1" (MATCH_MP MLT1_PARABOLIC_IN_H1 zpar) THEN
      LABEL_TAC "zspanF" (MATCH_MP MLHK_SPAN_COEFF_MAP
        (end_itlist CONJ [hsub; el 0 ths; el 3 ths; el 1 ths; el 2 ths])))
    THEN
    MLRK_CTX_TAC
     ["!l. prime l /\\ ~(l IN sp) ==> " ^ mlhk_s_tn ^
      " l (ring_module Fr) " ^ mlcl_s_cast ^ " = SND " ^ mlhk_s_h1 "Fr" ^
      " (jf (chi i (" ^ mlhk_s_pj ^ " (heckerest N (hecke l 2))))) " ^
      mlcl_s_cast]
     (fun tms -> SUBGOAL_THEN (hd tms) (LABEL_TAC "zeigF")) THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      MLRK_USE ["homF"; "zh1"; "chp"; "pjin"; "zeig"] (fun ths ->
        FIRST_ASSUM(fun lo ->
          ACCEPT_TAC(MATCH_MP MLRK_COEFF_EIGEN_ASCENT (end_itlist CONJ
           [MATCH_MP PRIME_IMP_NZ (CONJUNCT1 lo);
            ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF;
            el 0 ths; el 1 ths;
            MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
             (CONJ (el 2 ths) (MATCH_MP (el 3 ths) lo));
            MATCH_MP (el 4 ths) lo]))));
      ALL_TAC] THEN
    MLRK_USE ["none"; "zspanF"; "zeigF"] (fun ths -> LABEL_TAC "c0"
      (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
    MLRK_CTX_TAC
     ["pa i"; "ring_module (pa i)"; "jf"; "zc";
      "group_id (FST " ^ mlhk_s_h1 "(pa i)" ^ ")"; "ring_module Fr"]
     (fun tms ->
       MATCH_MP_TAC(ISPECL
        [el 0 tms; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
         el 1 tms; el 2 tms; el 3 tms; el 4 tms]
        MLLIFT_COEFF_MAP_INJECTIVE) THEN
       REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                   RING_ADDITIVE_GROUP; GROUP_ID; CARRIER_SUBGROUP_OF] THEN
       MLRK_USE ["inj"; "zh1"] (fun ths -> REWRITE_TAC ths) THEN
       MP_TAC(ISPECL
        [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
         el 1 tms; el 5 tms; el 2 tms] MLLIFT_COEFF_MAP_ID) THEN
       REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND] THEN
       MLRK_USE ["ghom"] (fun ths -> REWRITE_TAC ths) THEN
       DISCH_THEN SUBST1_TAC THEN USE_THEN "c0" ACCEPT_TAC);
    ALL_TAC];;

(* The conductor: an xc of Th with chi i xc = ha i a0 and chi j xc = 0 at    *)
(* the other points ("xcin", "xcv"); the element tq1 = T_l0 + xc ("tlin",    *)
(* "tq1in"); it satisfies the hypothesis of the passage for sa at q = l0     *)
(* ("pw").                                                                   *)
let mlcc_occ_tac_3 : tactic =
  USE_THEN "pts3" (MLRK_X_CHOOSE_THEN "a0" (CONJUNCTS_THEN2
   (LABEL_TAC "a0in") (CONJUNCTS_THEN2 (LABEL_TAC "a0nz")
     (LABEL_TAC "cond")))) THEN
  MLRK_CTX_TAC
   ["\\j:num. if j = i then ring_1 (pa i) else ring_0 (pa j)"] (fun tms ->
    USE_THEN "cond" (MP_TAC o BETA_RULE o SPEC (hd tms))) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "xc" (CONJUNCTS_THEN2
   (LABEL_TAC "xcin") (LABEL_TAC "xcv"))) THEN
  MLRK_USE ["pjin"; "pl0"; "l0sp"] (fun ths -> LABEL_TAC "tlin"
    (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLRK_USE ["tlin"; "xcin"] (fun ths -> LABEL_TAC "tq1in"
    (MATCH_MP RING_ADD (CONJ (el 0 ths) (el 1 ths)))) THEN
  MLRK_USE ["tq1in"; "pl0"] (fun ths ->
    SUBGOAL_THEN
     (vsubst [rand(rator(concl(el 0 ths))),mlhk_tq;
              rand(concl(el 1 ths)),mlhk_q] mlcc_pass_pt)
     (LABEL_TAC "pw")) THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; mlhk_zc] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jlt") (CONJUNCTS_THEN2
     (LABEL_TAC "zin") (LABEL_TAC "zeig"))) THEN
    ASM_CASES_TAC `j:num = i` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MLRK_USE ["zero"; "zin"; "zeig"] (fun ths ->
        SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
      MLRK_CTX_TAC ["pa i"] (fun tms ->
        let r = hd tms in
        let hsub =
          ISPEC `unit_group(integer_mod_ring N)` CARRIER_SUBGROUP_OF in
        let md = MATCH_MP MODULE_COHCARRIER_H1
                  (CONJ hsub (ISPEC r MODULE_RING_MODULE)) in
        MLRK_USE ["pl0"] (fun ths ->
          let th = MATCH_MP (ISPEC r MLLIFT_HECKE_T_HOMOMORPHISM)
                    (CONJ (MATCH_MP PRIME_IMP_NZ (hd ths)) hsub) in
          REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_OF_ID
           (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)])
        THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID_GEN md)) THEN
      MLRK_USE ["chp"; "tq1in"] (fun ths -> ACCEPT_TAC
       (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
         (CONJ (el 0 ths) (el 1 ths))));
      POP_ASSUM(LABEL_TAC "jni")] THEN
    MLRK_USE ["pts1"; "jlt"] (fun ths ->
      let cs = CONJUNCTS(MATCH_MP (el 0 ths) (el 1 ths)) in
      LABEL_TAC "haj" (el 3 cs) THEN LABEL_TAC "chj" (el 6 cs)) THEN
    MLRK_USE ["chj"; "tlin"; "xcin"] (fun ths ->
      SUBST1_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_ADD (el 0 ths))
        (CONJ (el 1 ths) (el 2 ths)))) THEN
    MLRK_USE ["xcv"; "jlt"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLRK_USE ["jni"] (fun ths -> REWRITE_TAC ths) THEN
    MLRK_USE ["haj"; "a0in"; "chj"; "tlin"] (fun ths ->
      let hin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                 (CONJ (el 0 ths) (el 1 ths))
      and cin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                 (CONJ (el 2 ths) (el 3 ths)) in
      SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; hin; cin]) THEN
    MLRK_USE ["zeig"; "pl0"; "l0sp"] (fun ths ->
      ACCEPT_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))));
    ALL_TAC];;

(* The passage for sa at tq1 ("pass"); xc kills sa ("kill"); the             *)
(* contradiction with chi i xc = ha i a0, which is not 0.                    *)
let mlcc_occ_tac_4 : tactic =
  MLRK_USE
   (mlhk_lab_fin @ mlhk_lab_ant0 @ mlhk_lab_corner @
    ["pl0"; "tq1in"; "pts1"; "pts2"; "pts3"; "ssub"; "pw"])
   (fun ths ->
     let hs,rs = chop_list 38 ths in
     let pts = CONJ (el 2 rs) (CONJ (el 3 rs) (el 4 rs)) in
     LABEL_TAC "pass" (MATCH_MP ML_T1_SUBMODULE_PASSAGE
       (end_itlist CONJ (hs @ [el 0 rs; el 1 rs; pts; el 5 rs; el 6 rs]))))
  THEN
  USE_THEN "csub" (fun th -> LABEL_TAC "cinH"
   (GEN_REWRITE_RULE I [SUBSET] (MATCH_MP SUBGROUP_OF_IMP_SUBSET
     (CONJUNCT1(GEN_REWRITE_RULE I [SUBMODULE_GEN] th))))) THEN
  MLRK_USE ["occ"; "xcin"] (fun ths ->
    let inst = SPEC (rand(rator(concl(el 1 ths)))) (el 0 ths) in
    SUBGOAL_THEN (rand(lhand(concl inst))) (LABEL_TAC "kill")) THENL
   [MLRK_X_GEN_TAC "x" THEN DISCH_THEN(LABEL_TAC "xsa") THEN
    MLRK_USE ["samo"; "xsa"] (fun ths ->
      LABEL_TAC "xin" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLRK_USE
     ["modT"; "tlin"; "xcin"; "xin"; "pass"; "etl"; "pl0"; "l0sp"; "eadd";
      "esm"; "cinH"; "einj"; "xsa"] (fun ths ->
      let md = el 0 ths and tlin = el 1 ths and xcin = el 2 ths
      and xin = el 3 ths in
      let uin = MATCH_MP (MATCH_MP MODULE_SMUL md) (CONJ tlin xin)
      and vin = MATCH_MP (MATCH_MP MODULE_SMUL md) (CONJ xcin xin) in
      let split = MATCH_MP (MATCH_MP MODULE_ADD_SMUL md)
                   (CONJ tlin (CONJ xcin xin)) in
      let p1 = MATCH_MP (el 4 ths) (el 12 ths) in
      let p2 = MATCH_MP (el 5 ths) (CONJ (el 6 ths) (CONJ (el 7 ths) xin)) in
      let ea = MATCH_MP (el 8 ths) (CONJ uin vin) in
      let ev = rator(lhand(concl p1)) in
      let eq = TRANS (SYM ea)
                (TRANS (AP_TERM ev (SYM split)) (TRANS p1 (SYM p2))) in
      let euin = MATCH_MP (el 10 ths) (MATCH_MP (el 9 ths) uin)
      and evin = MATCH_MP (el 10 ths) (MATCH_MP (el 9 ths) vin) in
      let ev0 = MATCH_MP GROUP_RID_UNIQUE (CONJ euin (CONJ evin eq)) in
      ACCEPT_TAC(MATCH_MP (el 11 ths) (CONJ vin ev0)));
    ALL_TAC] THEN
  MLRK_USE
   ["occ"; "xcin"; "kill"; "xcv"; "ilt"; "hA"; "a0in"; "dvro"; "maxO";
    "pinO"; "pp"; "chA"; "a0nz"] (fun ths ->
    let c0 = MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)) in
    let hin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
               (CONJ (el 5 ths) (el 6 ths)) in
    let v = REWRITE_RULE[MATCH_MP RING_MUL_RID hin]
             (MATCH_MP (el 3 ths) (el 4 ths)) in
    let h0 = TRANS (SYM v) c0 in
    let a00 = MATCH_MP DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE
     (end_itlist CONJ
       [el 7 ths; el 8 ths; el 9 ths; MATCH_MP PRIME_IMP_NZ (el 10 ths);
        el 5 ths; el 11 ths; el 6 ths; h0]) in
    MP_TAC a00 THEN REWRITE_TAC[el 12 ths]);;

(* ------------------------------------------------------------------------- *)
(* A point of a family that kills the annihilator in Th of a submodule sa of *)
(* Mo has a nonzero class of its system in the span over Fr of the casts of  *)
(* the classes e x, x in sa.                                                 *)
(* ------------------------------------------------------------------------- *)

let ML_T1_SUBMODULE_OCC_NONZERO = prove
 (mlcc_occ_sub_tm,
  mlcc_occ_tac_1 THEN mlcc_occ_tac_2 THEN mlcc_occ_tac_3 THEN
  mlcc_occ_tac_4);;

(* ========================================================================= *)
(* 2. THE OCCUPANCY AT A POINT OF THE IMAGE RING OF THE CUT. The 24          *)
(* variables and 49 hypotheses of FLT/ml_aut_cut.ml without a point of       *)
(* the image ring; a family (np, pa, ha, chi) of points of Th with the three *)
(* clauses of GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS; i < np; a field of          *)
(* fractions (Fr, jf) of pa i; the point i kills the annihilator in Th of    *)
(* the cut A (by ML_CUT_RING: it factors through the image ring of the cut). *)
(* The conclusion is the hypothesis on a class of ML_CUT_POSITIVE at         *)
(* (pa i, ha i, chi i, Fr, jf).                                              *)
(* ========================================================================= *)

let mlcc_occ_tm =
  let iv = `i:num` in
  let at t =
    vsubst [mk_comb(mlhk_pa,iv),mlcl_mv "Ap";
            mk_comb(mlhk_ha,iv),mlcl_mv "hAp";
            mk_comb(mlhk_chi,iv),mlcl_mv "chp"] t in
  let _,a,_ = mlcl_mult_parts in
  let parse = mlcm_parse_ctx (mlct_vars @ [mlcl_mv "Ap"; mlcl_mv "chp"]) in
  let occ = parse
    ("!a. a IN ring_carrier " ^ mlcm_s_th ^ " /\\ (!x. x IN group_carrier " ^
     mlci_s_ag ^ " ==> eT a x = group_id " ^ mlci_s_ag ^
     ") ==> chp a = ring_0 Ap") in
  let nz = last(conjuncts(lhand(snd(strip_forall(rand(snd(strip_forall
             mlcp_pos_tm))))))) in
  list_mk_forall
   (mlct_vars @
    [mlhk_np; mlhk_pa; mlhk_ha; mlhk_chi; iv; mlcl_mv "Fr"; mlcl_mv "jf"],
    mk_imp(list_mk_conj(mlct_hyps @
      [mlhk_pts; mk_binary "<" (iv,mlhk_np); at (el 50 a); at occ]),
      at nz));;

(* The hypotheses: 0 to 48 those of the cut (0-18 and 23-41 are the 38 of a  *)
(* corner realization), 49 to 51 the family of points, 52 i < np, 53 the     *)
(* field of fractions, 54 the point kills the annihilator of the cut. The    *)
(* cut is a submodule of Mo over Th and the carrier of its group             *)
(* (ML_CUT_RING, clauses 0 and 2).                                           *)

let ML_CUT_OCC_NONZERO = prove
 (mlcc_occ_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(fun hth ->
    let hs = CONJUNCTS hth in
    if length hs <> 55 then failwith "ML_CUT_OCC_NONZERO: the hypotheses"
    else
    let f0 = end_itlist CONJ (fst(chop_list 49 hs)) in
    let rg = CONJUNCTS(MP (SPECL mlct_vars ML_CUT_RING) f0) in
    let core = map (fun i -> el i hs) ((0--18) @ (23--41)) in
    let pts = CONJ (el 49 hs) (CONJ (el 50 hs) (el 51 hs)) in
    let occ = PURE_REWRITE_RULE[el 2 rg; CONJUNCT2 SUBGROUP_GENERATED]
                (el 54 hs) in
    ACCEPT_TAC(MATCH_MP ML_T1_SUBMODULE_OCC_NONZERO
      (end_itlist CONJ
        (core @ [pts; el 52 hs; el 53 hs; el 0 rg; occ])))));;

(* ========================================================================= *)
(* 3. THE POSITIVITY AT A POINT OF THE IMAGE RING OF THE CUT: the conclusion *)
(* of ML_CUT_POSITIVE at (pa i, ha i, chi i, Fr, jf), for a point i of a     *)
(* family that kills the annihilator of the cut. The nine clauses of the     *)
(* point are those of the family at i; the class is that of                  *)
(* ML_CUT_OCC_NONZERO.                                                       *)
(* ========================================================================= *)

let mlcc_point_args =
  let iv = `i:num` in
  [mk_comb(mlhk_pa,iv); mk_comb(mlhk_ha,iv); mk_comb(mlhk_chi,iv);
   mlcl_mv "Fr"; mlcl_mv "jf"];;
let mlcc_pos_point_tm =
  let vs,bod = strip_forall mlcc_occ_tm in
  let pos = SPECL mlcc_point_args
              (UNDISCH(SPECL mlct_vars ML_CUT_POSITIVE)) in
  list_mk_forall(vs,mk_imp(lhand bod,rand(concl pos)));;

let ML_CUT_POSITIVE_POINT = prove
 (mlcc_pos_point_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(fun hth ->
    let hs = CONJUNCTS hth in
    if length hs <> 55 then failwith "ML_CUT_POSITIVE_POINT: the hypotheses"
    else
    let f0 = end_itlist CONJ (fst(chop_list 49 hs)) in
    let pos = SPECL mlcc_point_args
                (MP (SPECL mlct_vars ML_CUT_POSITIVE) f0) in
    let nz = MP (SPECL (fst(strip_forall mlcc_occ_tm)) ML_CUT_OCC_NONZERO)
                hth in
    let pt = CONJUNCTS(MATCH_MP (el 49 hs) (el 52 hs)) in
    ACCEPT_TAC(MP pos (end_itlist CONJ (pt @ [el 53 hs; nz])))));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_occ_saved_interface;;
type_invention_error := ml_aut_cut_occ_saved_tie;;
