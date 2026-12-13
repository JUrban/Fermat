(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE POSITIVITY ON THE CUT.      *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut.ml: the corner realization of       *)
(* a level N = N0 m^2, m the product of a finite set INs of primes, a family *)
(* bs with the skew block, the operator X of the central element on the      *)
(* corner module Mo, its adjoint Xs, S = Xs o X and THE CUT A, the stable    *)
(* image of S, on which S is bijective (ML_CUT_SPLIT). No point of an image  *)
(* ring is asked.                                                            *)
(*                                                                           *)
(* ML_CUT_XI_INJECTIVE: for a ring Ap free of finite rank over O (hAp) with  *)
(* a field of fractions Fr (jf), the operator of the central element over Fr *)
(* is injective on the span over Fr of the classes x |-> jf (hAp (y x)), y a *)
(* class of the cut.                                                         *)
(*                                                                           *)
(* ML_CUT_POSITIVE_LS: for a point (Ap, hAp, chp) of the local Hecke algebra *)
(* with a field of fractions (Fr, jf) and a nonzero class z0 in that span    *)
(* that is an eigenclass of the T_l, l in a set ls of primes outside INs,    *)
(* with eigenvalues jf (cl l), cl l in Ap: there is a nonzero class z of     *)
(* Hom(Gamma_hn(N DIV m), Ap), hn the units of order prime to p modulo the   *)
(* primes of INs, with <d> T_l z = cl l z for l in ls and the unit classes d *)
(* with d d l in hn. ML_CUT_POSITIVE: the same for the primes l outside sp   *)
(* and the eigenvalues of chp. (These are the statements of                  *)
(* ML_XI_POSITIVE_NZ_LS and ML_XI_POSITIVE_NZ_A of FLT/                      *)
(* ml_aut_xi_positive2.ml with the classes of the cut in the place of the    *)
(* classes of the corner; no clause of the kind (BLOCK) on the corner is     *)
(* asked, and the level equation N0 m^2 = N is a hypothesis.)                *)
(*                                                                           *)
(* How the proofs go. An element z of the span, multiplied by a nonzero d of *)
(* Ap, is the class x |-> jf (v x) of a function v with values in Ap whose   *)
(* components y k in a basis of Ap over O are classes of the cut             *)
(* (MLCS_SPAN_COMPONENTS). The operator over Fr sends it to the class with   *)
(* the components (operator over O) (y k) (MLCS_UF_BUILD, ML_XI_LEVEL_COEFF_ *)
(* MAP). If that is 0, every (operator over O) (y k) is 0; then X is 0 at    *)
(* the element of A under y k, so S is 0 there, so that element is 0: z = 0  *)
(* (MLCP_SPAN_KERNEL, MLCP_H1_SPAN_KERNEL). So the operator over Fr does not *)
(* kill z0, and ML_XI_POSITIVE_CLASS_LS of FLT/ml_aut_xi_positive3.ml        *)
(* gives the class z.                                                        *)
(*                                                                           *)
(* The first section holds the general lemmas. The file pins its numeral     *)
(* priorities after its needs lines and restores the interface at its end.   *)
(* ========================================================================= *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_positive_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_xi_positive3.ml";;

let ml_aut_cut_positive_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

(* The submodules of the module on a submodule s of M are the submodules of  *)
(* M inside s (M any pair).                                                  *)

let MLCP_SUBMODULE_OF_SUBMODULE = prove
 (`!(r:A ring) (PM:C group#(A->C->C)) s u.
        submodule r PM s
        ==> (submodule r (subgroup_generated (FST PM) s,SND PM) u <=>
             submodule r PM u /\ u SUBSET s)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; SUBMODULE_OF_SUBGROUP_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* THE KERNEL ON A SPAN OF CASTS. Functions on a set gm: h : O -> Ap with a  *)
(* free basis w 0, ..., w (n - 1) of Ap over O, jf : Ap -> Fr a field of     *)
(* fractions; am a submodule of the functions gm -> O, uo a map of am to     *)
(* itself, uf a linear map over Fr of the span of the casts of am to itself  *)
(* with uf (cast y) = cast (uo y); sm a submodule inside am on which uo      *)
(* kills only 0. Then uf kills only 0 on the span of the casts of sm.        *)
(* ------------------------------------------------------------------------- *)

let mlcp_span_kernel_tm =
 `!(O:B ring) (Ap:C ring) (h:B->C) n (w:num->C) (Fr:Q ring) (jf:C->Q)
   (gm:G->bool) (am:(G->B)->bool) sm uo uf z.
     ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
     field_of_fractions (Ap,Fr) jf /\
     submodule O (product_module gm (\i:G. ring_module O)) am /\
     (!y. y IN am ==> uo y IN am) /\
     module_homomorphism Fr
      ((subgroup_generated (FST(product_module gm (\i:G. ring_module Fr)))
         (module_span Fr (product_module gm (\i:G. ring_module Fr))
           (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) am)),
        SND(product_module gm (\i:G. ring_module Fr))),
       (subgroup_generated (FST(product_module gm (\i:G. ring_module Fr)))
         (module_span Fr (product_module gm (\i:G. ring_module Fr))
           (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) am)),
        SND(product_module gm (\i:G. ring_module Fr)))) uf /\
     (!y. y IN am
          ==> uf (RESTRICTION gm (\x. jf (h (y x)))) =
              RESTRICTION gm (\x. jf (h (uo y x)))) /\
     submodule O (product_module gm (\i:G. ring_module O)) sm /\
     sm SUBSET am /\
     (!y. y IN sm /\
          uo y = group_id(FST(product_module gm (\i:G. ring_module O)))
          ==> y = group_id(FST(product_module gm (\i:G. ring_module O)))) /\
     z IN module_span Fr (product_module gm (\i:G. ring_module Fr))
           (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm) /\
     uf z = group_id(FST(product_module gm (\i:G. ring_module Fr)))
     ==> z = group_id(FST(product_module gm (\i:G. ring_module Fr)))`;;

(* The k-th component of the function v, as a string for the parser.         *)
let mlcp_s_fk =
  "(RESTRICTION gm (\\x. basis_coordinates (O,Ap) h n w (v x) k))";;
let mlcp_s_pmf = "(product_module gm (\\i. ring_module Fr))";;
let mlcp_s_spa =
  "(module_span Fr " ^ mlcp_s_pmf ^
  " (IMAGE (\\y. RESTRICTION gm (\\x. jf (h (y x)))) am))";;

(* The facts of the rings ("fld", "jmono", "jhom", "v1" to "v4"); d z is the *)
(* cast of v ("din", "dnz", "vin", "vc", "vz"; z is a function: "zext",      *)
(* "zval"); the components lie in am ("fam"); the instance of MLCS_UF_BUILD  *)
(* ("ub") and its left side ("lz").                                          *)
let mlcp_kernel_tac_1 : tactic =
  INTRO_TAC "!O Ap h n w Fr jf gm am sm uo uf z; hh fb ff sam stab homf \
             comp ssm incl inj zin zk" THEN
  USE_THEN "ff" (fun th ->
    let cs = CONJUNCTS(MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM th) in
    LABEL_TAC "fld" (el 1 cs) THEN LABEL_TAC "jmono" (el 2 cs) THEN
    LABEL_TAC "jhom" (el 3 cs)) THEN
  MLCM_USE ["hh"; "fb"; "jhom"] (fun ths ->
    MLCM_LABELS ["v1"; "v2"; "v3"; "v4"]
     (MATCH_MP MLCS_VALUES (end_itlist CONJ ths))) THEN
  MLCM_USE ["hh"; "fb"; "ff"; "ssm"; "zin"] (fun ths ->
    MP_TAC(MATCH_MP MLCS_SPAN_COMPONENTS (end_itlist CONJ ths))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zc") MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:C` (X_CHOOSE_THEN `v:G->C`
   (MLCM_LABELS ["din"; "dnz"; "vin"; "vc"; "vz"]))) THEN
  USE_THEN "zc" (fun th ->
    let fn = el 1 (CONJUNCTS(ISPECL [`Fr:Q ring`; `gm:G->bool`]
                    MLCS_FUNCTIONS)) in
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [fn] th) in
    LABEL_TAC "zext" (el 0 cs) THEN LABEL_TAC "zval" (el 1 cs)) THEN
  MLCM_CTX_TAC ["!k. k < n ==> " ^ mlcp_s_fk ^ " IN am"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "fam")) THENL
   [X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "kn") THEN
    USE_THEN "incl" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    MLCM_USE ["vc"; "kn"] (fun ths ->
      ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)));
    ALL_TAC] THEN
  MLCM_CTX_TAC
   ["O"; "Ap"; "h"; "n"; "w"; "Fr"; "jf"; "gm"; "am"; "uo"; "uf";
    "\\k. " ^ mlcp_s_fk] (fun ts ->
    MP_TAC(BETA_RULE(ISPECL ts MLCS_UF_BUILD))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "ub")] THEN
  USE_THEN "ub" (fun th ->
    let larg = rand(lhand(concl th)) in
    MLCM_CTX_TAC ["SND " ^ mlcp_s_pmf ^ " (jf d) z"] (fun ts ->
      SUBGOAL_THEN (mk_eq(larg,hd ts)) (LABEL_TAC "lz"))) THENL
   [REWRITE_TAC[MLCS_FUNCTIONS; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:G` THEN DISCH_THEN(LABEL_TAC "xg") THEN
    USE_THEN "xg" (fun th -> REWRITE_TAC[RESTRICTION; th]) THEN
    MLCM_USE ["fb"; "vin"; "xg"; "vz"] (fun ths ->
      SUBST1_TAC(MATCH_MP BASIS_COORDINATES_EXPAND
        (CONJ (el 0 ths) (MATCH_MP (el 1 ths) (el 2 ths)))) THEN
      ACCEPT_TAC(MATCH_MP (el 3 ths) (el 2 ths)));
    ALL_TAC];;

(* The span of the casts of am is a submodule ("sws") that contains z        *)
(* ("zam"); uf is linear on it ("e1" to "e4"); uf kills d z ("uzf"); so the  *)
(* cast of the function with the components uo (y k) is 0 at every point     *)
(* ("pz").                                                                   *)
let mlcp_kernel_tac_2 : tactic =
  MLCM_CTX_TAC ["submodule Fr " ^ mlcp_s_pmf ^ " " ^ mlcp_s_spa] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "sws")) THENL
   [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN REWRITE_TAC[MLCS_FUNCTIONS];
    ALL_TAC] THEN
  MLCM_CTX_TAC ["z IN " ^ mlcp_s_spa] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "zam")) THENL
   [USE_THEN "zin" MP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `s SUBSET t ==> (z:G->Q) IN s ==> z IN t`) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    USE_THEN "incl" ACCEPT_TAC;
    ALL_TAC] THEN
  MLCM_USE ["sws"; "homf"] (fun ths ->
    MLCM_LABELS ["e1"; "e2"; "e3"; "e4"]
     (MATCH_MP MLCS_ENDOMORPHISM_FACTS (end_itlist CONJ ths))) THEN
  MLCM_USE ["e4"; "v3"; "din"; "zam"; "zk"] (fun ths ->
    let jd = MATCH_MP (el 1 ths) (el 2 ths) in
    let a = SUBS[el 4 ths] (MATCH_MP (el 0 ths) (CONJ jd (el 3 ths))) in
    let mf = CONJUNCT1(ISPECL [`Fr:Q ring`; `gm:G->bool`] MLCS_FUNCTIONS) in
    LABEL_TAC "uzf"
     (TRANS a (MATCH_MP (MATCH_MP MODULE_SMUL_ID_GEN mf) jd))) THEN
  MLCM_USE ["ub"; "lz"; "uzf"] (fun ths ->
    LABEL_TAC "pz" (REWRITE_RULE[MLCS_FUNCTIONS; RESTRICTION_EXTENSION]
      (TRANS (SYM(SUBS[el 1 ths] (el 0 ths))) (el 2 ths))));;

(* The functions uo (y k) have values in O ("uv"), which are 0 by the        *)
(* independence of the basis ("u0"); so y k = 0 ("f0").                      *)
let mlcp_kernel_tac_3 : tactic =
  MLCM_CTX_TAC
   ["!k. k < n ==> uo " ^ mlcp_s_fk ^ " IN EXTENSIONAL gm /\\ " ^
    "(!x. x IN gm ==> uo " ^ mlcp_s_fk ^ " x IN ring_carrier O)"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "uv")) THENL
   [X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "kn") THEN
    MLCM_USE ["sam"; "stab"; "fam"; "kn"] (fun ths ->
      let ua = MATCH_MP (el 1 ths) (MATCH_MP (el 2 ths) (el 3 ths)) in
      ACCEPT_TAC(CONJUNCT2(MATCH_MP MLCS_SUBMODULE_VALUES
        (CONJ (el 0 ths) ua))));
    ALL_TAC] THEN
  MLCM_CTX_TAC
   ["!x k. x IN gm /\\ k < n ==> uo " ^ mlcp_s_fk ^ " x = ring_0 O"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "u0")) THENL
   [X_GEN_TAC `x:G` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_THEN(LABEL_TAC "xg") THEN
    MLCM_CTX_TAC ["h"; "O"; "Ap"; "n"; "w"; "\\k. uo " ^ mlcp_s_fk ^ " x"]
     (fun ts ->
      MATCH_MP_TAC(BETA_RULE(ISPECL ts FREE_BASIS_INDEPENDENT))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "fb" ACCEPT_TAC;
      X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "kn") THEN
      MLCM_USE ["uv"; "kn"; "xg"] (fun ths ->
        ACCEPT_TAC(MATCH_MP (CONJUNCT2(MATCH_MP (el 0 ths) (el 1 ths)))
                            (el 2 ths)));
      MLCM_USE ["jmono"; "pz"; "xg"] (fun ths ->
        MP_TAC(MATCH_MP (el 1 ths) (el 2 ths)) THEN
        MATCH_MP_TAC EQ_IMP THEN
        MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
        REWRITE_TAC[ETA_AX; el 0 ths; RING_SUM])];
    ALL_TAC] THEN
  MLCM_CTX_TAC
   ["!k. k < n ==> " ^ mlcp_s_fk ^
    " = group_id (FST (product_module gm (\\i. ring_module O)))"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "f0")) THENL
   [X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "kn") THEN
    USE_THEN "inj" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MLCM_USE ["vc"; "kn"] (fun ths ->
        ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)));
      ALL_TAC] THEN
    REWRITE_TAC[MLCS_FUNCTIONS] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `gm:G->bool` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MLCM_USE ["uv"; "kn"] (fun ths ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP (el 0 ths) (el 1 ths))]) THEN
    X_GEN_TAC `x:G` THEN DISCH_THEN(LABEL_TAC "xg") THEN
    USE_THEN "xg" (fun th -> REWRITE_TAC[RESTRICTION; th]) THEN
    MLCM_USE ["u0"; "xg"; "kn"] (fun ths ->
      ACCEPT_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))));
    ALL_TAC];;

let MLCP_SPAN_KERNEL = prove
 (mlcp_span_kernel_tm,
  mlcp_kernel_tac_1 THEN mlcp_kernel_tac_2 THEN mlcp_kernel_tac_3 THEN
  REWRITE_TAC[MLCS_FUNCTIONS] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `gm:G->bool` THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  USE_THEN "zext" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `x:G` THEN DISCH_THEN(LABEL_TAC "xg") THEN
  USE_THEN "xg" (fun th -> REWRITE_TAC[RESTRICTION; th]) THEN
  MLCM_CTX_TAC ["v x = ring_0 Ap"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "vx0")) THENL
   [MLCM_USE ["fb"; "vin"; "xg"] (fun ths ->
      GEN_REWRITE_TAC LAND_CONV [SYM(MATCH_MP BASIS_COORDINATES_EXPAND
        (CONJ (el 0 ths) (MATCH_MP (el 1 ths) (el 2 ths))))]) THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "kn" o CONJUNCT1) THEN
    MLCM_USE ["f0"; "kn"; "xg"] (fun ths ->
      SUBST1_TAC(REWRITE_RULE[MLCS_FUNCTIONS; RESTRICTION; el 2 ths]
        (AP_THM (MATCH_MP (el 0 ths) (el 1 ths)) `x:G`))) THEN
    USE_THEN "hh" (SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    MLCM_USE ["v2"; "kn"] (fun ths ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP (el 0 ths) (el 1 ths))));
    ALL_TAC] THEN
  MLCM_USE
   ["vz"; "xg"; "vx0"; "jhom"; "fld"; "v3"; "din"; "zval"; "jmono"; "dnz"]
   (fun ths ->
    let e1 = SUBS[el 2 ths] (MATCH_MP (el 0 ths) (el 1 ths)) in
    let e2 = TRANS (SYM e1) (MATCH_MP RING_HOMOMORPHISM_0 (el 3 ths)) in
    let jd = MATCH_MP (el 5 ths) (el 6 ths)
    and zx = MATCH_MP (el 7 ths) (el 1 ths) in
    let iff = MATCH_MP INTEGRAL_DOMAIN_MUL_EQ_0
      (CONJ (MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN (el 4 ths)) (CONJ jd zx)) in
    let dz = MATCH_MP RING_MONOMORPHISM_EQ_0 (CONJ (el 8 ths) (el 6 ths)) in
    MP_TAC(EQ_MP iff e2) THEN REWRITE_TAC[dz; el 9 ths]));;

(* ------------------------------------------------------------------------- *)
(* The same for the modules of classes: sm a submodule of H^1 over O, uo an  *)
(* endomorphism of H^1 over O that kills only 0 on sm, uf an endomorphism of *)
(* H^1 over Fr that covers uo on the casts of the classes over O. Then uf    *)
(* kills only 0 on the span over Fr of the casts of sm.                      *)
(* ------------------------------------------------------------------------- *)

let mlcp_h1_span_kernel_tm =
 `!(O:R ring) (Ap:P ring) (h:R->P) n (w:num->P) (Fr:W ring) (jf:P->W)
   M (H:int->bool) sm uo uf z.
     H subgroup_of unit_group(integer_mod_ring M) /\
     ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
     field_of_fractions (Ap,Fr) jf /\
     submodule O (cohcarrier_h1 M H (ring_module O)) sm /\
     module_homomorphism O
      (cohcarrier_h1 M H (ring_module O),
       cohcarrier_h1 M H (ring_module O)) uo /\
     (!y. y IN sm /\
          uo y = group_id(FST(cohcarrier_h1 M H (ring_module O)))
          ==> y = group_id(FST(cohcarrier_h1 M H (ring_module O)))) /\
     module_homomorphism Fr
      (cohcarrier_h1 M H (ring_module Fr),
       cohcarrier_h1 M H (ring_module Fr)) uf /\
     (!y. y IN group_carrier(FST(cohcarrier_h1 M H (ring_module O)))
          ==> uf (RESTRICTION (cohcarrier_gamma_h M H) (\x. jf (h (y x)))) =
              RESTRICTION (cohcarrier_gamma_h M H) (\x. jf (h (uo y x)))) /\
     z IN module_span Fr (cohcarrier_h1 M H (ring_module Fr))
           (IMAGE (\y. RESTRICTION (cohcarrier_gamma_h M H)
                                   (\x. jf (h (y x)))) sm) /\
     uf z = group_id(FST(cohcarrier_h1 M H (ring_module Fr)))
     ==> z = group_id(FST(cohcarrier_h1 M H (ring_module Fr)))`;;

(* The casts of the classes over O ("am" below) and of sm, as terms.         *)
let mlcp_cast_am,mlcp_cast_sm =
  let cast =
   `\y:int^2^2->R. RESTRICTION (cohcarrier_gamma_h M H)
                               (\x. (jf:P->W) ((h:R->P) (y x)))` in
  list_mk_icomb "IMAGE"
   [cast;
    `group_carrier(FST(cohcarrier_h1 M H (ring_module (O:R ring))))`],
  list_mk_icomb "IMAGE" [cast; `sm:(int^2^2->R)->bool`];;

(* H^1 inside the functions ("amsub", "smpm", "sma"), over Fr ("modF"); uo   *)
(* maps H^1 to itself ("stab"); the casts of classes are classes ("castel",  *)
(* "casta", "casts"); the span of the casts of all classes lies in H^1       *)
(* ("wsub").                                                                 *)
let mlcp_h1_tac_1 : tactic =
  REPEAT GEN_TAC THEN
  INTRO_TAC "hsub hom fb frac ssm homo inj homf comp zin zk" THEN
  USE_THEN "hsub" (fun th ->
    let fo = CONJUNCTS(MATCH_MP (ISPECL
      [`M:num`; `H:int->bool`; `O:R ring`] MLHK_H1_PRODUCT_FORMS) th) in
    LABEL_TAC "amsub" (el 0 fo) THEN
    USE_THEN "ssm" (LABEL_TAC "smpm" o MATCH_MP (el 5 fo)) THEN
    LABEL_TAC "modF" (MATCH_MP MODULE_COHCARRIER_H1
      (CONJ th (ISPEC `Fr:W ring` MODULE_RING_MODULE)))) THEN
  USE_THEN "ssm" (LABEL_TAC "sma" o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
    CONJUNCT1 o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  USE_THEN "frac" (LABEL_TAC "homj" o el 3 o CONJUNCTS o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  USE_THEN "homo" (LABEL_TAC "stab" o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(cohcarrier_h1 M H (ring_module (O:R ring))))
        ==> RESTRICTION (cohcarrier_gamma_h M H)
              (\x. (jf:P->W) ((h:R->P) (y x))) IN
            group_carrier(FST(cohcarrier_h1 M H (ring_module (Fr:W ring))))`
  (LABEL_TAC "castel") THENL
   [X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`O:R ring`; `Fr:W ring`; `M:num`; `H:int->bool`;
      `ring_module (O:R ring)`; `ring_module (Fr:W ring)`;
      `\v:R. (jf:P->W) ((h:R->P) v)`; `y:int^2^2->R`]
     MLLIFT_COEFF_MAP_IN_H1) THEN
    REWRITE_TAC[cohcarrier_coeff_map; o_DEF; MODULE_RING_MODULE;
                RING_MODULE_FST_SND] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MLCM_USE ["hom"; "homj"] (fun ths -> MP_TAC(MATCH_MP
      GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP
      (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ (el 0 ths) (el 1 ths)))))
    THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_binop `(SUBSET):((int^2^2->W)->bool)->((int^2^2->W)->bool)->bool`
     mlcp_cast_am
     `group_carrier(FST(cohcarrier_h1 M H (ring_module (Fr:W ring))))`)
  (LABEL_TAC "casta") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "castel" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_binop `(SUBSET):((int^2^2->W)->bool)->((int^2^2->W)->bool)->bool`
     mlcp_cast_sm
     `group_carrier(FST(cohcarrier_h1 M H (ring_module (Fr:W ring))))`)
  (LABEL_TAC "casts") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    USE_THEN "castel" MATCH_MP_TAC THEN
    USE_THEN "sma" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "modF" (fun th -> LABEL_TAC "wsub"
   (MATCH_MP SUBGROUP_OF_IMP_SUBSET (CONJUNCT1(GEN_REWRITE_RULE I
     [SUBMODULE_GEN] (ISPEC mlcp_cast_am
       (MATCH_MP SUBMODULE_MODULE_SPAN th))))));;

(* uf restricts to an endomorphism of the span of the casts of all classes   *)
(* ("homw").                                                                 *)
let mlcp_h1_tac_2 : tactic =
  MP_TAC(ISPECL
   [`Fr:W ring`; `FST(cohcarrier_h1 M H (ring_module (Fr:W ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (Fr:W ring)))`; mlcp_cast_am;
    `uf:(int^2^2->W)->(int^2^2->W)`] MLHK_SPAN_ENDOMORPHISM) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [MLCM_USE ["modF"; "homf"] (fun ths -> REWRITE_TAC ths) THEN
    X_GEN_TAC `u:int^2^2->W` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SPEC_TAC(`u:int^2^2->W`,`u:int^2^2->W`) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_THEN(LABEL_TAC "yh") THEN
    MLCM_USE ["comp"; "yh"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN
    USE_THEN "casta" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(uo:(int^2^2->R)->(int^2^2->R)) y` THEN REWRITE_TAC[] THEN
    MLCM_USE ["stab"; "yh"] (fun ths ->
      ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)));
    DISCH_THEN(LABEL_TAC "homw" o CONJUNCT2)];;

let MLCP_H1_SPAN_KERNEL = prove
 (mlcp_h1_span_kernel_tm,
  mlcp_h1_tac_1 THEN mlcp_h1_tac_2 THEN
  MP_TAC(ISPECL
   [`O:R ring`; `Ap:P ring`; `h:R->P`; `n:num`; `w:num->P`;
    `Fr:W ring`; `jf:P->W`; `cohcarrier_gamma_h M H`;
    `group_carrier(FST(cohcarrier_h1 M H (ring_module (O:R ring))))`;
    `sm:(int^2^2->R)->bool`; `uo:(int^2^2->R)->(int^2^2->R)`;
    `uf:(int^2^2->W)->(int^2^2->W)`; `z:int^2^2->W`]
   MLCP_SPAN_KERNEL) THEN
  MLCM_USE ["hsub"; "casta"; "casts"; "wsub"] (fun ths ->
    let fo = CONJUNCTS(MATCH_MP (ISPECL
      [`M:num`; `H:int->bool`; `O:R ring`] MLHK_H1_PRODUCT_FORMS)
      (el 0 ths))
    and ff = CONJUNCTS(MATCH_MP (ISPECL
      [`M:num`; `H:int->bool`; `Fr:W ring`] MLHK_H1_PRODUCT_FORMS)
      (el 0 ths)) in
    PURE_REWRITE_TAC[SYM(MATCH_MP (el 6 ff) (el 1 ths));
                     SYM(MATCH_MP (el 6 ff) (el 2 ths))] THEN
    PURE_REWRITE_TAC[SYM(MATCH_MP (el 7 ff) (el 3 ths))] THEN
    PURE_REWRITE_TAC[SYM(el 2 ff); SYM(el 3 ff); SYM(el 3 fo)]) THEN
  DISCH_THEN MATCH_MP_TAC THEN MLCM_HYPS_TAC);;

(* ========================================================================= *)
(* 2. THE OPERATOR OVER A FIELD IS INJECTIVE ON THE SPAN OF THE CUT. The     *)
(* front of FLT/ml_aut_cut.ml without a point, a ring Ap over O (hAp)        *)
(* with a free basis wb 0, ..., wb (nb - 1) and a field of fractions Fr      *)
(* (jf).                                                                     *)
(* ========================================================================= *)

let mlcp_nb = `nb:num`;;
let mlcp_wb = `wb:num->P`;;
let mlcp_ivars =
  mlct_vars @ [mlxp_ap; mlxp_hap; mlcp_nb; mlcp_wb; mlxp_fr; mlxp_jfp];;
let mlcp_iparse (s:string) = mlcm_parse_ctx mlcp_ivars s;;
let mlcp_s_gam = "(cohcarrier_gamma_h N " ^ mlcm_s_top ^ ")";;
let mlcp_s_span =
  "(module_span Fr " ^ mlcm_s_h1 "Fr" ^ " (IMAGE (\\y. RESTRICTION " ^
  mlcp_s_gam ^ " (\\x. jf (hAp (y x)))) (IMAGE e " ^ mlct_s_a ^ ")))";;

let mlcp_inj_tm =
  list_mk_forall(mlcp_ivars,
    mk_imp(list_mk_conj(mlct_hyps @
       [mlcp_iparse "ring_homomorphism (O,Ap) hAp";
        mlcp_iparse "free_basis (O,Ap) hAp nb wb";
        mlcp_iparse "field_of_fractions (Ap,Fr) jf"]),
      mlcp_iparse
       ("!z. z IN " ^ mlcp_s_span ^ " /\\ " ^ mlxp_s_xi "Fr" ^ " z = " ^
        mlxp_s_idf ^ " ==> z = " ^ mlxp_s_idf)));;

(* The setting of the corner; jf o hAp ("jhom", "jh"); the operator over Fr  *)
(* ("xiF") covers the operator over O on the casts of the classes ("cmp").   *)
let mlcp_inj_tac_1 : tactic =
  mlxp_corner_tac (mlct_labs @ ["ahom"; "afb"; "fof"]) THEN
  USE_THEN "fof" (LABEL_TAC "jhom" o el 3 o CONJUNCTS o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MLCM_USE ["ahom"; "jhom"] (fun ths -> LABEL_TAC "jh"
    (REWRITE_RULE[o_DEF]
      (MATCH_MP RING_HOMOMORPHISM_COMPOSE (end_itlist CONJ ths)))) THEN
  MLCM_CTX_TAC ["N0"; "INs"; "Fr"; "p"] (fun ts ->
    MP_TAC(ISPECL ts ML_XI_LEVEL)) THEN
  USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [MLCM_USE ["n00"; "insf"; "ipr"] (fun ths -> REWRITE_TAC ths);
    DISCH_THEN(LABEL_TAC "xiF" o CONJUNCT1 o CONJUNCT2)] THEN
  MLCM_CTX_TAC
   ["!y. y IN group_carrier (FST " ^ mlcm_s_h1 "O" ^ ") ==> " ^
    mlxp_s_xi "Fr" ^ " (RESTRICTION " ^ mlcp_s_gam ^
    " (\\x. jf (hAp (y x)))) = RESTRICTION " ^ mlcp_s_gam ^
    " (\\x. jf (hAp (" ^ mlxp_s_xi "O" ^ " y x)))"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "cmp")) THENL
   [X_GEN_TAC `y:int^2^2->R` THEN DISCH_THEN(LABEL_TAC "yh") THEN
    MLCM_CTX_TAC
     ["O"; "Fr"; "\\v. jf (hAp v)"; "p"; "N0"; "INs"; "y:int^2^2->R"]
     (fun ts -> MP_TAC(ISPECL ts ML_XI_LEVEL_COEFF_MAP)) THEN
    USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [MLCM_USE ["jh"; "n00"; "insf"; "ipr"; "yh"] (fun ths ->
        REWRITE_TAC ths);
      REWRITE_TAC[MLXP_COEFF_MAP_COMPOSE] THEN
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC];;

(* The clauses of ML_CUT_SPLIT ("xh", "xe", "xsh", "k1", "sinv"); A lies in  *)
(* Mo ("amo") and contains 0 ("aid"); X and Xs fix 0 ("x0", "xs0"); X kills  *)
(* only 0 on A, because S = Xs o X has an inverse there ("ainj").            *)
let mlcp_inj_tac_2 : tactic =
  MP_TAC(SPECL mlct_vars ML_CUT_SPLIT) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC;
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "xh" (el 0 cs) THEN LABEL_TAC "xe" (el 1 cs) THEN
      LABEL_TAC "xsh" (el 2 cs) THEN LABEL_TAC "k1" (el 8 cs) THEN
      LABEL_TAC "sinv" (el 18 cs))] THEN
  USE_THEN "k1" (fun th ->
    LABEL_TAC "amo"
     (REWRITE_RULE[SUBSET] (MATCH_MP SUBMODULE_IMP_SUBSET th)) THEN
    LABEL_TAC "aid"
     (MATCH_MP IN_SUBGROUP_ID (MATCH_MP SUBMODULE_IMP_SUBGROUP th))) THEN
  MLCM_USE ["xh"; "xsh"] (fun ths ->
    let oid th = REWRITE_RULE[FST] (MATCH_MP GROUP_HOMOMORPHISM_OF_ID
      (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)) in
    LABEL_TAC "x0" (oid (el 0 ths)) THEN LABEL_TAC "xs0" (oid (el 1 ths)))
  THEN
  MLCM_CTX_TAC
   ["!a. a IN " ^ mlct_s_a ^ " /\\ " ^ mlct_s_x ^ " a = group_id " ^
    mlcm_s_mo ^ " ==> a = group_id " ^ mlcm_s_mo] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "ainj")) THENL
   [MLCM_CTX_TAC [mlct_s_in "x"] (fun us ->
      X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xa") (LABEL_TAC "xz")) THEN
    USE_THEN "sinv" (fun th ->
      let tv = fst(dest_exists(concl th)) in
      X_CHOOSE_THEN (mk_var("tb",type_of tv))
       (LABEL_TAC "tinv" o CONJUNCT2) th) THEN
    MLCM_USE ["tinv"; "xa"; "aid"; "xz"; "x0"; "xs0"] (fun ths ->
      let a1 = CONJUNCT1(CONJUNCT2(MATCH_MP (el 0 ths) (el 1 ths)))
      and a2 = CONJUNCT1(CONJUNCT2(MATCH_MP (el 0 ths) (el 2 ths))) in
      let b1 = SUBS[el 5 ths] (SUBS[el 3 ths] a1)
      and b2 = SUBS[el 5 ths] (SUBS[el 4 ths] a2) in
      ACCEPT_TAC(TRANS (SYM b1) b2));
    ALL_TAC];;

(* The operator over O kills only 0 on the classes of the cut ("sinj"); the  *)
(* classes of the cut are a submodule of H^1 ("smh").                        *)
let mlcp_inj_tac_3 : tactic =
  MLCM_CTX_TAC
   ["!y. y IN IMAGE e " ^ mlct_s_a ^ " /\\ " ^ mlxp_s_xi "O" ^
    " y = group_id (FST " ^ mlcm_s_h1 "O" ^ ") ==> y = group_id (FST " ^
    mlcm_s_h1 "O" ^ ")"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "sinj")) THENL
   [REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    MLCM_CTX_TAC [mlct_s_in "x"] (fun us ->
      X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(LABEL_TAC "xa") THEN DISCH_THEN(LABEL_TAC "xk") THEN
    MLCM_USE ["amo"; "xa"] (fun ths ->
      LABEL_TAC "xm" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
    MLCM_USE ["xe"; "xm"] (fun ths ->
      let th = MATCH_MP (el 0 ths) (el 1 ths) in
      LABEL_TAC "xxm" (CONJUNCT1 th) THEN LABEL_TAC "xxe" (CONJUNCT2 th))
    THEN
    MLCM_USE ["eshom"; "xxe"; "xk"; "eid"; "einj"; "xxm"] (fun ths ->
      let es0 = MATCH_MP GROUP_HOMOMORPHISM_OF_ID
        (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN
          (el 0 ths)) in
      let ex0 = TRANS (TRANS (SUBS[el 2 ths] (el 1 ths)) es0)
                      (SYM (el 3 ths)) in
      let gid = ISPEC (rand(rand(concl(el 5 ths)))) GROUP_ID in
      LABEL_TAC "xx0"
       (MATCH_MP (el 4 ths) (CONJ (el 5 ths) (CONJ gid ex0)))) THEN
    MLCM_USE ["ainj"; "xa"; "xx0"; "eid"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))) THEN
      ACCEPT_TAC(el 3 ths));
    ALL_TAC] THEN
  MLCM_USE ["eiso"; "momod"; "cgmod"; "k1"; "csub"] (fun ths ->
    let eh = MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM (el 0 ths) in
    let s1 = MATCH_MP SUBMODULE_HOMOMORPHIC_IMAGE
      (CONJ (el 1 ths) (CONJ (el 2 ths) (CONJ eh (el 3 ths)))) in
    LABEL_TAC "smh" (CONJUNCT1(EQ_MP
      (ISPEC (rand(concl s1))
        (MATCH_MP MLCP_SUBMODULE_OF_SUBMODULE (el 4 ths))) s1)));;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_XI_INJECTIVE: the operator of the central element over Fr kills    *)
(* only 0 on the span over Fr of the casts of the classes of the cut.        *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_XI_INJECTIVE = mlxp_prove
 (mlcp_inj_tm,
  mlcp_inj_tac_1 THEN mlcp_inj_tac_2 THEN mlcp_inj_tac_3 THEN
  MLCM_CTX_TAC
   ["O"; "Ap"; "hAp"; "nb"; "wb"; "Fr"; "jf"; "N"; mlcm_s_top;
    "IMAGE e " ^ mlct_s_a; mlxp_s_xi "O"; mlxp_s_xi "Fr"] (fun ts ->
    MP_TAC(ISPECL ts MLCP_H1_SPAN_KERNEL)) THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `z:int^2^2->F` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zs") (LABEL_TAC "zx")) THEN
    MATCH_MP_TAC(SPEC `z:int^2^2->F` th)) THEN
  MLCM_HYPS_TAC);;

(* ========================================================================= *)
(* 3. THE POSITIVITY ON THE CUT FOR A SET ls OF PRIMES. The statement is     *)
(* that of ML_XI_POSITIVE_NZ_LS of FLT/ml_aut_xi_positive2.ml on the         *)
(* front without a point (with the level equation), the classes of the cut   *)
(* in the place of the classes of the corner inside the span.                *)
(* ========================================================================= *)

let mlcp_cor = mlct_parse mlcm_s_cor;;
let mlcp_cut = mlct_parse ("IMAGE e " ^ mlct_s_a);;
let mlcp_on_cut (tm:term) =
  let inner = rand(snd(strip_forall tm)) in
  let n = length(find_terms (fun t -> t = mlcp_cor) inner) in
  if n <> 1 then failwith "mlcp_on_cut: the corner in the inner statement"
  else
  list_mk_forall(mlct_vars,
    mk_imp(list_mk_conj mlct_hyps,subst [mlcp_cut,mlcp_cor] inner));;
let mlcp_pos_ls_tm = mlcp_on_cut mlxq_pos_ls_tm;;
let mlcp_pos_tm = mlcp_on_cut mlxq_pos_nz_a_tm;;

(* The variables of the point and the labels of its clauses.                 *)
let mlcp_ap = mlcl_mv "Ap" and mlcp_hap = mlcl_mv "hAp"
and mlcp_chp = mlcl_mv "chp" and mlcp_frv = mlcl_mv "Fr"
and mlcp_jfv = mlcl_mv "jf";;
let mlcp_tya = hd(snd(dest_type(type_of mlcp_ap)));;
let mlcp_z0 = mk_var("z0",type_of mlcl_zv);;
let mlcp_cl = mk_var("cl",mk_fun_ty `:num` mlcp_tya);;
let mlcp_wbv = mk_var("wb",mk_fun_ty `:num` mlcp_tya);;
let mlcp_pos_labs =
  ["adv"; "amx"; "ach0"; "ahom"; "afin"; "aun"; "chom"; "cstr"; "cun";
   "fof"; "zex"];;

(* ------------------------------------------------------------------------- *)
(* ML_CUT_POSITIVE_LS. The class z0 is not killed by the operator over Fr    *)
(* (ML_CUT_XI_INJECTIVE, with a free basis of Ap over O); the class z comes  *)
(* from ML_XI_POSITIVE_CLASS_LS.                                             *)
(* ------------------------------------------------------------------------- *)

let ML_CUT_POSITIVE_LS = mlxp_prove
 (mlcp_pos_ls_tm,
  MLCM_INTRO_TAC mlct_labs THEN MLCM_INTRO_TAC mlcp_pos_labs THEN
  USE_THEN "zex" (X_CHOOSE_THEN mlcp_z0
    (MLCM_LABELS ["zspan"; "znz"; "zeig"])) THEN
  mlxp_level_tac THEN
  MLCM_USE ["dvr"; "res"; "pp"; "pnu"; "adv"; "ach0"; "ahom"; "fof"]
   (fun ths ->
     MLCM_LABELS
      ["apid"; "adom"; "ffld"; "fch0"; "jmono"; "jhom"; "hinj"; "jhg"]
      (MATCH_MP MLCM_POINT_FACTS (end_itlist CONJ ths))) THEN
  USE_THEN "dvr" (LABEL_TAC "opid" o CONJUNCT1 o
    GEN_REWRITE_RULE I [DVR]) THEN
  MLCM_USE ["opid"; "adom"; "afin"; "hinj"] (fun ths ->
    MP_TAC(MATCH_MP MLDP_FINITE_ALGEBRA_FREE_BASIS (end_itlist CONJ ths)))
  THEN
  DISCH_THEN(X_CHOOSE_THEN mlcp_nb (X_CHOOSE_THEN mlcp_wbv
   (LABEL_TAC "afb" o CONJUNCT1))) THEN
  MP_TAC(ISPECL
   (mlct_vars @ [mlcp_ap; mlcp_hap; mlcp_nb; mlcp_wbv; mlcp_frv; mlcp_jfv])
   ML_CUT_XI_INJECTIVE) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(MP_TAC o SPEC mlcp_z0)] THEN
  MLCM_USE ["zspan"; "znz"] (fun ths -> REWRITE_TAC ths) THEN
  DISCH_THEN(LABEL_TAC "xinz") THEN
  USE_THEN "zspan" (fun th ->
    let sp_tm = rand(concl th) in
    let hh = rand(rator sp_tm) and ss = rand sp_tm in
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
      [mlcp_frv; list_mk_icomb "FST" [hh]; list_mk_icomb "SND" [hh]; ss]
      MODULE_SPAN_SUBSET))) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE];
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th ->
      USE_THEN "zspan" (LABEL_TAC "zin" o MATCH_MP th))] THEN
  MATCH_MP_TAC(ISPECL
   [`N:num`; `N0:num`; `INs:num->bool`; `p:num`; mlcp_ap; mlcp_frv;
    mlcp_jfv; mlcp_cl; `ls:num->bool`; mlcp_z0]
   ML_XI_POSITIVE_CLASS_LS) THEN
  MLCM_HYPS_TAC);;

(* ========================================================================= *)
(* 4. THE POSITIVITY ON THE CUT FOR THE EIGENVALUES OF A POINT: the          *)
(* statement for a set ls at ls = the primes outside sp and cl l = the value *)
(* of the point at T_l (such an l is not in INs, whose primes divide N; the  *)
(* condition on d d l modulo N DIV m is reduced modulo m). The derivation is *)
(* that of ML_XI_POSITIVE_NZ_A from ML_XI_POSITIVE_NZ_LS in FLT/             *)
(* ml_aut_xi_positive2.ml, with the level equation as a hypothesis.          *)
(* ========================================================================= *)

let ML_CUT_POSITIVE = mlxp_prove
 (mlcp_pos_tm,
  let ap = mlcl_mv "Ap" and hap = mlcl_mv "hAp" and chp = mlcl_mv "chp"
  and fr = mlcl_mv "Fr" and jf = mlcl_mv "jf" in
  let parse = mlcm_parse_ctx (mlct_vars @ [ap; hap; chp; fr; jf]) in
  let tya = hd(snd(dest_type(type_of ap))) in
  let m = `nproduct INs (\r. r)`
  and z0 = mk_var("z0",type_of mlcl_zv)
  and zeta_v = mk_var("zq",mk_fun_ty `:int^2^2` tya)
  and ls_tm = parse "{l | prime l /\\ ~(l IN sp)}"
  and cl_tm = parse ("\\l. chp (" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ ")")
  and th_tm = parse mlcm_s_th in
  REPEAT GEN_TAC THEN DISCH_THEN(fun hth ->
   let hs = CONJUNCTS hth in
   let rf = CONJUNCTS(MATCH_MP ML_T1_RING
              (end_itlist CONJ (map (fun i -> el i hs) (2--15)))) in
   REPEAT GEN_TAC THEN DISCH_THEN(fun pth ->
    let pts = CONJUNCTS pth in
    MAP_EVERY ASSUME_TAC [el 42 hs; el 6 pts; el 47 hs] THEN
    LABEL_TAC "prS" (el 3 hs) THEN LABEL_TAC "h44" (el 43 hs) THEN
    LABEL_TAC "pjhom" (el 6 rf) THEN
    SUBGOAL_THEN `!r. r IN INs ==> prime r` ASSUME_TAC THENL
     [X_GEN_TAC `r:num` THEN DISCH_TAC THEN mlxq_use "h44" [`r:num`] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `INs:num->bool` MGSP_NPRODUCT_PRIMES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `N DIV nproduct INs (\r. r) = N0 * nproduct INs (\r. r)`
    (LABEL_TAC "lev") THENL
     [MP_TAC(SPECL [`N0:num`; m] MLXQ_DIV_SQUARE) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [ap; hap; chp; fr; jf; cl_tm; ls_tm]
      (MP (SPECL mlct_vars ML_CUT_POSITIVE_LS) hth)) THEN
    USE_THEN "lev" SUBST1_TAC THEN
    ANTS_TAC THENL
     [MAP_EVERY (fun th -> CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC])
        (butlast pts) THEN
      X_CHOOSE_THEN z0 (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) (last pts) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeig")) THEN
      EXISTS_TAC z0 THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [DISCH_TAC THEN mlxq_use "h44" [`l:num`] THEN STRIP_TAC THEN
        UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
        USE_THEN "prS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `l EXP 2 divides N` THEN REWRITE_TAC[EXP_2] THEN
        CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC th_tm THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `gamma0_hecke_algebra N sp` THEN
        CONJ_TAC THENL [USE_THEN "pjhom" ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
        USE_THEN "prS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        mlxq_use "zeig" [`l:num`] THEN DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN zeta_v (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeq")))) THEN
    EXISTS_TAC zeta_v THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dcond")))) THEN
    USE_THEN "zeq" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "dcond" MP_TAC THEN
      MP_TAC(SPECL [`p:num`; `N0:num`; m; `INs:num->bool`]
        MLXQ_TW_UNITS_REDUCE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_ACCEPT_TAC MLXQ_REM_MUL_REDUCE;
      DISCH_THEN(ACCEPT_TAC o CONV_RULE(DEPTH_CONV BETA_CONV))])));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_positive_saved_interface;;
type_invention_error := ml_aut_cut_positive_saved_tie;;
