(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE LEVEL OF A POINT OF THE     *)
(* IMAGE RING WHOSE REPRESENTATION IS UNIPOTENT AT THE INSERTED PRIMES (the  *)
(* strong tie).                                                              *)
(*                                                                           *)
(* The setting is the corner of the localized cohomology of Gamma_0(N) at a  *)
(* level with primes of line type and its image ring (Ti, sT, eI), as in     *)
(* FLT/ml_aut_cornermult_ln.ml; INs is a finite set of primes q = 1          *)
(* mod p with q^2 | N, m their product.                                      *)
(*                                                                           *)
(*   ML_XI_TIE_LEVEL  In the setting of the corner: for every point x of     *)
(*       the image ring over O and every adic representation rw over O that  *)
(*       reduces to rbar, has the traces x (T_l) and the determinants l at   *)
(*       the Frobenius elements outside sp, and trace 2, determinant 1 on    *)
(*       the inertia groups at the primes of INs, the newform of x has a     *)
(*       level that divides N DIV m.                                         *)
(*                                                                           *)
(* How the proof goes. The point x of the image ring is a member of the      *)
(* family of points of the local Hecke algebra (MLXT_POINT_IN_FAMILY), so it *)
(* has a nonzero eigenclass in the span of the corner over the field of      *)
(* fractions of its ring (ML_T1_CORNER_OCC_NONZERO). The positive lemma for  *)
(* the central element, ML_XI_POSITIVE_NZ_A of                               *)
(* FLT/ml_aut_xi_positive2.ml, then gives a class z <> 0 of                  *)
(* Hom(Gamma_H(N DIV m), Ap), H the units modulo N DIV m of order prime to p *)
(* modulo every prime of INs, with <d> T_l z = (value of the point at T_l) z *)
(* for the primes l outside sp and the unit classes d with d d l in H. By    *)
(* MLXT_TWISTED_CLASS_POINT of FLT/ml_aut_xi_tw.ml the system of x is        *)
(* that of a point of the Hecke algebra of Gamma_0(N DIV m) over O, and      *)
(* MLPT_POINT_NEWFORM at the level N DIV m gives the newform.                *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let ml_aut_xi_tie_saved_tie = !type_invention_error;;

(* The files that this file needs, in the order of a fresh load.             *)
type_invention_error := false;;
needs "FLT/ml_aut_xi_positive2.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_xi_tw.ml";;

let ml_aut_xi_tie_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The statement. Its variables and its 52 hypotheses (the corner of a level *)
(* with primes of line type, the set INs, the image ring (Ti, sT, eI) and    *)
(* its point piTi) are those of the statement of ML_XI_POSITIVE_NZ_A; then   *)
(* three clauses on the residual representation rbar; then, for a point x of *)
(* the image ring over O and a representation rw over O: x is a point, rw is *)
(* adic and reduces to rbar, has trace 2 and determinant 1 on the inertia    *)
(* groups at the primes of INs and trace x (T_l), determinant l at the       *)
(* Frobenius elements outside sp. The conclusion is the clause on the        *)
(* newform of piTi (hypothesis 51) with x for piTi and N DIV m for N,        *)
(* without the clause that its level is prime to m.                          *)
(* ------------------------------------------------------------------------- *)

let mlxt_pos_vars,mlxt_pos_hyps =
  let vs,bod = strip_forall(concl ML_XI_POSITIVE_NZ_A) in
  let a = conjuncts(lhand bod) in
  if length vs = 23 && length a = 52 then vs,a
  else failwith "mlxt: the shape of ML_XI_POSITIVE_NZ_A";;
let mlxt_v = mlcl_var mlxt_pos_vars;;
let mlxt_xv = mk_var("x",type_of(mlxt_v "piTi"));;
let mlxt_rw = mk_var("rw",mk_fun_ty `:(A->A)`
  (mk_type("cart",[mk_type("cart",[mlcl_tyo; `:2`]); `:2`])));;
let mlxt_rb =
 [`residual_galois_rep (subfield_generated (qb:A ring) {},qb) I (k:K ring)
     (rbar:(A->A)->K^2^2)`;
  `galois_rep_absolutely_irreducible (subfield_generated (qb:A ring) {},qb) I
     (k:K ring) (rbar:(A->A)->K^2^2)`;
  `!q v m f. prime q /\ ~(q divides N) /\ ~(q IN sp) /\
             valuation_lies_over (qb:A ring) (v,m) q /\
             is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
             ==> ring_matrix_trace (k:K ring) ((rbar:(A->A)->K^2^2) f) =
                 (theta:((complex->complex)->complex->complex)->K)
                   (heckerest N (hecke q 2)) /\
                 ring_matrix_det k (rbar f) = ring_of_num k q`];;
let mlxt_newp_parts =
  let vs,bod = strip_exists(el 51 mlxt_pos_hyps) in
  let cs = conjuncts bod in
  if length vs = 3 && length cs = 7 then vs,cs
  else failwith "mlxt: the clause on the newform";;
let mlxt_m = rand(rand(el 1 (snd mlxt_newp_parts)));;
let mlxt_lev = mk_binop `DIV` (mlxt_v "N") mlxt_m;;

let mlxt_tie_tm =
  let xv = mlxt_xv and rw = mlxt_rw in
  let sub = vsubst [xv,mlxt_v "piTi"] in
  let pt = map sub [el 48 mlxt_pos_hyps; el 49 mlxt_pos_hyps] in
  let tpl = vsubst [mlxt_v "O",`O:R ring`; mlxt_v "k",`k:K ring`;
                    mlxt_v "pl",`pl:R->K`; mlxt_v "sp",`sp:num->bool`;
                    rw,`rw:(A->A)->R^2^2`; mlxt_v "INs",`INs:num->bool`]
   (list_mk_conj
    [`galois_rep_adic (subfield_generated (qb:A ring) {},qb) I (O:R ring)
        (ring_kernel (O,(k:K ring)) (pl:R->K)) (rw:(A->A)->R^2^2)`;
     `!s. s IN group_carrier
               (galois_group (subfield_generated (qb:A ring) {},qb) I)
          ==> ring_matrix_map (pl:R->K) ((rw:(A->A)->R^2^2) s) =
              (rbar:(A->A)->K^2^2) s`;
     `!q v m s. q IN (INs:num->bool) /\
                valuation_lies_over (qb:A ring) (v,m) q /\
                s IN group_carrier
                      (inertia_group (subfield_generated qb {},qb) I
                         (subring_generated qb v) m)
                ==> ring_matrix_trace (O:R ring) ((rw:(A->A)->R^2^2) s) =
                    ring_of_num O 2 /\
                    ring_matrix_det O (rw s) = ring_1 O`]) in
  let vs3,cs = mlxt_newp_parts in
  let lv,lb = dest_forall(el 6 cs) in
  let xrhs = vsubst [`l:num`,lv] (sub(rand(rand lb))) in
  let ov = mlxt_v "O" in
  let tr = list_mk_forall([`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`],
    mk_imp(list_mk_conj
     [`prime l`;
      mk_neg(mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,`l:num`),
                     mlxt_v "sp"));
      `valuation_lies_over (qb:A ring) (v,m) l /\
       is_frobenius_at (subfield_generated qb {},qb) I (v,m) l f`],
     mk_conj(mk_eq(list_mk_icomb "ring_matrix_trace"
                     [ov; mk_comb(rw,`f:A->A`)],xrhs),
             mk_eq(list_mk_icomb "ring_matrix_det"
                     [ov; mk_comb(rw,`f:A->A`)],
                   list_mk_icomb "ring_of_num" [ov; `l:num`])))) in
  let con = list_mk_exists(vs3,list_mk_conj
    (mk_comb(rator(el 0 cs),mlxt_lev) ::
     [el 2 cs; el 3 cs; el 4 cs; el 5 cs; sub(el 6 cs)])) in
  list_mk_forall(`qb:A ring` :: mlxt_pos_vars @ [`rbar:(A->A)->K^2^2`],
    mk_imp(list_mk_conj(`qbar_setting (qb:A ring)` :: mlxt_pos_hyps @ mlxt_rb),
      list_mk_forall([xv; rw],
        mk_imp(list_mk_conj(pt @ conjuncts tpl @ [tr]),con))));;

(* The type PT of the points of the trace rings: the sequences of elements   *)
(* of O inject into PT (MLXT_NUM_FUN_INJECTION).                             *)

let mlxt_pt_inst =
  [mk_fun_ty `:int^2^2` mlcl_tyo,`:U`; `:num+int`,`:V`; mlcl_tyo,`:R`];;
let mlxt_pt_ty =
  let ety = type_of(fst(dest_exists(concl MLXT_NUM_FUN_INJECTION))) in
  type_subst mlxt_pt_inst (snd(dest_fun_ty ety));;
let mlxt_inj = INST_TYPE mlxt_pt_inst MLXT_NUM_FUN_INJECTION;;
let mlxt_lab_pos =
  mlcl_lab_core @
  ["fins"; "insc"; "sepi"; "sker"; "seI"; "blk"; "pthom"; "ptstr"; "ann";
   "newp"];;
let mlxt_s_m = "(nproduct INs (\\q. q))";;
let mlxt_s_pjtl = "(" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ ")";;
let mlxt_s_frac =
  ["fraction_ring (pa i)";
   "ring_fractionate (pa i) {a | ring_regular (pa i) a}"];;

(* The setting; the points of the local algebra ("pts"); the points of the   *)
(* image ring ("q0" to "q3", "qfac"); the image ring is finite over O.       *)

let mlxt_t_tac_1 : tactic =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLHK_LABELS (["qs"] @ mlxt_lab_pos @ ["rb1"; "rb2"; "rb3"])) THEN
  MAP_EVERY X_GEN_TAC [mlxt_xv; mlxt_rw] THEN
  DISCH_THEN(MLHK_LABELS ["xh"; "xs"; "rwa"; "rwr"; "rwi"; "rwf"]) THEN
  MLHK_CORNER_SETUP_TAC THEN
  USE_THEN "sepi"
   (LABEL_TAC "shom" o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "dvro" (fun th ->
    LABEL_TAC "domo" (MATCH_MP PID_IMP_INTEGRAL_DOMAIN
      (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th)))) THEN
  MLCM_CTX_TAC ["O"; "k"; "pl"; "N"; "sp"; "theta"] (fun ts ->
    MP_TAC(ISPECL ts GAMMA0_HECKE_LOCAL_ALGEBRA_POINTS)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlhk_np (X_CHOOSE_THEN mlhk_pa
   (X_CHOOSE_THEN mlhk_ha (X_CHOOSE_THEN mlhk_chi (fun th ->
      LABEL_TAC "pts" th THEN
      MLHK_LABELS ["pts1"; "pts2"; "pts3"] th))))) THEN
  MLCM_CTX_TAC ["np"; "pa"; "ha"; "chi"; "Ti"; "sT"] (fun ts ->
    MP_TAC(SPECL (mlcm_v17 @ ts) MLCL_IMAGE_POINTS)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `f:num->num`
   (X_CHOOSE_THEN mlcl_chq
     (MLCM_LABELS ["q0"; "q1"; "q2"; "q3"; "qfac"])))) THEN
  MLCM_CTX_TAC ["LT"; "Ti"; "sT"; "eI"] (fun ts ->
    MP_TAC(SPECL (mlcm_v17 @ ts) MLCL_IMAGE_RING_FACTS)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "ialg" (el 0 cs) THEN LABEL_TAC "ifin" (el 1 cs));;

(* x is the member m1 of the family of points of the image ring ("xfam");    *)
(* the point i = f m1 of the local algebra kills the annihilator of the      *)
(* module ("occ"); so it has a nonzero eigenclass in the span of the corner  *)
(* over its field of fractions ("nz"), and the positive lemma gives the      *)
(* class z ("zin", "znz", "zeq").                                            *)

let mlxt_t_tac_2 : tactic =
  MLCM_CTX_TAC
   ["O"; "Ti"; mlcl_s_hti; "x"; "n1"; "\\m:num. pa (f m)";
    "\\m:num. ha (f m)"; "chq"]
   (fun ts -> MP_TAC(REWRITE_RULE[] (ISPECL ts MLXT_POINT_IN_FAMILY))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ifin"
       (ACCEPT_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION);
      USE_THEN "domo" ACCEPT_TAC;
      USE_THEN "xh" ACCEPT_TAC;
      USE_THEN "xs" ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MLXT_AT "q1" [`i:num`] (fun th -> REWRITE_TAC[th]) THEN
      MLXT_AT "q1" [`i:num`] (MP_TAC o CONJUNCT1) THEN REWRITE_TAC[DVR] THEN
      MESON_TAC[PID_IMP_INTEGRAL_DOMAIN];
      USE_THEN "q2" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "m1n") (LABEL_TAC "xfam"))) THEN
  MLXT_AT "q0" [`m1:num`]
   (CONJUNCTS_THEN2 (LABEL_TAC "ilt") (LABEL_TAC "occ")) THEN
  ABBREV_TAC `i = (f:num->num) m1` THEN
  MLXT_AT "pts1" [`i:num`] (MLHK_LABELS mlhk_lab_point) THEN
  USE_THEN "dvrA" (fun th ->
    LABEL_TAC "domi" (MATCH_MP PID_IMP_INTEGRAL_DOMAIN
      (CONJUNCT1(GEN_REWRITE_RULE I [DVR] th)))) THEN
  MLCM_CTX_TAC
   ["field_of_fractions (pa i,fraction_ring (pa i)) \
     (ring_fractionate (pa i) {a | ring_regular (pa i) a})"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "frac")) THENL
   [REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    USE_THEN "domi" ACCEPT_TAC;
    ALL_TAC] THEN
  MLCM_CTX_TAC (["np"; "pa"; "ha"; "chi"; "i"] @ mlxt_s_frac)
   (fun ts -> MP_TAC(ISPECL (mlcm_v17 @ ts) ML_T1_CORNER_OCC_NONZERO)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "nz")] THEN
  MLCM_CTX_TAC (["pa i"; "ha i"; "chi i"] @ mlxt_s_frac) (fun ts ->
    MLRK_USE mlxt_lab_pos (fun ths ->
      MP_TAC(ISPECL ts (MP (SPECL mlxt_pos_vars ML_XI_POSITIVE_NZ_A)
                           (end_itlist CONJ ths))))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "z" (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "zin" (el 0 cs) THEN LABEL_TAC "znz" (el 1 cs) THEN
    LABEL_TAC "zeq" (el 2 cs)));;

(* The level N DIV m ("mdn", "lev0", "levd", "levv"); the point i at a T_l   *)
(* is ha i of the value of x ("chx"); MLXT_TWISTED_CLASS_POINT gives a point *)
(* y of the Hecke algebra of level N DIV m with the values of x ("yh",       *)
(* "yv"); its newform (MLPT_POINT_NEWFORM).                                  *)

let mlxt_t_tac_3 : tactic =
  MP_TAC(SPECL [mlxt_v "N"; mlxt_v "INs"] MLXT_NPRODUCT_LEVEL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "n0" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "fins" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MLXT_AT "insc" [`q:num`] STRIP_ASSUME_TAC THEN
    MLXT_AT "lv1" [`q:num`] STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "mdn" (el 0 cs) THEN LABEL_TAC "lev0" (el 1 cs) THEN
    LABEL_TAC "levd" (el 2 cs) THEN LABEL_TAC "levv" (el 3 cs)) THEN
  MLCM_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> chi i " ^ mlxt_s_pjtl ^
    " = ha i (x (sT " ^ mlxt_s_pjtl ^ "))"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "chx")) THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MLXT_AT "pjin" [`l:num`] ASSUME_TAC THEN
    MLCM_CTX_TAC [mlxt_s_pjtl] (fun ts ->
      USE_THEN "qfac" (MP_TAC o SPECL [`m1:num`; hd ts])) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "xfam" MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    MLCM_CTX_TAC [mlcm_s_th] (fun ts -> EXISTS_TAC (hd ts)) THEN
    CONJ_TAC THENL [USE_THEN "shom" ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MLCM_CTX_TAC
   ["qb"; "O"; "k"; "pl"; "p"; "N DIV " ^ mlxt_s_m; "sp"; "INs"; "pa i";
    "ha i"; "\\l. x (sT " ^ mlxt_s_pjtl ^ ")"; "z"; "rw"; "rbar"]
   (fun ts ->
    let ith = REWRITE_RULE[]
     (ISPECL ts (INST_TYPE [mlxt_pt_ty,`:Q`] MLXT_TWISTED_CLASS_POINT)) in
    let a = conjuncts(lhand(concl ith)) in
    ASSUME_TAC mlxt_inj THEN
    SUBGOAL_THEN (el 9 a) ASSUME_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      USE_THEN "primes" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "levd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN (el 11 a) ASSUME_TAC THENL
     [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      MLXT_AT "insc" [`v:num`] STRIP_ASSUME_TAC THEN
      MLXT_AT "lv1" [`v:num`] STRIP_ASSUME_TAC THEN
      MLXT_AT "levv" [`v:num`] STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 18 a) ASSUME_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC (mlxt_v "Ti") THEN
      CONJ_TAC THENL [USE_THEN "xh" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      MLCM_CTX_TAC [mlcm_s_th] (fun ts -> EXISTS_TAC (hd ts)) THEN
      CONJ_TAC THENL [USE_THEN "shom" ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "pjin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 21 a) ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
      MLXT_AT "chx" [`l:num`] (SUBST1_TAC o SYM) THEN
      USE_THEN "zeq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC ith) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(MLRK_X_CHOOSE_THEN "y"
   (CONJUNCTS_THEN2 (LABEL_TAC "yh") (LABEL_TAC "yv"))) THEN
  MLCM_CTX_TAC ["N DIV " ^ mlxt_s_m; "sp"; "O"; "y"] (fun ts ->
    MP_TAC(ISPECL ts MLPT_POINT_NEWFORM)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M0:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f0:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN MLRK_X_GEN_TAC "e0" THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "ev" (last cs)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  MLXT_AT "ev" [`l:num`] SUBST1_TAC THEN
  MLXT_AT "yv" [`l:num`] ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* THE LEVEL OF A POINT OF THE IMAGE RING. In the setting of the corner of a *)
(* level N with primes of line type, with the image ring (Ti, sT, eI) and    *)
(* the set INs of primes q = 1 mod p whose squares divide N, m their         *)
(* product: for every point x of Ti over O and every adic representation rw  *)
(* over O that reduces to rbar, has trace x (T_l) and determinant l at the   *)
(* Frobenius elements outside sp, and trace 2 and determinant 1 on the       *)
(* inertia groups at the primes of INs, there is a newform f0 of a level M0  *)
(* that divides N DIV m, with an embedding e0 of its ring of coefficients    *)
(* into O that takes a_l(f0) to x (T_l) for the primes l outside sp.         *)
(* ------------------------------------------------------------------------- *)

let ML_XI_TIE_LEVEL = prove
 (mlxt_tie_tm,
  mlxt_t_tac_1 THEN mlxt_t_tac_2 THEN mlxt_t_tac_3);;

the_interface := ml_aut_xi_tie_saved_interface;;
type_invention_error := ml_aut_xi_tie_saved_tie;;
