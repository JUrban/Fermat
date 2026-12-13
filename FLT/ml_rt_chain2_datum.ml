(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE DATUM OF ONE LEVEL THAT THE *)
(* RESIDUE CHARACTERISTIC DIVIDES EXACTLY ONCE.                              *)
(*                                                                           *)
(* STATEMENT.                                                                *)
(*  MLSD_RHO_DATUM_LEVEL   Let lam divide the level N exactly once. From the *)
(*    hypotheses in the form of MLJS_RHO_STRICT_LEVEL of FLT/                *)
(*    ml_rt_chain_strict.ml without its clause on the newforms of the points *)
(*    (the residual representation rbar over the residue field kf of O, odd  *)
(*    and absolutely irreducible, with the traces of the character theta of  *)
(*    the Hecke algebra of (N, sp) at the Frobenius elements outside sp)     *)
(*    there is a representation rT over the local Hecke algebra              *)
(*    with the first six clauses of the representation theorem: it is adic;  *)
(*    it reduces to rbar; it has the traces T_p and the determinants p at    *)
(*    the Frobenius elements outside sp; it is unramified outside N lam; its *)
(*    determinant is cyclotomic; it is unipotent on inertia at the primes    *)
(*    that divide N exactly once. No clause at lam is asserted.              *)
(*                                                                           *)
(* HOW THE PROOF GOES. As the proof of MLJS_RHO_STRICT_LEVEL: a complex      *)
(* conjugation and its determinant (QBAR_COMPLEX_CONJUGATION), the roots of  *)
(* unity (LTD_PRIME_POWER_ROOTS), lam in the kernel of the residue map       *)
(* (MLJD_RESIDUE_CHAR_NONUNIT), the inertia element (MLJD_INERTIA_AT_P), the *)
(* traces at the generators (MLT1_TTL); then MLJS_RHO_DATUM of FLT/          *)
(* ml_aut_rhostrict.ml, which needs no hypothesis on the newforms of the     *)
(* points and no input at lam; its two antecedents on the representations at *)
(* the points of the Hecke algebra are theorems (MG_ES0_OF_G1_LEVEL,         *)
(* MG_ES4_UNIPOTENT_ON_INERTIA_AT, taken by mlt1_point_from of FLT/          *)
(* ml_aut_t1.ml).                                                            *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_datum_saved_tie = !type_invention_error;;
(* MLJD_RESIDUE_CHAR_NONUNIT, MLJD_INERTIA_AT_P, mljd_var; in its closure    *)
(* MLT1_TTL (FLT/ml_aut_t1.ml). It stands first, so that every file of       *)
(* its closure is read as in its own load.                                   *)
type_invention_error := false;;
needs "FLT/ml_rt_chain_data.ml";;
(* MLJS_RHO_DATUM, the pieces mljs_rt, mljs_cl of the statements.            *)
type_invention_error := false;;
needs "FLT/ml_aut_rhostrict.ml";;
(* MG_ES0_OF_G1_LEVEL.                                                       *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;
(* MG_ES4_UNIPOTENT_ON_INERTIA_AT.                                           *)
type_invention_error := false;;
needs "FLT/mg_es4_unipotent.ml";;

let ml_rt_chain2_datum_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let mlsd_rho_datum_tm =
  let typed =
   `qbar_setting (k:Q ring) /\ prime lam /\ ~(lam = 2) /\
    residue_map (O:B ring,kf:K ring) pl /\ DVR O /\
    adically_complete O (ring_kernel (O,kf) pl) /\
    FINITE (ring_carrier kf) /\ ring_char O = 0 /\ ring_char kf = lam /\
    residual_galois_rep (subfield_generated k {},k) I kf
      (rbar:(Q->Q)->K^2^2) /\
    galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
      rbar /\
    galois_rep_odd (subfield_generated k {},k) I kf rbar /\
    ring_homomorphism (gamma0_hecke_algebra N sp,kf) theta /\
    FINITE sp /\ lam IN sp /\ (!q. prime q /\ q divides N ==> q IN sp) /\
    lam divides N /\ ~(lam EXP 2 divides N) /\
    (!q v m f.
        prime q /\ ~(q IN sp) /\ valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_trace kf (rbar f) =
            theta (heckerest N (hecke q 2)) /\
            ring_matrix_det kf (rbar f) = ring_of_num kf q)` in
  let hyps = conjuncts typed in
  let tm = mk_imp(list_mk_conj hyps,
    mk_exists(mljs_rt,list_mk_conj(mljs_cl (0--5)))) in
  list_mk_forall
   (map (mljd_var (frees tm))
        ["N"; "sp"; "k"; "O"; "kf"; "pl"; "theta"; "rbar"; "lam"],tm);;

let MLSD_RHO_DATUM_LEVEL = prove
 (mlsd_rho_datum_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let pool = CONJUNCTS th in
    MAP_EVERY (fun (pth,i) ->
        ASSUME_TAC (mlt1_point_from pth pool (el i mljd_rho_raw_ants)))
      [MG_ES0_OF_G1_LEVEL,26; MG_ES4_UNIPOTENT_ON_INERTIA_AT,28] THEN
    MAP_EVERY ASSUME_TAC pool THEN
    LABEL_TAC "tr" (last pool)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [QBAR_SETTING_ALGEBRAIC]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  (* a complex conjugation and its determinant *)
  MP_TAC(ISPEC `k:Q ring` QBAR_COMPLEX_CONJUGATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cj:Q->Q` (X_CHOOSE_THEN `ec:Q->complex`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix_det (kf:K ring) ((rbar:(Q->Q)->K^2^2) cj) =
    ring_neg kf (ring_1 kf)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_odd (subfield_generated k {},k) I (kf:K ring)
        (rbar:(Q->Q)->K^2^2)` THEN
    REWRITE_TAC[galois_rep_odd] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the roots of unity, lam in the kernel, the inertia element *)
  MP_TAC(ISPECL [`k:Q ring`; `lam:num`] LTD_PRIME_POWER_ROOTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `lam:num`]
    MLJD_RESIDUE_CHAR_NONUNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:Q ring`; `lam:num`] MLJD_INERTIA_AT_P) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the traces at the generators mlt1_ttl *)
  SUBGOAL_THEN
   `!p v m f.
        prime p /\ ~(p IN sp) /\ valuation_lies_over (k:Q ring) (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p f
        ==> ring_matrix_trace (kf:K ring) ((rbar:(Q->Q)->K^2^2) f) =
            (theta:((complex->complex)->complex->complex)->K)
              (mlt1_ttl N sp p) /\
            ring_matrix_det kf (rbar f) = ring_of_num kf p`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `mlt1_ttl N sp q = heckerest N (hecke q 2)` SUBST1_TAC THENL
     [MATCH_MP_TAC MLT1_TTL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "tr" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:Q->bool`; `m:Q->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE (mlt1_text_tyin (el 26 mljd_rho_raw_ants)) (ISPECL
   [`N:num`; `sp:num->bool`; `k:Q ring`; `O:B ring`; `kf:K ring`; `pl:B->K`;
    `theta:((complex->complex)->complex->complex)->K`;
    `rbar:(Q->Q)->K^2^2`; `lam:num`; `cj:Q->Q`]
   MLJS_RHO_DATUM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_datum_saved_interface;;
type_invention_error := ml_rt_chain2_datum_saved_tie;;
