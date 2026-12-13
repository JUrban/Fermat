(* ========================================================================= *)
(* Modularity lifting: THE MINIMAL LEVEL OF A CHAIN OF INSERTED PRIMES on    *)
(* the side of the Hecke rings (the antecedents 43 to 61 of ML_RT_TOP_FLAT   *)
(* and 44 to 62 of ML_RT_TOP_ORD, the R = T theorems on universal            *)
(* deformation rings whose statements are terms of FLT/                      *)
(* ml_rt_chain_texts.ml, at the Hecke data of the automorphic side): the     *)
(* lemmas, the builder of the statement and the derivation.                  *)
(*                                                                           *)
(* THE CHAIN (FLT/ml_rt_chain_rungs.ml). Inserted primes qi 0, ..,           *)
(* qi (ni - 1); levels NI ix for ix <= ni with NI ni the minimal level; ONE  *)
(* set of primes Smin UNION {qi j | j < ni} for all indices; the DATA are,   *)
(* for every index, the objects of the level NI ix (the systems thI ix,      *)
(* tbI ix, a corner realization, a representation rT ix, a point piTI ix),   *)
(* the links of consecutive levels, and the system of the minimal level at   *)
(* the set Smin: tbI ni on all generators with the character thm of          *)
(* gamma0_hecke_algebra (NI ni) Smin. The Hecke rings, their structure and   *)
(* residue maps, the sets of Frobenius elements and the modules of the       *)
(* R = T theorems are lambda terms in the index.                             *)
(*                                                                           *)
(* THE STATEMENT that mljm_statement builds and mljm_min_prove derives from  *)
(* a Taylor-Wiles theorem: under the frame of the lift for a curve           *)
(* good at p and the DATA with NI ni = N0, the nineteen antecedents of       *)
(* ML_RT_TOP_FLAT on the index ni hold at the lambda terms: the Hecke ring   *)
(* of the minimal level is a complete noetherian local l-algebra with        *)
(* residue field k, finite free over l; its module is not zero and finite    *)
(* free over l; rT ni is adic, unramified outside Smin, reduces to r, has    *)
(* cyclotomic determinant, is flat at p and unipotent on inertia at the      *)
(* primes of Smin other than p; the traces at the Frobenius elements         *)
(* outside the set of primes generate the Hecke ring; the Taylor-Wiles       *)
(* antecedent; the type of the Hecke rings is infinite; and the same under   *)
(* the frame of the lift for a curve multiplicative at p. The theorems of    *)
(* the minimal level of the chains, with the Taylor-Wiles datum on rings of  *)
(* traces, are CHAIN3_MIN_FLAT and CHAIN3_MIN_ORD of FLT/                    *)
(* ml_rt_chain3_min.ml.                                                      *)
(* NO INPUT ON THE POINTS: neither the theorem on the corner at two sets of  *)
(* primes (MLJP_CORNER_SP) nor the Taylor-Wiles theorem asks a text on the   *)
(* points of the Hecke algebras of its levels.                               *)
(*                                                                           *)
(* HOW THE PROOFS GO. The ring clauses are ML_T1_RING at the level NI ni;    *)
(* the module clauses are clauses of the corner realization; the clauses of  *)
(* the representation are those of the DATA in the forms of                  *)
(* MLT1B_UNRAMIFIED_FORM and MLT1B_UNIPOTENT_FORM (the primes of NI ni are   *)
(* in Smin and divide it once: MLJR_LEVELS_FRAME at the index ni), the       *)
(* generation by traces is MLT1_RHO_TRACES_GENERATE. The Taylor-Wiles        *)
(* antecedent is the Taylor-Wiles theorem at N := NI ni, sp := Smin,         *)
(* thetabar := tbI ni and sp' := the set of the chain: its module of the     *)
(* level at the set Smin is carried to the module of the chain by the        *)
(* isomorphism psi of MLJP_CORNER_SP (FLT/ml_aut_cornersp.ml: the            *)
(* corner of one level does not depend on the set of primes), whose          *)
(* hypotheses at the inserted primes are clauses of the frame and of the     *)
(* system at Smin; the complex conjugation is QBAR_COMPLEX_CONJUGATION with  *)
(* the oddness of r. Under the frame of a curve multiplicative at p          *)
(* the two antecedents of that theorem on flatness at p of the residual      *)
(* representation (the flat module at the place of p, the flat tangent       *)
(* bound) are not hypotheses: they come from the Hecke data of the level ni  *)
(* (MLJM_RES_FLAT_TANGENT: rT ni is flat at p and reduces to r, and the      *)
(* point piTI ni carries rT ni to a lift of r over l with cyclotomic         *)
(* determinant; ML_LIFT_RES_FLAT and ML_LIFT_RES_TANGENT of FLT/             *)
(* ml_frame_lift_old.ml).                                                    *)
(*                                                                           *)
(* GENERALITY. The lemmas of Section 1 mention no level. The builder of the  *)
(* statement (mljm_statement) and the derivation (mljm_min_derive) take the  *)
(* rung theorem (for the letters and the clauses of a level), the number of  *)
(* clauses of its representations, the minimal level, the R = T theorem      *)
(* with its frame, the Taylor-Wiles theorem, the theorem on the corner at    *)
(* two sets, the facts on the minimal level and the facts of the family at   *)
(* p as arguments, so that the chain of the levels divisible by p exactly    *)
(* once (the Taylor-Wiles theorem and the R = T statement of that family)    *)
(* can use them with the arguments mljm_min_strict and mljm_strict_facts of  *)
(* Section 3.                                                                *)
(*                                                                           *)
(* The statements are built by code from the statements of the theorems      *)
(* they use; the derivation is by rules. No constant is defined. The file    *)
(* pins the numeral priorities after its needs lines and restores the        *)
(* interface at its end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)

(* Loading. The four needs lines stand in an order such that a fresh load    *)
(* of this file reads every file of its closure under the numeral            *)
(* priorities of a fresh load of the needs line that brings it (Library/     *)
(* agm.ml is read a second time by a file of the third line, as in a fresh   *)
(* load of that line). Each line is for theorems cited in the text (named    *)
(* at the line).                                                             *)

let ml_rt_chain_min_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* For the order of loading (the text cites no name of these files).         *)
needs "FLT/ml_aut_repchi_form.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_eigenspan_transport.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_repchi_untwist.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_repchi_strict.ml";;
needs "FLT/contduality.ml";;
needs "FLT/gslocalization.ml";;
needs "FLT/sunit_h3.ml";;
needs "FLT/gseuler.ml";;
needs "FLT/gstail.ml";;
needs "FLT/poitoutate.ml";;
needs "FLT/gsselmer.ml";;
needs "FLT/levelbounds.ml";;
needs "FLT/tamepowers.ml";;
needs "FLT/ordline.ml";;
needs "FLT/ml_rt_type.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/ml_aut_frobidem.ml";;
needs "FLT/ml_aut_t3_alg.ml";;
needs "FLT/ml_aut_t3_units.ml";;
needs "FLT/ml_aut_t3_free.ml";;
needs "FLT/ml_aut_t3_level0.ml";;
type_invention_error := false;;
(* The terms of a chain (mljr_rung_parts, mljr_lv_pairs, mljr_data,          *)
(* mljr_data_vars, mljr_lams, the texts of the frames), MLJR_LEVELS_FRAME,   *)
(* MLJR_SP_HEAD, mljr_min_flat, mljr_find; in its closure ML_RUNG_SQ_TSIDE,  *)
(* the tools mlrsqt_var, mlrsqt_from_pool, mlrsqt_mp, mlrsqt_spec,           *)
(* mlrsqt_use, mlrsqt_first_consequent, the terms of the letters of a level, *)
(* MLRSQT_ADIC_HOMOMORPHISM, MLRSQT_PLACES, MLRSQT_COEFF_FACTS,              *)
(* MLRSQT_KERNEL_IDEAL, MLRSQT_POINT_KERNEL (FLT/ml_aut_rungsq_tside         *)
(* .ml), ML_T1_RING, MLT1_RHO_TRACES_GENERATE (FLT/ml_aut_t1.ml),            *)
(* MLT1B_UNRAMIFIED_FORM, MLT1B_UNIPOTENT_FORM, MLT1B_POINT_CLAUSES (FLT/    *)
(* FLT/ml_aut_t1b.ml).                                                       *)
needs "FLT/ml_rt_chain_rungs.ml";;
type_invention_error := false;;
(* ML_LIFT_RES_FLAT, ML_LIFT_RES_TANGENT.                                    *)
needs "FLT/ml_frame_lift_old.ml";;
type_invention_error := false;;
(* MLJP_CORNER_SP.                                                           *)
needs "FLT/ml_aut_cornersp.ml";;

let ml_rt_chain_min_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The primes of the set of a chain outside Smin are inserted primes: they   *)
(* are primes other than p.                                                  *)
(* ------------------------------------------------------------------------- *)

let MLJM_INSERTED_OUTSIDE = prove
 (`!(Smin:num->bool) (qi:num->num) ni p.
        (!j. j < ni ==> prime (qi j) /\ ~(qi j = p) /\ ~(qi j IN Smin))
        ==> !q. q IN Smin UNION {qi j | j | j < ni} /\ ~(q IN Smin)
                ==> prime q /\ ~(q = p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A system of eigenvalues that has the traces of r at the Frobenius         *)
(* elements outside Smin (ia_theta_frob) has them at the inserted primes.    *)
(* ------------------------------------------------------------------------- *)

let MLJM_FROB_TRACE_INSERTED = prove
 (`!(qb:A ring) (r:(A->A)->K^2^2) (k:K ring) (Smin:num->bool)
    (tb:num+int->K) (qi:num->num) ni p.
        ia_theta_frob qb r k Smin tb /\
        (!j. j < ni ==> prime (qi j) /\ ~(qi j = p) /\ ~(qi j IN Smin))
        ==> !q v m f.
                q IN Smin UNION {qi j | j | j < ni} /\ ~(q IN Smin) /\
                valuation_lies_over qb (v,m) q /\
                is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                ==> ring_matrix_trace k (r f) = tb (INL q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ia_theta_frob] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime q` ASSUME_TAC THENL
   [UNDISCH_TAC `q IN Smin UNION {(qi:num->num) j | j | j < ni}` THEN
    ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The type of the elements of the local Hecke algebras is infinite: a type  *)
(* into which the natural numbers inject.                                    *)
(* ------------------------------------------------------------------------- *)

let MLJM_INFINITE_OF_INJECTION = prove
 (`!(f:A->B). (!x y. f x = f y ==> x = y) /\ INFINITE(:A) ==> INFINITE(:B)`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC INFINITE_SUPERSET THEN
  EXISTS_TAC `IMAGE (f:A->B) (:A)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP INFINITE_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[]);;

let MLJM_HECKE_TYPE_INFINITE = prove
 (`INFINITE(:((Z->int)->bool)#((Z->int)->bool)->bool)`,
  MATCH_MP_TAC(ISPEC
   `\n:num. {({(\z:Z. (&n:int))},({}:(Z->int)->bool))}`
   MLJM_INFINITE_OF_INJECTION) THEN
  REWRITE_TAC[num_INFINITE] THEN
  REWRITE_TAC[SET_RULE `!a b:A. {a} = {b} <=> a = b`; PAIR_EQ] THEN
  REWRITE_TAC[FUN_EQ_THM; INT_OF_NUM_EQ]);;

(* ========================================================================= *)
(* Section 3. The derivation, by rules, in the manner of FLT/                *)
(* ml_rt_chain_rungs.ml: every cited theorem is specialized at the letters   *)
(* of the level of the index ni by the names of its variables, and its       *)
(* antecedents are found, up to alpha, in a pool of theorems. The lambda     *)
(* terms of the statement go away by beta reduction: the last pools hold     *)
(* beta normal theorems and a term is looked up by its beta normal form.     *)
(* ========================================================================= *)

let mljm_beta_rule (th:thm) = CONV_RULE (REDEPTH_CONV BETA_CONV) th;;

let mljm_from_pool (pool:thm list) (tm:term) =
  let e = REDEPTH_CONV BETA_CONV tm in
  EQ_MP (SYM e) (mlrsqt_from_pool pool (rand(concl e)));;

let mljm_mp (pool:thm list) (th:thm) =
  MP th (mljm_from_pool pool (lhand(concl th)));;

(* tm = !vs. a ==> c from th = |- !vs. a' ==> c' (or |- !vs. c') with the    *)
(* conjuncts of a' among those of a and those of c among those of c'.        *)

let mljm_weaken (th:thm) (tm:term) =
  let avs,b = strip_forall tm in
  let a,c = dest_imp b in
  let th1 = SPECL avs th in
  let th2 =
    if is_imp(concl th1) then mlrsqt_mp (CONJUNCTS(ASSUME a)) th1 else th1 in
  let th3 = GENL avs (DISCH a (mlrsqt_from_pool (CONJUNCTS th2) c)) in
  if aconv (concl th3) tm then th3 else failwith "mljm_weaken";;

(* The theorem !vs. a ==> c1 /\ c2 of a pool whose first consequent          *)
(* !vs. a ==> c1 is tm.                                                      *)

let mljm_find_first (pool:thm list) (tm:term) =
  try find (fun th ->
        try aconv (concl(mlrsqt_first_consequent th)) tm
        with Failure _ -> false) pool
  with Failure _ -> failwith "mljm_find_first";;

(* One step of modus ponens inside a pool: the consequents of its            *)
(* implications whose antecedents are in it.                                 *)

let mljm_forward (pool:thm list) =
  mapfilter (fun th -> MP th (mljr_find pool (lhand(concl th))))
            (filter (is_imp o concl) pool);;

(* The theorems of a pool whose conclusion has the constant named s at its   *)
(* head.                                                                     *)

let mljm_headed (s:string) (pool:thm list) =
  filter (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = s
    with Failure _ -> false) pool;;

(* Three clauses of the theorems on the system at the set Smin, in the       *)
(* letters N, thetabar of a level: the ideals of the primes of Smin, the tie *)
(* of Smin to the level, the values of the system on the generators.         *)

let mljm_ideals_tm =
 `!q. prime q /\ q IN (Smin:num->bool)
      ==> ideal_generated
            (ring_of_integers (subfield_generated (qb:A ring) {}))
            {ring_of_num qb q} IN (Sp:(A->bool)->bool)`;;

let mljm_tie_tm =
 `!q. q IN (Smin:num->bool) /\ ~(q = p)
      ==> q divides N /\ ~(q EXP 2 divides N)`;;

let mljm_gens_tm =
 `!t. t IN cohcarrier_gens N (Smin:num->bool)
      ==> (thetabar:num+int->K) t IN ring_carrier (k:K ring)`;;

let mljm_values_tm =
 `!t. (thetabar:num+int->K) t IN ring_carrier (k:K ring)`;;

let mljm_places_tm =
 `!q. prime q
      ==> valuation_lies_over (qb:A ring)
            ((Vq:num->A->bool) q,(M:num->A->bool) q) q`;;

(* ------------------------------------------------------------------------- *)
(* For the family of the levels divisible by p exactly once (the minimal     *)
(* level N0 * p): the facts of MLJR_MIN_LEVEL_P on the minimal level from    *)
(* the frame (the argument minf of the derivation), and the two facts "p     *)
(* divides the level of the index ni" and "its square does not" (the         *)
(* argument xf: the pool holds the equation of the minimal level and its     *)
(* facts at the level of the index ni).                                      *)
(* ------------------------------------------------------------------------- *)

let mljm_min_strict (pool:thm list) =
  CONJUNCTS(mlrsqt_mp pool (BETA_RULE(ISPECL
    [`N0:num`; `p:num`; `Smin:num->bool`; mljr_unr] MLJR_MIN_LEVEL_P)));;

let mljm_strict_facts (bvs:term list) (names:(string*term) list)
                      (lvs:term->term) (pool:thm list) =
  let p = mlrsqt_var bvs "p" and nn = assoc "N" names in
  let eq = find (fun th -> is_eq(concl th) && lhand(concl th) = nn) pool in
  let n0 = rand(concl eq) in
  if not(is_binop `( * ):num->num->num` n0 && rand n0 = p)
  then failwith "mljm_strict_facts: the minimal level" else
  let dv = SUBS [SYM eq]
    (SPECL [lhand n0; p] (NUMBER_RULE `!a b:num. b divides a * b`)) in
  let sq = mlrsqt_from_pool pool
    (vsubst [nn,`N:num`] `!q. prime q ==> ~(q EXP 2 divides N)`) in
  [dv; mlrsqt_mp pool (SPEC p sq)];;

(* ------------------------------------------------------------------------- *)
(* THE DERIVATION of the minimal level of a chain. rung_th, nrho, n0 and the *)
(* parts of the statement as in mljm_statement; tw_th = the Taylor-Wiles     *)
(* theorem; cs_th = the theorem on the corner at two sets of primes;         *)
(* minf pool =                                                               *)
(* the facts on n0 (those of MLJR_MIN_LEVEL and whatever else the family     *)
(* knows of n0) from the conjuncts of the frame and of the DATA and the      *)
(* clause "the elements of Smin are primes"; xf bvs names lvs pool = further *)
(* facts of the family from the facts of the level (see mljm_res_flat).      *)
(* Result: the conjunction of the conclusions from the antecedents after the *)
(* binders and the antecedent as hypotheses (and what minf and xf assume).   *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain_min_saved_interface;;
type_invention_error := ml_rt_chain_min_saved_tie;;
