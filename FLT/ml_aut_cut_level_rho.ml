(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE REPRESENTATION OVER THE     *)
(* IMAGE RING OF THE CUT.                                                    *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cut_level.ml: the cut A of the          *)
(* module Mo of a corner realization, its image ring TA = quotient_ring Th J *)
(* (J the annihilator of A in the local Hecke algebra Th) with the map sA =  *)
(* ring_coset Th J and the residue map pTA = ring_quotient_lift Th J pT.     *)
(* For a representation rT of the Galois group of the rationals over Th the  *)
(* representation over TA is                                                 *)
(*          rA = \g. ring_matrix_map sA (rT g).                              *)
(*                                                                           *)
(* ML_CUT_LEVEL_RHO: on the hypotheses of the cut with a point, if rT has    *)
(* five clauses of the conclusion of ML_T1_RHO (FLT/ml_aut_t1.ml): it        *)
(* is adic for the kernel of pT, reduces to r, is unramified at the primes   *)
(* outside N p, has cyclotomic determinant and is unipotent on inertia at    *)
(* the primes that divide N exactly once other than p; and if a set fr of    *)
(* elements of the Galois group is such that the scalars and the traces of   *)
(* the rT g, g in fr, generate Th: then rA has the same five clauses over TA *)
(* with pTA, and the scalars and the traces of the rA g, g in fr, generate   *)
(* TA. The first, the second, the fourth and the last conclusion are the     *)
(* clauses 7, 9, 10 and 26 of the rung of line type (mlrlnt_rung_text of     *)
(* FLT/ml_aut_rungln_tside.ml) at the letters ThL := TA, hTL := \c. sA       *)
(* (hT c), pTL := pTA, rL := rA, FrL := fr; the third and the fifth are the  *)
(* antecedents of the passages MLRLNT_UNRAMIFIED_FORM and                    *)
(* MLT1B_UNIPOTENT_FORM to its clauses 8 and 12.                             *)
(*                                                                           *)
(* No clause at the residue characteristic p is pushed: over Th the theorem  *)
(* gives ordinary at p where p divides N, and the clause of the R = T        *)
(* theorems for these levels (strictly ordinary at p) holds over TA only.    *)
(*                                                                           *)
(* How the theorem is made: by rules from the conjunction of its hypotheses  *)
(* (the statement is computed, as the statements of                          *)
(* FLT/ml_aut_rungln_tside.ml are): sA is a ring epimorphism                 *)
(* (ML_CUT_RING), pTA (sA a) = pT a and pTA is a residue map (ML_CUT_LEVEL), *)
(* so sA maps the kernel of pT into the kernel of pTA (MLRLNT_IMAGE_KERNEL); *)
(* then GALOIS_REP_ADIC_BASE_CHANGE, MLRLNT_MATRIX_MAP_TIE,                  *)
(* GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE, GALOIS_REP_DET_CYCLOTOMIC_BASE_     *)
(* CHANGE, GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE and                *)
(* MLRLNT_TRACES_GENERATE_IMAGE. A check at the end compares four            *)
(* conclusions with the text of the rung.                                    *)
(*                                                                           *)
(* The file defines no constant, pins its numeral priorities after its needs *)
(* line and restores the interface at its end.                               *)
(* ========================================================================= *)

(* The file that this file needs.                                            *)
let ml_aut_cut_level_rho_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_level.ml";;

let ml_aut_cut_level_rho_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE HYPOTHESES ON THE REPRESENTATION OVER Th. Five clauses of the      *)
(* conclusion of ML_T1_RHO at its letters k := qb, kf := k, rbar := r, lam   *)
(* := p (the clauses 1, 2, 4, 5, 6 of its eight); a set fr of elements of    *)
(* the Galois group; the scalars and the traces of the rT g, g in fr,        *)
(* generate Th (the antecedent of MLRLNT_TRACES_GENERATE_IMAGE at the        *)
(* letters).                                                                 *)
(* ========================================================================= *)

let mlcw_qb = `qb:A ring`;;
let mlcw_r = `r:(A->A)->K^2^2`;;
let mlcw_fr = `fr:(A->A)->bool`;;

let mlcw_rt,mlcw_rho_hyps =
  let vs,bod = strip_forall(concl ML_T1_RHO) in
  let fv nm = find (fun v -> fst(dest_var v) = nm) vs in
  let ety nm = hd(snd(dest_type(type_of(fv nm)))) in
  let tyin = [`:A`,ety "k"; `:R`,ety "O"; `:K`,ety "kf"] in
  let fv' nm = inst tyin (fv nm) in
  let rT,rcl = dest_exists(inst tyin (rand bod)) in
  let cls = conjuncts(vsubst
    [mlcw_qb,fv' "k"; `O:R ring`,fv' "O"; `k:K ring`,fv' "kf";
     mlcw_r,fv' "rbar"; `p:num`,fv' "lam"] rcl) in
  if length cls <> 8 then failwith "mlcw: the conclusion of ML_T1_RHO"
  else rT,map (fun i -> el i cls) [0; 1; 3; 4; 5];;

(* The letters: Th, hT, pT, TA, sA, pTA.                                     *)
let mlcw_letters =
  let p = mlct_pparse in
  p mlcm_s_th,p mlcm_s_ht,p mlcv_s_pt,p mlci_s_ta,p mlci_s_sa,p mlcv_s_pta;;

let mlcw_gen_inst =
  let th,ht,_,ta,sa,_ = mlcw_letters in
  ISPECL [th; ta; sa; `O:R ring`; ht; mlcw_rt; mlcw_fr]
         MLRLNT_TRACES_GENERATE_IMAGE;;

let mlcw_vars = mlct_pvars @ [mlcw_qb; mlcw_r; mlcw_rt; mlcw_fr];;
let mlcw_hyps =
  mlct_phyps @ mlcw_rho_hyps @
  [mlcm_parse_ctx [mlcw_qb; mlcw_fr]
    "fr SUBSET group_carrier (galois_group (subfield_generated qb {},qb) I)";
   el 3 (conjuncts(lhand(concl mlcw_gen_inst)))];;
if not(length mlcw_hyps = 60 &&
       subtract (freesl mlcw_hyps) mlcw_vars = [])
then failwith "mlcw: the shape of the hypotheses" else ();;

(* ========================================================================= *)
(* 2. THE THEOREM, by rules from the conjunction of the hypotheses: 0 to 52  *)
(* the hypotheses of the cut with a point (0-46, 51, 52: those without a     *)
(* point; 2-15: those of ML_T1_RING), 53 to 57 the five clauses of rT, 58 fr *)
(* lies in the Galois group, 59 the generation of Th.                        *)
(* ========================================================================= *)

let ML_CUT_LEVEL_RHO =
  let th,ht,pt,ta,sa,pta = mlcw_letters in
  let hyp_tm = list_mk_conj mlcw_hyps in
  let hs = CONJUNCTS(ASSUME hyp_tm) in
  if length hs <> 60 then failwith "ML_CUT_LEVEL_RHO: the hypotheses" else
  let pick l = end_itlist CONJ (map (fun i -> el i hs) l) in
  let lv = CONJUNCTS(MP (SPECL mlct_pvars ML_CUT_LEVEL) (pick (0--52))) in
  let rg = CONJUNCTS(MP (SPECL mlct_vars ML_CUT_RING)
                        (pick ((0--46) @ [51; 52]))) in
  let t1 = CONJUNCTS(MATCH_MP ML_T1_RING (pick (2--15))) in
  let adic = el 53 hs and resid = el 54 hs and unram = el 55 hs
  and detc = el 56 hs and unip = el 57 hs and frsub = el 58 hs
  and gen = el 59 hs in
  let epi = el 4 rg and rma = el 0 lv and tie = el 19 lv
  and rmt = el 0 t1 and hth = el 1 t1 in
  (* sA is a homomorphism; rT maps into GL_2 (Th); the two kernels *)
  let sth = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM epi in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM adic in
  let gg = fst(dest_pair(rand(rator(concl hom)))) in
  let kid = MATCH_MP MLRSQT_KERNEL_IDEAL rmt
  and kid' = MATCH_MP MLRSQT_KERNEL_IDEAL rma in
  let kim = mlrlnt_subset_of_eq
    (MP (ISPECL [th; ta; `k:K ring`; sa; pt; pta] MLRLNT_IMAGE_KERNEL)
        (CONJ epi tie)) in
  (* |- !x. P x ==> Q x gives |- !x. P x ==> R x, with the same variable *)
  let under (th:thm) (rule:term->thm->thm->thm) =
    let x,b = dest_forall(concl th) in
    let ha = ASSUME(lhand b) in
    GEN x (DISCH (lhand b) (rule x ha (MP (SPEC x th) ha))) in
  (* adic; residual; unramified; determinant; unipotent *)
  let c_adic = MATCH_MP GALOIS_REP_ADIC_BASE_CHANGE
    (end_itlist CONJ [adic; sth; kid; kid'; kim]) in
  let c_res = under resid (fun f ha rf ->
    let m = MP (ISPECL [gg; th; mlcw_rt; f] MLRLNT_REP_MATRIX)
               (CONJ hom ha) in
    TRANS (MP (ISPECL [th; sa; pt; pta; mk_comb(mlcw_rt,f)]
                 MLRLNT_MATRIX_MAP_TIE) (CONJ tie m)) rf) in
  let c_unr = under unram (fun q _ uq ->
    MATCH_MP GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE (CONJ sth uq)) in
  let c_det = MATCH_MP GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE
    (end_itlist CONJ [sth; kim; hom; detc]) in
  let c_uni = under unip (fun q _ uq ->
    MATCH_MP GALOIS_REP_UNIPOTENT_ON_INERTIA_AT_BASE_CHANGE
      (end_itlist CONJ [sth; hom; uq])) in
  (* the traces generate TA *)
  let matfr =
    let gv = genvar `:A->A` in
    let asm = mk_comb(mk_comb(`(IN):(A->A)->((A->A)->bool)->bool`,gv),
                      mlcw_fr) in
    let gin = MP (SPEC gv (REWRITE_RULE[SUBSET] frsub)) (ASSUME asm) in
    GEN gv (DISCH asm
      (MP (ISPECL [gg; th; mlcw_rt; gv] MLRLNT_REP_MATRIX) (CONJ hom gin))) in
  let c_gen = MP mlcw_gen_inst (end_itlist CONJ [epi; hth; matfr; gen]) in
  GENL mlcw_vars (DISCH hyp_tm
    (end_itlist CONJ [c_adic; c_res; c_unr; c_det; c_uni; c_gen]));;

(* The first, the second, the fourth and the sixth conclusion are the        *)
(* entries 6, 8, 9, 25 (counted from 0) of the text of the rung of line type *)
(* at the letters ThL := TA, hTL := \c. sA (hT c), pTL := pTA, rL := rA,     *)
(* FrL := fr, after beta reduction.                                          *)
let mlcw_text_check =
  let _,_,_,ta,sa,pta = mlcw_letters in
  let gv = `g:A->A` in
  let hta = mlct_pparse mlcv_s_hta
  and ra = mk_abs(gv,list_mk_icomb "ring_matrix_map"
                       [sa; mk_comb(mlcw_rt,gv)]) in
  let tyz = hd(snd(dest_type(type_of ta))) in
  let pick = map (fun i -> el i mlrlnt_rung_text) [6; 8; 9; 25] in
  let body = inst [tyz,`:Z`; `:R`,`:L`] (list_mk_conj pick) in
  let fv = mlrsqt_var (frees body) in
  let at nm = mk_comb(fv nm,mlrlnt_jx) in
  let cl = conjuncts(vsubst [`O:R ring`,fv "l"] (subst
    [ta,at "ThL"; hta,at "hTL"; pta,at "pTL"; ra,at "rL"; mlcw_fr,at "FrL"]
    body)) in
  let cl' = map (fun c -> rand(concl(REDEPTH_CONV BETA_CONV c))) cl in
  let got = conjuncts(rand(snd(strip_forall(concl ML_CUT_LEVEL_RHO)))) in
  length got = 6 && hyp ML_CUT_LEVEL_RHO = [] &&
  forall2 aconv cl' (map (fun i -> el i got) [0; 1; 3; 5]);;
if not mlcw_text_check
then failwith "mlcw: the conclusions against the text of the rung" else ();;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_cut_level_rho_saved_interface;;
type_invention_error := ml_aut_cut_level_rho_saved_tie;;
