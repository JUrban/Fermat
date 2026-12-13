(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE DATA OF THE   *)
(* STRICT CHAIN on the side of the Hecke rings, for a curve that is          *)
(* multiplicative at p and not residually modular of any SQUAREFREE level    *)
(* prime to p. First part: the statement of the data and the newform of the  *)
(* minimal level.                                                            *)
(*                                                                           *)
(* THE TWO CHAINS. The minimal level is N0 * p. First chain: primes qi j, 1  *)
(* modulo p, inserted with their squares, levels NI kk (kk <= ni, NI ni = N0 *)
(* * p, NI kk = NI (SUC kk) * qi kk EXP 2). Second chain, above the top NI 0 *)
(* of the first: primes tl j, not 1 modulo p, inserted once, levels NL jx    *)
(* (jx <= nl, NL nl = NI 0, NL jx = NL (SUC jx) * tl jx). Every level        *)
(* carries the module of its corner realization, cut by the operator of the  *)
(* central element (FLT/ml_aut_cut.ml); the hypotheses of the cut on         *)
(* one level are its front with a point (FLT/ml_aut_cut_level_rho.ml).       *)
(*                                                                           *)
(* STATEMENTS.                                                               *)
(*  mlsd_data_stm          the statement of the data of the two chains, as a *)
(*                         term: under the frame of the lift there are, for  *)
(*                         every level of both chains, the letters of the    *)
(*                         front of the cut with its hypotheses, the datum   *)
(*                         of the representation over the local Hecke        *)
(*                         algebra, the clauses that tie consecutive levels, *)
(*                         the lines over the rings of the cuts, the system  *)
(*                         of the minimal level, and the junction of the two *)
(*                         chains as equations of letters.                   *)
(*  MLSD_BASE_NEWFORM      the newform of the eigenform of the frame has     *)
(*                         level exactly N0 * p.                             *)
(*                                                                           *)
(* HOW THE PROOF GOES. MLSD_BASE_NEWFORM is the proof of MLJS_BASE_NEWFORM   *)
(* of FLT/ml_rt_chain_strict.ml: the level M1 of the newform divides N0      *)
(* * p and holds the primes of N0, where r is ramified; p divides M1, since  *)
(* a newform of a level prime to p that divides the squarefree level N0 * p  *)
(* cannot carry the system of the curve (ML_T1_NOLOW_OF_RM_SQF, the          *)
(* statement on squarefree levels, at the coefficient ring as a point of     *)
(* itself).                                                                  *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

(* Loading. The first line brings the strict chain of the first ladder: the  *)
(* frame texts (mljr_curve_mult, mljr_link, mljr_smin, mljr_ring, mljt_      *)
(* names), the texts of a chain (mljd_nf_hyp, mljd_es0b, mljt_base_concl,    *)
(* mljt_base_labels), mljs_cls, MLJD_POINT_RESIDUAL,                         *)
(* ML_T1_LEVEL_L3_AT_P and the tools mlrsqt_var, mljd_var, mljd_in_letters,  *)
(* MLJD_LABELS_TAC, MLJD_INPUT_AT_TAC, MLJT_POINT_L_TAC. It stands first, so *)
(* that every file of its closure is read as in its own load.                *)

let ml_rt_chain2_strict_data_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain_strict.ml";;
(* MLSD_RHO_DATUM_LEVEL: the datum of one level that p divides exactly once  *)
(* (a representation over the local Hecke algebra with the first six clauses *)
(* of the representation theorem); its six conclusions are clauses of a      *)
(* level.                                                                    *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_datum.ml";;
(* The cut: the variables and hypotheses of its front (mlct_pparse,          *)
(* mlcw_vars, mlcw_hyps) and the texts of its letters.                       *)
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_cut_level_rho.ml";;
(* Two files of the closure of the next line, for the order of loading only. *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_rt_line_bound.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
(* For the order of loading only (the text cites no name of this file): the  *)
(* files of its closure are read here.                                       *)
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_rt_numcrit_le.ml";;
(* The chains with two kinds of rungs for a curve good at p: the clauses of  *)
(* the two chains (mlc2_chain_clauses).                                      *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_rungs.ml";;
(* ML_T1_NOLOW_OF_RM_SQF: no newform of a level prime to p that divides a    *)
(* squarefree level carries the system of the curve.                         *)
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_rhostrict_cut.ml";;
(* ml_rt_top2_strict_text: the statement of the R = T theorem ML_RT_TOP2_    *)
(* STRICT on universal deformation rings; its antecedents 1 to 43 and 64 to  *)
(* 67 are in the frame.                                                      *)
type_invention_error := false;;
needs "FLT/ml_rt_chain2_texts.ml";;

let ml_rt_chain2_strict_data_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* A theorem by a tactic that may use theorems with hypotheses: the result   *)
(* carries them.                                                             *)

let mlsd_prove ((t:term),(tac:tactic)) : thm =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else EQ_MP (ALPHA t' t) th;;

(* ========================================================================= *)
(* Section 1. The sets of the terms of a finite sequence from an index       *)
(* on.                                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The set of the terms from the index i on is the term at i and the set of  *)
(* the terms from SUC i on; from the last index on it is empty.              *)
(* ------------------------------------------------------------------------- *)

let MLSD_INSERTED_STEP = prove
 (`!(qi:num->num) ni i.
        i < ni
        ==> {qi j | j | i <= j /\ j < ni} =
            qi i INSERT {qi j | j | SUC i <= j /\ j < ni}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN X_GEN_TAC `q:num` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `j:num = i` THENL
     [DISJ1_TAC THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `i:num <= j` THEN UNDISCH_TAC `~(j:num = i)` THEN
      ARITH_TAC];
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THENL
     [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[LE_REFL];
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `SUC i <= j` THEN ARITH_TAC]]);;

let MLSD_INSERTED_EMPTY = prove
 (`!(qi:num->num) ni. {qi j | j | ni <= j /\ j < ni} = {}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; NOT_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `~a ==> ~(a /\ b)`) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same with one more element p in front (the primes of line type of the *)
(* levels of a chain of primes inserted once above a level that p divides    *)
(* exactly once).                                                            *)
(* ------------------------------------------------------------------------- *)

let MLSD_LINE_SET_TOP = prove
 (`!(tl:num->num) nl (p:num).
        p INSERT {tl j | j | nl <= j /\ j < nl} = {p}`,
  REWRITE_TAC[MLSD_INSERTED_EMPTY]);;


(* ========================================================================= *)
(* Section 2. THE TERMS: the letters of the two chains, the clauses of one   *)
(* level and of one rung, the data, the frame, the texts on the points and   *)
(* the statement of the data of the two chains.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The letters of one level: the 25 variables of the front of the cut with a *)
(* point (N sp O k pl theta thetabar l0 p eT bT n es ms i0 pik e LT INs Ti   *)
(* sT eI piTi N0 bs) and qb, r, rT, fr. The image ring Ti of the module of a *)
(* level is a ring of cosets of the local Hecke algebra: its type Z is       *)
(* instantiated to the type of the elements of the ring TA of the cut.       *)
(* ------------------------------------------------------------------------- *)

let mlsd_fv = mlrsqt_var mlcw_vars;;
let mlsd_ta = mlct_pparse mlci_s_ta and mlsd_sa = mlct_pparse mlci_s_sa
and mlsd_pta = mlct_pparse mlcv_s_pta and mlsd_ag = mlct_pparse mlci_s_ag;;
let mlsd_tyz = hd(snd(dest_type(type_of mlsd_ta)))
and mlsd_tyx = hd(snd(dest_type(type_of mlsd_ag)));;
let mlsd_z = inst [mlsd_tyz,`:Z`];;

(* The letters that depend on the level, and their names as functions of the *)
(* index in the chain of the primes inserted with their squares (index kk <= *)
(* ni) and in the chain of the primes inserted once (index jx <= nl).        *)

let mlsd_lev_vars =
  map (mlsd_z o mlsd_fv)
      ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e";
       "Ti"; "sT"; "eI"; "piTi"] @ [mlcw_rt];;
let mlsd_fn (s:string) (v:term) = mk_var(s,mk_fun_ty `:num` (type_of v));;
let mlsd_ins_letters =
  map2 mlsd_fn
    ["thI"; "tbI"; "eHI"; "bHI"; "cnI"; "esI"; "msI"; "i0I"; "pikI"; "eeI";
     "TiI"; "sTI"; "eII"; "piI"; "rHI"] mlsd_lev_vars
and mlsd_ln_letters =
  map2 mlsd_fn
    ["thL"; "tbL"; "eHL"; "bHL"; "cnL"; "esL"; "msL"; "i0L"; "pikL"; "eeL";
     "TiL"; "sTL"; "eIL"; "piL"; "rHL"] mlsd_lev_vars;;
let mlsd_NI = `NI:num->num` and mlsd_NL = `NL:num->num`
and mlsd_NZ = `NZ:num->num`;;
let mlsd_kk = mlrsqt_kk and mlsd_jx = mlrlnt_jx;;

(* ONE set of primes for the Hecke algebras of all levels; the inserted      *)
(* primes of the level of index ix of the first chain; the primes of line    *)
(* type of the level of index ix of the second chain; the minimal level; the *)
(* Frobenius elements at the primes outside the set.                         *)

let mlsd_sp2 =
 `((Smin:num->bool) UNION {(qi:num->num) j | j | j < ni}) UNION
  {(tl:num->num) j | j | j < nl}`;;
let mlsd_ins_at (ix:term) =
  vsubst [ix,`ix:num`] `{(qi:num->num) j | j | ix <= j /\ j < ni}`;;
let mlsd_lt_at (ix:term) =
  vsubst [ix,`ix:num`]
   `(p:num) INSERT {(tl:num->num) j | j | ix <= j /\ j < nl}`;;
let mlsd_n0p = `(N0:num) * p`;;
let mlsd_frob = vsubst [mlsd_sp2,`sp:num->bool`] mlrsqt_frobset;;

(* A term in the letters of one level, at the level of index ix of the first *)
(* chain (level NI ix, LT = {p}, INs = the qi j with ix <= j, the front's N0 *)
(* = N0 * p) and of the second chain (level NL ix, LT = p and the tl j with  *)
(* ix <= j, INs = all the qi j, the front's N0 = NZ ix).                     *)

let mlsd_at_ins (ix:term) =
  let at f = mk_comb(f,ix) in
  vsubst ([ix,`ix:num`; at mlsd_NI,mlsd_fv "N"; mlsd_sp2,mlsd_fv "sp";
           `{p:num}`,mlsd_fv "LT"; mlsd_ins_at ix,mlsd_fv "INs";
           mlsd_n0p,mlsd_fv "N0"; mlsd_frob,mlcw_fr] @
          map2 (fun f v -> at f,v) mlsd_ins_letters mlsd_lev_vars);;
let mlsd_at_ln (ix:term) =
  let at f = mk_comb(f,ix) in
  vsubst ([ix,`ix:num`; at mlsd_NL,mlsd_fv "N"; mlsd_sp2,mlsd_fv "sp";
           mlsd_lt_at ix,mlsd_fv "LT"; mlsd_ins_at `0`,mlsd_fv "INs";
           at mlsd_NZ,mlsd_fv "N0"; mlsd_frob,mlcw_fr] @
          map2 (fun f v -> at f,v) mlsd_ln_letters mlsd_lev_vars);;

(* A term of a rung: the unprimed letters are those of the lower level       *)
(* (index SUC ix), the primed ones those of the upper level (index ix), Nu   *)
(* is the upper level.                                                       *)

let mlsd_prime (v:term) = let n,ty = dest_var v in mk_var(n ^ "'",ty);;
let mlsd_nu = `Nu:num`;;
let mlsd_up =
  vsubst ((mlsd_nu,mlsd_fv "N") ::
          map (fun v -> mlsd_prime v,v) mlsd_lev_vars);;
let mlsd_rung (lev:term) (letters:term list) (at_lev:term->term->term)
              (ix:term) (tm:term) =
  let at f = mk_comb(f,ix) in
  at_lev (mk_comb(`SUC`,ix))
   (vsubst ([ix,`ix:num`; at lev,mlsd_nu] @
            map2 (fun f v -> at f,mlsd_prime v) letters mlsd_lev_vars) tm);;
let mlsd_rung_ins = mlsd_rung mlsd_NI mlsd_ins_letters mlsd_at_ins
and mlsd_rung_ln = mlsd_rung mlsd_NL mlsd_ln_letters mlsd_at_ln;;

(* ------------------------------------------------------------------------- *)
(* THE CLAUSES OF ONE LEVEL (65). The 53 hypotheses of the front of the cut  *)
(* with a point; the six clauses of the datum rT over the local Hecke        *)
(* algebra (adic; it reduces to r; the traces and determinants at the        *)
(* Frobenius elements outside sp; unramified outside N and p; cyclotomic     *)
(* determinant; unipotent on inertia at the primes that divide N once other  *)
(* than p); the Frobenius set lies in the Galois group; the scalars and the  *)
(* traces on it generate the local Hecke algebra; and four clauses on the    *)
(* level: p is of line type, the front's N0 is squarefree and prime to the   *)
(* inserted primes, the system is that of the curve outside sp.              *)
(* ------------------------------------------------------------------------- *)

let mlsd_T =
  let ety nm = hd(snd(dest_type(type_of(mlrsqt_var mljs_vars nm)))) in
  let tyin = [`:A`,ety "k"; `:R`,ety "O"; `:K`,ety "kf"] in
  let fv nm = inst tyin (mlrsqt_var mljs_vars nm) in
  vsubst [mlcw_qb,fv "k"; `O:R ring`,fv "O"; `k:K ring`,fv "kf";
          mlcw_r,fv "rbar"; `p:num`,fv "lam"; mlcw_rt,inst tyin mljs_rt]
         (inst tyin (el 2 mljs_cls));;

let mlsd_level62 =
  map mlsd_z (fst(chop_list 55 mlcw_hyps) @ [mlsd_T] @
              snd(chop_list 55 mlcw_hyps));;

let mlsd_extra4 =
  [`(p:num) IN LT`; `squarefree (N0:num)`;
   `coprime((N0:num),nproduct (INs:num->bool) (\q. q))`;
   `!l1. prime l1 /\ ~(l1 IN (sp:num->bool))
         ==> (thetabar:num+int->K) (INL l1) =
             ring_of_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6) l1)`];;

let mlsd_level_clauses = mlsd_level62 @ mlsd_extra4;;

if not(length mlsd_level_clauses = 65 &&
       subtract (freesl mlsd_level62) (map mlsd_z mlcw_vars) = [])
then failwith "ml_rt_chain2_strict_data: the clauses of a level" else ();;

(* THE CLAUSES OF A RUNG beyond the two levels. The value of the point of    *)
(* the image ring at T_l1; the two points have equal values; the link of the *)
(* two systems at a prime inserted with its square (the upper system is 0    *)
(* there) and at a prime inserted once (the upper system is zl ix there).    *)

let mlsd_val =
  mlsd_z (mlct_pparse
   ("piTi (sT (hecke_local_projection O (gamma0_hecke_algebra N sp) k " ^
    "pl theta (heckerest N (hecke l1 2))))"));;
let mlsd_compat =
  mk_forall(`l1:num`,mk_imp(`prime l1 /\ ~(l1 IN (sp:num->bool))`,
    mk_eq(mlsd_up mlsd_val,mlsd_val)));;
let mlsd_link2 =
 [`!l. prime l /\ ~(l IN (sp:num->bool))
       ==> (thetabar':num+int->K) (INL l) = (thetabar:num+int->K) (INL l)`;
  `!l. prime l /\ l divides N
       ==> (thetabar':num+int->K) (INL l) = (thetabar:num+int->K) (INL l)`];;
let mlsd_sq_link =
 [`prime ((qi:num->num) ix)`; `~((qi:num->num) ix divides N)`;
  `(qi:num->num) ix IN (sp:num->bool)`; `~((qi:num->num) ix = p)`] @
 mlsd_link2 @
 [`(thetabar':num+int->K) (INL ((qi:num->num) ix)) = ring_0 (k:K ring)`;
  mlsd_compat];;
let mlsd_ln_link =
 [`prime ((tl:num->num) ix)`; `~((tl:num->num) ix divides N)`;
  `(tl:num->num) ix IN (sp:num->bool)`] @
 mlsd_link2 @
 [mlsd_compat;
  `(thetabar':num+int->K) (INL ((tl:num->num) ix)) = (zl:num->K) ix`];;

(* THE LINES over the ring TA of the cut of a level of the second chain, at  *)
(* the primes tl j with ix <= j: the representation over TA is \g. sA (rT g) *)
(* (sA the coset map), pTA the residue map of TA.                            *)

let mlsd_ra =
  let gv = `g:A->A` in
  mk_abs(gv,list_mk_icomb "ring_matrix_map" [mlsd_sa; mk_comb(mlcw_rt,gv)]);;
let mlsd_lines =
  let tpl = inst [mlsd_tyz,`:W`]
   `!j. ix <= j /\ j < nl
        ==> ?z:W. z IN ring_carrier (ta:W ring) /\
                  (pta:W->K) z = (zl:num->K) j /\
                  ml_galois_rep_line_at
                    (subfield_generated (qb:A ring) {},qb) I ta
                    (ra:(A->A)->W^2^2) ((tl:num->num) j) z` in
  let tv = mlrsqt_var (frees tpl) in
  mlsd_z (vsubst [mlsd_ta,tv "ta"; mlsd_pta,tv "pta"; mlsd_ra,tv "ra"] tpl);;

(* ------------------------------------------------------------------------- *)
(* THE DATA OF THE TWO CHAINS. The levels; the 65 clauses at every level of  *)
(* both chains; the clauses of every rung; the lines at every level of the   *)
(* second chain below its top; the system of the minimal level at the set    *)
(* Smin (with its character thm) and the set of primes against Smin; THE     *)
(* JUNCTION: the letters of the second chain at its last index nl are those  *)
(* of the first chain at the index 0.                                        *)
(* ------------------------------------------------------------------------- *)

let mlsd_all (iv:term) (cond:term) (body:term) =
  mk_forall(iv,mk_imp(vsubst [iv,`ix:num`] cond,body));;

let mlsd_levels =
 [`(NI:num->num) ni = N0 * p`;
  mlsd_all mlsd_kk `ix < ni`
   (vsubst [mlsd_kk,`ix:num`]
     `(NI:num->num) ix = NI (SUC ix) * (qi:num->num) ix EXP 2`);
  `(NL:num->num) nl = (NI:num->num) 0`;
  mlsd_all mlsd_jx `ix < nl`
   (vsubst [mlsd_jx,`ix:num`]
     `(NL:num->num) ix = NL (SUC ix) * (tl:num->num) ix`);
  `(NZ:num->num) nl = N0 * p`;
  mlsd_all mlsd_jx `ix < nl`
   (vsubst [mlsd_jx,`ix:num`]
     `(NZ:num->num) ix = NZ (SUC ix) * (tl:num->num) ix`)];;

let mlsd_thm = `thm:((complex->complex)->complex->complex)->K`;;

let mlsd_min_extra =
  [`(INs:num->bool) = {}`;
   `(p:num) IN LT`;
   `!t. (thetabar:num+int->K) t IN ring_carrier (k:K ring)`;
   `!d. (thetabar:num+int->K) (INR d) = ring_1 (k:K ring)`;
   `ia_theta_frob (qb:A ring) (r:(A->A)->K^2^2) (k:K ring) Smin
      (thetabar:num+int->K)`;
   `ml_non_eisenstein (k:K ring) Smin (thetabar:num+int->K)`;
   `ring_homomorphism (gamma0_hecke_algebra N Smin,(k:K ring))
      (thm:((complex->complex)->complex->complex)->K)`;
   `!l1. prime l1 /\ ~(l1 IN Smin)
         ==> (thm:((complex->complex)->complex->complex)->K)
               (heckerest N (hecke l1 2)) =
             (thetabar:num+int->K) (INL l1)`;
   `!q. prime q /\ q divides N ==> q IN (Smin:num->bool)`;
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> q divides N /\ ~(q EXP 2 divides N)`;
   `(Smin:num->bool) SUBSET sp`;
   `!q. q IN (sp:num->bool) /\ ~(q IN Smin) ==> prime q /\ ~(q = p)`;
   `!q v m f.
        q IN (sp:num->bool) /\ ~(q IN Smin) /\
        valuation_lies_over (qb:A ring) (v,m) q /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
        ==> ring_matrix_trace (k:K ring) ((r:(A->A)->K^2^2) f) =
            (thetabar:num+int->K) (INL q)`;
   `ia_modular_level (O:R ring) N Smin (k:K ring) pl
      (thetabar:num+int->K)`];;

let mlsd_junction =
  map2 (fun fl fi -> mk_eq(mk_comb(fl,`nl:num`),mk_comb(fi,`0`)))
       mlsd_ln_letters mlsd_ins_letters;;

let mlsd_data =
  mlsd_levels @
  [mlsd_all mlsd_kk `ix <= ni`
     (list_mk_conj(map (mlsd_at_ins mlsd_kk) mlsd_level_clauses));
   mlsd_all mlsd_jx `ix <= nl`
     (list_mk_conj(map (mlsd_at_ln mlsd_jx) mlsd_level_clauses));
   mlsd_all mlsd_kk `ix < ni`
     (list_mk_conj(map (mlsd_rung_ins mlsd_kk) mlsd_sq_link));
   mlsd_all mlsd_jx `ix < nl`
     (list_mk_conj(map (mlsd_rung_ln mlsd_jx) mlsd_ln_link));
   mlsd_all mlsd_jx `ix < nl` (mlsd_at_ln mlsd_jx mlsd_lines)] @
  map (mlsd_at_ins `ni:num`) mlsd_min_extra @
  mlsd_junction;;

let mlsd_letters =
  [mlsd_NI] @ mlsd_ins_letters @ [mlsd_NL; mlsd_NZ] @ mlsd_ln_letters @
  [mlsd_fv "l0"; mlsd_fv "bs"; mlsd_thm];;

(* ------------------------------------------------------------------------- *)
(* THE FRAME: the hypotheses of the lift for a curve multiplicative at p     *)
(* that is not residually modular of any squarefree level prime to p and is  *)
(* residually modular of level N0 * p; the antecedents 1 to 43 and 64 to 67  *)
(* of the R = T theorem ML_RT_TOP2_STRICT (at the types of the cut, O for    *)
(* its coefficient ring l); the link of r with the p-torsion; Smin; the two  *)
(* chains; the coefficient ring. Its variables: those of the R = T theorem   *)
(* that belong to the frame, then N0 and the coefficients of the curve.      *)
(* ------------------------------------------------------------------------- *)

let mlsd_o = `O:R ring`;;
let mlsd_ol (tm:term) = vsubst [mlsd_o,`l:R ring`] (inst [`:R`,`:L`] tm);;

let mlsd_ns =
 `~(?N'. ~(N' = 0) /\ ~((p:num) divides N') /\ squarefree N' /\
         ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N')`;;

let mlsd_top_ants =
  let tm = inst [mlsd_tyz,`:T`; mlsd_tyz,`:Z`; mlsd_tyx,`:X`;
                 mk_fun_ty mlsd_tyx bool_ty,`:Y`; `:R`,`:L`]
                ml_rt_top2_strict_text in
  let tvs,tbody = strip_forall tm in
  map (vsubst [mlsd_o,`l:R ring`]) tvs,
  map (vsubst [mlsd_o,`l:R ring`]) (conjuncts(lhand tbody));;

let mlsd_fvars,mlsd_frame =
  let tvs,ants = mlsd_top_ants in
  let fvars = map (mlrsqt_var tvs)
    (map (fun s -> if s = "l" then "O" else s)
         (mljt_names @ ["nl"; "tl"; "zl"])) in
  let frame = list_mk_conj
    ([mlsd_ol mljr_curve_mult; mlsd_ns;
      vsubst [mlsd_n0p,`N0:num`] mljr_rm] @
     map (fun i -> el (i - 1) ants) ((1--43) @ (64--67)) @
     [mlsd_ol mljr_link; mljr_smin] @ mlc2_chain_clauses @
     [mlsd_ol (vsubst [mlsd_n0p,`N0:num`] mljr_ring)]) in
  let xs = [`N0:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] in
  if length ants = 74 && subtract (frees frame) (fvars @ xs) = []
  then fvars @ xs,frame
  else failwith "ml_rt_chain2_strict_data: the frame";;

(* THE STATEMENT of the data of the two chains.                              *)

let mlsd_data_stm =
  let tm = list_mk_forall(mlsd_fvars,
    mk_imp(mlsd_frame,
      list_mk_exists(mlsd_letters,list_mk_conj mlsd_data))) in
  if frees tm = [] && type_of tm = bool_ty then tm
  else failwith "ml_rt_chain2_strict_data: the statement is not closed";;

(* The datum of one level in the letters of a chain (MLSD_RHO_DATUM_LEVEL):  *)
(* its six clauses are the clauses 54 to 59 of a level.                      *)

let mlsd_rho_level_th =
  mljd_in_letters MLSD_RHO_DATUM_LEVEL
   ["k",`qb:A ring`; "O",`O:R ring`; "kf",`k:K ring`;
    "rbar",`r:(A->A)->K^2^2`; "lam",`p:num`];;

if not(let rT,cb = dest_exists(rand(concl mlsd_rho_level_th)) in
       rT = mlcw_rt &&
       forall2 aconv (conjuncts cb)
         (map (fun i -> el i mlcw_hyps) [53; 54] @ [mlsd_T] @
          map (fun i -> el i mlcw_hyps) [55; 56; 57]))
then failwith "ml_rt_chain2_strict_data: the six clauses of the datum"
else ();;

(* ========================================================================= *)
(* Section 3. THE BASE: the newform of the minimal level N0 * p, the twin of *)
(* MLJS_BASE_NEWFORM of FLT/ml_rt_chain_strict.ml for a curve that is        *)
(* not residually modular of any SQUAREFREE level prime to p. The hypotheses *)
(* are those of that theorem (the clauses of the frame that its proof reads, *)
(* in the letters of the first ladder: l the coefficient ring, one chain qi  *)
(* of the bad primes with unramified p-torsion) with the hypothesis on       *)
(* squarefree levels in the place of the one on levels without cubes; the    *)
(* conclusion is the same: a normalized newform f1 of level N0 * p with a    *)
(* homomorphism of its coefficients outside Smin into l whose residues are   *)
(* the traces of r at the Frobenius elements outside Smin and the a_q of the *)
(* curve outside Smin and the chain. The proof is the proof of that theorem; *)
(* its step "p divides the level M1 of the newform" reads ML_T1_NOLOW_OF_    *)
(* RM_SQF at the level N0 * p, which is squarefree.                          *)
(* ========================================================================= *)

let mlsd_base_hyp =
  map (fun i -> el i mljd_nf_hyp)
      [0; 2; 3; 4; 6; 7; 9; 10; 11; 12; 13; 14; 18; 20; 28; 17] @
  [`!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> ~galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
               I (general_linear_group (k:K ring)) (r:(A->A)->K^2^2) q`;
   el 8 (conjuncts mljr_curve_mult); mljr_link; mljr_smin;
   el 1 mljr_chain_clauses; last(conjuncts(last mljt_post));
   el 5 mljd_nf_hyp; el 4 (conjuncts mljr_curve_mult); el 21 mljd_nf_hyp;
   mlsd_ns;
   `!q. q IN (Smin:num->bool) ==> prime q`];;

let mlsd_base_tm =
  let tm = mk_imp(list_mk_conj mlsd_base_hyp,mljt_base_concl) in
  list_mk_forall(frees tm,tm);;

let MLSD_BASE_NEWFORM = prove
 (mlsd_base_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "es0" (mlrep_closed_from (CONJUNCTS th) mljd_es0b) THEN
    MLJD_LABELS_TAC mljt_base_labels th) THEN
  (* the level N0 * p; the residue map; the bad primes *)
  MP_TAC mljt_min_level_p THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MLJD_LABELS_TAC ["k16"; "k17"; "k29"; "k33"])] THEN
  SUBGOAL_THEN `ring_homomorphism (l:L ring,k:K ring) pl`
   (LABEL_TAC "plh") THENL
   [USE_THEN "b7" MP_TAC THEN SIMP_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  MP_TAC mljt_bad_in_sp THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "bad")] THEN
  (* the eigenform of the frame and its newform *)
  USE_THEN "b22" (X_CHOOSE_THEN `M0:num`
   (X_CHOOSE_THEN `f0:complex->complex` (X_CHOOSE_THEN `iota:complex->L`
     (MLJD_LABELS_TAC ["r1"; "r2"; "r3"; "r4"])))) THEN
  SUBGOAL_THEN `~(M0:num = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "r1" MP_TAC THEN
    REWRITE_TAC[DIVIDES_ZERO] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`M0:num`; `f0:complex->complex`] ML_PT_NEWFORM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:num` (X_CHOOSE_THEN `f1:complex->complex`
   (MLJD_LABELS_TAC ["n1"; "n2"; "n3"; "n4"; "n5"]))) THEN
  SUBGOAL_THEN `(M1:num) divides N0 * p /\ ~(M1 = 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "n1" MP_TAC THEN
      REWRITE_TAC[DIVIDES_ZERO] THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides M1 ==> q IN (Smin:num->bool)`
   (LABEL_TAC "m1s") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "k17" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M1:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the primes outside Smin that are not inserted are good *)
  SUBGOAL_THEN
   `!q. prime q /\
        ~(q IN (Smin:num->bool) UNION {(qi:num->num) j | j | j < ni})
        ==> ec_good_prime_for (A1,A2,A3,A4,A6) q /\ ~(q = p) /\
            ~(q divides N0 * p) /\ ~(q divides M0) /\ ~(q IN Smin)`
   (LABEL_TAC "good") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((q:num) IN Smin)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `~(q IN (Smin:num->bool) UNION {(qi:num->num) j | j | j < ni})` THEN
      ASM_REWRITE_TAC[IN_UNION];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((q:num) divides N0 * p)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((q:num) IN Smin)` THEN
      REWRITE_TAC[] THEN USE_THEN "k17" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
      UNDISCH_TAC
       `~(q IN (Smin:num->bool) UNION {(qi:num->num) j | j | j < ni})` THEN
      REWRITE_TAC[] THEN USE_THEN "bad" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((p:num) IN Smin)` THEN
      REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~((q:num) divides N0 * p)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `M0:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  (* iota on the coefficients of the newform at the primes outside Smin *)
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated complex_ring
       {qcoefficient (&1) f1 l1 | l1 |
        prime l1 /\ ~(l1 divides M1) /\ ~(l1 IN (Smin:num->bool))},
      (l:L ring)) iota`
   (LABEL_TAC "ih") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC `{qcoefficient (&1) (f0:complex->complex) n | n | n IN (:num)}`
    THEN
    CONJ_TAC THENL
     [USE_THEN "r3"
       (ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM);
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV] THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "n5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((q:num) IN Smin)` THEN REWRITE_TAC[] THEN
    USE_THEN "k17" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the congruence of the newform with the curve outside the set *)
  SUBGOAL_THEN
   `!q. prime q /\
        ~(q IN (Smin:num->bool) UNION {(qi:num->num) j | j | j < ni})
        ==> (pl:L->K) (iota (qcoefficient (&1) f1 q)) =
            ring_of_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6) q)`
   (LABEL_TAC "k28") THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "good" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "n5" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o check (is_conj o concl));
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "r4" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o check (is_conj o concl));
    ALL_TAC] THEN
  (* the traces of r at the primes outside Smin that are not inserted *)
  SUBGOAL_THEN
   `!l1 v m sg.
        prime l1 /\ ~(l1 IN {(qi:num->num) j | j | j < ni}) /\
        ~(l1 IN (Smin:num->bool)) /\
        valuation_lies_over (qb:A ring) (v,m) l1 /\
        is_frobenius_at (subfield_generated qb {},qb) I (v,m) l1 sg
        ==> ring_matrix_trace (k:K ring) ((r:(A->A)->K^2^2) sg) =
            (pl:L->K) (iota (qcoefficient (&1) f1 l1)) /\
            ring_matrix_det k (r sg) = ring_of_num k l1`
   (LABEL_TAC "tr0") THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `prime q /\
      ~(q IN (Smin:num->bool) UNION {(qi:num->num) j | j | j < ni})`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; ALL_TAC] THEN
    USE_THEN "good" (fun th ->
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "k28" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `k:K ring`; `r:(A->A)->K^2^2`; `p:num`; `A1:int`;
      `A2:int`; `A3:int`; `A4:int`; `A6:int`] MLJD_EC_FROBENIUS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* r is unramified outside M1 p; its traces at every prime outside Smin *)
  MLJD_INPUT_AT_TAC "es0" [`M1:num`; `Smin:num->bool`] ASSUME_TAC THEN
  MP_TAC(INST_TYPE (mlrep_text_tyin mljd_es0b) (ISPECL
   [`qb:A ring`; `p:num`; `k:K ring`; `r:(A->A)->K^2^2`; `l:L ring`;
    `pl:L->K`; `M1:num`; `Smin:num->bool`; `f1:complex->complex`;
    `iota:complex->L`; `{(qi:num->num) j | j | j < ni}`]
   MLJD_POINT_RESIDUAL)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`Smin:num->bool`; `qi:num->num`; `ni:num`]
        MLJD_FINITE_INSERTED) THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN NO_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "unr") (LABEL_TAC "k27"))] THEN
  (* p divides the level of the newform *)
  SUBGOAL_THEN `(p:num) divides M1` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`qb:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      mljt_n0; mljd_sp; `l:L ring`; `k:K ring`; `pl:L->K`;
      `ml_theta_int (k:K ring) (ec_ap (A1,A2,A3,A4,A6))`]
     (INST_TYPE [`:L`,`:P`] ML_T1_NOLOW_OF_RM_SQF)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[SQUAREFREE_PRIME] THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC MLJD_FINITE_INSERTED THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `q:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_UNION] THEN
        DISJ1_TAC THEN USE_THEN "k17" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `p:num`]
          MLJD_RESIDUE_CHAR_NONUNIT) THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
        REWRITE_TAC[MLDICT_THETA_INT_INL] THEN NO_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o ISPECL
     [`l:L ring`; `\c:L. c`; `M1:num`; `f1:complex->complex`;
      `iota:complex->L`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_ACCEPT_TAC RING_HOMOMORPHISM_ID;
        MATCH_MP_TAC FINITE_ALGEBRA_EPIMORPHISM THEN
        MATCH_ACCEPT_TAC RING_EPIMORPHISM_ID;
        MLJT_POINT_L_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `l1:num` (X_CHOOSE_THEN `c:L`
     (MLJD_LABELS_TAC ["u1"; "u2"; "u3"; "u4"; "u5"]))) THEN
    USE_THEN "good" (MP_TAC o SPEC `l1:num`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `~((l1:num) divides M1)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((l1:num) divides N0 * p)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `M1:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(iota:complex->L) (qcoefficient (&1) f1 l1) IN ring_carrier (l:L ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLJD_COEFF_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`M1:num`; `Smin:num->bool`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(pl:L->K) (ring_sub l (iota (qcoefficient (&1) f1 l1)) c) =
         ring_0 (k:K ring)`
    ASSUME_TAC THENL
     [USE_THEN "plh" (fun th -> MP_TAC(ISPECL
       [`(iota:complex->L) (qcoefficient (&1) f1 l1)`; `c:L`]
       (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "u4" SUBST1_TAC THEN REWRITE_TAC[MLDICT_THETA_INT_INL] THEN
      USE_THEN "k28" (MP_TAC o SPEC `l1:num`) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    USE_THEN "u5" MP_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`; `k:K ring`; `pl:L->K`;
      `ring_sub l ((iota:complex->L) (qcoefficient (&1) f1 l1)) (c:L)`]
     RESIDUE_MAP_UNIT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(TAUT `a ==> ~a ==> F`) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the level of the newform is N0 * p *)
  SUBGOAL_THEN `M1 = N0 * p` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC MLJD_SQUAREFREE_DIVISOR_EQ THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SQUAREFREE_PRIME] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `q:num = p` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~a ==> F) ==> a`) THEN DISCH_TAC THEN
    USE_THEN "b17" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      USE_THEN "k17" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN USE_THEN "unr" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`f1:complex->complex`; `iota:complex->L`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_data_saved_interface;;
type_invention_error := ml_rt_chain2_strict_data_saved_tie;;
