(* ========================================================================= *)
(* Modularity lifting, the ladder with two kinds of rungs: THE HECKE SIDE OF *)
(* THE R = T THEOREM FOR THE STRICT CHAIN, for a curve that is               *)
(* multiplicative at p and not residually modular of any squarefree level    *)
(* prime to p (the antecedents 44 to 63 and 68 to 74 of ML_RT_TOP2_STRICT,   *)
(* the R = T theorem on universal deformation rings whose statement is the   *)
(* term ml_rt_top2_strict_text of FLT/ml_rt_chain2_texts.ml, at the          *)
(* data of the cuts of the two chains), with the strong tie at the top       *)
(* ring.                                                                     *)
(*                                                                           *)
(* THE LEVELS (FLT/ml_rt_chain2_strict_rungs.ml): the minimal level          *)
(* N0 * p; the levels NI kk with the squares of the primes qi j, kk <= j,    *)
(* inserted; the levels NL jx above NI 0 with the primes tl j, jx <= j,      *)
(* inserted once. Every level carries the cut of its module by the operator  *)
(* of the central elements at the inserted primes, with the ring TA of the   *)
(* cut.                                                                      *)
(*                                                                           *)
(* MAIN STATEMENT AND TERMS.                                                 *)
(*  MLC4B_TIE_PUSH: at one level, in the letters of the cut: every point x   *)
(*    of TA over O whose composition with the representation has trace 2 on  *)
(*    the inertia groups at the inserted primes is the system of a newform   *)
(*    of a level dividing N DIV m, m the product of the inserted primes      *)
(*    (ML_CUT_TIE_LEVEL at the push-forward of the representation).          *)
(*  mlc4b_hecke_tm, the Hecke side of the lift: the antecedents 44 to 63 and *)
(*    68 to 74 of ML_RT_TOP2_STRICT at its twenty-six Hecke variables, and   *)
(*    the strong tie (mlc4b_tie_tm): if the top module has a finite basis    *)
(*    over the top ring, every such point x of the top ring is the system of *)
(*    an eigenform of a squarefree level whose primes are in Smin or are     *)
(*    qi j or tl j.                                                          *)
(*                                                                           *)
(* THE WITNESSES. At every index of either chain: the ring TA of the cut of  *)
(* the level with its structure map, its residue map and its point, the      *)
(* representation pushed to TA, the Frobenius elements outside the set of    *)
(* primes, the group of the cut with the action of TA and the pairing; the   *)
(* maps and elements of the rungs. The junction map is the identity: the     *)
(* second chain starts from the letters of the top of the first.             *)
(*                                                                           *)
(* HOW THE HECKE SIDE IS DERIVED (FLT/ml_rt_chain3_strict.ml, with the       *)
(* minimal level on rings of traces). By rules, from the theorem on the      *)
(* rungs (CHAIN2_RUNGS_STRICT). At the minimal level, the letters of the     *)
(* index ni: with no inserted prime the cut is the whole module (ML_CUT_     *)
(* EMPTY); the representation over its ring is strictly ordinary at p        *)
(* (MLC4B_CUT_STRICT); every point of the trace ring of a Taylor-Wiles level *)
(* carries a newform new at p (ML_IA_PN), because the module of the level N0 *)
(* is zero (MLC4_NOLOW_MODULE). The rungs are the two conjuncts of the       *)
(* theorem on the rungs in normal form. The tie: for a point x of the top    *)
(* ring, x o sA reduces to the residue map (MLCV_POINT_RESIDUE), so the      *)
(* push-forward of the representation has the clauses that ML_CUT_TIE_LEVEL  *)
(* asks (MLC5_PUSH_REP of FLT/ml_rt_chain2_tie.ml); the level of its         *)
(* newform divides NL 0 DIV m, which is squarefree (MLC4B_TIE_ARITH of       *)
(* FLT/ml_rt_chain2_tiearith.ml).                                            *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface of the parser and the flag         *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

(* Loading. The first line brings the strict chain, as in the files of the   *)
(* minimal level and of the rungs. The second line brings the rungs of the   *)
(* two chains (CHAIN2_RUNGS_STRICT, MLC4B_CUT_STRICT, the rules and terms    *)
(* mlc4b_..) and in its closure the tools of the minimal level               *)
(* (MLC4_NOLOW_MODULE), the cut (ML_CUT_RING, ML_CUT_TIE_LEVEL,              *)
(* MLCV_POINT_RESIDUE), MLJS_LEVEL_IDEALS and the                            *)
(* tools mljf_exists_list, mljf_chooses, mljm_min_strict, mljm_weaken. The   *)
(* third line brings the arithmetic of the strong tie (MLC4B_TIE_ARITH) and  *)
(* in its closure the strong tie of the chains for a curve good at p         *)
(* (FLT/ml_rt_chain2_tie.ml) with its general lemma MLC5_PUSH_REP (the       *)
(* push-forward of an adic representation along a point).                    *)

let ml_rt_chain2_strict_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_rt_chain_strict.ml";;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict_rungs.ml";;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_tiearith.ml";;

let ml_rt_chain2_strict_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* A property of the values of a function on a segment of indices is a       *)
(* property of all elements of the set of these values.                      *)

let MLC4B_SEGMENT_FORALL = prove
 (`!(f:num->A) n i (P:A->bool).
        (!j. i <= j /\ j < n ==> P (f j))
        ==> !x. x IN {f j | j | i <= j /\ j < n} ==> P x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A prime whose square divides a level NL jx is one of the primes qi j,     *)
(* when the squares that divide NL jx divide n0 and the primes whose squares *)
(* divide n0 are qi j.                                                       *)
(* ------------------------------------------------------------------------- *)

let MLC4B_SQUARES_INS = prove
 (`!(NL:num->num) n0 (qi:num->num) ni p jx.
        (!t. t * t divides NL jx ==> t * t divides n0) /\
        (!t. prime t /\ t EXP 2 divides n0
             ==> ~(t EXP 3 divides n0) /\ ~(t = p) /\
                 (?j. 0 <= j /\ j < ni /\ t = qi j))
        ==> !q. prime q /\ q EXP 2 divides NL jx
                ==> q IN {qi j | j | 0 <= j /\ j < ni}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sq") (LABEL_TAC "fr")) THEN
  X_GEN_TAC `q:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pq") (LABEL_TAC "dq")) THEN
  USE_THEN "fr" (MP_TAC o SPEC `q:num`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "pq" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXP_2] THEN USE_THEN "sq" MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM EXP_2] THEN USE_THEN "dq" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[IN_ELIM_THM; CONJ_ASSOC]);;

(* ========================================================================= *)
(* Section 2. THE STRONG TIE AT ONE LEVEL, at the letters of the cut (N the  *)
(* level, INs its inserted primes, TA the ring of the cut with the coset map *)
(* sA, rT the representation over the local Hecke algebra): the statement    *)
(* ML_CUT_TIE_LEVEL at the push-forward of rT along x o sA, for a point x of *)
(* TA. Hypotheses: the front of the cut with a point, r is a residual        *)
(* representation and absolutely irreducible, and four clauses of rT (adic,  *)
(* residual, the traces and determinants at the Frobenius elements, the      *)
(* cyclotomic determinant). For x: a homomorphism over O with trace 2 of     *)
(* x o sA o rT on the inertia groups at the primes of INs. Conclusion: the   *)
(* newform of x of a level dividing N DIV m (m the product of INs) with the  *)
(* six clauses of that statement, and the traces of x o sA o rT at the       *)
(* Frobenius elements outside sp. Derived by rules.                          *)
(* ========================================================================= *)

(* The statement at rbar := r: the                                           *)
(* theorem, its 57 hypotheses (qbar_setting qb, the 53 of the front, three   *)
(* clauses on r: the last one, the traces of r, is derived); the hypotheses  *)
(* of MLC4B_TIE_PUSH.                                                        *)

let mlc4b_push_parts =
  let tie0 = mlrsqt_spec [] ["qb",mlcw_qb; "rbar",mlcw_r]
               ML_CUT_TIE_LEVEL in
  let hy = conjuncts(lhand(concl tie0)) in
  if length hy <> 57 then failwith "mlc4b: the shape of ML_CUT_TIE_LEVEL"
  else
  let hyps = butlast hy @ map (fun i -> el i mlc4_datum) [0; 1; 2; 4] in
  tie0,hy,hyps;;

(* The first half of the derivation: from the conjuncts pool0 of the         *)
(* hypotheses, the statement with its 57 hypotheses discharged, the clauses  *)
(* of ML_T1_RING, the clauses of qbar_setting, the coset map as a            *)
(* homomorphism.                                                             *)

let mlc4b_push_level (tie0:thm) (hy:term list) (pool0:thm list) =
  let get = mlrsqt_from_pool pool0 in
  let qbs = CONJUNCTS(EQ_MP (ISPEC mlcw_qb qbar_setting) (get (el 0 hy))) in
  let rb,ring = mlc4b_residual_traces I pool0 in
  let rb3 = mljm_weaken rb (last hy) in
  let rgi = SPECL mlct_vars ML_CUT_RING in
  let rg = CONJUNCTS(MP rgi (get (lhand(concl rgi)))) in
  let sth = MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM (el 4 rg) in
  mlrsqt_mp (rb3 :: pool0) tie0,ring,qbs,sth;;

(* THE STRONG TIE AT ONE LEVEL OF THE CUT.                                   *)

let MLC4B_TIE_PUSH =
  let tie0,hy,hyps = mlc4b_push_parts in
  let hyp_tm = list_mk_conj hyps in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let get = mlrsqt_from_pool pool0 in
  let nN = mlc4b_fv "N" and sp = mlc4b_fv "sp" and kf = mlc4b_fv "k"
  and pl = mlc4b_fv "pl" and rt = mlcw_rt in
  let tie1,ring,qbs,sth = mlc4b_push_level tie0 hy pool0 in
  (* a point x of the ring of the cut: x o sA reduces to the residue map *)
  let xv = fst(dest_forall(concl tie1)) in
  let ants = conjuncts(lhand(snd(strip_forall(concl tie1)))) in
  let xh = ASSUME(el 0 ants) and xs = ASSUME(el 1 ants) in
  let compx = REWRITE_RULE[o_DEF]
    (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ sth xh)) in
  let yx = rand(concl compx) in
  let redx = mlrsqt_use_beta [] (compx :: xs :: ring @ pool0)
    ["a",mlc4_th; "l",mlc4_o; "k",kf; "h",mlc4_ht; "pa",mlc4_pt; "pl",pl;
     "pt",yx] MLCV_POINT_RESIDUE in
  (* the push-forward of the representation along x o sA *)
  let sgv = `sg:A->A` in
  let rwt = mk_abs(sgv,
    list_mk_icomb "ring_matrix_map" [yx; mk_comb(rt,sgv)]) in
  let tt =
    let vs,b = strip_forall(el 2 mlc4_datum) in
    mk_abs(hd vs,rand(lhand(rand b))) in
  let push = CONJUNCTS(mlrsqt_use_beta [] (compx :: redx :: ring @ qbs @ pool0)
    ["qb",mlcw_qb; "a",mlc4_th; "pa",mlc4_pt; "l",mlc4_o; "k",kf; "pl",pl;
     "y",yx; "rT",rt; "rbar",mlcw_r; "p",mlc4b_fv "p"; "sx",sp; "tt",tt]
    MLC5_PUSH_REP) in
  let tie2 = BETA_RULE(SPECL [xv; rwt] tie1) in
  let ants2 = conjuncts(lhand(concl tie2)) in
  (* trace 2 (assumed in the form x o sA o rT) and determinant 1 on inertia *)
  let avs5,b5 = strip_forall(el 4 ants2) in
  let e5 = lhand(rand b5) in
  let mm5 = ISPECL [xv; mlc4_sa; mk_comb(rt,last avs5)]
                   MLRLNT_MATRIX_MAP_MAP in
  let xi_tm = list_mk_forall(avs5,mk_imp(lhand b5,
    mk_eq(mk_comb(rator(lhs e5),lhs(concl mm5)),rhs e5))) in
  let h5 = ASSUME(lhand b5) in
  let i45 = CONJUNCTS(MP (SPEC (hd avs5) (get (el 44 hy))) (CONJUNCT1 h5)) in
  let l1q = CONJUNCTS(MP (SPEC (hd avs5) (get (el 20 hy)))
                         (CONJ (el 0 i45) (el 1 i45))) in
  let d5 = MP (SPECL avs5 (el 2 push))
              (CONJ (el 0 i45) (CONJ (el 1 l1q) (CONJUNCT2 h5))) in
  let t5 = SUBS [mm5] (MP (SPECL avs5 (ASSUME xi_tm)) h5) in
  let c5 = GENL avs5 (DISCH (lhand b5) (CONJ t5 d5)) in
  (* the Frobenius elements: T_q for the value of the family at q *)
  let avs6,b6 = strip_forall(el 5 ants2) in
  let h6 = ASSUME(lhand b6) in
  let pq6 = CONJ (el 0 (CONJUNCTS h6)) (el 1 (CONJUNCTS h6)) in
  let fr6 = MP (SPECL avs6 (el 3 push)) h6 in
  let teq = MP (SPECL [nN; sp; hd avs6] MLT1_TTL) pq6 in
  let fr7 = SUBS [teq] (CONJUNCT1 fr6) in
  let c6 = GENL avs6 (DISCH (lhand b6) (CONJ fr7 (CONJUNCT2 fr6))) in
  let exth = mlrsqt_mp [xh; xs; el 0 push; el 1 push; c5; c6] tie2 in
  (* the newform of x; the traces of x o sA o rT *)
  let evs3,eb3 = strip_exists(concl exth) in
  let cs = CONJUNCTS(ASSUME eb3) in
  let v6 = MP (SPEC (hd avs6) (el 5 cs)) pq6 in
  let mm6 = ISPECL [xv; mlc4_sa; mk_comb(rt,last avs6)]
                   MLRLNT_MATRIX_MAP_MAP in
  let tr7 = GENL avs6 (DISCH (lhand b6)
    (TRANS (AP_TERM (rator(lhs(concl fr7))) mm6) (TRANS fr7 (SYM v6)))) in
  let th8 = mljf_chooses evs3 exth
    (itlist SIMPLE_EXISTS evs3 (end_itlist CONJ (cs @ [tr7]))) in
  (* the statement *)
  let hx_tm = list_mk_conj [el 0 ants; el 1 ants; xi_tm] in
  let th9 = GEN xv (DISCH hx_tm
    (itlist PROVE_HYP (CONJUNCTS(ASSUME hx_tm)) th8)) in
  let body = mk_imp(hyp_tm,concl th9) in
  let vars0 = filter (fun v -> vfree_in v body) mlcw_vars in
  let vars = vars0 @ mlc4b_sort_vars (subtract (frees body) vars0) in
  GENL vars (DISCH hyp_tm th9);;

(* ========================================================================= *)
(* Section 3. The Hecke side of ML_RT_TOP2_STRICT at the types of the cut    *)
(* (the rings of both chains are rings of cosets; O for its coefficient ring *)
(* l): its variables, those of the frame by name, the 26 Hecke variables,    *)
(* its antecedents by number; the strong tie.                                *)
(* ========================================================================= *)

let mlc4b_tvs =
  let tm = inst [mlc4_tyz,`:T`; mlc4_tyz,`:Z`; mlc4_tyx,`:X`;
                 mk_fun_ty mlc4_tyx bool_ty,`:Y`; `:R`,`:L`]
                ml_rt_top2_strict_text in
  map (vsubst [mlc4_o,`l:R ring`]) (fst(strip_forall tm));;

let mlc4b_frame_names =
  map (fun s -> if s = "l" then "O" else s) (mljt_names @ ["nl"; "tl"; "zl"]);;

let mlc4b_hvs =
  subtract mlc4b_tvs (map (mlrsqt_var mlc4b_tvs) mlc4b_frame_names);;

if not(length mlc4_top_ants = 74 && length mlc4b_hvs = 26)
then failwith "mlc4b: the antecedents of ML_RT_TOP2_STRICT" else ();;

(* THE STRONG TIE of the Hecke side of the lift for a curve multiplicative   *)
(* at p, at the Hecke variables: if the top module MoL 0 has a finite basis  *)
(* over the top ring ThL 0, then every homomorphism x of ThL 0 to O over O   *)
(* whose composition with the top representation has trace 2 on the inertia  *)
(* groups at the qi j is the system of an eigenform of a squarefree level    *)
(* supported on Smin, the qi and the tl, with the traces of x at the         *)
(* Frobenius elements outside these primes.                                  *)

let mlc4b_tie_tm =
  let tpl = inst [mlc4_tyz,`:Z`]
   `!x:Z->R.
       ring_homomorphism (Th:Z ring,O:R ring) x /\
       (!c. c IN ring_carrier O ==> x ((hT:R->Z) c) = c) /\
       (!j v m s. j < ni /\
                  valuation_lies_over (qb:A ring) (v,m) ((qi:num->num) j) /\
                  s IN group_carrier
                        (inertia_group (subfield_generated qb {},qb) I
                           (subring_generated qb v) m)
                  ==> ring_matrix_trace O
                        (ring_matrix_map x ((rho:(A->A)->Z^2^2) s)) =
                      ring_of_num O 2)
       ==> ?N (fm:complex->complex) (e:complex->R).
             squarefree N /\
             (!q. prime q /\ q divides N
                  ==> q IN (Smin:num->bool) \/
                      (?j. j < ni /\ q = qi j) \/
                      (?j. j < nl /\ q = (tl:num->num) j)) /\
             gamma0_normalized_eigenform N 2 fm /\
             ring_monomorphism
              (subring_generated complex_ring
                {qcoefficient (&1) fm q | q |
                 prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
                 (!j. j < nl ==> ~(q = tl j))},O)
              e /\
             (!q v m f.
                  prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
                  (!j. j < nl ==> ~(q = tl j)) /\
                  valuation_lies_over qb (v,m) q /\
                  is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                  ==> ring_matrix_trace O (ring_matrix_map x (rho f)) =
                      e (qcoefficient (&1) fm q))`
  and blk = inst [mlc4_tyz,`:Z`; mlc4_tyx,`:X`]
   `?b. FINITE b /\
        module_basis (Th:Z ring) ((Mo:X group),(eT:Z->X->X)) b` in
  let tm = mk_imp(blk,tpl) in
  let fv = mlrsqt_var (frees tm) and hv = mlrsqt_var mlc4b_hvs in
  let at0 s = mk_comb(hv s,`0`) in
  vsubst [at0 "ThL",fv "Th"; at0 "hTL",fv "hT"; at0 "rL",fv "rho";
          at0 "MoL",fv "Mo"; at0 "eTL",fv "eT"] tm;;

(* ========================================================================= *)
(* Section 4. Tools for THE MINIMAL LEVEL at the index ni of the first       *)
(* chain: "the module of the level N0 at the set Smin is zero" (MLC4_NOLOW_  *)
(* MODULE: N0 is squarefree and prime to p), a statement on one level at the *)
(* letters of an index, and the antecedents of a theorem assumed.            *)
(* ========================================================================= *)

(* The module of the level NI ni DIV p = N0 at the set Smin and the system   *)
(* of the minimal level is zero. The pool holds the conjuncts of the frame   *)
(* and of the data and the facts of mlc4b_frame_facts. Result: the theorem.  *)

let mlc4b_nolow (ev:string->term) (pool:thm list) =
  let fromp = mlrsqt_from_pool pool in
  let ni = `ni:num` and smin = `Smin:num->bool` in
  let nn = mk_comb(ev "NI",ni) in
  let nl0 = mlrsqt_spec []
    ["qb",mlcw_qb; "p",`p:num`; "Lv",`N0:num`; "sp",smin; "spx",mlc4b_sp2;
     "l",mlc4_o; "k",mlc4b_fv "k"; "pl",mlc4b_fv "pl";
     "th",mk_comb(ev "tbI",ni); "r",mlcw_r] MLC4_NOLOW_MODULE in
  let nz = MATCH_MP SQUAREFREE_IMP_NZ (fromp `squarefree (N0:num)`) in
  let sub = REWRITE_RULE[SUBSET] (fromp (mk_comb(mk_comb(
    `(SUBSET):(num->bool)->(num->bool)->bool`,smin),mlc4b_sp2))) in
  let x2 = mlrsqt_mp (nz :: sub :: pool) nl0 in
  let dm = MP (prove(`prime p ==> (N0 * p) DIV p = N0`,
      DISCH_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      MATCH_MP_TAC DIV_MULT THEN ASM_MESON_TAC[PRIME_0]))
    (fromp `prime (p:num)`) in
  let eqx = SYM(TRANS
    (AP_THM (AP_TERM `(DIV)` (fromp (mk_eq(nn,mlc4b_n0p)))) `p:num`) dm) in
  SUBS [eqx] x2;;

(* A statement on one level (|- c1 ==> .. ==> !letters. body, the closed     *)
(* inputs in front) at the type of the cosets for the type of its image      *)
(* ring and at the letters given by name (the others by name from dflt), the *)
(* closed inputs assumed: the instance and the closed inputs.                *)

let mlc4b_at_index (dflt:term list) (names:(string*term) list) (th:thm) =
  let rec front th acc =
    if is_forall(concl th) then th,acc else
    let a = lhand(concl th) in
    front (MP th (ASSUME a)) (acc @ [a]) in
  let th1,cl = front (INST_TYPE [mlc4_tyz,`:Z`] th) [] in
  mlrsqt_spec dflt names th1,cl;;

(* th = |- a1 ==> .. ==> an ==> c, c not an implication: |- c with the       *)
(* antecedents assumed, and their list.                                      *)

let rec mlc4b_undisch_all (th:thm) =
  if is_imp(concl th) then
    let a = lhand(concl th) in
    let th',l = mlc4b_undisch_all (MP th (ASSUME a)) in
    th',a :: l
  else th,[];;

(* ========================================================================= *)
(* Section 5. The witnesses and the normal forms.                            *)
(* ========================================================================= *)

(* A term in the letters of one level, at the level of index ix of the first *)
(* chain (ins) or of the second; ev = the letters of the data by name.       *)

let mlc4b_z = inst [mlc4_tyz,`:Z`];;

let mlc4b_at_level (ev:string->term) (ins:bool) (ix:term) (tm:term) =
  let zv = mlrsqt_var (map mlc4b_z mlcw_vars) in
  vsubst (map (fun (s,t) -> t,zv s)
              (mlc4b_level_names ev ins "" ix @ ["sp",mlc4b_sp2]))
         (mlc4b_z tm);;

(* The witnesses of the twenty-six Hecke variables, from the letters evs of  *)
(* the theorem on the rungs: pairs (witness, variable) in the order of the   *)
(* variables. At every index the ring of the cut of the level with its       *)
(* structure map, residue map and point, the pushed representation, the      *)
(* Frobenius elements outside the set of primes, the group of the cut with   *)
(* the action of the ring and the pairing; the maps and elements of the      *)
(* rungs; the junction map is the identity.                                  *)

let mlc4b_witnesses (evs:term list) =
  let ev = mlrsqt_var evs and hv = mlrsqt_var mlc4b_hvs in
  let kk = mlrsqt_kk and jx = mlrlnt_jx in
  let frob = vsubst [mlc4b_sp2,mlc4b_fv "sp"] mlrsqt_frobset in
  let lam ins ix tm = mk_abs(ix,mlc4b_at_level ev ins ix tm) in
  let levs = [mlc4_ta; mlc4_hta; mlc4_pta; mlc4_ra; mlc4b_pia; mlc4_ag;
              mlc4_ea; mlc4b_bsl] in
  let wit =
    map2 (fun s t -> lam true kk t,hv s)
      ["ThI"; "hTI"; "pTI"; "rT"; "piTI"; "MoI"; "eTI"; "BI"] levs @
    map2 (fun s t -> lam false jx t,hv s)
      ["ThL"; "hTL"; "pTL"; "rL"; "piTL"; "MoL"; "eTL"; "BL"] levs @
    [mk_abs(kk,frob),hv "FrI"; mk_abs(jx,frob),hv "FrL";
     mk_const("I",[mlc4_tyz,`:A`]),hv "sJ"] @
    map (fun s -> ev s,hv s)
        ["imI"; "jmI"; "dlI"; "ioL"; "joL"; "dlL"; "alL"] in
  map (fun x -> find (fun (_,y) -> y = x) wit) mlc4b_hvs;;

(* The normal form: beta reduction. A term whose normal form is the          *)
(* conclusion of a theorem of a pool of theorems in normal form.             *)

let mlc4b_beta = REDEPTH_CONV BETA_CONV;;

(* THE JUNCTION (an antecedent 68 to 73 at the witnesses). The letters of    *)
(* the second chain at its last index are those of the first chain at the    *)
(* index 0 (the equations jeqs of the data), so with the identity as the     *)
(* junction map the clause holds by reflexivity, and the identity is an      *)
(* isomorphism.                                                              *)

let mlc4b_junction (jeqs:thm list) (tm:term) =
  let iz = [mlc4_tyz,`:A`] in
  let e =
    (mlc4b_beta THENC
     PURE_REWRITE_CONV (INST_TYPE iz I_THM :: jeqs) THENC
     PURE_REWRITE_CONV [INST_TYPE iz I_DEF; RING_MATRIX_MAP_ID]) tm in
  let t' = rand(concl e) in
  let th' =
    try prove(t',REPEAT STRIP_TAC THEN REFL_TAC)
    with Failure _ -> prove(t',MATCH_ACCEPT_TAC RING_ISOMORPHISM_ID) in
  EQ_MP (SYM e) th';;

(* ========================================================================= *)
(* Section 6. THE STRONG TIE AT THE TOP of the two chains: the text of the   *)
(* tie at the witnesses. For a point x of the ring of the cut of the top     *)
(* level NL 0, MLC4B_TIE_PUSH at the letters of that level gives a newform   *)
(* of a level M0 dividing NL 0 DIV m, m the product of the qi j; M0 is       *)
(* squarefree with its primes in Smin, the qi and the tl (MLC4B_TIE_ARITH:   *)
(* the squares that divide NL 0 are those of the qi j). The trace 2 on the   *)
(* inertia groups at the qi j is passed to the primes of the set of the      *)
(* inserted primes by MLC4B_SEGMENT_FORALL.                                  *)
(* ========================================================================= *)

let mlc4b_tie_top (dflt:term list) (ev:string->term) (f2:thm list)
      (dths:thm list) (lf0:thm list) (lev:thm) (common:thm list)
      (wit:(term*term) list) =
  let z0 = `0` and nl = `nl:num` and ni = `ni:num` and qi = `qi:num->num`
  and jv = `j:num` in
  let le0 = SPEC nl LE_0 in
  let l0 = CONJUNCTS(MP (SPEC z0 (el 7 dths)) le0)
  and lev0 = CONJUNCTS(MP (SPEC z0 lev) le0) in
  let pool = l0 @ common @ dths @ f2 in
  let ti,clt = mlc4b_at_index dflt
    (mlc4b_level_names ev false "" z0 @ ["sp",mlc4b_sp2]) MLC4B_TIE_PUSH in
  (* the text of the tie at the witnesses, in normal form *)
  let etm = mlc4b_beta (vsubst wit mlc4b_tie_tm) in
  let blk,body = dest_imp(rand(concl etm)) in
  let xv,xb = dest_forall body in
  let hx,ex = dest_imp xb in
  let hs = CONJUNCTS(ASSUME hx) in
  let t1 = SPEC xv (mlrsqt_mp pool ti) in
  (* trace 2 on inertia: from the indices j < ni to the set of the qi j *)
  let avs,b = strip_forall(el 2 (conjuncts(lhand(concl t1)))) in
  let ha = ASSUME(lhand b) in
  let rest = CONJUNCT2 ha and q = hd avs in
  let hj = ASSUME (mk_conj(mk_binary "<=" (z0,jv),mk_binary "<" (jv,ni))) in
  let rj = ASSUME (vsubst [mk_comb(qi,jv),q] (concl rest)) in
  let hall = GEN jv (DISCH (concl hj) (GENL (tl avs) (DISCH (concl rj)
    (MP (SPECL (jv :: tl avs) (el 2 hs)) (CONJ (CONJUNCT2 hj) rj))))) in
  let pv = mk_abs(q,list_mk_forall(tl avs,mk_imp(concl rest,rand b))) in
  let allq = MP (BETA_RULE(ISPECL [qi; ni; z0; pv] MLC4B_SEGMENT_FORALL))
                hall in
  let xi = GENL avs (DISCH (lhand b)
    (MP (SPECL (tl avs) (MP (SPEC q allq) (CONJUNCT1 ha))) rest)) in
  let tie2 = mlrsqt_mp [el 0 hs; el 1 hs; xi] t1 in
  (* the newform of x and the arithmetic of its level *)
  let evs3,eb3 = strip_exists(concl tie2) in
  let cs = CONJUNCTS(ASSUME eb3) in
  let tr =
    let vs6,b6 = strip_forall(concl(el 6 cs)) in
    mk_abs(last vs6,lhs(rand b6)) in
  let nl0 = mk_comb(ev "NL",z0) and ni0 = mk_comb(ev "NI",z0) in
  let ari = BETA_RULE(mlrsqt_spec dflt
    (["l",mlc4_o; "sp",mlc4b_sp2; "N",nl0; "INs",mlc4b_ins_at z0;
      "tr",tr] @
     map2 (fun s v -> s,v) ["M0"; "f0"; "e0"] evs3) MLC4B_TIE_ARITH) in
  let hy = conjuncts(lhand(concl ari)) in
  let spc = prove(el 0 hy,REWRITE_TAC[IN_UNION; IN_ELIM_THM; GSYM DISJ_ASSOC])
  and cub = mljm_weaken
    (mlrsqt_from_pool l0 (mlc4b_at_level ev false z0 (el 19 mlct_phyps)))
    (el 4 hy)
  and sqi = mlrsqt_use [] (lev0 @ lf0)
    ["NL",ev "NL"; "n0",ni0; "qi",qi; "ni",ni; "p",`p:num`; "jx",z0]
    MLC4B_SQUARES_INS in
  let ar = mlrsqt_mp (spc :: cub :: sqi :: cs @ lev0 @ pool) ari in
  let nvs,nb = strip_exists ex in
  let exth = mljf_chooses evs3 tie2 (mljf_exists_list nvs evs3 nb
    (mlrsqt_from_pool (CONJUNCTS ar) (vsubst (zip evs3 nvs) nb))) in
  EQ_MP (SYM etm) (DISCH blk (GEN xv (DISCH hx exth))),clt;;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_strict_saved_interface;;
type_invention_error := ml_rt_chain2_strict_saved_tie;;
