(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE HECKE SIDE OF THE R = T     *)
(* THEOREM WITH TWO KINDS OF RUNGS FOR A CURVE GOOD AT p (the antecedents 43 *)
(* to 62 and 67 to 73 of ML_RT_TOP2_FLAT, the R = T theorem on universal     *)
(* deformation rings whose statement is the term ml_rt_top2_flat_text of     *)
(* FLT/ml_rt_chain2_texts.ml, at the Hecke data of the two chains).          *)
(*                                                                           *)
(* THE FRAME (FLT/ml_rt_chain2_data.ml): the antecedents 1 to 42 and 63      *)
(* to 66 of ML_RT_TOP2_FLAT, a semistable curve good at p with irreducible   *)
(* p-torsion and its squarefree minimal level N0, the set Smin, the chain qi *)
(* of the bad primes with unramified p-torsion that are 1 modulo p, the      *)
(* chain tl of those that are not, the scalars zl of the lines of the        *)
(* residual representation at the tl j, and the coefficient ring l.          *)
(*                                                                           *)
(* THE STATEMENT that the rule mlc3_flat_derive gives: under the frame there *)
(* are the twenty-six                                                        *)
(* Hecke variables of ML_RT_TOP2_FLAT (ThI, hTI, pTI, rT, FrI, piTI, MoI,    *)
(* eTI, BI, imI, jmI, dlI for the chain of inserted primes; sJ; ThL, hTL,    *)
(* pTL, rL, FrL, piTL, MoL, eTL, BL, ioL, joL, dlL, alL for the line chain)  *)
(* with its antecedents 43 to 62 (the minimal level and the insert rungs),   *)
(* 67 to 72 (the junction) and 73 (the rungs of line type).                  *)
(*                                                                           *)
(* THE WITNESSES. For the chain of inserted primes: the Hecke data of the    *)
(* combined chain (the tl j, then the qi j) at the index nl + kk. For the    *)
(* line chain: the image rings ThL jx with their structure maps \c. sTL jx   *)
(* (structure c), residue maps pTL jx and points piTL jx, the pushed         *)
(* representations \g. ring_matrix_map (sTL jx) (rHL jx g), the Frobenius    *)
(* elements outside the set of primes, the localized modules with the        *)
(* actions eTL jx and the pairings BL jx, and the maps and elements of the   *)
(* rungs. The junction map sJ is the coset map sTL nl.                       *)
(*                                                                           *)
(* HOW THE PROOF GOES. By rules, from the theorem on the rungs of line type  *)
(* (the argument of the rule). Each antecedent at the witnesses is brought   *)
(* to a                                                                      *)
(* normal form by a conversion (beta reduction of the witnesses; nl + SUC kk *)
(* for SUC (nl + kk); the terms of the combined chain of index nl + kk are   *)
(* the qi kk); in that form 43 to 61 are the clauses of the minimal level of *)
(* the combined chain, 62 its rungs of index nl + kk, 67 the isomorphism of  *)
(* the junction, 73 the rungs of line type; 68 to 72 hold by the equations   *)
(* of the DATA at the index nl. The derivation takes the strong tie of the   *)
(* boundary statement of the lift as one more conjunct when it is given      *)
(* (mlc3_tie_tm is its text at the Hecke variables).                         *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs line and restores the interface of the parser and the flag          *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain2_flat_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The rungs of line type; in its closure the terms and rules of the line    *)
(* chain (FLT/ml_rt_chain2_data.ml, ml_rt_chain2_point.ml), the term         *)
(* ml_rt_top2_flat_text (FLT/ml_rt_chain2_texts.ml), mljf_exists_list        *)
(* (FLT/ml_rt_chain_flat_top.ml), mljr_lams, mljr_rung_parts (FLT/           *)
(* ml_rt_chain_rungs.ml), ML_RUNG_SQ_TSIDE (FLT/                             *)
(* ml_aut_rungsq_tside_step.ml).                                             *)
needs "FLT/ml_rt_chain2_linerungs.ml";;

let ml_rt_chain2_flat_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The Hecke side of ML_RT_TOP2_FLAT at the types of the Hecke    *)
(* data: its variables, its antecedents by number; the strong tie.           *)
(* ========================================================================= *)

let mlc3_tvs,mlc3_ants =
  let tvs,tbody = strip_forall(inst mlc2_tyin ml_rt_top2_flat_text) in
  tvs,conjuncts(lhand tbody);;

let mlc3_hvs =
  subtract mlc3_tvs (map (mlrsqt_var mlc3_tvs) mlc2_frame_names);;

if not(length mlc3_ants = 73 && length mlc3_hvs = 26)
then failwith "mlc3: the antecedents of ML_RT_TOP2_FLAT" else ();;

(* THE STRONG TIE of the boundary statement of the lift for a curve good at  *)
(* p, at the Hecke variables: if the top module MoL 0 has a finite basis     *)
(* over the top ring ThL 0, then every homomorphism x of ThL 0 to l over l   *)
(* whose composition with the top representation has trace 2 on the inertia  *)
(* groups at the qi j is the system of an eigenform of a squarefree level    *)
(* prime to p, supported on Smin, the qi and the tl, with the traces of x at *)
(* the Frobenius elements outside these primes.                              *)

let mlc3_tie_tm =
  let tpl = inst mlc2_tyin
   `!x:Z->L.
       ring_homomorphism (Th:Z ring,l:L ring) x /\
       (!c. c IN ring_carrier l ==> x ((hT:L->Z) c) = c) /\
       (!j v m s. j < ni /\
                  valuation_lies_over (qb:A ring) (v,m) ((qi:num->num) j) /\
                  s IN group_carrier
                        (inertia_group (subfield_generated qb {},qb) I
                           (subring_generated qb v) m)
                  ==> ring_matrix_trace l
                        (ring_matrix_map x ((rho:(A->A)->Z^2^2) s)) =
                      ring_of_num l 2)
       ==> ?N (fm:complex->complex) (e:complex->L).
             squarefree N /\ ~(p divides N) /\
             (!q. prime q /\ q divides N
                  ==> q IN (Smin:num->bool) \/
                      (?j. j < ni /\ q = qi j) \/
                      (?j. j < nl /\ q = (tl:num->num) j)) /\
             gamma0_normalized_eigenform N 2 fm /\
             ring_monomorphism
              (subring_generated complex_ring
                {qcoefficient (&1) fm q | q |
                 prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
                 (!j. j < nl ==> ~(q = tl j))},l)
              e /\
             (!q v m f.
                  prime q /\ ~(q IN Smin) /\ (!j. j < ni ==> ~(q = qi j)) /\
                  (!j. j < nl ==> ~(q = tl j)) /\
                  valuation_lies_over qb (v,m) q /\
                  is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                  ==> ring_matrix_trace l (ring_matrix_map x (rho f)) =
                      e (qcoefficient (&1) fm q))`
  and blk = inst mlc2_tyin
   `?b. FINITE b /\
        module_basis (Th:Z ring) ((Mo:X group),(eT:Z->X->X)) b` in
  let tm = mk_imp(blk,tpl) in
  let fv = mlrsqt_var (frees tm) and hv = mlrsqt_var mlc3_hvs in
  let at0 s = mk_comb(hv s,`0`) in
  vsubst [at0 "ThL",fv "Th"; at0 "hTL",fv "hT"; at0 "rL",fv "rho";
          at0 "MoL",fv "Mo"; at0 "eTL",fv "eT"] tm;;

(* ========================================================================= *)
(* Section 2. The witnesses and the normal forms.                            *)
(* ========================================================================= *)

(* The term of index nl + i of the combined chain is qi i.                   *)

let MLC3_COMBINED_APP = prove
 (`!nl i (tl:num->num) (qi:num->num).
        (if nl + i < nl then tl (nl + i) else qi ((nl + i) - nl)) = qi i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARITH_RULE `~(nl + i < nl)`; ADD_SUB2]);;

(* The witnesses of the twenty-six Hecke variables, from the letters evs of  *)
(* the DATA: pairs (witness, variable) in the order of the variables.        *)

let mlc3_witnesses (evs:term list) =
  let ev = mlrsqt_var evs and hv = mlrsqt_var mlc3_hvs and f = mlc2_fn in
  let ix = mlrsqt_kk and jx = mlc2_jx and nl = `nl:num` in
  let shift t =
    mk_abs(ix,mk_comb(t,mk_binop `(+):num->num->num` nl ix)) in
  let outer,_,_,_ = mljr_rung_parts ML_RUNG_SQ_TSIDE in
  let lams = map (fun (s,t) -> s,mlc2_csub t) (mljr_lams outer) in
  let at s = mk_comb(f s,jx) and lvn = mlc3_lvn jx in
  let cv = `c:L` and sv = `sg:A->A` in
  let wit =
    map (fun (s,t) -> shift t,hv s) lams @
    map (fun s -> shift (ev s),hv s)
        ["rT"; "piTI"; "eTI"; "BI"; "imI"; "jmI"; "dlI"] @
    [mk_comb(f "sTL",nl),hv "sJ";
     mk_abs(jx,mk_abs(cv,mk_comb(at "sTL",mk_comb(lvn mlrsqt_ht_n,cv)))),
     hv "hTL";
     mk_abs(jx,mk_abs(sv,list_mk_icomb "ring_matrix_map"
       [at "sTL"; mk_comb(at "rHL",sv)])),hv "rL";
     mk_abs(jx,vsubst [mlc2_sp2,mlc2_ov "sp"] mlrsqt_frobset),hv "FrL";
     mk_abs(jx,lvn mlrsqt_mo_n),hv "MoL"] @
    map (fun s -> ev s,hv s)
        ["ThL"; "pTL"; "piTL"; "eTL"; "BL"; "ioL"; "joL"; "dlL"; "alL"] in
  map (fun x -> find (fun (_,y) -> y = x) wit) mlc3_hvs;;

(* The normal forms: beta reduction; then nl + SUC i for SUC (nl + i), the   *)
(* terms of index nl + i of the combined chain, the cancellation of nl in    *)
(* the conditions on the indices; nl + 0 = nl.                               *)

let mlc3_beta = REDEPTH_CONV BETA_CONV;;

let mlc3_norm =
  mlc3_beta THENC PURE_REWRITE_CONV[GSYM ADD_SUC] THENC
  PURE_REWRITE_CONV
   [MLC3_COMBINED_APP; LT_ADD_LCANCEL; LE_ADD_LCANCEL; MLC2_SHIFT_NE];;

let mlc3_norm0 = mlc3_beta THENC PURE_REWRITE_CONV[ADD_CLAUSES];;

(* th = |- a and a term tm with the same normal form under the conversions   *)
(* c1 (for a) and c2 (for tm): |- tm.                                        *)

let mlc3_via (c1:conv) (c2:conv) (th:thm) (tm:term) =
  let e1 = c1 (concl th) and e2 = c2 tm in
  if aconv (rand(concl e1)) (rand(concl e2))
  then EQ_MP (SYM e2) (EQ_MP e1 th)
  else failwith "mlc3_via: the normal forms differ";;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_rt_chain2_flat_saved_interface;;
type_invention_error := ml_rt_chain2_flat_saved_tie;;
