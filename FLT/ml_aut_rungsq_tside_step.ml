(* ========================================================================= *)
(* Modularity lifting: ONE INSERT RUNG ON THE SIDE OF THE HECKE RINGS, the   *)
(* statement for a chain of inserted primes (second file; the first is       *)
(* FLT/ml_aut_rungsq_tside.ml).                                              *)
(*                                                                           *)
(* ML_RUNG_SQ_TSIDE: let N be a level, qi kk a prime that does not divide    *)
(* it, and take the Hecke data of the levels N (index SUC kk) and            *)
(* N * qi kk EXP 2 (index kk) as in the first file: the local Hecke          *)
(* algebras, two corner realizations, representations rT, rT' with the       *)
(* clauses of ML_T1_RHO, compatible points piT, piT'. Under the common       *)
(* antecedent of MLRSQ_RUNG_MAPS, the frame of the chain and the clauses on  *)
(* the levels                                                                *)
(*   L1: a prime whose square divides N divides it exactly twice, is not p,  *)
(*       and thetabar is 0 at it;                                            *)
(*   L2: thetabar is 1 at the diamonds;                                      *)
(*   L3: at a prime that divides the level exactly once the newform of       *)
(*       every point is new, with the sign of thetabar (at both levels),     *)
(* there are im, jm, dl with the 56 clauses of the rung kk.                  *)
(* ML_RUNG_SQ_TSIDE_STRICT is the same for the                               *)
(* rung of ML_RT_TOP_STRICT.                                                 *)
(*                                                                           *)
(* The proof joins MLRSQT_RUNG_CLAUSES with four theorems: the Hecke element *)
(* at q (an element tq of the local algebra of the level N that acts as T_q  *)
(* and is the trace of rT at the Frobenius elements at q: ML_T1_HECKE_AT_Q   *)
(* of FLT/ml_aut_rungrank_q.ml), the inequality (q - 1) ((piT tq)^2 -        *)
(* (q + 1)^2) <> 0 (ML_T1_HECKE_AT_Q_NE of FLT/ml_aut_rungrank.ml), the      *)
(* rank clauses of a corner realization and the rank inequality of the rung  *)
(* (ML_T1_CORNER_RANK, ML_T1_RUNG_RANK_LE of FLT/ml_aut_cornermult.ml).      *)
(* The upper level satisfies L1 and L2 by MLRSQT_LEVEL_UP_SQ and the         *)
(* antecedent of MLRSQ_RUNG_MAPS.                                            *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs lines and restores the interface at its end.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

(* Loading. These files do not pin their numeral priorities. The
   needs lines below stand in an order, and with calls of prioritize_<type>
   between them, such that a fresh load of this file reads every file of its
   closure under the priorities of a fresh load of the needs line that
   brings it (where that load has not yet met the complex numbers: the same
   order with complex last). Three lines are for theorems cited in the text
   (named at the line); one line is for the order only and adds no file;
   the last line names the file of the theorem on which ML_T1_HECKE_AT_Q
   rests. *)

let ml_aut_rungsq_tside_step_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* MLRSQT_RUNG_CLAUSES, MLRSQT_RUNG_CLAUSES_STRICT, MLRSQT_LEVEL_UP_SQ and   *)
(* the tools of the first file.                                              *)
needs "FLT/ml_aut_rungsq_tside.ml";;
(* ML_T1_HECKE_AT_Q; ML_T1_HECKE_AT_Q_NE (FLT/ml_aut_rungrank.ml).           *)
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_rungrank_q.ml";;
(* For the order of loading only (a file of the closure of the next line).   *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* ML_T1_CORNER_RANK, ML_T1_RUNG_RANK_LE.                                    *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_aut_cornermult.ml";;
(* MG_ES0_OF_G1_LEVEL: the Galois representations at the points of the Hecke *)
(* algebras.                                                                 *)
type_invention_error := false;;
needs "FLT/mg_es0_of_g1.ml";;

let ml_aut_rungsq_tside_step_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. Terms: the clauses on a level.                                 *)
(* ========================================================================= *)

(* The clauses L1, L2, L3 on a level N in the letters of MLRSQ_RUNG_MAPS (O  *)
(* the coefficient ring; P the type of the rings of the points, a type that  *)
(* is made from the type of the local Hecke algebra below).                  *)

let mlrsqt_level_tpl =
 [`!t. prime t /\ t EXP 2 divides N
       ==> ~(t EXP 3 divides N) /\ ~(t = p) /\
           (thetabar:num+int->K) (INL t) = ring_0 (k:K ring)`;
  `!d. d IN group_carrier(unit_group(integer_mod_ring N))
       ==> (thetabar:num+int->K) (INR d) = ring_1 (k:K ring)`;
  `!t (Ap:P ring) hAp chp M0 f0 e0.
      prime t /\ t divides N /\ ~(t EXP 2 divides N) /\
      DVR Ap /\
      (?mp. maximal_ideal Ap mp /\ adically_complete Ap mp /\
            FINITE(ring_carrier(quotient_ring Ap mp))) /\
      ring_char Ap = 0 /\
      ring_homomorphism ((O:R ring),Ap) hAp /\ finite_algebra (O,Ap) hAp /\
      (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
      ring_homomorphism
       (hecke_local_algebra O (gamma0_hecke_algebra N sp) (k:K ring) pl
          theta,Ap) chp /\
      (!c. c IN ring_carrier O
           ==> chp (hecke_local_structure O (gamma0_hecke_algebra N sp) k pl
                      theta c) = hAp c) /\
      (!x. x IN ring_carrier
                 (hecke_local_algebra O (gamma0_hecke_algebra N sp) k pl
                    theta) /\
           ring_unit Ap (chp x)
           ==> ring_unit (hecke_local_algebra O (gamma0_hecke_algebra N sp)
                            k pl theta) x) /\
      M0 divides N /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
      gamma0_normalized_eigenform M0 2 f0 /\
      ring_monomorphism
       (subring_generated complex_ring
         {qcoefficient (&1) f0 l | l | prime l /\ ~(l divides M0) /\
          ~(l IN sp)},
        Ap) e0 /\
      (!l. prime l /\ ~(l IN sp)
           ==> e0 (qcoefficient (&1) f0 l) =
               chp (hecke_local_projection O (gamma0_hecke_algebra N sp) k
                      pl theta (heckerest N (hecke l 2))))
      ==> t divides M0 /\
          (qcoefficient (&1) f0 t = Cx(&1)
           ==> (thetabar:num+int->K) (INL t) = ring_1 k) /\
          (qcoefficient (&1) f0 t = --Cx(&1)
           ==> thetabar (INL t) = ring_neg k (ring_1 k))`];;

(* ========================================================================= *)
(* Section 2. The statement and its derivation.                              *)
(* ========================================================================= *)

(* The statement from the parts of the statement of the first file: the     *)
(* same outer variables without tq; the hypotheses                          *)
(* qbar_setting qb, FINITE sp, p IN sp, FINITE (ring_carrier k), the common *)
(* antecedent of MLRSQ_RUNG_MAPS, L1, L2, L3 at the level N and L3 at the   *)
(* upper level, the two corner realizations, the clauses on rT and on rT',  *)
(* on the points, the frame; the witnesses im, jm, dl; the 56 clauses.      *)

let mlrsqt_step_build (outer,blocks,(im,jm),clauses,rung,(dl,dlx,cls_dl)) =
  let kkv = mlrsqt_kk in
  let qk = mk_comb(`qi:num->num`,kkv) in
  let lv = `l:L ring` in
  let ren = mlrsqt_rename_bound "l" "l1" in
  let lsub tm =
    let t1 = inst [`:L`,`:R`; `:A`,`:Q`] tm in
    let fs = frees t1 in
    let s1 = try [lv,mlrsqt_var fs "O"] with Failure _ -> [] in
    let s2 = try [qk,mlrsqt_var fs "q"] with Failure _ -> [] in
    ren(vsubst (s1 @ s2) t1) in
  let corner = el 2 blocks in
  let tyth = hd(snd(dest_type(type_of(lhand(el 0 corner))))) in
  let tyth_r = type_subst [`:R`,`:L`] tyth in
  let tyap = mk_fun_ty
    (mk_type("prod",[mk_fun_ty tyth_r bool_ty; mk_fun_ty tyth_r bool_ty]))
    bool_ty in
  let lev = map (inst [tyap,`:P`]) mlrsqt_level_tpl in
  let l3' = vsubst [`N * q EXP 2`,`N:num`;
                    `theta':((complex->complex)->complex->complex)->K`,
                    `theta:((complex->complex)->complex->complex)->K`;
                    `thetabar':num+int->K`,`thetabar:num+int->K`]
                   (el 2 lev) in
  let level = map lsub lev @ [lsub l3'] in
  let setting = [el 0 (el 0 blocks); el 1 (el 0 blocks); `(p:num) IN sp`;
                 el 2 (el 0 blocks)] in
  let hblocks = [setting; el 1 blocks; level] @
                map (fun i -> el i blocks) (2--7) in
  let outer' = butlast outer in
  let stm = list_mk_forall(outer',
    mk_imp(list_mk_conj(flat hblocks),
      list_mk_exists([im; jm; dl],list_mk_conj cls_dl))) in
  if frees stm <> [] then failwith "mlrsqt_step_build: not closed" else
  outer',hblocks,level,stm;;

(* THE DERIVATION. core_th = the theorem of the first file for the family;  *)
(* a_th, a2_th, b_th, c_th = the Hecke element at q, the inequality, the    *)
(* rank clauses, the rank inequality.                                       *)

let mlrsqt_step_prove (strict:bool) (core_th:thm)
      ((outer,blocks,(im,jm),clauses,rung,(dl,dlx,cls_dl)) as parts)
      (a_th,a2_th,b_th,c_th) =
  let outer',hblocks,level,stm = mlrsqt_step_build parts in
  let hyp_tm = list_mk_conj(flat hblocks) in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let pool,ring,ring' =
    mlrsqt_core_pool strict outer' (butlast blocks @ [[]]) pool0 in
  let ov = mlrsqt_var outer' in
  let kkv = ov "kk" and l = ov "l" in
  let qk = mk_comb(ov "qi",kkv) in
  let n' = mlrsqt_up `N:num` in
  let use = mlrsqt_use outer' in
  let tq = last outer in
  (* the level clauses L1, L2 of the upper level; rT is unramified at q *)
  let d5 = use pool ["N",ov "N"; "p",ov "p"; "q",qk; "k",ov "k";
                     "tb",ov "thetabar"; "tb'",ov "thetabar'"]
               MLRSQT_LEVEL_UP_SQ in
  let unr = mlrsqt_mp pool
    (SPEC qk (mlrsqt_from_pool pool0 (el 3 (el 4 blocks)))) in
  let pool1 = d5 :: unr :: pool in
  (* the Hecke element at q *)
  let a1 = mlrsqt_spec outer' ["qb",ov "qb"; "O",l; "q",qk] a_th in
  let a2 = mlrsqt_mp pool1 a1 in
  let tq0,tqb = dest_exists(concl a2) in
  let tqths = CONJUNCTS(ASSUME(vsubst [tq,tq0] tqb)) in
  (* the ranks *)
  let i73 = CONJUNCT1(use pool1 ["O",l] b_th) in
  let ne = use (i73 :: tqths @ pool1) ["O",l; "q",qk; "tq",tq] a2_th in
  let primed = map (fun s -> s,ov (s ^ "'"))
    ["theta"; "thetabar"; "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e"] in
  let rk' = CONJUNCTS(use pool1
    (["N",n'; "O",l; "piT",ov "piT'"] @ primed) b_th) in
  let rle = use pool1 ["O",l; "q",qk] c_th in
  (* the first file *)
  let core = mlrsqt_mp
    (ne :: el 0 rk' :: el 1 rk' :: rle :: tqths @ pool0)
    (SPECL outer core_th) in
  (* the three witnesses *)
  let ims,cb = strip_exists(concl core) in
  let im0 = el 0 ims and jm0 = el 1 ims in
  let target = vsubst [im0,im; jm0,jm] (list_mk_conj cls_dl) in
  let dlx0 = lhand(el 51 (conjuncts cb)) in
  if not(aconv (vsubst [dlx0,dl] target) cb) then
    failwith "mlrsqt_step_prove: the clauses" else
  let e3 = mk_exists(dl,target) in
  let e2 = mk_exists(jm0,e3) in
  let e1 = mk_exists(im0,e2) in
  let th1 = EXISTS (e1,im0) (EXISTS (e2,jm0) (EXISTS (e3,dlx0) (ASSUME cb))) in
  let th2 = CHOOSE (jm0,ASSUME(mk_exists(jm0,cb))) th1 in
  let th3 = CHOOSE (im0,core) th2 in
  let th4 = CHOOSE (tq,a2) th3 in
  let th5 = GENL outer' (DISCH hyp_tm th4) in
  if aconv (concl th5) stm then th5
  else failwith "mlrsqt_step_prove: the statement";;

(* ========================================================================= *)
(* Section 3. The two theorems.                                              *)
(* ========================================================================= *)

let ML_RUNG_SQ_TSIDE =
  mlrsqt_step_prove false MLRSQT_RUNG_CLAUSES mlrsqt_rung_clauses_parts
    (ML_T1_HECKE_AT_Q,ML_T1_HECKE_AT_Q_NE,ML_T1_CORNER_RANK,
     ML_T1_RUNG_RANK_LE);;

the_interface := ml_aut_rungsq_tside_step_saved_interface;;
type_invention_error := ml_aut_rungsq_tside_step_saved_tie;;
