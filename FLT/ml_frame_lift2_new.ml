(* ========================================================================= *)
(* Modularity lifting, the frame: the third lift of a semistable elliptic    *)
(* curve to an eigenform of a SQUAREFREE level, through the ladder with two  *)
(* kinds of rungs.                                                           *)
(*                                                                           *)
(*   ML_LIFT_MULT_NEW2  the curve is multiplicative at p and NO squarefree   *)
(*                      level prime to p carries its residual system: the    *)
(*                      residual system is carried by the level N0 * p (the  *)
(*                      strict ladder with the cut: the top theorem          *)
(*                      ML_RT2_STRICT).                                      *)
(*                                                                           *)
(* k an algebraic closure of the rationals, (A1,..,A6) a semistable integral *)
(* model with nonzero discriminant, p an odd prime with irreducible          *)
(* p-torsion at which the model is not good, N0 squarefree and prime to p    *)
(* with the primes other than p at which the p-torsion is ramified. Then     *)
(* there is a normalized eigenform of weight two of a squarefree level, all  *)
(* of whose primes are bad for the model, with the coefficients ec_ap of the *)
(* curve at the good primes other than p: the antecedent of ML_EXACT_SQF     *)
(* (FLT/ml_frame_exact.ml). It stands beside ML_LIFT_GOOD2 and               *)
(* ML_LIFT_MULT_OLD2 of FLT/ml_frame_lift2.ml, whose header describes        *)
(* the ladder.                                                               *)
(*                                                                           *)
(* THE INPUTS. The Hecke data of the strict ladder (ML_LIFT3_HECKE_NEW of    *)
(* FLT/ml_rt_chain3_strict.ml) is a statement without inputs. It is          *)
(* opened by code (mll2n_open), at the types of the coefficient ring of      *)
(* ML_LIFT_COEFF_DATA and of its residue field, never typed here. The rule   *)
(* is general: inputs of the Hecke statement (closed ones in front of its    *)
(* binders, others after them at the field and the prime) would stand in the *)
(* theorem of this file in the same places, and the theorem carries the      *)
(* premises under which that statement was derived, if it has any            *)
(* (mll2_prove). The proof uses no input.                                    *)
(*                                                                           *)
(* How the proof goes (the skeleton of ML_LIFT_MULT_OLD2, by its tactics).   *)
(* (1) to (4): MLL2_FRONT1_TAC at the level N0 * p of the residual           *)
(* modularity, MLL2_FRONT2_TAC with the Tate module (ML_LIFT2_TATE_MULT: it  *)
(* is strictly ordinary at p, with cyclotomic determinant). (5) In the place *)
(* of the residual conditions "ordinary, flat, tangent bound" of the other   *)
(* two lifts: the character chi = det rw of the decomposition group at p     *)
(* with its three clauses (ML_LIFT_CHI of FLT/ml_frame_lift_new.ml):         *)
(* it lifts the cyclotomic character modulo p, the residual representation   *)
(* satisfies strict_ordinary_condition for it, and it is cyclotomic          *)
(* p-adically. (6) The Hecke data (MLL2_HECKE_TAC). (7), (8) The top theorem *)
(* ML_RT2_STRICT, trace 2 on inertia at the primes qi, the eigenform of      *)
(* the point and ML_LIFT2_HINGE (MLL2_TOP_TAC); the level of the eigenform   *)
(* may be divisible by p, which is a bad prime here.                         *)
(*                                                                           *)
(* The ring of the Hecke statement. The statement names its coefficient ring *)
(* O where the tactics of FLT/ml_frame_lift2.ml go by the name l of the      *)
(* R = T theorems: mll2n_open specializes that binder to the variable l (and *)
(* accepts a statement that names it l).                                     *)
(*                                                                           *)
(* Loading. FLT/ml_frame_lift2.ml first (the tactics with the prefix         *)
(* MLL2_, the lemmas ML_LIFT2_..; its chain is read as in its own load and   *)
(* holds the files of the two other Hecke statements and FLT/                *)
(* ml_rt_top.ml with ML_RT2_STRICT), then FLT/ml_frame_lift_new.ml           *)
(* (ML_LIFT_CHI) and FLT/ml_rt_chain3_strict.ml, which binds                 *)
(* ML_LIFT3_HECKE_NEW to the derived statement. A needs                      *)
(* line of a file that is not named here holds a file that the text below    *)
(* no longer reads. type_invention_error is off before                       *)
(* every needs line. For its own text the file calls prioritize_int,         *)
(* _complex, _num, _real (real on top) with type_invention_error on, and     *)
(* restores the interface and the flag at the end.                           *)
(* ========================================================================= *)

let ml_frame_lift2_new_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_frame_lift2.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_lift_new.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/ml_rt_chain2_strict.ml";;
type_invention_error := false;;
(* ML_LIFT3_HECKE_NEW (the Hecke side of the strict ladder).                 *)
needs "FLT/ml_rt_chain3_strict.ml";;
type_invention_error := ml_frame_lift2_new_saved_tie;;

let ml_frame_lift2_new_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* mll2n_open hk: mll2_open of FLT/ml_frame_lift2.ml for a statement hk      *)
(* = |- C1 ==> .. ==> !qb k r .. . O1 ==> .. ==> FRAME ==> ?.. whose binder  *)
(* of the coefficient ring is named O (or l). The inputs C in front; the     *)
(* inputs O after the binders, at the field k:A ring and the prime p; and    *)
(* the theorem with these inputs as premises, generalized over the other     *)
(* binders, the ring under the name l: C, O |- !k r .. l .. . FRAME ==> ?..  *)
(* The types: the ring is that of ML_LIFT_COEFF_DATA, the residue field its  *)
(* quotient. An input in which another binder occurs is refused.             *)
(* ------------------------------------------------------------------------- *)

let mll2n_open (hk:thm) : term list * term list * thm =
  let rec front t = if is_imp t then front(rand t) else t in
  let vs0 = fst(strip_forall(front(concl hk))) in
  let named nm v = fst(dest_var v) = nm in
  let ring = if exists (named "l") vs0 then "l" else "O" in
  let ty nm =
    try type_of(find (named nm) vs0)
    with Failure _ -> failwith ("mll2n_open: no binder " ^ nm) in
  let tyin = itlist2 type_match [ty "qb"; ty "k"; ty ring]
    [`:A ring`; `:((num->complex->bool)->bool)ring`;
     `:(num->complex->bool)ring`] [] in
  let rec strip ins th =
    if is_imp(concl th) && not(mll2_is_frame(concl th)) then
      let a = lhand(concl th) in strip (ins @ [a]) (MP th (ASSUME a))
    else ins,th in
  let cl,th1 = strip [] (INST_TYPE tyin hk) in
  let vs = fst(strip_forall(concl th1)) in
  let kv = `k:A ring` and pv = `p:num` in
  let ws = map (fun v ->
    let nm = fst(dest_var v) in
    if nm = "qb" then kv else if nm = "p" then pv
    else if nm = ring then mk_var("l",type_of v) else v) vs in
  let op,th2 = strip [] (SPECL ws th1) in
  let rest = filter (fun v -> not(v = kv) && not(v = pv)) ws in
  if not(mll2_is_frame(concl th2)) then failwith "mll2n_open: no frame"
  else if exists (fun i -> exists (fun v -> vfree_in v i) rest) (cl @ op)
  then failwith "mll2n_open: an input with another variable of the frame"
  else cl,op,GENL rest th2;;

(* ------------------------------------------------------------------------- *)
(* The curve is multiplicative at p and no squarefree level prime to p       *)
(* carries the residual system: it is carried at the level N0 * p. Step (5): *)
(* the character chi of the decomposition group at p (ML_LIFT_CHI).          *)
(* ------------------------------------------------------------------------- *)

let mll2_new_cl,mll2_new_op,mll2_new_hecke = mll2n_open ML_LIFT3_HECKE_NEW;;

let ML_LIFT_MULT_NEW2 = mll2_prove
 (mll2_final_tm mll2_new_cl mll2_new_op
  `!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) N0.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
     ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
     ec_semistable_model (A1,A2,A3,A4,A6) /\
     ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
     ~ec_good_prime_for (A1,A2,A3,A4,A6) p /\ squarefree N0 /\
     (!q. prime q /\ ~(q = p)
          ==> (q divides N0 <=>
               ~ec_galois_unramified_at (subfield_generated k {},k) I
                  (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) p q)) /\
     ~(p divides N0) /\
     ~(?N'. ~(N' = 0) /\ ~(p divides N') /\ squarefree N' /\
            ec_residually_modular_of_level (A1,A2,A3,A4,A6) p N') /\
     ec_residually_modular_of_level (A1,A2,A3,A4,A6) p (N0 * p)
     ==> ?N (fm:complex->complex).
            squarefree N /\
            (!q. prime q /\ q divides N
                 ==> ~ec_good_prime_for (A1,A2,A3,A4,A6) q) /\
            gamma0_normalized_eigenform N 2 fm /\
            (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
                 ~(l = p)
                 ==> qcoefficient (&1) fm l =
                     Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l)))`,
  MLL2_INPUTS_TAC THEN
  MLL2_FRONT1_TAC `(N0:num) * p` THEN MLL2_FRONT2_TAC ML_LIFT2_TATE_MULT THEN
  W(fun (asl,w) ->
    let v = mll2_fv asl in
    MLL2_LEMMA_TAC
     ["v",mk_comb(v "Vq",v "p"); "m",mk_comb(v "M",v "p")] ML_LIFT_CHI) THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:(A->A)->num->complex->bool`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  MLL2_HECKE_TAC mll2_new_hecke THEN
  MLL2_TOP_TAC ML_RT2_STRICT);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_frame_lift2_new_saved_interface;;
type_invention_error := ml_frame_lift2_new_saved_tie;;
