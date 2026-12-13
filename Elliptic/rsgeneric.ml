(* ========================================================================= *)
(* The Rubin-Silverberg family, part 3: the generic member and               *)
(* specialization.                                                           *)
(*                                                                           *)
(*   the group law of a Weierstrass curve specializes along a local          *)
(*   subring O of a field (elements with nonzero image invertible in O):     *)
(*   sums of points with coordinates in O whose specializations are not      *)
(*   opposite (EC_SPECIALIZE_ADD), and every i P1 + j P2 for points whose    *)
(*   specializations are independent of order n (EC_SPECIALIZE_SPAN)         *)
(*   a rational function field K(tt): transcendence, generation, lifts of    *)
(*   automorphisms (RS_GENERIC_FIELD), and evaluation at tt = t on the       *)
(*   local ring of t (RS_GENERIC_EVALUATION)                                 *)
(*   for rational a, b <> 0, l, t0 and a Klein datum u0, the member at t0    *)
(*   has 5-torsion Galois-isomorphic to that of y^2 = x^3 + a x + b          *)
(*   (RS_MEMBER_TORSION_GALOIS_ISO): the generic sections over K(T)          *)
(*   specialize to bases at t = 0 and t = t0 on which the Galois group acts  *)
(*   by the same matrices                                                    *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/rsdescent.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_rsgeneric_iface = !the_interface;;
let ellport_rsgeneric_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Specialization of the group law.                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Pushing ev through ring expressions. SPL_EV_CLAUSES and SPL_EV_INV give   *)
(* the closure and image rules; SPL_EV_RULE applies them to an L-expression  *)
(* in elements of O, inverses and divisions included.                        *)
(* ------------------------------------------------------------------------- *)

let SPL_EV_CLAUSES = prove
 (`!(L:A ring) (K:B ring) O ev.
        O subring_of L /\ ring_homomorphism(subring_generated L O,K) ev
        ==> (ring_0 L IN O /\ ev(ring_0 L) = ring_0 K) /\
            (ring_1 L IN O /\ ev(ring_1 L) = ring_1 K) /\
            (!n. ring_of_num L n IN O /\
                 ev(ring_of_num L n) = ring_of_num K n) /\
            (!x x'. x IN O /\ ev x = x'
                    ==> ring_neg L x IN O /\
                        ev(ring_neg L x) = ring_neg K x') /\
            (!n x x'. x IN O /\ ev x = x'
                      ==> ring_pow L x n IN O /\
                          ev(ring_pow L x n) = ring_pow K x' n) /\
            (!x x' y y'. (x IN O /\ ev x = x') /\ (y IN O /\ ev y = y')
                         ==> ring_add L x y IN O /\
                             ev(ring_add L x y) = ring_add K x' y') /\
            (!x x' y y'. (x IN O /\ ev x = x') /\ (y IN O /\ ev y = y')
                         ==> ring_sub L x y IN O /\
                             ev(ring_sub L x y) = ring_sub K x' y') /\
            (!x x' y y'. (x IN O /\ ev x = x') /\ (y IN O /\ ev y = y')
                         ==> ring_mul L x y IN O /\
                             ev(ring_mul L x y) = ring_mul K x' y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun r -> MP_TAC(MATCH_MP r th))
     [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
      RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_NEG;
      RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_ADD;
      RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL]) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED;
                  RING_OF_NUM_SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NUM; IN_SUBRING_NEG;
               IN_SUBRING_POW; IN_SUBRING_ADD; IN_SUBRING_SUB;
               IN_SUBRING_MUL] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let SPL_EV_INV = prove
 (`!(L:A ring) (K:B ring) O ev.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O)
        ==> (!x x'. (x IN O /\ ev x = x') /\ ~(x' = ring_0 K)
                    ==> ring_inv L x IN O /\
                        ev(ring_inv L x) = ring_inv K x') /\
            (!x x' y y'. (x IN O /\ ev x = x') /\ (y IN O /\ ev y = y') /\
                         ~(y' = ring_0 K)
                         ==> ring_div L x y IN O /\
                             ev(ring_div L x y) = ring_div K x' y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `K:B ring`; `O:A->bool`; `ev:A->B`]
    SPL_EV_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN O ==> (ev:A->B) x IN ring_carrier K`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated L (O:A->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN O ==> x IN ring_carrier L` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `x':B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv L x IN (O:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `~(x:A = ring_0 L)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_mul L x (ring_inv L x) = ring_1 (L:A ring)`
    MP_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `ev:A->B`) THEN ASM_SMT_TAC[];
    DISCH_TAC THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ring_div] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* SPL_EV_RULE cth ith tm, with cth and ith the conclusions of the two      *)
(* lemmas above, proves asms |- tm IN O /\ ev tm = tm', for an L-expression  *)
(* tm and its K-image tm' (atoms x go to ev x); asms are x IN O for atoms x  *)
(* and ~(t' = ring_0 K) for the images of inverted terms. ith may be TRUTH. *)
(* ------------------------------------------------------------------------- *)

let SPL_EV_RULE (cth:thm) (ith:thm) =
  let pth_0,cth = CONJ_PAIR cth in
  let pth_1,cth = CONJ_PAIR cth in let pth_num,cth = CONJ_PAIR cth in
  let pth_neg,cth = CONJ_PAIR cth in let pth_pow,cth = CONJ_PAIR cth in
  let pth_add,cth = CONJ_PAIR cth in let pth_sub,pth_mul = CONJ_PAIR cth in
  let pth_inv, pth_div =
    try CONJ_PAIR ith with Failure _ -> TRUTH,TRUTH in
  let zero = rand(rand(concl pth_0)) in
  let evf = rator(lhand(rand(concl pth_0))) in
  let memb = lhand(concl pth_0) in
  let inc = rator(rator memb) and otm = rand memb in
  let atom tm = CONJ (ASSUME(mk_comb(mk_comb(inc,tm),otm)))
                     (REFL(mk_comb(evf,tm))) in
  let nz th = ASSUME(mk_neg(mk_eq(rand(rand(concl th)),zero))) in
  let rec mterm tm =
    match tm with
      Comb(Const("ring_0",_),_) -> pth_0
    | Comb(Const("ring_1",_),_) -> pth_1
    | Comb(Comb(Const("ring_of_num",_),_),n) -> SPEC n pth_num
    | Comb(Comb(Const("ring_neg",_),_),s) -> MATCH_MP pth_neg (mterm s)
    | Comb(Comb(Const("ring_inv",_),_),s) ->
        let ths = mterm s in MATCH_MP pth_inv (CONJ ths (nz ths))
    | Comb(Comb(Comb(Const("ring_pow",_),_),s),n) ->
        MATCH_MP (SPEC n pth_pow) (mterm s)
    | Comb(Comb(Comb(Const("ring_add",_),_),s),t) ->
        MATCH_MP pth_add (CONJ (mterm s) (mterm t))
    | Comb(Comb(Comb(Const("ring_sub",_),_),s),t) ->
        MATCH_MP pth_sub (CONJ (mterm s) (mterm t))
    | Comb(Comb(Comb(Const("ring_mul",_),_),s),t) ->
        MATCH_MP pth_mul (CONJ (mterm s) (mterm t))
    | Comb(Comb(Comb(Const("ring_div",_),_),s),t) ->
        let tht = mterm t in
        MATCH_MP pth_div (CONJ (mterm s) (CONJ tht (nz tht)))
    | _ -> atom tm in
  mterm;;

(* ------------------------------------------------------------------------- *)
(* Tactics using the assumptions labelled "spl_ev" (the conclusion of        *)
(* SPL_EV_CLAUSES) and optionally "spl_inv" (that of SPL_EV_INV). The side   *)
(* facts of SPL_EV_RULE must be assumptions (up to alpha).                   *)
(*  - SPL_EV_TAC proves conjunctions of goals tm IN O, ev tm = tm' and       *)
(*    tm' = ev tm, with tm' syntactically the K-image of tm.                 *)
(*  - SPL_EV_REWRITE_TAC rewrites every ev tm in the goal, with tm headed by *)
(*    a ring operation of L, to the K-image of tm.                           *)
(* ------------------------------------------------------------------------- *)

let SPL_EV_GET (asl:(string*thm)list) =
  let cth = snd(find (fun (s,_) -> s = "spl_ev") asl) in
  let ith = try snd(find (fun (s,_) -> s = "spl_inv") asl)
            with Failure _ -> TRUTH in
  let evf = rator(lhand(rand(concl(CONJUNCT1 cth)))) in
  let check th =
    let miss = filter (fun h -> not(exists (fun (_,a) -> aconv (concl a) h)
                                           asl)) (hyp th) in
    if miss = [] then th
    else failwith("SPL_EV: missing assumption " ^
                  string_of_term(hd miss)) in
  cth,ith,evf,(fun tm -> check(SPL_EV_RULE cth ith tm));;

let SPL_EV_TAC : tactic =
  let rec tac (asl,w as g) =
    let _,_,evf,rule = SPL_EV_GET asl in
    if is_conj w then (CONJ_TAC THEN tac) g
    else if is_comb w && is_comb(rator w) &&
            (match rator(rator w) with Const("IN",_) -> true | _ -> false)
    then ACCEPT_TAC(CONJUNCT1(rule(lhand w))) g
    else
      let l,r = dest_eq w in
      if is_comb r && rator r = evf then
        let th = CONJUNCT2(rule(rand r)) in
        (GEN_REWRITE_TAC RAND_CONV [th] THEN REFL_TAC) g
      else if is_comb l && rator l = evf then
        let th = CONJUNCT2(rule(rand l)) in
        (GEN_REWRITE_TAC LAND_CONV [th] THEN REFL_TAC) g
      else failwith "SPL_EV_TAC: goal form" in
  tac;;

let SPL_EV_REWRITE_TAC : tactic =
  let ops = ["ring_0"; "ring_1"; "ring_of_num"; "ring_neg"; "ring_inv";
             "ring_pow"; "ring_add"; "ring_sub"; "ring_mul"; "ring_div"] in
  let is_op t = match fst(strip_comb t) with
                  Const(s,_) -> mem s ops | _ -> false in
  fun (asl,w as g) ->
    let _,_,evf,rule = SPL_EV_GET asl in
    let tms = find_terms (fun t -> is_comb t && rator t = evf &&
                                   is_op(rand t)) w in
    let ths = map (fun t -> CONJUNCT2(rule(rand t))) tms in
    let ths' = filter (fun th -> not(lhs(concl th) = rhs(concl th))) ths in
    if ths' = [] then failwith "SPL_EV_REWRITE_TAC: nothing to do"
    else PURE_REWRITE_TAC ths' g;;

(* ------------------------------------------------------------------------- *)
(* Points with coordinates in O specialize to points of the curve with the   *)
(* specialized coefficients.                                                 *)
(* ------------------------------------------------------------------------- *)

let SPL_EC_CURVE_EV = prove
 (`!(L:A ring) (K:B ring) O ev a1 a2 a3 a4 a6 x y.
        O subring_of L /\ ring_homomorphism(subring_generated L O,K) ev /\
        a1 IN O /\ a2 IN O /\ a3 IN O /\ a4 IN O /\ a6 IN O /\
        x IN O /\ y IN O /\ ec_curve(L,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_curve(K,ev a1,ev a2,ev a3,ev a4,ev a6) (SOME(ev x,ev y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN O ==> (ev:A->B) x IN ring_carrier K`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated L (O:A->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  UNDISCH_TAC `ec_curve(L,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
  REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ev:A->B` o check (is_eq o concl)) THEN
  MP_TAC(ISPECL [`L:A ring`; `K:B ring`; `O:A->bool`; `ev:A->B`]
    SPL_EV_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "spl_ev") THEN
  SPL_EV_REWRITE_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The group law specializes (chord and tangent cases).                      *)
(* ------------------------------------------------------------------------- *)

let EC_SPECIALIZE_ADD = prove
 (`!(L:A ring) (K:B ring) O ev a1 a2 a3 a4 a6 x1 y1 x2 y2.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\ a1 IN O /\
        a2 IN O /\ a3 IN O /\ a4 IN O /\ a6 IN O /\ x1 IN O /\ y1 IN O /\
        x2 IN O /\ y2 IN O /\ ec_curve(L,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(L,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(ec_add(K,ev a1,ev a2,ev a3,ev a4,ev a6) (SOME(ev x1,ev y1))
           (SOME(ev x2,ev y2)) = NONE) /\
        (ev x1 = ev x2 /\ ev y1 = ev y2 ==> x1 = x2 /\ y1 = y2)
        ==> ?x3 y3. ec_add(L,a1,a2,a3,a4,a6) (SOME(x1,y1))
             (SOME(x2,y2)) = SOME(x3,y3) /\
            x3 IN O /\
            y3 IN O /\
            ec_add(K,ev a1,ev a2,ev a3,ev a4,ev a6) (SOME(ev x1,ev y1))
             (SOME(ev x2,ev y2)) = SOME(ev x3,ev y3)`,
  MAP_EVERY X_GEN_TAC [`L:A ring`; `K:B ring`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `K:B ring`; `O:A->bool`; `ev:A->B`]
    SPL_EV_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "spl_ev")] THEN
  MP_TAC(ISPECL [`L:A ring`; `K:B ring`; `O:A->bool`; `ev:A->B`]
    SPL_EV_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "spl_inv")] THEN
  SUBGOAL_THEN `!x:A. x IN O ==> (ev:A->B) x IN ring_carrier K`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated L (O:A->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  ASM_CASES_TAC `(ev:A->B) x1 = ev x2` THENL
   [SUBGOAL_THEN `(ev:A->B) y1 = ev y2` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`K:B ring`; `(ev:A->B) a1`; `(ev:A->B) a2`;
                     `(ev:A->B) a3`; `(ev:A->B) a4`; `(ev:A->B) a6`;
                     `(ev:A->B) x2`; `(ev:A->B) y1`; `(ev:A->B) y2`]
        EC_CURVE_SAME_X) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
        CONJ_TAC THENL
         [FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)); ALL_TAC] THEN
        MATCH_MP_TAC SPL_EC_CURVE_EV THEN
        MAP_EVERY EXISTS_TAC [`L:A ring`; `O:A->bool`] THEN
        ASM_REWRITE_TAC[];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `~(ec_add(K,(ev:A->B) a1,ev a2,ev a3,ev a4,ev a6)
             (SOME(ev x1,ev y1)) (SOME(ev x2,ev y2)) = NONE)` THEN
        ASM_REWRITE_TAC[EC_ADD_EQ_NONE]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
    SUBGOAL_THEN
     `~(ring_add K ((ev:A->B) y1)
          (ring_add K (ev y1) (ring_add K (ring_mul K (ev a1) (ev x1))
                                          (ev a3))) = ring_0 K)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(ec_add(K,(ev:A->B) a1,ev a2,ev a3,ev a4,ev a6)
           (SOME(ev x1,ev y1)) (SOME(ev x1,ev y1)) = NONE)` THEN
      REWRITE_TAC[EC_ADD_EQ_NONE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_add K (ring_mul K (ring_of_num K 2) ((ev:A->B) y1))
          (ring_add K (ring_mul K (ev a1) (ev x1)) (ev a3)) = ring_0 K)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`K:B ring`; `(ev:A->B) y1`;
       `ring_add K (ring_mul K ((ev:A->B) a1) (ev x1)) (ev a3)`]
        EC_DOUBLE_DENOM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_ADD; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_add L y1 (ring_add L y1 (ring_add L (ring_mul L a1 x1) a3)) =
        ring_0 (L:A ring))`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `ev:A->B`) THEN SPL_EV_REWRITE_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ; GSYM CONJ_ASSOC;
                RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
    SPL_EV_TAC;
    SUBGOAL_THEN `~(x1:A = x2)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((ev:A->B) x1 = ev x2)` THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_sub K ((ev:A->B) x2) (ev x1) = ring_0 K)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ; GSYM CONJ_ASSOC;
                RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
    SPL_EV_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Group lemmas for the span: points p1, p2 of order dividing n and points   *)
(* q1, q2 independent of order n.                                            *)
(* ------------------------------------------------------------------------- *)

let SPL_GROUP_EQ_ID = prove
 (`!G (H:B group) (p1:A) p2 q1 q2 n i j.
        p1 IN group_carrier G /\ p2 IN group_carrier G /\
        group_pow G p1 n = group_id G /\ group_pow G p2 n = group_id G /\
        (!i j. group_mul H (group_pow H q1 i) (group_pow H q2 j) =
               group_id H
               ==> n divides i /\ n divides j) /\
        group_mul H (group_pow H q1 i) (group_pow H q2 j) = group_id H
        ==> group_mul G (group_pow G p1 i) (group_pow G p2 j) = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow G (p1:A) i = group_id G /\ group_pow G p2 j = group_id G`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_POW_EQ_ID_DIVISOR THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID]]);;

let SPL_GROUP_EQ_AXIS = prove
 (`!G (H:B group) (p:A) q n j.
        p IN group_carrier G /\ q IN group_carrier H /\
        group_pow G p n = group_id G /\
        (!j. group_pow H q j = group_id H ==> n divides j) /\
        group_pow H q j = q
        ==> group_pow G p j = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
   (SPEC `j:num` num_CASES) THENL
   [SUBGOAL_THEN `n:num = 1` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_ONE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_POW_1] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[group_pow] THEN MESON_TAC[];
      REWRITE_TAC[group_pow] THEN ASM_MESON_TAC[GROUP_POW_1]];
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[group_pow; GROUP_RID_EQ; GROUP_POW] THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_pow G (p:A) m = group_id G` SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_POW_EQ_ID_DIVISOR THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GROUP_MUL_RID]]]);;

let SPL_GROUP_EQ_GEN = prove
 (`!G (H:B group) (p1:A) p2 q1 q2 n i j.
        p1 IN group_carrier G /\ p2 IN group_carrier G /\
        q1 IN group_carrier H /\ q2 IN group_carrier H /\ ~(n = 0) /\
        group_pow G p1 n = group_id G /\ group_pow G p2 n = group_id G /\
        group_pow H q2 n = group_id H /\
        (!i j. group_mul H (group_pow H q1 i) (group_pow H q2 j) =
               group_id H
               ==> n divides i /\ n divides j) /\
        group_mul H (group_pow H q1 i) (group_pow H q2 j) = q1
        ==> group_mul G (group_pow G p1 i) (group_pow G p2 j) = p1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
   (SPEC `i:num` num_CASES) THENL
   [SUBGOAL_THEN `group_pow H (q2:B) j = q1` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `q1:B`)) THEN
      ASM_SIMP_TAC[group_pow; GROUP_MUL_LID; GROUP_POW];
      ALL_TAC] THEN
    MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n0:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `SUC n0 = 1` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_ONE] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `(n0:num) * j`]) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_SIMP_TAC[GROUP_POW_1] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rand(concl th) = `q1:B`)) THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
      REWRITE_TAC[ARITH_RULE `j + n0 * j = SUC n0 * j`] THEN
      ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN `p1 = group_id G /\ group_pow G (p2:A) j = group_id G`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[GROUP_POW_1];
        MATCH_MP_TAC GROUP_POW_EQ_ID_DIVISOR THEN EXISTS_TAC `1` THEN
        ASM_REWRITE_TAC[DIVIDES_1]];
      REWRITE_TAC[group_pow] THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ID]];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `q1:B`)) THEN
    ASM_SIMP_TAC[group_pow; GSYM GROUP_MUL_ASSOC; GROUP_POW; GROUP_MUL;
                 GROUP_RID_EQ] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `H:B group`; `p1:A`; `p2:A`; `q1:B`; `q2:B`;
                   `n:num`; `m:num`; `j:num`] SPL_GROUP_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_RID_EQ; GROUP_POW; GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The span for abstract groups: a relation rel between the two groups that  *)
(* is kept by adding p1 on the left (q1 on the other side), and likewise p2  *)
(* and q2, except when q1 R' = 1 or when R' = q1 but R is not p1, holds      *)
(* between all p1^i p2^j and q1^i q2^j.                                      *)
(* ------------------------------------------------------------------------- *)

let SPL_SPAN_ABSTRACT = prove
 (`!G (H:B group) (rel:A->B->bool) p1 p2 q1 q2 n.
        p1 IN group_carrier G /\ p2 IN group_carrier G /\
        q1 IN group_carrier H /\ q2 IN group_carrier H /\ ~(n = 0) /\
        group_pow G p1 n = group_id G /\ group_pow G p2 n = group_id G /\
        (!i j. group_mul H (group_pow H q1 i) (group_pow H q2 j) =
               group_id H
               ==> n divides i /\ n divides j) /\
        rel (group_id G) (group_id H) /\
        (!R'. rel (group_id G) R' ==> R' = group_id H) /\
        (!R R'. R IN group_carrier G /\ R' IN group_carrier H /\
                rel R R' /\ ~(group_mul H q1 R' = group_id H) /\
                (R' = q1 ==> R = p1)
                ==> rel (group_mul G p1 R) (group_mul H q1 R')) /\
        (!R R'. R IN group_carrier G /\ R' IN group_carrier H /\
                rel R R' /\ ~(group_mul H q2 R' = group_id H) /\
                (R' = q2 ==> R = p2)
                ==> rel (group_mul G p2 R) (group_mul H q2 R'))
        ==> !i j. rel (group_mul G (group_pow G p1 i) (group_pow G p2 j))
                      (group_mul H (group_pow H q1 i) (group_pow H q2 j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
   (zip ["p1"; "p2"; "q1"; "q2"; "n"; "p1n"; "p2n"; "ind"; "s0"; "s0'";
         "st1"; "st2"] (CONJUNCTS th))) THEN
  REMOVE_THEN "s0'" (LABEL_TAC "s0'" o
    GEN_REWRITE_RULE BINDER_CONV [GSYM CONTRAPOS_THM]) THEN
  SUBGOAL_THEN `!j. group_pow H (q2:B) j = group_id H ==> n divides j`
  (LABEL_TAC "ind0") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "ind" (MP_TAC o SPECL [`0`; `j:num`]) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[group_pow; GROUP_MUL_LID; GROUP_POW; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. rel (group_pow G (p2:A) j) (group_pow H (q2:B) j)`
  (LABEL_TAC "axis") THENL
   [INDUCT_TAC THENL [ASM_REWRITE_TAC[group_pow]; ALL_TAC] THEN
    REWRITE_TAC[group_pow] THEN
    ASM_CASES_TAC
     `group_mul H q2 (group_pow H q2 j) = group_id (H:B group)` THENL
     [SUBGOAL_THEN
       `group_mul G p2 (group_pow G p2 j) = group_id (G:A group)`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`G:A group`; `H:B group`; `p1:A`; `p2:A`; `q1:B`;
                     `q2:B`; `n:num`; `0`; `SUC j`] SPL_GROUP_EQ_ID) THEN
      ASM_REWRITE_TAC[group_pow] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; GROUP_POW; GROUP_MUL];
      USE_THEN "st2" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW] THEN
      DISCH_TAC THEN MATCH_MP_TAC(ISPECL [`G:A group`; `H:B group`]
        SPL_GROUP_EQ_AXIS) THEN
      MAP_EVERY EXISTS_TAC [`q2:B`; `n:num`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow H (q2:B) n = group_id H` (LABEL_TAC "q2n") THENL
   [REMOVE_THEN "s0'" (MP_TAC o SPEC `group_pow H (q2:B) n`) THEN
    MATCH_MP_TAC(TAUT `b ==> (~a ==> ~b) ==> a`) THEN
    USE_THEN "axis" (MP_TAC o SPEC `n:num`) THEN
    USE_THEN "p2n" SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[group_pow; GROUP_MUL_LID; GROUP_POW]; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[group_pow] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_POW] THEN
  ASM_CASES_TAC
   `group_mul H q1 (group_mul H (group_pow H q1 i) (group_pow H q2 j)) =
    group_id (H:B group)` THENL
   [SUBGOAL_THEN
     `group_mul G p1 (group_mul G (group_pow G p1 i) (group_pow G p2 j)) =
      group_id (G:A group)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`G:A group`; `H:B group`; `p1:A`; `p2:A`; `q1:B`;
                   `q2:B`; `n:num`; `SUC i`; `j:num`] SPL_GROUP_EQ_ID) THEN
    ASM_REWRITE_TAC[group_pow] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_POW; GROUP_MUL];
    USE_THEN "st1" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW; GROUP_MUL] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `H:B group`; `p1:A`; `p2:A`; `q1:B`;
                   `q2:B`; `n:num`; `i:num`; `j:num`] SPL_GROUP_EQ_GEN) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Adding a point with coordinates in O to a specialized pair, and the span  *)
(* of two points of order dividing n with independent specializations of     *)
(* order n.                                                                  *)
(* ------------------------------------------------------------------------- *)

let SPL_SPAN_STEP = prove
 (`!(L:A ring) (K:B ring) O ev a1 a2 a3 a4 a6 x0 y0 R R'.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\
        a1 IN O /\ a2 IN O /\ a3 IN O /\ a4 IN O /\ a6 IN O /\
        x0 IN O /\ y0 IN O /\
        ec_curve(L,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_curve(L,a1,a2,a3,a4,a6) R /\
        ((R = NONE /\ R' = NONE) \/
         (?x y. R = SOME(x,y) /\ x IN O /\ y IN O /\
                R' = SOME(ev x,ev y))) /\
        ~(ec_add(K,ev a1,ev a2,ev a3,ev a4,ev a6) (SOME(ev x0,ev y0)) R' =
          NONE) /\
        (R' = SOME(ev x0,ev y0) ==> R = SOME(x0,y0))
        ==> (ec_add(L,a1,a2,a3,a4,a6) (SOME(x0,y0)) R = NONE /\
             ec_add(K,ev a1,ev a2,ev a3,ev a4,ev a6) (SOME(ev x0,ev y0)) R' =
             NONE) \/
            (?x y. ec_add(L,a1,a2,a3,a4,a6) (SOME(x0,y0)) R = SOME(x,y) /\
                   x IN O /\ y IN O /\
                   ec_add(K,ev a1,ev a2,ev a3,ev a4,ev a6)
                     (SOME(ev x0,ev y0)) R' = SOME(ev x,ev y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISJ2_TAC THENL
   [ASM_REWRITE_TAC[ec_add] THEN
    MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN ASM_REWRITE_TAC[];
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    MATCH_MP_TAC EC_SPECIALIZE_ADD THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]]);;

let EC_SPECIALIZE_SPAN = prove
 (`!(L:A ring) (K:B ring) O ev a1 a2 a3 a4 a6 x1 y1 x2 y2 n.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\ a1 IN O /\
        a2 IN O /\ a3 IN O /\ a4 IN O /\ a6 IN O /\ x1 IN O /\ y1 IN O /\
        x2 IN O /\ y2 IN O /\ ~(ec_disc(L,a1,a2,a3,a4,a6) = ring_0 L) /\
        ~(ec_disc(K,ev a1,ev a2,ev a3,ev a4,ev a6) = ring_0 K) /\
        ec_curve(L,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(L,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\ ~(n = 0) /\
        group_pow (ec_group(L,a1,a2,a3,a4,a6)) (SOME(x1,y1)) n = NONE /\
        group_pow (ec_group(L,a1,a2,a3,a4,a6)) (SOME(x2,y2)) n = NONE /\
        (!i j. group_mul (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
          (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
            (SOME(ev x1,ev y1))
            i)
          (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
            (SOME(ev x2,ev y2))
            j) = NONE ==>
         n divides i /\ n divides j)
        ==> !i j.
             (group_mul (ec_group(L,a1,a2,a3,a4,a6))
               (group_pow (ec_group(L,a1,a2,a3,a4,a6)) (SOME(x1,y1)) i)
               (group_pow (ec_group(L,a1,a2,a3,a4,a6))
                 (SOME(x2,y2))
                 j) = NONE /\
              group_mul (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
               (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
                 (SOME(ev x1,ev y1))
                 i)
               (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
                 (SOME(ev x2,ev y2))
                 j) = NONE) \/
            (?x y. group_mul (ec_group(L,a1,a2,a3,a4,a6))
              (group_pow (ec_group(L,a1,a2,a3,a4,a6)) (SOME(x1,y1)) i)
              (group_pow (ec_group(L,a1,a2,a3,a4,a6))
                (SOME(x2,y2))
                j) = SOME(x,y) /\
             x IN O /\
             y IN O /\
             group_mul (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
              (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
                (SOME(ev x1,ev y1))
                i)
              (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
                (SOME(ev x2,ev y2))
                j) = SOME(ev x,ev y))`,
  MAP_EVERY X_GEN_TAC [`L:A ring`; `K:B ring`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN O ==> x IN ring_carrier L` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN O ==> (ev:A->B) x IN ring_carrier K`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated L (O:A->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(L:A ring,a1,a2,a3,a4,a6)`;
    `ec_group(K:B ring,(ev:A->B) a1,ev a2,ev a3,ev a4,ev a6)`;
    `\(R:(A#A)option) (R':(B#B)option).
        (R = NONE /\ R' = NONE) \/
        (?x y. R = SOME(x,y) /\ x IN O /\ y IN O /\
               R' = SOME((ev:A->B) x,ev y))`;
    `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`;
    `SOME((ev:A->B) x1,ev y1)`; `SOME((ev:A->B) x2,ev y2)`; `n:num`]
   SPL_SPAN_ABSTRACT) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `(!P. P IN group_carrier(ec_group(L,a1,a2,a3,a4,a6)) <=>
         ec_curve(L:A ring,a1,a2,a3,a4,a6) P) /\
    group_id(ec_group(L,a1,a2,a3,a4,a6)) = NONE`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
    REWRITE_TAC[IN] THEN ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!P. P IN group_carrier(ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6)) <=>
         ec_curve(K:B ring,ev a1,ev a2,ev a3,ev a4,ev a6) P) /\
    group_id(ec_group(K,(ev:A->B) a1,ev a2,ev a3,ev a4,ev a6)) = NONE`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
    REWRITE_TAC[IN] THEN ASM_SIMP_TAC[EC_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[option_DISTINCT] THEN NO_TAC) THEN
  TRY(ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SPL_EC_CURVE_EV THEN
      MAP_EVERY EXISTS_TAC [`L:A ring`; `O:A->bool`] THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  (SUBGOAL_THEN
    `group_mul(ec_group(L,a1,a2,a3,a4,a6)) =
     ec_add(L:A ring,a1,a2,a3,a4,a6) /\
     group_mul(ec_group(K,(ev:A->B) a1,ev a2,ev a3,ev a4,ev a6)) =
     ec_add(K,ev a1,ev a2,ev a3,ev a4,ev a6)`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC SPL_SPAN_STEP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rational function field K(tt) and evaluation.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Fraction identities in a field (FIELD_DIV_EQ_DIV of algebra.ml gives      *)
(* a/b = c/d <=> ad = cb).                                                   *)
(* ------------------------------------------------------------------------- *)

let GFD_FIELD_DIV_ADD = prove
 (`!f a b c d:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f)
        ==> ring_div f (ring_add f (ring_mul f a d) (ring_mul f c b))
                       (ring_mul f b d) =
            ring_add f (ring_div f a b) (ring_div f c d)`,
  FIELD_TAC);;

let GFD_FIELD_DIV_MUL = prove
 (`!f a b c d:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f)
        ==> ring_div f (ring_mul f a c) (ring_mul f b d) =
            ring_mul f (ring_div f a b) (ring_div f c d)`,
  FIELD_TAC);;

let GFD_FIELD_DIV_NEG = prove
 (`!f a b:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f
        ==> ring_div f (ring_neg f a) b = ring_neg f (ring_div f a b)`,
  SIMP_TAC[ring_div; RING_MUL_LNEG; RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* Fraction arithmetic in a ring: if b x = a and d y = c then (bd)(x + y) =  *)
(* ad + cb, (bd)(xy) = ac and b(-x) = -a; if moreover xy = 1 then ay = b.    *)
(* ------------------------------------------------------------------------- *)

let GFD_FRAC_ADD = prove
 (`!r a b c d x y:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r b x = a /\ ring_mul r d y = c
        ==> ring_mul r (ring_mul r b d) (ring_add r x y) =
            ring_add r (ring_mul r a d) (ring_mul r c b)`,
  RING_TAC);;

let GFD_FRAC_MUL = prove
 (`!r a b c d x y:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r b x = a /\ ring_mul r d y = c
        ==> ring_mul r (ring_mul r b d) (ring_mul r x y) = ring_mul r a c`,
  RING_TAC);;

let GFD_FRAC_NEG = prove
 (`!r a b x:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r b x = a
        ==> ring_mul r b (ring_neg r x) = ring_neg r a`,
  RING_TAC);;

let GFD_FRAC_INV = prove
 (`!r a b x y:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r b x = a /\ ring_mul r x y = ring_1 r
        ==> ring_mul r a y = b`,
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The local ring at a homomorphism e : R -> K inside a field L containing   *)
(* R (via the monomorphism E): the elements f with E(q) f = E(p), e(q) <> 0, *)
(* form a subring O of L, and f |-> e(p)/e(q) is a homomorphism O -> K.      *)
(* ------------------------------------------------------------------------- *)

let GFD_LOC_SUBRING = prove
 (`!(R:B ring) (L:C ring) (K:A ring) (E:B->C) (e:B->A) O.
        field K /\ ring_homomorphism(R,L) E /\ ring_homomorphism(R,K) e /\
        (!f. f IN O <=>
             f IN ring_carrier L /\
             ?p q. p IN ring_carrier R /\ q IN ring_carrier R /\
                   ~(e q = ring_0 K) /\ ring_mul L (E q) f = E p)
        ==> O subring_of L`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mem")))) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier R ==> (E:B->C) x IN ring_carrier L) /\
    (!x. x IN ring_carrier R ==> (e:B->A) x IN ring_carrier K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t
     (ASSUME `ring_homomorphism(R,L) (E:B->C)`)))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t
     (ASSUME `ring_homomorphism(R,K) (e:B->A)`)))
   [RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_MUL] THEN
  REWRITE_TAC[subring_of; SUBSET] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "mem" (fun th -> SIMP_TAC[th]);
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[RING_0] THEN
    MAP_EVERY EXISTS_TAC [`ring_0 R:B`; `ring_1 R:B`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; FIELD_NONTRIVIAL];
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[RING_1] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 R:B`; `ring_1 R:B`] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; FIELD_NONTRIVIAL];
    X_GEN_TAC `x:C` THEN USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_neg R p:B`; `q:B`] THEN
    ASM_SIMP_TAC[RING_NEG] THEN MATCH_MP_TAC GFD_FRAC_NEG THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p':B` (X_CHOOSE_THEN `q':B` STRIP_ASSUME_TAC)))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add R (ring_mul R p q') (ring_mul R p' q):B`;
      `ring_mul R q q':B`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; FIELD_MUL_EQ_0] THEN
    MATCH_MP_TAC GFD_FRAC_ADD THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p':B` (X_CHOOSE_THEN `q':B` STRIP_ASSUME_TAC)))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_mul R p p':B`; `ring_mul R q q':B`] THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
    MATCH_MP_TAC GFD_FRAC_MUL THEN ASM_SIMP_TAC[]]);;

let GFD_LOC_HOM = prove
 (`!(R:B ring) (L:C ring) (K:A ring) (E:B->C) (e:B->A) O ev.
        field K /\ ring_homomorphism(R,L) E /\ ring_homomorphism(R,K) e /\
        O subring_of L /\
        (!f. f IN O <=>
             f IN ring_carrier L /\
             ?p q. p IN ring_carrier R /\ q IN ring_carrier R /\
                   ~(e q = ring_0 K) /\ ring_mul L (E q) f = E p) /\
        (!f p q. f IN ring_carrier L /\ p IN ring_carrier R /\
                 q IN ring_carrier R /\ ~(e q = ring_0 K) /\
                 ring_mul L (E q) f = E p
                 ==> ev f = ring_div K (e p) (e q))
        ==> ring_homomorphism(subring_generated L O,K) ev`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "ev")))))) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier R ==> (E:B->C) x IN ring_carrier L) /\
    (!x. x IN ring_carrier R ==> (e:B->A) x IN ring_carrier K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t
     (ASSUME `ring_homomorphism(R,L) (E:B->C)`)))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t
     (ASSUME `ring_homomorphism(R,K) (e:B->A)`)))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING o
    check (fun th -> concl th = `(O:C->bool) subring_of L`)) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC))) THEN
    USE_THEN "ev" (MP_TAC o SPECL [`x:C`; `p:B`; `q:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[];
    USE_THEN "ev"
     (MP_TAC o SPECL [`ring_0 L:C`; `ring_0 R:B`; `ring_1 R:B`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; FIELD_NONTRIVIAL];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_DIV_1; RING_0];
    USE_THEN "ev"
     (MP_TAC o SPECL [`ring_1 L:C`; `ring_1 R:B`; `ring_1 R:B`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_1; RING_MUL_LID; FIELD_NONTRIVIAL];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_DIV_1; RING_1];
    X_GEN_TAC `x:C` THEN USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC))) THEN
    USE_THEN "ev" (MP_TAC o SPECL [`x:C`; `p:B`; `q:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ev" (MP_TAC o SPECL
     [`ring_neg L x:C`; `ring_neg R p:B`; `q:B`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG] THEN MATCH_MP_TAC GFD_FRAC_NEG THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GFD_FIELD_DIV_NEG];
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p':B` (X_CHOOSE_THEN `q':B` STRIP_ASSUME_TAC)))) THEN
    USE_THEN "ev" (MP_TAC o SPECL [`x:C`; `p:B`; `q:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ev" (MP_TAC o SPECL [`y:C`; `p':B`; `q':B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ev" (MP_TAC o SPECL
     [`ring_add L x y:C`;
      `ring_add R (ring_mul R p q') (ring_mul R p' q):B`;
      `ring_mul R q q':B`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL; FIELD_MUL_EQ_0] THEN
      MATCH_MP_TAC GFD_FRAC_ADD THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    MATCH_MP_TAC GFD_FIELD_DIV_ADD THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p':B` (X_CHOOSE_THEN `q':B` STRIP_ASSUME_TAC)))) THEN
    USE_THEN "ev" (MP_TAC o SPECL [`x:C`; `p:B`; `q:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ev" (MP_TAC o SPECL [`y:C`; `p':B`; `q':B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ev" (MP_TAC o SPECL
     [`ring_mul L x y:C`; `ring_mul R p p':B`; `ring_mul R q q':B`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
      MATCH_MP_TAC GFD_FRAC_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC GFD_FIELD_DIV_MUL THEN ASM_SIMP_TAC[]]);;

let GFD_LOC_INV = prove
 (`!(R:B ring) (L:C ring) (K:A ring) (E:B->C) (e:B->A) O ev.
        field L /\ field K /\ ring_monomorphism(R,L) E /\
        ring_homomorphism(R,K) e /\
        (!f. f IN O <=>
             f IN ring_carrier L /\
             ?p q. p IN ring_carrier R /\ q IN ring_carrier R /\
                   ~(e q = ring_0 K) /\ ring_mul L (E q) f = E p) /\
        (!f p q. f IN ring_carrier L /\ p IN ring_carrier R /\
                 q IN ring_carrier R /\ ~(e q = ring_0 K) /\
                 ring_mul L (E q) f = E p
                 ==> ev f = ring_div K (e p) (e q))
        ==> !f. f IN O /\ ~(ev f = ring_0 K) ==> ring_inv L f IN O`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "ev")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier R ==> (E:B->C) x IN ring_carrier L) /\
    (!x. x IN ring_carrier R ==> (e:B->A) x IN ring_carrier K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `x:C` THEN USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC))) MP_TAC) THEN
  USE_THEN "ev" (MP_TAC o SPECL [`x:C`; `p:B`; `q:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((E:B->C) p = ring_0 L)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `L:C ring`; `E:B->C`; `p:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((e:B->A) (ring_0 R) = ring_0 K)` THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(R,K) (e:B->A)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:C = ring_0 L)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul L ((E:B->C) q) (ring_0 L) = E p` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV] THEN
  MAP_EVERY EXISTS_TAC [`q:B`; `p:B`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GFD_FRAC_INV THEN EXISTS_TAC `x:C` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]);;

let GFD_FRAC_CROSS = prove
 (`!r a b c d x:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r b x = a /\ ring_mul r d x = c
        ==> ring_mul r a d = ring_mul r c b`,
  RING_TAC);;

(* The value e(p)/e(q) does not depend on the representation E(q) f = E(p).  *)

let GFD_LOC_WD = prove
 (`!(R:B ring) (L:C ring) (K:A ring) (E:B->C) (e:B->A) f p q p' q'.
        field K /\ ring_monomorphism(R,L) E /\ ring_homomorphism(R,K) e /\
        f IN ring_carrier L /\
        p IN ring_carrier R /\ q IN ring_carrier R /\
        p' IN ring_carrier R /\ q' IN ring_carrier R /\
        ~(e q = ring_0 K) /\ ~(e q' = ring_0 K) /\
        ring_mul L (E q) f = E p /\ ring_mul L (E q') f = E p'
        ==> ring_div K (e p) (e q) = ring_div K (e p') (e q')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier R ==> (E:B->C) x IN ring_carrier L) /\
    (!x. x IN ring_carrier R ==> (e:B->A) x IN ring_carrier K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul R p q' = ring_mul R p' (q:B)` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism(R,L) (E:B->C)`)] THEN
    MATCH_MP_TAC GFD_FRAC_CROSS THEN EXISTS_TAC `f:C` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_DIV] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `e:B->A`) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism(R,K) (e:B->A)`)]);;

(* The local ring and the evaluation map, with their characterizations.      *)

let GFD_LOCAL_EVAL = prove
 (`!(R:B ring) (L:C ring) (K:A ring) (E:B->C) (e:B->A).
        field L /\ field K /\ ring_monomorphism(R,L) E /\
        ring_homomorphism(R,K) e
        ==> ?O ev. O subring_of L /\
                   ring_homomorphism(subring_generated L O,K) ev /\
                   (!f. f IN O /\ ~(ev f = ring_0 K) ==> ring_inv L f IN O) /\
                   (!f. f IN O <=>
                        f IN ring_carrier L /\
                        ?p q. p IN ring_carrier R /\ q IN ring_carrier R /\
                              ~(e q = ring_0 K) /\ ring_mul L (E q) f = E p) /\
                   (!f p q. f IN ring_carrier L /\ p IN ring_carrier R /\
                            q IN ring_carrier R /\ ~(e q = ring_0 K) /\
                            ring_mul L (E q) f = E p
                            ==> ev f = ring_div K (e p) (e q))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `O = {f | f IN ring_carrier L /\
             ?p q. p IN ring_carrier R /\ q IN ring_carrier R /\
                   ~((e:B->A) q = ring_0 K) /\
                   ring_mul L ((E:B->C) q) f = E p}` THEN
  ABBREV_TAC
   `ev = \f. @y. ?p q. p IN ring_carrier R /\ q IN ring_carrier R /\
                       ~((e:B->A) q = ring_0 K) /\
                       ring_mul L ((E:B->C) q) f = E p /\
                       y = ring_div K (e p) (e q)` THEN
  SUBGOAL_THEN
   `!f. f IN O <=>
        f IN ring_carrier L /\
        ?p q. p IN ring_carrier R /\ q IN ring_carrier R /\
              ~((e:B->A) q = ring_0 K) /\ ring_mul L ((E:B->C) q) f = E p`
  ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f p q. f IN ring_carrier L /\ p IN ring_carrier R /\
            q IN ring_carrier R /\ ~((e:B->A) q = ring_0 K) /\
            ring_mul L ((E:B->C) q) f = E p
            ==> (ev:C->A) f = ring_div K (e p) (e q)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "ev" THEN BETA_TAC THEN
    MATCH_MP_TAC(MESON[SELECT_AX]
     `!P c:A. P c /\ (!y. P y ==> y = c) ==> (@y. P y) = c`) THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`p:B`; `q:B`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:A` THEN
      DISCH_THEN(X_CHOOSE_THEN `p':B` (X_CHOOSE_THEN `q':B`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:B ring`; `L:C ring`; `K:A ring`; `E:B->C`;
                     `e:B->A`; `f:C`; `p':B`; `q':B`; `p:B`; `q:B`]
        GFD_LOC_WD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `L:C ring`; `K:A ring`; `E:B->C`; `e:B->A`;
                 `O:C->bool`] GFD_LOC_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `L:C ring`; `K:A ring`; `E:B->C`; `e:B->A`;
                 `O:C->bool`; `ev:C->A`] GFD_LOC_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `L:C ring`; `K:A ring`; `E:B->C`; `e:B->A`;
                 `O:C->bool`; `ev:C->A`] GFD_LOC_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`O:C->bool`; `ev:C->A`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* An automorphism G of L compatible with g on K and fixing tt acts on p(tt) *)
(* by moving the coefficients of p by g.                                     *)
(* ------------------------------------------------------------------------- *)

let GFD_POLY_EXTEND_LIFT = prove
 (`!(K:A ring) (L:C ring) iota tt g G p.
        ring_homomorphism(K,L) iota /\ tt IN ring_carrier L /\
        ring_homomorphism(K,K) g /\ ring_homomorphism(L,L) G /\
        (!x. x IN ring_carrier K ==> G(iota x) = iota(g x)) /\ G tt = tt /\
        p IN ring_carrier(poly_ring K (:1))
        ==> G(poly_extend (K,L) iota (\v. tt) p) =
            poly_extend (K,L) iota (\v. tt) (g o p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `L:C ring`; `iota:A->C`; `(:1)`;
                 `\v:1. (tt:C)`; `G:C->C`; `p:(1->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(K,L) ((iota:A->C) o (g:A->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `K:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `poly_extend (K,L) ((iota:A->C) o (g:A->A)) (\v:1. (tt:C)) p` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
    ASM_SIMP_TAC[o_THM; IN_UNIV];
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; o_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at tt = t on the local ring of t in K(tt).                     *)
(* ------------------------------------------------------------------------- *)

let RS_GENERIC_EVALUATION = prove
 (`!(K:A ring) (L:C ring) iota tt t.
        field K /\ field L /\ ring_monomorphism(K,L) iota /\
        tt IN ring_carrier L /\
        (!p. p IN ring_carrier(poly_ring K (:1)) /\
         poly_extend (K,L) iota (\v. tt) p = ring_0 L ==>
         p = ring_0 (poly_ring K (:1))) /\
        (!f. f IN ring_carrier L ==>
         ?p q. p IN ring_carrier(poly_ring K (:1)) /\
         q IN ring_carrier(poly_ring K (:1)) /\
         ~(q = ring_0 (poly_ring K (:1))) /\
         ring_mul L (poly_extend (K,L) iota (\v. tt) q) f =
         poly_extend (K,L) iota (\v. tt) p) /\
        t IN ring_carrier K
        ==> ?O ev. O subring_of L /\
            ring_homomorphism(subring_generated L O,K) ev /\
            (!f. f IN O /\ ~(ev f = ring_0 K) ==> ring_inv L f IN O) /\
            (!x. x IN ring_carrier K ==> iota x IN O /\ ev(iota x) = x) /\
            tt IN O /\
            ev tt = t /\
            (!p. p IN ring_carrier(poly_ring K (:1)) ==>
             poly_extend (K,L) iota (\v. tt) p IN O /\
             ev(poly_extend (K,L) iota (\v. tt) p) = poly_eval K p t) /\
            (!g G. ring_automorphism K g /\
             ring_automorphism L G /\
             (!x. x IN ring_carrier K ==>
              G(iota x) = iota(g x)) /\ G tt = tt /\ g t = t ==>
             !f. f IN O ==> G f IN O /\ ev(G f) = g(ev f))`,
  MAP_EVERY X_GEN_TAC [`K:A ring`; `L:C ring`; `iota:A->C`; `tt:C`; `t:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "trans")
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_monomorphism(poly_ring K (:1),L)
      (poly_extend (K,L) (iota:A->C) (\v:1. tt))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "trans" MATCH_ACCEPT_TAC];
    REMOVE_THEN "trans" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring K (:1),K) (\p. poly_eval (K:A ring) p t)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EVAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (K:A ring) (:1)`; `L:C ring`; `K:A ring`;
                 `poly_extend (K,L) (iota:A->C) (\v:1. tt)`;
                 `\p. poly_eval (K:A ring) p t`] GFD_LOCAL_EVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `O:C->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `ev:C->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "ev"))))) THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring K (:1))
        ==> poly_extend (K,L) (iota:A->C) (\v:1. tt) p IN O /\
            (ev:C->A)(poly_extend (K,L) iota (\v. tt) p) = poly_eval K p t`
  (LABEL_TAC "P") THENL
   [X_GEN_TAC `p:(1->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_1(poly_ring K (:1)) IN ring_carrier(poly_ring K (:1)) /\
      ~(poly_eval K (ring_1(poly_ring K (:1))) t = ring_0 (K:A ring)) /\
      ring_mul L (poly_extend (K,L) (iota:A->C) (\v:1. tt)
                   (ring_1(poly_ring K (:1))))
                 (poly_extend (K,L) iota (\v. tt) (p:(1->num)->A)) =
      poly_extend (K,L) iota (\v. tt) p`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_1;
        MATCH_MP RING_HOMOMORPHISM_1 (MATCH_MP
         RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
          `ring_monomorphism(poly_ring K (:1),L)
             (poly_extend (K,L) (iota:A->C) (\v:1. tt))`));
        BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
          `ring_homomorphism(poly_ring K (:1),K)
             (\p. poly_eval (K:A ring) p t)`))] THEN
      ASM_SIMP_TAC[POLY_EXTEND; RING_MUL_LID; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[POLY_EXTEND] THEN
      MAP_EVERY EXISTS_TAC
       [`p:(1->num)->A`; `ring_1(poly_ring (K:A ring) (:1))`] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "ev" (MP_TAC o SPECL
       [`poly_extend (K,L) (iota:A->C) (\v:1. tt) p`; `p:(1->num)->A`;
        `ring_1(poly_ring (K:A ring) (:1))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_EXTEND]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
          `ring_homomorphism(poly_ring K (:1),K)
             (\p. poly_eval (K:A ring) p t)`))] THEN
      SIMP_TAC[RING_DIV_1; POLY_EVAL]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "P" (MP_TAC o SPEC `poly_const K (x:A):(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    SIMP_TAC[POLY_EXTEND_CONST; POLY_EVAL_CONST;
             ASSUME `ring_homomorphism(K,L) (iota:A->C)`;
             ASSUME `(x:A) IN ring_carrier K`];
    USE_THEN "P" (MP_TAC o SPEC `poly_var K one:(1->num)->A`) THEN
    ANTS_TAC THENL [REWRITE_TAC[POLY_VAR; IN_UNIV]; ALL_TAC] THEN
    SIMP_TAC[POLY_EXTEND_VAR; POLY_EVAL_VAR;
             ASSUME `ring_homomorphism(K,L) (iota:A->C)`;
             ASSUME `(tt:C) IN ring_carrier L`;
             ASSUME `(t:A) IN ring_carrier K`];
    USE_THEN "P" (MP_TAC o SPEC `poly_var K one:(1->num)->A`) THEN
    ANTS_TAC THENL [REWRITE_TAC[POLY_VAR; IN_UNIV]; ALL_TAC] THEN
    SIMP_TAC[POLY_EXTEND_VAR; POLY_EVAL_VAR;
             ASSUME `ring_homomorphism(K,L) (iota:A->C)`;
             ASSUME `(tt:C) IN ring_carrier L`;
             ASSUME `(t:A) IN ring_carrier K`];
    REMOVE_THEN "P" ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `G:C->C`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(K,K) (g:A->A) /\ ring_homomorphism(K,K) g /\
    ring_homomorphism(L,L) (G:C->C)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_automorphism]) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `f:C` THEN USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p:(1->num)->A` (X_CHOOSE_THEN `q:(1->num)->A`
     STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(g:A->A) o p IN ring_carrier(poly_ring K (:1)) /\
    (g:A->A) o q IN ring_carrier(poly_ring K (:1)) /\
    poly_eval K ((g:A->A) o p) t = g(poly_eval K p t) /\
    poly_eval K ((g:A->A) o q) t = g(poly_eval K q t) /\
    (G:C->C)(poly_extend (K,L) (iota:A->C) (\v:1. tt) p) =
    poly_extend (K,L) iota (\v. tt) ((g:A->A) o p) /\
    (G:C->C)(poly_extend (K,L) (iota:A->C) (\v:1. tt) q) =
    poly_extend (K,L) iota (\v. tt) ((g:A->A) o q)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
      TRANS_TAC EQ_TRANS `poly_eval K ((g:A->A) o p) (g t)` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_EVAL_HOMOMORPHIC_IMAGE THEN
        ASM_REWRITE_TAC[]];
      TRANS_TAC EQ_TRANS `poly_eval K ((g:A->A) o q) (g t)` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC POLY_EVAL_HOMOMORPHIC_IMAGE THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC GFD_POLY_EXTEND_LIFT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GFD_POLY_EXTEND_LIFT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(poly_eval K ((g:A->A) o q) t = ring_0 K)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`K:A ring`; `K:A ring`; `g:A->A`;
                   `poly_eval (K:A ring) q t`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[POLY_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(G:C->C) f IN ring_carrier L` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `L:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul L (poly_extend (K,L) (iota:A->C) (\v:1. tt) ((g:A->A) o q))
               ((G:C->C) f) =
    poly_extend (K,L) iota (\v. tt) (g o (p:(1->num)->A))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      rand(concl th) =
      `poly_extend (K,L) (iota:A->C) (\v:1. tt) ((g:A->A) o q)`)) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      rand(concl th) =
      `poly_extend (K,L) (iota:A->C) (\v:1. tt) ((g:A->A) o p)`)) THEN
    UNDISCH_TAC
     `ring_mul L (poly_extend (K,L) (iota:A->C) (\v:1. tt) q) f =
      poly_extend (K,L) iota (\v. tt) (p:(1->num)->A)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism(L,L) (G:C->C)`)) THEN
    ASM_REWRITE_TAC[POLY_EXTEND];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`(g:A->A) o (p:(1->num)->A)`; `(g:A->A) o (q:(1->num)->A)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ev" (MP_TAC o SPECL
   [`(G:C->C) f`; `(g:A->A) o (p:(1->num)->A)`;
    `(g:A->A) o (q:(1->num)->A)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ev" (MP_TAC o SPECL [`f:C`; `p:(1->num)->A`; `q:(1->num)->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(MATCH_MP FIELD_HOMOMORPHISM_DIV
   (CONJ (ASSUME `field (K:A ring)`)
         (ASSUME `ring_homomorphism(K,K) (g:A->A)`))) THEN
  REWRITE_TAC[POLY_EVAL]);;

(* ------------------------------------------------------------------------- *)
(* The rational function field K(tt): the fraction field of K[tt].           *)
(* ------------------------------------------------------------------------- *)

let RS_GENERIC_FIELD = prove
 (`!(K:A ring).
        field K
        ==> ?(L:((((1->num)->A)#((1->num)->A))->bool) ring) iota tt. field L /\
            ring_monomorphism(K,L) iota /\
            tt IN ring_carrier L /\
            (!p. p IN ring_carrier(poly_ring K (:1)) /\
             poly_extend (K,L) iota (\v. tt) p = ring_0 L ==>
             p = ring_0 (poly_ring K (:1))) /\
            (!f. f IN ring_carrier L ==>
             ?p q. p IN ring_carrier(poly_ring K (:1)) /\
             q IN ring_carrier(poly_ring K (:1)) /\
             ~(q = ring_0 (poly_ring K (:1))) /\
             ring_mul L (poly_extend (K,L) iota (\v. tt) q) f =
             poly_extend (K,L) iota (\v. tt) p) /\
            (!g. ring_automorphism K g ==>
             ?G. ring_automorphism L G /\
             (!x. x IN ring_carrier K ==>
              G(iota x) = iota(g x)) /\ G tt = tt)`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `h = ring_fractionate (poly_ring (K:A ring) (:1))
          {a | ring_regular (poly_ring K (:1)) a}` THEN
  SUBGOAL_THEN
   `field_of_fractions (poly_ring (K:A ring) (:1),
                        fraction_ring(poly_ring K (:1))) h`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; INTEGRAL_DOMAIN_POLY_RING;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(GEN_REWRITE_RULE I
   [field_of_fractions] th) THEN
   LABEL_TAC "gen" (CONJUNCT2(CONJUNCT2(GEN_REWRITE_RULE I
   [field_of_fractions] th)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_homomorphism(K,fraction_ring(poly_ring K (:1)))
      ((h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool)) o
       poly_const K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (K:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring K (:1))
        ==> poly_extend (K,fraction_ring(poly_ring K (:1)))
              ((h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool)) o
               poly_const K)
              (\v:1. h(poly_var K one)) p = h p`
  (LABEL_TAC "ext") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_EXTEND_UNIQUE THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[o_THM; IN_UNIV; FORALL_ONE_THM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`fraction_ring(poly_ring (K:A ring) (:1))`;
    `(h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool)) o
     poly_const K`;
    `(h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool))
     (poly_var K one)`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (K:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_POLY_CONST];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (K:A ring) (:1)` THEN
    ASM_REWRITE_TAC[POLY_VAR; IN_UNIV];
    X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`poly_ring (K:A ring) (:1)`; `fraction_ring(poly_ring (K:A ring) (:1))`;
      `h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool)`;
      `p:(1->num)->A`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "ext" (MP_TAC o SPEC `p:(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `f:(((1->num)->A)#((1->num)->A))->bool` THEN DISCH_TAC THEN
    USE_THEN "gen" (MP_TAC o SPEC
     `f:(((1->num)->A)#((1->num)->A))->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(K,K) (g:A->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism(poly_ring K (:1),poly_ring K (:1))
      (\p:(1->num)->A. (g:A->A) o p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_POLY_RINGS THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_of_fractions (poly_ring (K:A ring) (:1),
                        fraction_ring(poly_ring K (:1)))
      ((h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool)) o
       (\p:(1->num)->A. (g:A->A) o p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_OF_FRACTIONS_ISOMORPHISM_LEFT THEN
    EXISTS_TAC `poly_ring (K:A ring) (:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `fraction_field_map (poly_ring (K:A ring) (:1),
                        fraction_ring(poly_ring K (:1)))
      (h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool))
      (fraction_ring(poly_ring K (:1)))
      (h o (\p:(1->num)->A. (g:A->A) o p))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_automorphism] THEN
    MATCH_MP_TAC FRACTION_FIELD_MAP_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (K:A ring) (:1)`; `fraction_ring(poly_ring (K:A ring) (:1))`;
    `h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool)`;
    `fraction_ring(poly_ring (K:A ring) (:1))`;
    `(h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool)) o
     (\p:(1->num)->A. (g:A->A) o p)`] FRACTION_FIELD_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `field_of_fractions (poly_ring (K:A ring) (:1),
                          fraction_ring(poly_ring K (:1)))
        ((h:((1->num)->A)->((((1->num)->A)#((1->num)->A))->bool)) o
         (\p:(1->num)->A. (g:A->A) o p))` THEN
    SIMP_TAC[field_of_fractions];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier K
         ==> (g:A->A) o (poly_const K x:(1->num)->A) = poly_const K (g x)) /\
    (g:A->A) o poly_var K one = poly_var K one`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_CONST THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC POLY_COMPOSE_HOMOMORPHISM_VAR THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM; POLY_CONST];
    ASM_SIMP_TAC[o_THM; POLY_VAR; IN_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois isomorphism of 5-torsion for the members.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: carrier facts, and ring and field homomorphisms pushed through    *)
(* the Klein forms, rs_beta, rs_gamma and the family.                        *)
(* ------------------------------------------------------------------------- *)

let MTI_RS_CARRIER = prove
 (`(!(r:A ring) u.
        u IN ring_carrier r ==> rs_klein_v r u IN ring_carrier r) /\
   (!(r:A ring) u.
        u IN ring_carrier r ==> rs_klein_h r u IN ring_carrier r) /\
   (!(r:A ring) u.
        u IN ring_carrier r ==> rs_klein_t r u IN ring_carrier r) /\
   (!(r:A ring) n d.
        n IN ring_carrier r /\ d IN ring_carrier r
        ==> rs_klein_vhom r n d IN ring_carrier r) /\
   (!(r:A ring) n d.
        n IN ring_carrier r /\ d IN ring_carrier r
        ==> rs_klein_hhom r n d IN ring_carrier r) /\
   (!(r:A ring) n d.
        n IN ring_carrier r /\ d IN ring_carrier r
        ==> rs_klein_thom r n d IN ring_carrier r) /\
   (!(r:A ring) u.
        u IN ring_carrier r ==> rs_beta r u IN ring_carrier r) /\
   (!(r:A ring) u.
        u IN ring_carrier r ==> rs_gamma r u IN ring_carrier r) /\
   (!(r:A ring) u0 l t.
        u0 IN ring_carrier r /\ l IN ring_carrier r /\ t IN ring_carrier r
        ==> rs_num r u0 l t IN ring_carrier r) /\
   (!(r:A ring) u0 l t.
        u0 IN ring_carrier r /\ l IN ring_carrier r /\ t IN ring_carrier r
        ==> rs_den r u0 l t IN ring_carrier r) /\
   (!(r:A ring) a u0 l t.
        a IN ring_carrier r /\ u0 IN ring_carrier r /\
        l IN ring_carrier r /\ t IN ring_carrier r
        ==> rs_family_a r a u0 l t IN ring_carrier r) /\
   (!(r:A ring) b u0 l t.
        b IN ring_carrier r /\ u0 IN ring_carrier r /\
        l IN ring_carrier r /\ t IN ring_carrier r
        ==> rs_family_b r b u0 l t IN ring_carrier r) /\
   (!(r:A ring) u.
        u IN ring_carrier r ==> rs_klein_x r u IN ring_carrier r) /\
   (!(r:A ring) u.
        u IN ring_carrier r ==> rs_klein_y r u IN ring_carrier r)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rs_klein_v; rs_klein_h; rs_klein_t; rs_klein_vhom;
              rs_klein_hhom; rs_klein_thom; rs_beta; rs_gamma; rs_num;
              rs_den; rs_family_a; rs_family_b; rs_klein_x; rs_klein_y] THEN
  RING_CARRIER_TAC);;

(* Prove f tm = tm'' from a rule giving hyps |- f tm = tm', discharging the  *)
(* hypotheses by the side tactic and closing tm' = tm'' by fin.             *)

let MTI_IMAGE_TAC (rule:term->thm) (side:tactic) (fin:tactic) : tactic =
  fun (asl,w as g) ->
    let l,r = dest_eq w in
    let th = rule (rand l) in
    let tm' = rand(concl th) in
    (TRANS_TAC EQ_TRANS tm' THEN CONJ_TAC THENL
      [MP_TAC(itlist DISCH (hyp th) th) THEN
       REPEAT(ANTS_TAC THENL [side THEN NO_TAC; ALL_TAC]) THEN
       DISCH_THEN ACCEPT_TAC;
       fin]) g;;

let MTI_HOM_RULE_TAC : tactic =
  FIRST_ASSUM(fun hth ->
    MTI_IMAGE_TAC (RING_HOMOMORPHISM_IMAGE_RULE hth)
      (FIRST_ASSUM ACCEPT_TAC) REFL_TAC);;

let MTI_FHOM_RULE_TAC : tactic =
  FIRST_ASSUM(fun fth -> FIRST_ASSUM(fun hth ->
    MTI_IMAGE_TAC (FIELD_HOMOMORPHISM_IMAGE_RULE fth hth)
      (FIRST_ASSUM ACCEPT_TAC) REFL_TAC));;

let MTI_HOM_V = prove
 (`!r r' (f:A->B) u.
        ring_homomorphism(r,r') f /\ u IN ring_carrier r
        ==> f(rs_klein_v r u) = rs_klein_v r' (f u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_v] THEN MTI_HOM_RULE_TAC);;

let MTI_HOM_H = prove
 (`!r r' (f:A->B) u.
        ring_homomorphism(r,r') f /\ u IN ring_carrier r
        ==> f(rs_klein_h r u) = rs_klein_h r' (f u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_h] THEN MTI_HOM_RULE_TAC);;

let MTI_HOM_T = prove
 (`!r r' (f:A->B) u.
        ring_homomorphism(r,r') f /\ u IN ring_carrier r
        ==> f(rs_klein_t r u) = rs_klein_t r' (f u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_t] THEN MTI_HOM_RULE_TAC);;

let MTI_HOM_VHOM = prove
 (`!r r' (f:A->B) n d.
        ring_homomorphism(r,r') f /\ n IN ring_carrier r /\
        d IN ring_carrier r
        ==> f(rs_klein_vhom r n d) = rs_klein_vhom r' (f n) (f d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_vhom] THEN MTI_HOM_RULE_TAC);;

let MTI_HOM_HHOM = prove
 (`!r r' (f:A->B) n d.
        ring_homomorphism(r,r') f /\ n IN ring_carrier r /\
        d IN ring_carrier r
        ==> f(rs_klein_hhom r n d) = rs_klein_hhom r' (f n) (f d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_hhom] THEN MTI_HOM_RULE_TAC);;

let MTI_HOM_THOM = prove
 (`!r r' (f:A->B) n d.
        ring_homomorphism(r,r') f /\ n IN ring_carrier r /\
        d IN ring_carrier r
        ==> f(rs_klein_thom r n d) = rs_klein_thom r' (f n) (f d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_thom] THEN MTI_HOM_RULE_TAC);;

let MTI_FHOM_BETA = prove
 (`!r r' (f:A->B) u.
        field r /\ ring_homomorphism(r,r') f /\ u IN ring_carrier r
        ==> f(rs_beta r u) = rs_beta r' (f u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_beta; rs_klein_t] THEN
  MTI_FHOM_RULE_TAC);;

let MTI_FHOM_GAMMA = prove
 (`!r r' (f:A->B) u.
        field r /\ ring_homomorphism(r,r') f /\ u IN ring_carrier r
        ==> f(rs_gamma r u) = rs_gamma r' (f u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_gamma; rs_klein_t] THEN
  MTI_FHOM_RULE_TAC);;

let MTI_FHOM_NUM = prove
 (`!r r' (f:A->B) u0 l t.
        field r /\ ring_homomorphism(r,r') f /\ u0 IN ring_carrier r /\
        l IN ring_carrier r /\ t IN ring_carrier r
        ==> f(rs_num r u0 l t) = rs_num r' (f u0) (f l) (f t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_num; rs_beta; rs_klein_t] THEN
  MTI_FHOM_RULE_TAC);;

let MTI_FHOM_DEN = prove
 (`!r r' (f:A->B) u0 l t.
        field r /\ ring_homomorphism(r,r') f /\ u0 IN ring_carrier r /\
        l IN ring_carrier r /\ t IN ring_carrier r
        ==> f(rs_den r u0 l t) = rs_den r' (f u0) (f l) (f t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_den; rs_gamma; rs_klein_t] THEN
  MTI_FHOM_RULE_TAC);;

let MTI_FHOM_FAMILY_A = prove
 (`!r r' (f:A->B) a u0 l t.
        field r /\ ring_homomorphism(r,r') f /\ a IN ring_carrier r /\
        u0 IN ring_carrier r /\ l IN ring_carrier r /\ t IN ring_carrier r
        ==> f(rs_family_a r a u0 l t) =
            rs_family_a r' (f a) (f u0) (f l) (f t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rs_family_a; rs_klein_hhom; rs_klein_h; rs_num; rs_den;
              rs_beta; rs_gamma; rs_klein_t] THEN
  MTI_FHOM_RULE_TAC);;

let MTI_FHOM_FAMILY_B = prove
 (`!r r' (f:A->B) b u0 l t.
        field r /\ ring_homomorphism(r,r') f /\ b IN ring_carrier r /\
        u0 IN ring_carrier r /\ l IN ring_carrier r /\ t IN ring_carrier r
        ==> f(rs_family_b r b u0 l t) =
            rs_family_b r' (f b) (f u0) (f l) (f t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rs_family_b; rs_klein_thom; rs_num; rs_den;
              rs_beta; rs_gamma; rs_klein_t] THEN
  MTI_FHOM_RULE_TAC);;

let MTI_HOM_DATUM = prove
 (`!r r' (f:A->B) a b u.
        ring_monomorphism(r,r') f /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ u IN ring_carrier r
        ==> (rs_klein_datum r' (f a) (f b) (f u) <=>
             rs_klein_datum r a b u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `rs_klein_h r u IN ring_carrier r /\ rs_klein_v r (u:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MTI_RS_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[rs_klein_datum] THEN
  FIND_ASSUM(fun mth -> W(fun (asl,w) ->
    let th = RING_MONOMORPHIC_IMAGE_RULE mth (rand w) in
    MP_TAC(itlist DISCH (hyp th) th)))
   `ring_monomorphism(r,r') (f:A->B)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun hth ->
    ASM_SIMP_TAC[MATCH_MP (REWRITE_RULE[IMP_CONJ] MTI_HOM_H) hth;
                 MATCH_MP (REWRITE_RULE[IMP_CONJ] MTI_HOM_V) hth]));;

(* ------------------------------------------------------------------------- *)
(* Part 2: evaluation on a local subring O of a field L, a ring              *)
(* homomorphism ev from O to K such that elements with nonzero image are     *)
(* invertible in O. Clauses for the ring operations, a rule pushing ev       *)
(* through ring expressions, and its use on the Klein forms and sections.    *)
(* ------------------------------------------------------------------------- *)

let MTI_EV_CLAUSES = prove
 (`!(L:C ring) (K:A ring) O ev.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O)
        ==> (!x. x IN O ==> x IN O /\ ev x = ev x) /\
            (ring_0 L IN O /\ ev(ring_0 L) = ring_0 K) /\
            (ring_1 L IN O /\ ev(ring_1 L) = ring_1 K) /\
            (!n. ring_of_num L n IN O /\
                 ev(ring_of_num L n) = ring_of_num K n) /\
            (!x x'. x IN O /\ ev x = x'
                    ==> ring_neg L x IN O /\
                        ev(ring_neg L x) = ring_neg K x') /\
            (!x x'. x IN O /\ ev x = x'
                    ==> ~(x' = ring_0 K)
                    ==> ring_inv L x IN O /\
                        ev(ring_inv L x) = ring_inv K x') /\
            (!n x x'.
                x IN O /\ ev x = x'
                ==> ring_pow L x n IN O /\
                    ev(ring_pow L x n) = ring_pow K x' n) /\
            (!x x' y y'.
                (x IN O /\ ev x = x') /\ (y IN O /\ ev y = y')
                ==> ring_add L x y IN O /\
                    ev(ring_add L x y) = ring_add K x' y') /\
            (!x x' y y'.
                (x IN O /\ ev x = x') /\ (y IN O /\ ev y = y')
                ==> ring_sub L x y IN O /\
                    ev(ring_sub L x y) = ring_sub K x' y') /\
            (!x x' y y'.
                (x IN O /\ ev x = x') /\ (y IN O /\ ev y = y')
                ==> ring_mul L x y IN O /\
                    ev(ring_mul L x y) = ring_mul K x' y') /\
            (!x x' y y'.
                (x IN O /\ ev x = x') /\ (y IN O /\ ev y = y')
                ==> ~(y' = ring_0 K)
                ==> ring_div L x y IN O /\
                    ev(ring_div L x y) = ring_div K x' y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(fun sub ->
   let cth = MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING sub in
   FIRST_ASSUM((fun hth -> MAP_EVERY (fun th ->
     ASSUME_TAC(REWRITE_RULE[cth; CONJUNCT2 SUBRING_GENERATED;
                             RING_SUB_SUBRING_GENERATED;
                             RING_POW_SUBRING_GENERATED;
                             RING_OF_NUM_SUBRING_GENERATED]
                 (MATCH_MP th hth)))
    [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
     RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_NEG;
     RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_ADD;
     RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
     REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) o
    check (fun th -> can (term_match []
      `ring_homomorphism(subring_generated (L:C ring) O,(K:A ring)) ev`)
      (concl th)))) THEN
  SUBGOAL_THEN
   `!x. x IN O /\ ~((ev:C->A) x = ring_0 K)
        ==> ring_inv L x IN O /\ ev(ring_inv L x) = ring_inv K (ev x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv L (x:C) IN O` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(x:C) IN ring_carrier L` ASSUME_TAC THENL
     [UNDISCH_TAC `(O:C->bool) SUBSET ring_carrier L` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x = ring_0 (L:C ring))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((ev:C->A) (ring_0 L) = ring_0 K)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS `(ev:C->A)(ring_mul L x (ring_inv L x))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `ring_mul L x (ring_inv L x) = ring_1 (L:C ring)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NUM; IN_SUBRING_NEG;
               IN_SUBRING_POW; IN_SUBRING_ADD; IN_SUBRING_SUB;
               IN_SUBRING_MUL; ring_div]);;

(* The setting theorem from the assumptions: the homomorphism assumption     *)
(* fixes L, O, K and ev, and the other four conjuncts are looked up.         *)

let mti_ev_setting (asl:(string*thm)list) =
  let pat = `ring_homomorphism(subring_generated (L:C ring) O,(K:A ring))
              (ev:C->A)`
  and tmpl = `field (L:C ring) /\ field (K:A ring) /\ O subring_of L /\
              ring_homomorphism(subring_generated L O,K) (ev:C->A) /\
              (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O)` in
  let hth = snd(find (fun (_,th) -> can (term_match [] pat) (concl th))
                     asl) in
  let i = term_match [] pat (concl hth) in
  let stm = instantiate i tmpl in
  end_itlist CONJ
   (map (fun t -> snd(find (fun (_,th) -> aconv (concl th) t) asl))
        (conjuncts stm));;

(* MTI_EV_RULE sth facts tm, for sth the setting conjunction, gives          *)
(* hyps |- tm IN O /\ ev tm = tm'. Atoms are looked up in facts: theorems    *)
(* t IN O /\ ev t = t', or implications !x. P x ==> f x IN O /\ ... used by  *)
(* matching; other atoms x give the hypothesis x IN O. Inverses and          *)
(* quotients give hypotheses ~(t' = ring_0 K).                               *)

let MTI_EV_RULE (sth:thm) (facts:thm list) =
  let [pth_asm; pth_0; pth_1; pth_num; pth_neg; pth_inv; pth_pow;
       pth_add; pth_sub; pth_mul],pth_div =
    splitlist CONJ_PAIR (MATCH_MP MTI_EV_CLAUSES sth) in
  let lookup tm =
    tryfind (fun th ->
      let c = concl(SPEC_ALL th) in
      if is_imp c then UNDISCH(PART_MATCH (lhand o lhand o rand) th tm)
      else if aconv (lhand(lhand c)) tm then th
      else failwith "lookup") facts in
  let rec mterm tm =
    try lookup tm with Failure _ ->
    match tm with
      Comb(Const("ring_0",_),_) -> pth_0
    | Comb(Const("ring_1",_),_) -> pth_1
    | Comb(Comb(Const("ring_of_num",_),_),n) -> SPEC n pth_num
    | Comb(Comb(Const("ring_neg",_),_),s) -> MATCH_MP pth_neg (mterm s)
    | Comb(Comb(Const("ring_inv",_),_),s) ->
        UNDISCH(MATCH_MP pth_inv (mterm s))
    | Comb(Comb(Comb(Const("ring_pow",_),_),s),n) ->
        MATCH_MP (SPEC n pth_pow) (mterm s)
    | Comb(Comb(Comb(Const("ring_add",_),_),s),t) ->
        MATCH_MP pth_add (CONJ (mterm s) (mterm t))
    | Comb(Comb(Comb(Const("ring_sub",_),_),s),t) ->
        MATCH_MP pth_sub (CONJ (mterm s) (mterm t))
    | Comb(Comb(Comb(Const("ring_mul",_),_),s),t) ->
        MATCH_MP pth_mul (CONJ (mterm s) (mterm t))
    | Comb(Comb(Comb(Const("ring_div",_),_),s),t) ->
        UNDISCH(MATCH_MP pth_div (CONJ (mterm s) (mterm t)))
    | _ -> UNDISCH(SPEC tm pth_asm) in
  mterm;;

(* On a goal tm IN O /\ ev tm = rhs: apply the rule with the setting from    *)
(* the assumptions, discharge its hypotheses by side, rewrite the goal with  *)
(* the result and finish the remaining tm' = rhs by fin.                     *)

let MTI_EV_TAC (facts:thm list) (side:tactic) (fin:tactic) : tactic =
  fun (asl,w as g) ->
    let mem,eq = dest_conj w in
    let t = lhand mem in
    if not(is_eq eq && is_comb(lhs eq) && rand(lhs eq) = t)
    then failwith "MTI_EV_TAC: goal shape" else
    let sth = mti_ev_setting asl in
    let th = MTI_EV_RULE sth facts t in
    (MP_TAC(itlist DISCH (hyp th) th) THEN
     REPEAT(ANTS_TAC THENL [side THEN NO_TAC; ALL_TAC]) THEN
     DISCH_THEN(fun th' -> REWRITE_TAC[th']) THEN fin THEN NO_TAC) g;;

(* The same on a conjunction of such goals.                                *)

let rec MTI_EV_CONJ_TAC (facts:thm list) (side:tactic) (fin:tactic)
        : tactic =
  fun g ->
    try MTI_EV_TAC facts side fin g with Failure _ ->
    (CONJ_TAC THENL [MTI_EV_CONJ_TAC facts side fin;
                     MTI_EV_CONJ_TAC facts side fin]) g;;

let MTI_EV_FORMS = prove
 (`!(L:C ring) (K:A ring) O ev n d.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\
        n IN O /\ d IN O
        ==> (rs_klein_vhom L n d IN O /\
             ev(rs_klein_vhom L n d) = rs_klein_vhom K (ev n) (ev d)) /\
            (rs_klein_hhom L n d IN O /\
             ev(rs_klein_hhom L n d) = rs_klein_hhom K (ev n) (ev d)) /\
            (rs_klein_thom L n d IN O /\
             ev(rs_klein_thom L n d) = rs_klein_thom K (ev n) (ev d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rs_klein_vhom; rs_klein_hhom; rs_klein_thom] THEN
  MTI_EV_CONJ_TAC [] (FIRST_ASSUM ACCEPT_TAC) ALL_TAC);;

let MTI_EV_XY = prove
 (`!(L:C ring) (K:A ring) O ev w.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\
        ring_char K = 0 /\ w IN O
        ==> (rs_klein_x L w IN O /\
             ev(rs_klein_x L w) = rs_klein_x K (ev w)) /\
            (rs_klein_y L w IN O /\
             ev(rs_klein_y L w) = rs_klein_y K (ev w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num K 12 = ring_0 (K:A ring)) /\
    ~(ring_of_num K 2 = ring_0 (K:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  REWRITE_TAC[rs_klein_x; rs_klein_y] THEN
  MTI_EV_CONJ_TAC [] (FIRST_ASSUM ACCEPT_TAC) ALL_TAC);;

let MTI_EV_DIV = prove
 (`!(L:C ring) (K:A ring) O ev x y.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\
        x IN O /\ y IN O /\ ~(ev y = ring_0 K)
        ==> ring_div L x y IN O /\
            ev(ring_div L x y) = ring_div K (ev x) (ev y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MTI_EV_TAC [] (FIRST_ASSUM ACCEPT_TAC) ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 3: evaluation of the generic objects. L contains K through iota, tt  *)
(* is in O with ev tt = t, and iota x is in O with ev(iota x) = x.           *)
(* ------------------------------------------------------------------------- *)

(* Facts from the assumptions for MTI_EV_RULE: conjunctions t IN O /\       *)
(* ev t = t', implications !x. P ==> f x IN O /\ ev(f x) = g x, and pairs of *)
(* assumptions s IN O and ev s = s'.                                         *)

let mti_auto_facts (asl:(string*thm)list) (oo:term) (ev:term) =
  let ths = map snd asl in
  let is_mem_eq c =
    is_conj c &&
    (let m,e = dest_conj c in
     is_binary "IN" m && rand m = oo && is_eq e &&
     (let l = lhs e in is_comb l && rator l = ev && rand l = lhand m)) in
  let conjs = filter (fun th -> is_mem_eq(concl th)) ths in
  let imps = filter (fun th ->
    let c = snd(strip_forall(concl th)) in
    is_imp c && is_mem_eq(rand c)) ths in
  let pairs = mapfilter (fun th ->
    let c = concl th in
    if is_eq c && is_comb(lhs c) && rator(lhs c) = ev then
      let s = rand(lhs c) in
      let mth = find (fun th' ->
        let c' = concl th' in
        is_binary "IN" c' && lhand c' = s && rand c' = oo) ths in
      CONJ mth th
    else failwith "pairs") ths in
  conjs @ imps @ pairs;;

let MTI_EVA_TAC (side:tactic) (fin:tactic) : tactic =
  fun (asl,w as g) ->
    let mem,eq = dest_conj w in
    let t = lhand mem in
    if not(is_eq eq && is_comb(lhs eq) && rand(lhs eq) = t)
    then failwith "MTI_EVA_TAC: goal shape" else
    let sth = mti_ev_setting asl in
    let hc = concl(el 3 (CONJUNCTS sth)) in
    let ev = rand hc and oo = rand(lhand(rand(rator hc))) in
    let facts = mti_auto_facts asl oo ev in
    let th = MTI_EV_RULE sth facts t in
    (MP_TAC(itlist DISCH (hyp th) th) THEN
     REPEAT(ANTS_TAC THENL [side THEN NO_TAC; ALL_TAC]) THEN
     DISCH_THEN(fun th' -> REWRITE_TAC[th']) THEN fin THEN NO_TAC) g;;

let rec MTI_EVA_CONJ_TAC (side:tactic) (fin:tactic) : tactic =
  fun g ->
    try MTI_EVA_TAC side fin g with Failure _ ->
    (CONJ_TAC THENL [MTI_EVA_CONJ_TAC side fin;
                     MTI_EVA_CONJ_TAC side fin]) g;;

let MTI_EV_NUM_DEN = prove
 (`!(L:C ring) (K:A ring) O ev iota tt t u0 l.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\
        ring_monomorphism(K,L) iota /\
        (!x. x IN ring_carrier K ==> iota x IN O /\ ev(iota x) = x) /\
        tt IN O /\ ev tt = t /\
        u0 IN ring_carrier K /\ l IN ring_carrier K
        ==> (rs_num L (iota u0) (iota l) tt IN O /\
             ev(rs_num L (iota u0) (iota l) tt) = rs_num K u0 l t) /\
            (rs_den L (iota u0) (iota l) tt IN O /\
             ev(rs_den L (iota u0) (iota l) tt) = rs_den K u0 l t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `rs_beta L ((iota:A->C) u0) IN O /\
    (ev:C->A)(rs_beta L (iota u0)) = rs_beta K u0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `rs_beta L ((iota:A->C) u0) = iota(rs_beta K u0)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MTI_FHOM_BETA THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[MTI_RS_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_gamma L ((iota:A->C) u0) IN O /\
    (ev:C->A)(rs_gamma L (iota u0)) = rs_gamma K u0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `rs_gamma L ((iota:A->C) u0) = iota(rs_gamma K u0)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MTI_FHOM_GAMMA THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[MTI_RS_CARRIER]];
    ALL_TAC] THEN
  REWRITE_TAC[rs_num; rs_den] THEN
  MTI_EVA_CONJ_TAC (FIRST_ASSUM ACCEPT_TAC) ALL_TAC);;

let MTI_EV_FAMILY = prove
 (`!(L:C ring) (K:A ring) O ev iota tt t a b u0 l.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\
        ring_monomorphism(K,L) iota /\
        (!x. x IN ring_carrier K ==> iota x IN O /\ ev(iota x) = x) /\
        tt IN O /\ ev tt = t /\
        a IN ring_carrier K /\ b IN ring_carrier K /\
        u0 IN ring_carrier K /\ l IN ring_carrier K /\
        ~(rs_klein_h K u0 = ring_0 K) /\ ~(rs_klein_t K u0 = ring_0 K)
        ==> (rs_family_a L (iota a) (iota u0) (iota l) tt IN O /\
             ev(rs_family_a L (iota a) (iota u0) (iota l) tt) =
             rs_family_a K a u0 l t) /\
            (rs_family_b L (iota b) (iota u0) (iota l) tt IN O /\
             ev(rs_family_b L (iota b) (iota u0) (iota l) tt) =
             rs_family_b K b u0 l t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`;
                 `iota:A->C`; `tt:C`; `t:A`; `u0:A`; `l:A`]
    MTI_EV_NUM_DEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`;
                 `rs_num L ((iota:A->C) u0) (iota l) tt`;
                 `rs_den L ((iota:A->C) u0) (iota l) tt`]
    MTI_EV_FORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `rs_klein_h L ((iota:A->C) u0) IN O /\
    (ev:C->A)(rs_klein_h L (iota u0)) = rs_klein_h K u0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `rs_klein_h L ((iota:A->C) u0) = iota(rs_klein_h K u0)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MTI_HOM_H THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[MTI_RS_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_klein_t L ((iota:A->C) u0) IN O /\
    (ev:C->A)(rs_klein_t L (iota u0)) = rs_klein_t K u0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `rs_klein_t L ((iota:A->C) u0) = iota(rs_klein_t K u0)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC MTI_HOM_T THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[MTI_RS_CARRIER]];
    ALL_TAC] THEN
  REWRITE_TAC[rs_family_a; rs_family_b] THEN
  MTI_EVA_CONJ_TAC (FIRST_ASSUM ACCEPT_TAC) ALL_TAC);;

let MTI_EV_POINTS = prove
 (`!(L:C ring) (K:A ring) O ev iota tt t u0 l c z.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\
        ring_monomorphism(K,L) iota /\
        (!x. x IN ring_carrier K ==> iota x IN O /\ ev(iota x) = x) /\
        tt IN O /\ ev tt = t /\ ring_char K = 0 /\
        u0 IN ring_carrier K /\ l IN ring_carrier K /\
        c IN ring_carrier K /\ z IN ring_carrier K /\
        ~(rs_den K u0 l t = ring_0 K)
        ==> (ring_mul L (ring_mul L (ring_pow L (iota c) 2)
                          (ring_pow L (rs_den L (iota u0) (iota l) tt) 10))
              (rs_klein_x L (ring_div L (rs_num L (iota u0) (iota l) tt)
                              (rs_den L (iota u0) (iota l) tt))) IN O /\
             ev(ring_mul L (ring_mul L (ring_pow L (iota c) 2)
                             (ring_pow L (rs_den L (iota u0) (iota l) tt) 10))
                 (rs_klein_x L (ring_div L (rs_num L (iota u0) (iota l) tt)
                                 (rs_den L (iota u0) (iota l) tt)))) =
             ring_mul K (ring_mul K (ring_pow K c 2)
                          (ring_pow K (rs_den K u0 l t) 10))
              (rs_klein_x K (ring_div K (rs_num K u0 l t)
                                         (rs_den K u0 l t)))) /\
            (ring_mul L (ring_mul L (ring_pow L (iota c) 3)
                          (ring_pow L (rs_den L (iota u0) (iota l) tt) 15))
              (rs_klein_y L (ring_div L (rs_num L (iota u0) (iota l) tt)
                              (rs_den L (iota u0) (iota l) tt))) IN O /\
             ev(ring_mul L (ring_mul L (ring_pow L (iota c) 3)
                             (ring_pow L (rs_den L (iota u0) (iota l) tt) 15))
                 (rs_klein_y L (ring_div L (rs_num L (iota u0) (iota l) tt)
                                 (rs_den L (iota u0) (iota l) tt)))) =
             ring_mul K (ring_mul K (ring_pow K c 3)
                          (ring_pow K (rs_den K u0 l t) 15))
              (rs_klein_y K (ring_div K (rs_num K u0 l t)
                                         (rs_den K u0 l t)))) /\
            (ring_mul L (ring_mul L (ring_pow L (iota c) 2)
                          (ring_pow L (rs_den L (iota u0) (iota l) tt) 10))
              (rs_klein_x L (ring_mul L (iota z)
                              (ring_div L (rs_num L (iota u0) (iota l) tt)
                                (rs_den L (iota u0) (iota l) tt)))) IN O /\
             ev(ring_mul L (ring_mul L (ring_pow L (iota c) 2)
                             (ring_pow L (rs_den L (iota u0) (iota l) tt) 10))
                 (rs_klein_x L (ring_mul L (iota z)
                                 (ring_div L (rs_num L (iota u0) (iota l) tt)
                                   (rs_den L (iota u0) (iota l) tt))))) =
             ring_mul K (ring_mul K (ring_pow K c 2)
                          (ring_pow K (rs_den K u0 l t) 10))
              (rs_klein_x K (ring_mul K z (ring_div K (rs_num K u0 l t)
                                            (rs_den K u0 l t))))) /\
            (ring_mul L (ring_mul L (ring_pow L (iota c) 3)
                          (ring_pow L (rs_den L (iota u0) (iota l) tt) 15))
              (rs_klein_y L (ring_mul L (iota z)
                              (ring_div L (rs_num L (iota u0) (iota l) tt)
                                (rs_den L (iota u0) (iota l) tt)))) IN O /\
             ev(ring_mul L (ring_mul L (ring_pow L (iota c) 3)
                             (ring_pow L (rs_den L (iota u0) (iota l) tt) 15))
                 (rs_klein_y L (ring_mul L (iota z)
                                 (ring_div L (rs_num L (iota u0) (iota l) tt)
                                   (rs_den L (iota u0) (iota l) tt))))) =
             ring_mul K (ring_mul K (ring_pow K c 3)
                          (ring_pow K (rs_den K u0 l t) 15))
              (rs_klein_y K (ring_mul K z (ring_div K (rs_num K u0 l t)
                                            (rs_den K u0 l t)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`;
                 `iota:A->C`; `tt:C`; `t:A`; `u0:A`; `l:A`]
    MTI_EV_NUM_DEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`;
                 `rs_num L ((iota:A->C) u0) (iota l) tt`;
                 `rs_den L ((iota:A->C) u0) (iota l) tt`]
    MTI_EV_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul L ((iota:A->C) z)
     (ring_div L (rs_num L (iota u0) (iota l) tt)
       (rs_den L (iota u0) (iota l) tt)) IN O /\
    (ev:C->A)(ring_mul L (iota z)
     (ring_div L (rs_num L (iota u0) (iota l) tt)
       (rs_den L (iota u0) (iota l) tt))) =
    ring_mul K z (ring_div K (rs_num K u0 l t) (rs_den K u0 l t))`
  ASSUME_TAC THENL
   [MTI_EVA_TAC (FIRST_ASSUM ACCEPT_TAC) ALL_TAC; ALL_TAC] THEN
  MAP_EVERY (fun w ->
    MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`; w]
      MTI_EV_XY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC))
   [`ring_div L (rs_num L ((iota:A->C) u0) (iota l) tt)
       (rs_den L (iota u0) (iota l) tt)`;
    `ring_mul L ((iota:A->C) z)
     (ring_div L (rs_num L (iota u0) (iota l) tt)
       (rs_den L (iota u0) (iota l) tt))`] THEN
  MTI_EVA_CONJ_TAC (FIRST_ASSUM ACCEPT_TAC) ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 4: abstract groups. Combinations P^i Q^j of two independent          *)
(* elements of order 5 in an abelian group; spanning the 5-torsion when it   *)
(* has at most 25 elements; and the map P1^i P2^j -> Q1^i Q2^j as an         *)
(* injective additive map compatible with endomorphisms acting by the same   *)
(* matrices.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MTI_DIV5 = prove
 (`!i i':num. 5 divides (i + 4 * i') <=> (i == i') (mod 5)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[num_divides; num_congruent; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  MP_TAC(ISPECL [`&5:int`; `&i:int`; `&i':int`]
   (INTEGER_RULE
     `!n x y:int. n divides (x + (n - &1) * y) <=> (x == y) (mod n)`)) THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_SUB_CONV) THEN REWRITE_TAC[]);;

let MTI_COMB_MUL = prove
 (`!G (P:A) Q a b c d.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G
        ==> group_mul G (group_mul G (group_pow G P a) (group_pow G Q b))
                        (group_mul G (group_pow G P c) (group_pow G Q d)) =
            group_mul G (group_pow G P (a + c)) (group_pow G Q (b + d))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_ADD] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC(CONJUNCTS(GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] th) @
                 [GROUP_POW; GROUP_MUL])));;

let MTI_COMB_POW = prove
 (`!G (P:A) Q a b n.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G
        ==> group_pow G (group_mul G (group_pow G P a) (group_pow G Q b)) n =
            group_mul G (group_pow G P (a * n)) (group_pow G Q (b * n))`,
  SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_POW_MUL]);;

let MTI_COMB_EQ = prove
 (`!G (P:A) Q.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P 5 = group_id G /\ group_pow G Q 5 = group_id G /\
        (!i j. group_mul G (group_pow G P i) (group_pow G Q j) = group_id G
               ==> 5 divides i /\ 5 divides j)
        ==> !i j i' j'.
              group_mul G (group_pow G P i) (group_pow G Q j) =
              group_mul G (group_pow G P i') (group_pow G Q j') <=>
              (i == i') (mod 5) /\ (j == j') (mod 5)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")))))) THEN
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM
     `\x:A. group_mul G x (group_mul G (group_pow G P (4 * i'))
                                      (group_pow G Q (4 * j')))`) THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[MTI_COMB_MUL] THEN
    REWRITE_TAC[ARITH_RULE `!x:num. x + 4 * x = 5 * x`] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID; GROUP_MUL_LID; GROUP_ID] THEN
    DISCH_THEN(fun th -> USE_THEN "ind" (MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[MTI_DIV5];
    STRIP_TAC THEN BINOP_TAC THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `5` THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID]]);;

let MTI_SPAN = prove
 (`!G (P:A) Q s.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G /\
        group_pow G P 5 = group_id G /\ group_pow G Q 5 = group_id G /\
        (!i j. group_mul G (group_pow G P i) (group_pow G Q j) = group_id G
               ==> 5 divides i /\ 5 divides j) /\
        (!x. x IN s <=> x IN group_carrier G /\
                        group_pow G x 5 = group_id G) /\
        FINITE s /\ CARD s <= 25
        ==> !x. x IN s <=>
                ?i j. x = group_mul G (group_pow G P i) (group_pow G Q j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "s") STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`G:A group`; `P:A`; `Q:A`] MTI_COMB_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!i j. group_mul G (group_pow G P i) (group_pow G (Q:A) j) IN s`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REMOVE_THEN "s" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; MTI_COMB_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID; GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  REMOVE_THEN "s" (K ALL_TAC) THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` SUBST1_TAC)) THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\p:num#num. group_mul G (group_pow G P (FST p))
                                  (group_pow G (Q:A) (SND p)))
          ({i | i < 5} CROSS {j | j < 5}) = s`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `CARD(IMAGE (\p:num#num. group_mul G (group_pow G P (FST p))
                                         (group_pow G (Q:A) (SND p)))
                 ({i | i < 5} CROSS {j | j < 5})) = 25`
    SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS;
             CARD_NUMSEG_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[CONG_IMP_EQ];
    DISCH_THEN(MP_TAC o SPEC `x:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM] THEN MESON_TAC[]]);;

let MTI_ISO_EXISTS = prove
 (`!G H (P1:A) P2 (Q1:B) Q2.
        abelian_group G /\ abelian_group H /\
        P1 IN group_carrier G /\ P2 IN group_carrier G /\
        Q1 IN group_carrier H /\ Q2 IN group_carrier H /\
        group_pow G P1 5 = group_id G /\ group_pow G P2 5 = group_id G /\
        group_pow H Q1 5 = group_id H /\ group_pow H Q2 5 = group_id H /\
        (!i j. group_mul G (group_pow G P1 i) (group_pow G P2 j) =
               group_id G
               ==> 5 divides i /\ 5 divides j) /\
        (!i j. group_mul H (group_pow H Q1 i) (group_pow H Q2 j) =
               group_id H
               ==> 5 divides i /\ 5 divides j)
        ==> ?iso. !i j. iso(group_mul G (group_pow G P1 i)
                                        (group_pow G P2 j)) =
                        group_mul H (group_pow H Q1 i) (group_pow H Q2 j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `P1:A`; `P2:A`] MTI_COMB_EQ) THEN
  MP_TAC(ISPECL [`H:B group`; `Q1:B`; `Q2:B`] MTI_COMB_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "eqH") THEN DISCH_THEN(LABEL_TAC "eqG") THEN
  EXISTS_TAC
   `\x:A. @y:B. ?i j. x = group_mul G (group_pow G P1 i)
                                     (group_pow G P2 j) /\
                     y = group_mul H (group_pow H Q1 i)
                                     (group_pow H Q2 j)` THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `y:B` THEN BETA_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `i':num` (X_CHOOSE_THEN `j':num`
     (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[CONG_SYM];
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN REWRITE_TAC[]]);;

let MTI_TORS_ISO = prove
 (`!G H (P1:A) P2 (Q1:B) Q2 s t gs (sg:C->A->A) (tg:C->B->B).
        abelian_group G /\ abelian_group H /\
        P1 IN group_carrier G /\ P2 IN group_carrier G /\
        Q1 IN group_carrier H /\ Q2 IN group_carrier H /\
        group_pow G P1 5 = group_id G /\ group_pow G P2 5 = group_id G /\
        group_pow H Q1 5 = group_id H /\ group_pow H Q2 5 = group_id H /\
        (!i j. group_mul G (group_pow G P1 i) (group_pow G P2 j) =
               group_id G
               ==> 5 divides i /\ 5 divides j) /\
        (!i j. group_mul H (group_pow H Q1 i) (group_pow H Q2 j) =
               group_id H
               ==> 5 divides i /\ 5 divides j) /\
        (!x. x IN s <=>
             ?i j. x = group_mul G (group_pow G P1 i) (group_pow G P2 j)) /\
        (!y. y IN t <=>
             ?i j. y = group_mul H (group_pow H Q1 i) (group_pow H Q2 j)) /\
        (!g. g IN gs
             ==> group_homomorphism(G,G) (sg g) /\
                 group_homomorphism(H,H) (tg g) /\
                 ?m n m' n'.
                   sg g P1 =
                   group_mul G (group_pow G P1 m) (group_pow G P2 n) /\
                   sg g P2 =
                   group_mul G (group_pow G P1 m') (group_pow G P2 n') /\
                   tg g Q1 =
                   group_mul H (group_pow H Q1 m) (group_pow H Q2 n) /\
                   tg g Q2 =
                   group_mul H (group_pow H Q1 m') (group_pow H Q2 n'))
        ==> ?iso. IMAGE iso s = t /\
                  (!x y. x IN s /\ y IN s
                         ==> iso (group_mul G x y) =
                             group_mul H (iso x) (iso y)) /\
                  (!x y. x IN s /\ y IN s /\ iso x = iso y ==> x = y) /\
                  (!g x. g IN gs /\ x IN s ==> iso (sg g x) = tg g (iso x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `H:B group`; `P1:A`; `P2:A`; `Q1:B`; `Q2:B`]
    MTI_ISO_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `iso:A->B` (LABEL_TAC "iso")) THEN
  EXISTS_TAC `iso:A->B` THEN
  MP_TAC(ISPECL [`G:A group`; `P1:A`; `P2:A`] MTI_COMB_EQ) THEN
  MP_TAC(ISPECL [`H:B group`; `Q1:B`; `Q2:B`] MTI_COMB_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "eqH") THEN DISCH_THEN(LABEL_TAC "eqG") THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_AND_EXISTS_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` SUBST1_TAC)))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[CONG_REFL];
      DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
        SUBST1_TAC)) THEN
      EXISTS_TAC
       `group_mul G (group_pow G P1 i) (group_pow G (P2:A) j)` THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[CONG_REFL]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `i:num`; `j:num`; `i':num`;
                         `j':num`] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REMOVE_THEN "eqG" (K ALL_TAC) THEN REMOVE_THEN "eqH" (K ALL_TAC) THEN
    ASM_SIMP_TAC[MTI_COMB_MUL];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `i:num`; `j:num`; `i':num`;
                         `j':num`] THEN
    REWRITE_TAC[IMP_CONJ] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:C`; `x:A`; `i:num`; `j:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    REMOVE_THEN "eqG" (K ALL_TAC) THEN REMOVE_THEN "eqH" (K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `m':num`
       (X_CHOOSE_THEN `n':num` STRIP_ASSUME_TAC)))))) THEN
    FIRST_ASSUM((fun sth -> FIRST_ASSUM((fun tth ->
      ASM_SIMP_TAC[GROUP_POW; GRC_GROUP_POW_LINEAR;
                   MATCH_MP GROUP_HOMOMORPHISM_MUL sth;
                   MATCH_MP GROUP_HOMOMORPHISM_POW sth;
                   MATCH_MP GROUP_HOMOMORPHISM_MUL tth;
                   MATCH_MP GROUP_HOMOMORPHISM_POW tth]) o
      check (fun th -> rand(concl th) = `(tg:C->B->B) g`))) o
      check (fun th -> rand(concl th) = `(sg:C->A->A) g`))]);;

(* ------------------------------------------------------------------------- *)
(* Part 5: the two sections of a member are a basis of its 5-torsion,        *)
(* over any field of characteristic 0.                                       *)
(* ------------------------------------------------------------------------- *)

let MTI_EC_BASIS_GEN = prove
 (`!(k:A ring) a1 a2 a3 a4 a6 P1 P2.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) P1 /\
        group_element_order (ec_group(k,a1,a2,a3,a4,a6)) P1 = 5 /\
        ec_curve(k,a1,a2,a3,a4,a6) P2 /\
        group_element_order (ec_group(k,a1,a2,a3,a4,a6)) P2 = 5 /\
        (!i j:int.
           group_mul (ec_group(k,a1,a2,a3,a4,a6))
            (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) P1 i)
            (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) P2 j) = NONE
           ==> (&5:int) divides i /\ (&5:int) divides j)
        ==> P1 IN ec_tors(k,a1,a2,a3,a4,a6) 5 /\
            P2 IN ec_tors(k,a1,a2,a3,a4,a6) 5 /\
            (!i j. group_mul (ec_group(k,a1,a2,a3,a4,a6))
                    (group_pow (ec_group(k,a1,a2,a3,a4,a6)) P1 i)
                    (group_pow (ec_group(k,a1,a2,a3,a4,a6)) P2 j) = NONE
                   ==> 5 divides i /\ 5 divides j) /\
            (!R. R IN ec_tors(k,a1,a2,a3,a4,a6) 5 <=>
                 ?i j. R = group_mul (ec_group(k,a1,a2,a3,a4,a6))
                            (group_pow (ec_group(k,a1,a2,a3,a4,a6)) P1 i)
                            (group_pow (ec_group(k,a1,a2,a3,a4,a6)) P2 j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `5`]
    EC_TORSION_CARD_LE) THEN
  ASM_REWRITE_TAC[ARITH_EQ; GSYM ec_tors] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN
  ABBREV_TAC `G = ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN
  DISCH_TAC THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(P1:(A#A)option) IN group_carrier G /\ P2 IN group_carrier G /\
      (!x. x IN ec_tors(k,a1,a2,a3,a4,a6) 5 <=>
           x IN group_carrier G /\ group_pow G x 5 = NONE)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[th; ec_tors; IN_ELIM_THM] THEN ASM_REWRITE_TAC[IN];
      ALL_TAC]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `group_pow G P1 5 = NONE /\ group_pow G (P2:(A#A)option) 5 = NONE`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `group_id (G:((A#A)option)group) = NONE`)) THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. group_mul G (group_pow G (P1:(A#A)option) i) (group_pow G P2 j) =
          NONE
          ==> 5 divides i /\ 5 divides j`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&i:int`; `&j:int`]) THEN
    ASM_REWRITE_TAC[GROUP_NPOW; GSYM num_divides];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `P1:(A#A)option`;
                 `P2:(A#A)option`; `ec_tors(k:A ring,a1,a2,a3,a4,a6) 5`]
    MTI_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let MTI_DISC_NZ = prove
 (`!(k:A ring) a v h.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        v IN ring_carrier k /\ h IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(v = ring_0 k) /\ ~(h = ring_0 k)
        ==> ~(ring_div k (ring_mul k (ring_mul k (ring_of_num k 110592)
                                       (ring_pow k a 3))
                           (ring_pow k v 5))
               (ring_pow k h 3) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_of_num k 110592) (ring_pow k a 3))
     (ring_pow k v 5) IN ring_carrier k /\
    ring_mul k (ring_of_num k 110592) (ring_pow k a 3) IN ring_carrier k /\
    ring_pow k h 3 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0; FIELD_MUL_EQ_0; FIELD_POW_EQ_0; RING_POW;
               RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]);;

let MTI_MEMBER_BASIS = prove
 (`!(k:A ring) a b u0 l t c z.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ l IN ring_carrier k /\
        t IN ring_carrier k /\ c IN ring_carrier k /\ z IN ring_carrier k /\
        ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 k) /\
        rs_klein_datum k a b u0 /\ ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
        ~(rs_den k u0 l t = ring_0 k) /\
        ~(rs_klein_vhom k (rs_num k u0 l t) (rs_den k u0 l t) = ring_0 k) /\
        ring_pow k c 2 =
        ring_div k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                 (ring_div k b a))
                     (rs_klein_h k u0))
         (rs_klein_t k u0)
        ==> ~(ec_disc(rs_member k a b u0 l t) = ring_0 k) /\
            SOME(ring_mul k (ring_mul k (ring_pow k c 2)
                              (ring_pow k (rs_den k u0 l t) 10))
                  (rs_klein_x k (ring_div k (rs_num k u0 l t)
                                  (rs_den k u0 l t))),
                 ring_mul k (ring_mul k (ring_pow k c 3)
                              (ring_pow k (rs_den k u0 l t) 15))
                  (rs_klein_y k (ring_div k (rs_num k u0 l t)
                                  (rs_den k u0 l t))))
            IN ec_tors (rs_member k a b u0 l t) 5 /\
            SOME(ring_mul k (ring_mul k (ring_pow k c 2)
                              (ring_pow k (rs_den k u0 l t) 10))
                  (rs_klein_x k (ring_mul k z (ring_div k (rs_num k u0 l t)
                                                (rs_den k u0 l t)))),
                 ring_mul k (ring_mul k (ring_pow k c 3)
                              (ring_pow k (rs_den k u0 l t) 15))
                  (rs_klein_y k (ring_mul k z (ring_div k (rs_num k u0 l t)
                                                (rs_den k u0 l t)))))
            IN ec_tors (rs_member k a b u0 l t) 5 /\
            (!i j.
              group_mul (ec_group(rs_member k a b u0 l t))
               (group_pow (ec_group(rs_member k a b u0 l t))
                 (SOME(ring_mul k (ring_mul k (ring_pow k c 2)
                                    (ring_pow k (rs_den k u0 l t) 10))
                        (rs_klein_x k (ring_div k (rs_num k u0 l t)
                                        (rs_den k u0 l t))),
                       ring_mul k (ring_mul k (ring_pow k c 3)
                                    (ring_pow k (rs_den k u0 l t) 15))
                        (rs_klein_y k (ring_div k (rs_num k u0 l t)
                                        (rs_den k u0 l t)))))
                 i)
               (group_pow (ec_group(rs_member k a b u0 l t))
                 (SOME(ring_mul k (ring_mul k (ring_pow k c 2)
                                    (ring_pow k (rs_den k u0 l t) 10))
                        (rs_klein_x k (ring_mul k z
                                        (ring_div k (rs_num k u0 l t)
                                          (rs_den k u0 l t)))),
                       ring_mul k (ring_mul k (ring_pow k c 3)
                                    (ring_pow k (rs_den k u0 l t) 15))
                        (rs_klein_y k (ring_mul k z
                                        (ring_div k (rs_num k u0 l t)
                                          (rs_den k u0 l t))))))
                 j) = NONE
              ==> 5 divides i /\ 5 divides j) /\
            (!R. R IN ec_tors (rs_member k a b u0 l t) 5 <=>
                 ?i j.
                   R =
                   group_mul (ec_group(rs_member k a b u0 l t))
                    (group_pow (ec_group(rs_member k a b u0 l t))
                      (SOME(ring_mul k (ring_mul k (ring_pow k c 2)
                                         (ring_pow k (rs_den k u0 l t) 10))
                             (rs_klein_x k (ring_div k (rs_num k u0 l t)
                                             (rs_den k u0 l t))),
                            ring_mul k (ring_mul k (ring_pow k c 3)
                                         (ring_pow k (rs_den k u0 l t) 15))
                             (rs_klein_y k (ring_div k (rs_num k u0 l t)
                                             (rs_den k u0 l t)))))
                      i)
                    (group_pow (ec_group(rs_member k a b u0 l t))
                      (SOME(ring_mul k (ring_mul k (ring_pow k c 2)
                                         (ring_pow k (rs_den k u0 l t) 10))
                             (rs_klein_x k (ring_mul k z
                                             (ring_div k (rs_num k u0 l t)
                                               (rs_den k u0 l t)))),
                            ring_mul k (ring_mul k (ring_pow k c 3)
                                         (ring_pow k (rs_den k u0 l t) 15))
                             (rs_klein_y k (ring_mul k z
                                             (ring_div k (rs_num k u0 l t)
                                               (rs_den k u0 l t))))))
                      j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2 = ring_0 (k:A ring)) /\
    ~(ring_of_num k 3 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_num k u0 l t IN ring_carrier k /\ rs_den k u0 l t IN ring_carrier k /\
    rs_family_a k a u0 l t IN ring_carrier k /\
    rs_family_b k b u0 l t IN ring_carrier (k:A ring) /\
    rs_klein_h k u0 IN ring_carrier k /\
    rs_klein_vhom k (rs_num k u0 l t) (rs_den k u0 l t) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MTI_RS_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (rs_num k u0 l t) (rs_den k u0 l t) IN ring_carrier k /\
    ring_mul k z (ring_div k (rs_num k u0 l t) (rs_den k u0 l t))
    IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_mul k z (ring_div k (rs_num k u0 l t)
                               (rs_den k u0 l t))) 5 =
    ring_pow k (ring_div k (rs_num k u0 l t) (rs_den (k:A ring) u0 l t)) 5`
  ASSUME_TAC THENL [MATCH_MP_TAC RSM_POW5_ROOT THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(rs_klein_v k (ring_div k (rs_num k u0 l t) (rs_den k u0 l t)) =
      ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `rs_num (k:A ring) u0 l t`;
                   `rs_den (k:A ring) u0 l t`] RS_KLEIN_FORMS_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_klein_h k u0 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC RS_KLEIN_DATUM_H_NZ THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rs_member k a b u0 l t) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`; `t:A`]
      RS_MEMBER_DISC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MTI_DISC_NZ THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`; `t:A`; `c:A`;
                 `ring_div k (rs_num k u0 l t) (rs_den (k:A ring) u0 l t)`]
    RS_MEMBER_POINT_ORDER_FIVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`; `t:A`; `c:A`;
                 `ring_mul k z (ring_div k (rs_num k u0 l t)
                                 (rs_den (k:A ring) u0 l t))`]
    RS_MEMBER_POINT_ORDER_FIVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `a:A`; `b:A`; `u0:A`; `l:A`; `t:A`;
                 `c:A`] RS_MEMBER_SECTIONS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rs_member]) THEN REWRITE_TAC[rs_member] THEN
  MATCH_MP_TAC MTI_EC_BASIS_GEN THEN ASM_REWRITE_TAC[RING_0]);;

(* ------------------------------------------------------------------------- *)
(* Part 6: the specialization of the Galois action, and the lift G of a      *)
(* Galois element fixes the coefficients of the generic member.              *)
(* ------------------------------------------------------------------------- *)

let MTI_SPEC_CORE = prove
 (`!(L:A ring) (K:B ring) O ev a1 a2 a3 a4 a6 x1 y1 x2 y2 g G xr yr m n.
        field L /\ field K /\ O subring_of L /\
        ring_homomorphism(subring_generated L O,K) ev /\
        (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\
        a1 IN O /\ a2 IN O /\ a3 IN O /\ a4 IN O /\ a6 IN O /\
        x1 IN O /\ y1 IN O /\ x2 IN O /\ y2 IN O /\
        ~(ec_disc(L,a1,a2,a3,a4,a6) = ring_0 L) /\
        ~(ec_disc(K,ev a1,ev a2,ev a3,ev a4,ev a6) = ring_0 K) /\
        ec_curve(L,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(L,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        group_pow (ec_group(L,a1,a2,a3,a4,a6)) (SOME(x1,y1)) 5 = NONE /\
        group_pow (ec_group(L,a1,a2,a3,a4,a6)) (SOME(x2,y2)) 5 = NONE /\
        (!i j. group_mul (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
                (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
                  (SOME(ev x1,ev y1)) i)
                (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
                  (SOME(ev x2,ev y2)) j) = NONE
               ==> 5 divides i /\ 5 divides j) /\
        (!f. f IN O ==> G f IN O /\ ev(G f) = g(ev f)) /\
        xr IN O /\ yr IN O /\
        ec_map G (SOME(xr,yr)) =
        group_mul (ec_group(L,a1,a2,a3,a4,a6))
         (group_pow (ec_group(L,a1,a2,a3,a4,a6)) (SOME(x1,y1)) m)
         (group_pow (ec_group(L,a1,a2,a3,a4,a6)) (SOME(x2,y2)) n)
        ==> ec_map g (SOME(ev xr,ev yr)) =
            group_mul (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
             (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
               (SOME(ev x1,ev y1)) m)
             (group_pow (ec_group(K,ev a1,ev a2,ev a3,ev a4,ev a6))
               (SOME(ev x2,ev y2)) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `K:B ring`; `O:A->bool`; `ev:A->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `5`] EC_SPECIALIZE_SPAN) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `n:num`]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rator(lhs(concl th)) = `ec_map (G:A->A)`)) THEN
  REWRITE_TAC[ec_map; option_DISTINCT; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  ASM_SIMP_TAC[ec_map]);;

let MTI_GENERIC_FIXED = prove
 (`!(K:A ring) (L:C ring) iota tt g G a b u0 l z.
        field K /\ ring_char K = 0 /\ field L /\ ring_monomorphism(K,L) iota /\
        tt IN ring_carrier L /\
        ring_automorphism K g /\ ring_automorphism L G /\
        (!x. x IN ring_carrier K ==> G(iota x) = iota(g x)) /\ G tt = tt /\
        a IN ring_carrier K /\ b IN ring_carrier K /\ u0 IN ring_carrier K /\
        l IN ring_carrier K /\ z IN ring_carrier K /\
        ring_pow K z 5 = ring_1 K /\ ~(z = ring_1 K) /\
        ~(a = ring_0 K) /\ ~(b = ring_0 K) /\
        g a = a /\ g b = b /\ g l = l /\ rs_klein_datum K a b u0
        ==> G(rs_family_a L (iota a) (iota u0) (iota l) tt) =
            rs_family_a L (iota a) (iota u0) (iota l) tt /\
            G(rs_family_b L (iota b) (iota u0) (iota l) tt) =
            rs_family_b L (iota b) (iota u0) (iota l) tt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `ring_monomorphism(K,K) (g:A->A) /\ ring_homomorphism(K,K) g /\
    ring_homomorphism(L,L) (G:C->C)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_automorphism]) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) u0 IN ring_carrier K` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `rs_klein_datum K a b ((g:A->A) u0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `K:A ring`; `g:A->A`; `a:A`; `b:A`; `u0:A`]
      MTI_HOM_DATUM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_klein_datum L ((iota:A->C) a) (iota b) (iota u0) /\
    rs_klein_datum L (iota a) (iota b) (iota ((g:A->A) u0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `a:A`; `b:A`;
                   `u0:A`] MTI_HOM_DATUM) THEN
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `a:A`; `b:A`;
                   `(g:A->A) u0`] MTI_HOM_DATUM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (L:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:A->C) a IN ring_carrier L /\ iota b IN ring_carrier L /\
    iota u0 IN ring_carrier L /\ iota l IN ring_carrier L /\
    iota z IN ring_carrier L /\ iota ((g:A->A) u0) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow L ((iota:A->C) z) 5 = ring_1 L` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`]
      RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `~((iota:A->C) z = ring_1 L)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `z:A`;
                   `ring_1 (K:A ring)`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((iota:A->C) a = ring_0 L) /\ ~((iota:A->C) b = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `a:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `b:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(G:C->C)(rs_family_a L (iota a) (iota u0) (iota l) tt) =
    rs_family_a L ((iota:A->C) a) (iota ((g:A->A) u0)) (iota l) tt /\
    G(rs_family_b L (iota b) (iota u0) (iota l) tt) =
    rs_family_b L (iota b) (iota (g u0)) (iota l) tt`
  (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_ASSUM((fun fth -> FIRST_ASSUM((fun hth ->
      ASM_SIMP_TAC[MATCH_MP (MATCH_MP (REWRITE_RULE[IMP_CONJ]
                     MTI_FHOM_FAMILY_A) fth) hth;
                   MATCH_MP (MATCH_MP (REWRITE_RULE[IMP_CONJ]
                     MTI_FHOM_FAMILY_B) fth) hth]) o
      check (fun th -> concl th = `ring_homomorphism(L,L) (G:C->C)`))) o
      check (fun th -> concl th = `field (L:C ring)`));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`; `(iota:A->C) z`; `(iota:A->C) a`;
                 `(iota:A->C) b`; `(iota:A->C) u0`;
                 `(iota:A->C) ((g:A->A) u0)`] RS_KLEIN_DATUM_ORBIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g00:C`; `g01:C`; `g10:C`; `g11:C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`L:C ring`; `g00:C`; `g01:C`; `g10:C`; `g11:C`;
                 `(iota:A->C) a`; `(iota:A->C) b`; `(iota:A->C) u0`;
                 `(iota:A->C) l`; `tt:C`] RS_FAMILY_ICO_INVARIANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rs_klein_datum] o check
     (fun th -> concl th =
       `rs_klein_datum L ((iota:A->C) a) (iota b) (iota u0)`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `(iota:A->C) ((g:A->A) u0)`)) THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 7: small facts for the assembly, and the evaluation of all the       *)
(* generic objects at a point t of K.                                        *)
(* ------------------------------------------------------------------------- *)

let MTI_C2_HOM = prove
 (`!(K:A ring) (L:C ring) f a b u0 c.
        field K /\ ring_homomorphism(K,L) f /\ a IN ring_carrier K /\
        b IN ring_carrier K /\ u0 IN ring_carrier K /\ c IN ring_carrier K /\
        ring_pow K c 2 =
        ring_div K (ring_mul K (ring_mul K (ring_neg K (ring_of_num K 18))
                                 (ring_div K b a))
                     (rs_klein_h K u0))
         (rs_klein_t K u0)
        ==> ring_pow L (f c) 2 =
            ring_div L (ring_mul L (ring_mul L (ring_neg L (ring_of_num L 18))
                                     (ring_div L (f b) (f a)))
                         (rs_klein_h L (f u0)))
             (rs_klein_t L (f u0))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `f:A->C`) THEN
  SUBGOAL_THEN
   `rs_klein_h K u0 IN ring_carrier K /\ rs_klein_t K (u0:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MTI_RS_CARRIER]; ALL_TAC] THEN
  FIND_ASSUM(fun fth -> FIND_ASSUM(fun hth ->
    CONV_TAC(LAND_CONV(BINOP_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth))) THEN
    ASM_SIMP_TAC[MATCH_MP (REWRITE_RULE[IMP_CONJ] MTI_HOM_H) hth;
                 MATCH_MP (REWRITE_RULE[IMP_CONJ] MTI_HOM_T) hth])
    `ring_homomorphism(K,L) (f:A->C)`) `field(K:A ring)`);;

let MTI_GAL_FIX = prove
 (`!(k:A ring) h g q.
        field k /\ ring_monomorphism(rational_field,k) h /\
        g IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
        rational q
        ==> g(h q) = h q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `g:A->A`;
                 `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `(h:real->A) q`] GALOIS_GROUP_FIXES) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    is_comb(rator(lhs(concl th))) &&
    rator(rator(lhs(concl th))) = `IMAGE:(real->A)->(real->bool)->A->bool`))
  THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `q:real` THEN
  ASM_REWRITE_TAC[]);;

let MTI_NUM_DEN_ZERO = prove
 (`!(r:A ring) u0 l.
        u0 IN ring_carrier r /\ l IN ring_carrier r
        ==> rs_num r u0 l (ring_0 r) = u0 /\
            rs_den r u0 l (ring_0 r) = ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rs_beta r u0 IN ring_carrier r /\ rs_gamma r (u0:A) IN ring_carrier r`
  MP_TAC THENL [ASM_SIMP_TAC[MTI_RS_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[rs_num; rs_den] THEN
  SPEC_TAC(`rs_beta r (u0:A)`,`p:A`) THEN
  SPEC_TAC(`rs_gamma r (u0:A)`,`q:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let MTI_EVAL_FACTS = prove
 (`!(K:A ring) (L:C ring) iota tt t a b u0 l c z.
        field K /\ ring_char K = 0 /\ field L /\
        ring_monomorphism(K,L) iota /\ tt IN ring_carrier L /\
        (!p. p IN ring_carrier(poly_ring K (:1)) /\
             poly_extend (K,L) iota (\v. tt) p = ring_0 L
             ==> p = ring_0 (poly_ring K (:1))) /\
        (!f. f IN ring_carrier L
             ==> ?p q. p IN ring_carrier(poly_ring K (:1)) /\
                       q IN ring_carrier(poly_ring K (:1)) /\
                       ~(q = ring_0 (poly_ring K (:1))) /\
                       ring_mul L (poly_extend (K,L) iota (\v. tt) q) f =
                       poly_extend (K,L) iota (\v. tt) p) /\
        t IN ring_carrier K /\ a IN ring_carrier K /\ b IN ring_carrier K /\
        u0 IN ring_carrier K /\ l IN ring_carrier K /\
        c IN ring_carrier K /\ z IN ring_carrier K /\
        ~(rs_klein_h K u0 = ring_0 K) /\ ~(rs_klein_t K u0 = ring_0 K) /\
        ~(rs_den K u0 l t = ring_0 K)
        ==> ?O ev.
              O subring_of L /\
              ring_homomorphism(subring_generated L O,K) ev /\
              (!x. x IN O /\ ~(ev x = ring_0 K) ==> ring_inv L x IN O) /\
              (!g G. ring_automorphism K g /\ ring_automorphism L G /\
                     (!x. x IN ring_carrier K ==> G(iota x) = iota(g x)) /\
                     G tt = tt /\ g t = t
                     ==> !f. f IN O ==> G f IN O /\ ev(G f) = g(ev f)) /\
              ring_0 L IN O /\ ev(ring_0 L) = ring_0 K /\
              rs_family_a L (iota a) (iota u0) (iota l) tt IN O /\
              ev(rs_family_a L (iota a) (iota u0) (iota l) tt) =
              rs_family_a K a u0 l t /\
              rs_family_b L (iota b) (iota u0) (iota l) tt IN O /\
              ev(rs_family_b L (iota b) (iota u0) (iota l) tt) =
              rs_family_b K b u0 l t /\
              rs_den L (iota u0) (iota l) tt IN O /\
              ev(rs_den L (iota u0) (iota l) tt) = rs_den K u0 l t /\
              rs_klein_vhom L (rs_num L (iota u0) (iota l) tt)
                              (rs_den L (iota u0) (iota l) tt) IN O /\
              ev(rs_klein_vhom L (rs_num L (iota u0) (iota l) tt)
                                 (rs_den L (iota u0) (iota l) tt)) =
              rs_klein_vhom K (rs_num K u0 l t) (rs_den K u0 l t) /\
              (ring_mul L (ring_mul L (ring_pow L (iota c) 2)
                            (ring_pow L (rs_den L (iota u0) (iota l) tt) 10))
                (rs_klein_x L (ring_div L (rs_num L (iota u0) (iota l) tt)
                                (rs_den L (iota u0) (iota l) tt))) IN O /\
               ev(ring_mul L (ring_mul L (ring_pow L (iota c) 2)
                               (ring_pow L (rs_den L (iota u0) (iota l) tt)
                                 10))
                   (rs_klein_x L (ring_div L (rs_num L (iota u0) (iota l) tt)
                                   (rs_den L (iota u0) (iota l) tt)))) =
               ring_mul K (ring_mul K (ring_pow K c 2)
                            (ring_pow K (rs_den K u0 l t) 10))
                (rs_klein_x K (ring_div K (rs_num K u0 l t)
                                (rs_den K u0 l t)))) /\
              (ring_mul L (ring_mul L (ring_pow L (iota c) 3)
                            (ring_pow L (rs_den L (iota u0) (iota l) tt) 15))
                (rs_klein_y L (ring_div L (rs_num L (iota u0) (iota l) tt)
                                (rs_den L (iota u0) (iota l) tt))) IN O /\
               ev(ring_mul L (ring_mul L (ring_pow L (iota c) 3)
                               (ring_pow L (rs_den L (iota u0) (iota l) tt)
                                 15))
                   (rs_klein_y L (ring_div L (rs_num L (iota u0) (iota l) tt)
                                   (rs_den L (iota u0) (iota l) tt)))) =
               ring_mul K (ring_mul K (ring_pow K c 3)
                            (ring_pow K (rs_den K u0 l t) 15))
                (rs_klein_y K (ring_div K (rs_num K u0 l t)
                                (rs_den K u0 l t)))) /\
              (ring_mul L (ring_mul L (ring_pow L (iota c) 2)
                            (ring_pow L (rs_den L (iota u0) (iota l) tt) 10))
                (rs_klein_x L (ring_mul L (iota z)
                                (ring_div L (rs_num L (iota u0) (iota l) tt)
                                  (rs_den L (iota u0) (iota l) tt)))) IN O /\
               ev(ring_mul L (ring_mul L (ring_pow L (iota c) 2)
                               (ring_pow L (rs_den L (iota u0) (iota l) tt)
                                 10))
                   (rs_klein_x L (ring_mul L (iota z)
                                   (ring_div L (rs_num L (iota u0) (iota l) tt)
                                     (rs_den L (iota u0) (iota l) tt))))) =
               ring_mul K (ring_mul K (ring_pow K c 2)
                            (ring_pow K (rs_den K u0 l t) 10))
                (rs_klein_x K (ring_mul K z (ring_div K (rs_num K u0 l t)
                                              (rs_den K u0 l t))))) /\
              (ring_mul L (ring_mul L (ring_pow L (iota c) 3)
                            (ring_pow L (rs_den L (iota u0) (iota l) tt) 15))
                (rs_klein_y L (ring_mul L (iota z)
                                (ring_div L (rs_num L (iota u0) (iota l) tt)
                                  (rs_den L (iota u0) (iota l) tt)))) IN O /\
               ev(ring_mul L (ring_mul L (ring_pow L (iota c) 3)
                               (ring_pow L (rs_den L (iota u0) (iota l) tt)
                                 15))
                   (rs_klein_y L (ring_mul L (iota z)
                                   (ring_div L (rs_num L (iota u0) (iota l) tt)
                                     (rs_den L (iota u0) (iota l) tt))))) =
               ring_mul K (ring_mul K (ring_pow K c 3)
                            (ring_pow K (rs_den K u0 l t) 15))
                (rs_klein_y K (ring_mul K z (ring_div K (rs_num K u0 l t)
                                              (rs_den K u0 l t)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `tt:C`; `t:A`]
    RS_GENERIC_EVALUATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O:C->bool` (X_CHOOSE_THEN `ev:C->A`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `O:C->bool` THEN EXISTS_TAC `ev:C->A` THEN
  MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`]
    MTI_EV_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`;
                 `iota:A->C`; `tt:C`; `t:A`; `a:A`; `b:A`; `u0:A`; `l:A`]
    MTI_EV_FAMILY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`;
                 `iota:A->C`; `tt:C`; `t:A`; `u0:A`; `l:A`]
    MTI_EV_NUM_DEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`;
                 `rs_num L ((iota:A->C) u0) (iota l) tt`;
                 `rs_den L ((iota:A->C) u0) (iota l) tt`] MTI_EV_FORMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`; `K:A ring`; `O:C->bool`; `ev:C->A`;
                 `iota:A->C`; `tt:C`; `t:A`; `u0:A`; `l:A`; `c:A`; `z:A`]
    MTI_EV_POINTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[]);;

let MTI_IOTA_FACTS = prove
 (`!(K:A ring) (L:C ring) iota a b u0 z.
        field K /\ ring_monomorphism(K,L) iota /\ a IN ring_carrier K /\
        b IN ring_carrier K /\ u0 IN ring_carrier K /\ z IN ring_carrier K /\
        ring_pow K z 5 = ring_1 K /\ ~(z = ring_1 K) /\
        ~(a = ring_0 K) /\ ~(b = ring_0 K) /\ rs_klein_datum K a b u0
        ==> ring_char L = ring_char K /\
            ring_pow L (iota z) 5 = ring_1 L /\ ~(iota z = ring_1 L) /\
            ~(iota a = ring_0 L) /\ ~(iota b = ring_0 L) /\
            rs_klein_datum L (iota a) (iota b) (iota u0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`]
      RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]);
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `z:A`;
                   `ring_1 (K:A ring)`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_REWRITE_TAC[RING_1];
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `a:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `b:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `a:A`; `b:A`;
                   `u0:A`] MTI_HOM_DATUM) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 8: the torsion isomorphism, for any rational function field L        *)
(* given as in RS_GENERIC_FIELD.                                             *)
(* ------------------------------------------------------------------------- *)

(* The Galois step inside MTI_MAIN_GEN: for g in the Galois group, the     *)
(* lift G of g fixes the generic member, so G acts on its 5-torsion by a     *)
(* matrix (m,n;m',n'); specialization at 0 and at t0 gives the same matrix   *)
(* for g on both bases. It refers to the variable names of MTI_MAIN_GEN.     *)

let MTI_GAL_TAC : tactic =
  fun (asl0,w0 as gl0) ->
  let pt lab = lhand(concl(assoc lab asl0)) in
  let q1 = pt "P1T" and q2 = pt "P2T" in
  let x1,y1 = dest_pair(rand q1) and x2,y2 = dest_pair(rand q2) in
  let fa = `rs_family_a L ((iota:A->C)((h:real->A) a)) (iota u0) (iota (h l))
              tt`
  and fb = `rs_family_b L ((iota:A->C)((h:real->A) b)) (iota u0) (iota (h l))
              tt` in
  let tors = rand(concl(assoc "P1T" asl0)) in
  let et = rand(rator tors) in
  let gt = mk_icomb(mk_const("ec_group",[]),et) in
  let evths = filter (fun th ->
    let c = concl th in
    is_eq c && is_comb(lhs c) &&
    (rator(lhs c) = `ev0:C->A` || rator(lhs c) = `ev1:C->A`)) (map snd asl0) in
  let spec_core oo ev xr yr mm nn =
    MP_TAC(ISPECL [`L:C ring`; `k:A ring`; oo; ev; `ring_0 (L:C ring)`;
                   `ring_0 (L:C ring)`; `ring_0 (L:C ring)`; fa; fb;
                   x1; y1; x2; y2; `g:A->A`; `G:C->C`; xr; yr; mm; nn]
      MTI_SPEC_CORE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE evths) in
  let tors_map q =
    SUBGOAL_THEN (mk_icomb(mk_icomb(mk_const("IN",[]),
                    mk_comb(`ec_map (G:C->C)`,q)),tors)) ASSUME_TAC THENL
     [MP_TAC(ISPECL [`L:C ring`; `ring_0 (L:C ring)`; `ring_0 (L:C ring)`;
                     `ring_0 (L:C ring)`; fa; fb; `5`] EC_TORS_GROUP_POW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; IN_ELIM_THM] THEN
        MP_TAC(REWRITE_RULE[th; IN_ELIM_THM]
          (snd(find (fun (_,t) -> concl t = mk_icomb(mk_icomb(
             mk_const("IN",[]),q),tors)) asl0)))) THEN
      STRIP_TAC THEN MATCH_MP_TAC GRA_HOM_TORSION THEN EXISTS_TAC gt THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] in
  let span_pick q mv nv : tactic = fun (asl,w as gg) ->
    let gq = mk_comb(`ec_map (G:C->C)`,q) in
    let memth = snd(find (fun (_,t) -> concl t =
      mk_icomb(mk_icomb(mk_const("IN",[]),gq),tors)) asl) in
    (USE_THEN "spanT" (fun th ->
      MP_TAC(MATCH_MP (fst(EQ_IMP_RULE(SPEC gq th))) memth)) THEN
     DISCH_THEN(X_CHOOSE_THEN mv (X_CHOOSE_THEN nv ASSUME_TAC))) gg in
  (X_GEN_TAC `g:A->A` THEN
   DISCH_THEN(fun gth -> ASSUME_TAC gth THEN
     ASSUME_TAC(MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM gth) THEN
     ASSUME_TAC(MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM gth)) THEN
   SUBGOAL_THEN
    `(g:A->A)((h:real->A) a) = h a /\ g(h b) = h b /\ g(h l) = h l /\
     g(h t0) = h t0 /\ g(ring_0 k) = ring_0 k`
   STRIP_ASSUME_TAC THENL
    [REPEAT CONJ_TAC THENL
      [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `g:A->A`; `a:real`]
         MTI_GAL_FIX) THEN ASM_REWRITE_TAC[];
       MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `g:A->A`; `b:real`]
         MTI_GAL_FIX) THEN ASM_REWRITE_TAC[];
       MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `g:A->A`; `l:real`]
         MTI_GAL_FIX) THEN ASM_REWRITE_TAC[];
       MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `g:A->A`; `t0:real`]
         MTI_GAL_FIX) THEN ASM_REWRITE_TAC[];
       MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
     ALL_TAC] THEN
   USE_THEN "lift" (MP_TAC o SPEC `g:A->A`) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(X_CHOOSE_THEN `G:C->C` STRIP_ASSUME_TAC) THEN
   SUBGOAL_THEN `ring_homomorphism(L,L) (G:C->C)` ASSUME_TAC THENL
    [UNDISCH_TAC `ring_automorphism L (G:C->C)` THEN
     SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
     ALL_TAC] THEN
   SUBGOAL_THEN `(G:C->C)(ring_0 L) = ring_0 L` ASSUME_TAC THENL
    [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `iota:A->C`; `tt:C`; `g:A->A`;
                  `G:C->C`; `(h:real->A) a`; `(h:real->A) b`; `u0:A`;
                  `(h:real->A) l`; `z:A`] MTI_GENERIC_FIXED) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
   SUBGOAL_THEN
    `!f. f IN O0 ==> (G:C->C) f IN O0 /\ (ev0:C->A)(G f) = (g:A->A)(ev0 f)`
   ASSUME_TAC THENL
    [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
       is_forall(concl th) && free_in `ev0:C->A` (concl th) &&
       free_in `iota:A->C` (concl th))) THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `!f. f IN O1 ==> (G:C->C) f IN O1 /\ (ev1:C->A)(G f) = (g:A->A)(ev1 f)`
   ASSUME_TAC THENL
    [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
       is_forall(concl th) && free_in `ev1:C->A` (concl th) &&
       free_in `iota:A->C` (concl th))) THEN
     ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   MP_TAC(ISPECL [`L:C ring`; `ring_0 (L:C ring)`; `ring_0 (L:C ring)`;
                  `ring_0 (L:C ring)`; fa; fb; `G:C->C`]
     TMC_EC_MAP_AUTOMORPHISM) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
   REWRITE_TAC[group_endomorphism] THEN DISCH_TAC THEN
   tors_map q1 THEN tors_map q2 THEN
   span_pick q1 `m:num` `n:num` THEN span_pick q2 `m':num` `n':num` THEN
   spec_core `O0:C->bool` `ev0:C->A` x1 y1 `m:num` `n:num` THEN
   spec_core `O0:C->bool` `ev0:C->A` x2 y2 `m':num` `n':num` THEN
   spec_core `O1:C->bool` `ev1:C->A` x1 y1 `m:num` `n:num` THEN
   spec_core `O1:C->bool` `ev1:C->A` x2 y2 `m':num` `n':num` THEN
   SUBGOAL_THEN
    `(g:A->A)(rs_family_a k ((h:real->A) a) u0 (h l) (h t0)) =
     rs_family_a k (h a) u0 (h l) (h t0) /\
     g(rs_family_b k ((h:real->A) b) u0 (h l) (h t0)) =
     rs_family_b k (h b) u0 (h l) (h t0)`
   STRIP_ASSUME_TAC THENL
    [CONJ_TAC THENL
      [FIRST_ASSUM(MP_TAC o SPEC fa o check (fun th ->
         is_forall(concl th) && free_in `ev1:C->A` (concl th) &&
         not(free_in `iota:A->C` (concl th)) &&
         free_in `G:C->C` (concl th)));
       FIRST_ASSUM(MP_TAC o SPEC fb o check (fun th ->
         is_forall(concl th) && free_in `ev1:C->A` (concl th) &&
         not(free_in `iota:A->C` (concl th)) &&
         free_in `G:C->C` (concl th)))] THEN
     (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
     DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(ACCEPT_TAC o SYM);
     ALL_TAC] THEN
   CONJ_TAC THENL
    [MP_TAC(ISPECL [`k:A ring`; `ring_0 (k:A ring)`; `ring_0 (k:A ring)`;
                    `ring_0 (k:A ring)`; `(h:real->A) a`; `(h:real->A) b`;
                    `g:A->A`] TMC_EC_MAP_AUTOMORPHISM) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
     REWRITE_TAC[group_endomorphism];
     ALL_TAC] THEN
   CONJ_TAC THENL
    [MP_TAC(ISPECL [`k:A ring`; `ring_0 (k:A ring)`; `ring_0 (k:A ring)`;
                    `ring_0 (k:A ring)`;
                    `rs_family_a k ((h:real->A) a) u0 (h l) (h t0)`;
                    `rs_family_b k ((h:real->A) b) u0 (h l) (h t0)`;
                    `g:A->A`] TMC_EC_MAP_AUTOMORPHISM) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
     REWRITE_TAC[group_endomorphism];
     ALL_TAC] THEN
   MAP_EVERY EXISTS_TAC [`m:num`; `n:num`; `m':num`; `n':num`] THEN
   ASM_REWRITE_TAC[]) gl0;;

let MTI_MAIN_GEN = prove
 (`!(k:A ring) (L:C ring) iota tt h a b l t0 u0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\ rational a /\ rational b /\
        rational l /\ rational t0 /\ ~(a = &0) /\ ~(b = &0) /\
        u0 IN ring_carrier k /\ rs_klein_datum k (h a) (h b) u0 /\
        ~(ec_disc(rs_member k (h a) (h b) u0 (h l) (h t0)) = ring_0 k) /\
        field L /\ ring_monomorphism(k,L) iota /\ tt IN ring_carrier L /\
        (!p. p IN ring_carrier(poly_ring k (:1)) /\
             poly_extend (k,L) iota (\v. tt) p = ring_0 L
             ==> p = ring_0 (poly_ring k (:1))) /\
        (!f. f IN ring_carrier L
             ==> ?p q. p IN ring_carrier(poly_ring k (:1)) /\
                       q IN ring_carrier(poly_ring k (:1)) /\
                       ~(q = ring_0 (poly_ring k (:1))) /\
                       ring_mul L (poly_extend (k,L) iota (\v. tt) q) f =
                       poly_extend (k,L) iota (\v. tt) p) /\
        (!g. ring_automorphism k g
             ==> ?G. ring_automorphism L G /\
                     (!x. x IN ring_carrier k ==> G(iota x) = iota(g x)) /\
                     G tt = tt)
        ==> ?iso. IMAGE iso (ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b)
                              5) =
            ec_tors (rs_member k (h a) (h b) u0 (h l) (h t0)) 5 /\
            (!R1 R2. R1 IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) 5 /\
             R2 IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) 5 ==>
             iso (ec_add (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) R1 R2) =
             ec_add (rs_member k (h a) (h b) u0 (h l) (h t0))
              (iso R1)
              (iso R2)) /\
            (!R1 R2. R1 IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) 5 /\
             R2 IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b)
                    5 /\ iso R1 = iso R2 ==> R1 = R2) /\
            (!g R. g IN group_carrier
                         (galois_group(subfield_generated k {},k) I) /\
             R IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) 5 ==>
             iso (ec_map g R) = ec_map g (iso R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "lift" o check (fun th ->
    is_forall(concl th) &&
    (let bod = snd(dest_forall(concl th)) in
     is_imp bod &&
     can (term_match [] `ring_automorphism (k:A ring) g`) (lhand bod)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism] o check (fun th ->
      concl th = `ring_monomorphism(rational_field,k) (h:real->A)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism] o check (fun th ->
      concl th = `ring_monomorphism(k,L) (iota:A->C)`)) THEN
  SUBGOAL_THEN
   `(h:real->A) a IN ring_carrier k /\ h b IN ring_carrier k /\
    h l IN ring_carrier k /\ h t0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((h:real->A) a = ring_0 k) /\ ~((h:real->A) b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a:real`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `b:real`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2 = ring_0 (k:A ring)) /\
    ~(ring_of_num k 3 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_klein_h k u0 IN ring_carrier k /\ rs_klein_t k u0 IN ring_carrier k /\
    rs_klein_v k (u0:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MTI_RS_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(rs_klein_h k u0 = ring_0 (k:A ring)) /\
    ~(rs_klein_t k u0 = ring_0 (k:A ring)) /\
    ~(rs_klein_v k u0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RS_KLEIN_DATUM_H_NZ THEN
      MAP_EVERY EXISTS_TAC [`(h:real->A) a`; `(h:real->A) b`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RS_KLEIN_DATUM_T_NZ THEN
      MAP_EVERY EXISTS_TAC [`(h:real->A) a`; `(h:real->A) b`] THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rs_klein_datum] o
        check (fun th -> concl th =
          `rs_klein_datum k ((h:real->A) a) (h b) u0`)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. c IN ring_carrier k /\
        ring_pow k c 2 =
        ring_div k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                 (ring_div k ((h:real->A) b) (h a)))
                     (rs_klein_h k u0))
         (rs_klein_t k u0)`
  (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c2k"))) THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `2`; `ring_0 (k:A ring)`;
      `ring_div k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                (ring_div k ((h:real->A) b) (h a)))
                    (rs_klein_h k u0))
        (rs_klein_t k (u0:A))`] ALGCLOSED_XPOW_LIN_ROOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_EQ; RING_0] THEN RING_CARRIER_TAC;
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `5`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow k z 5 = ring_1 k /\ ~(z = ring_1 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_order k (ring_1 (k:A ring)) = 5` THEN
      REWRITE_TAC[RING_ORDER_1; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(rs_den k u0 ((h:real->A) l) (ring_0 k) = ring_0 k) /\
    ~(rs_klein_vhom k (rs_num k u0 ((h:real->A) l) (ring_0 k))
                      (rs_den k u0 (h l) (ring_0 k)) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u0:A`; `(h:real->A) l`] MTI_NUM_DEN_ZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; RS_KLEIN_VHOM_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(rs_klein_vhom k (rs_num k u0 ((h:real->A) l) (h t0))
                      (rs_den k u0 (h l) (h t0)) = ring_0 k)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ec_disc(rs_member k ((h:real->A) a) (h b) u0 (h l) (h t0)) =
        ring_0 k)` THEN
    MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a`; `(h:real->A) b`; `u0:A`;
                   `(h:real->A) l`; `(h:real->A) t0`] RS_MEMBER_DISC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_RZERO; RING_MUL_LZERO;
                 ring_div; RING_MUL; RING_POW; RING_OF_NUM; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_den k u0 ((h:real->A) l) (h t0) = ring_0 k)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(rs_klein_vhom k (rs_num k u0 ((h:real->A) l) (h t0))
                      (rs_den k u0 (h l) (h t0)) = ring_0 k)` THEN
    ASM_SIMP_TAC[ICS_VHOM_ZERO; MTI_RS_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `iota:A->C`; `tt:C`;
                 `ring_0 (k:A ring)`; `(h:real->A) a`; `(h:real->A) b`;
                 `u0:A`; `(h:real->A) l`; `c:A`; `z:A`] MTI_EVAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O0:C->bool` (X_CHOOSE_THEN `ev0:C->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `iota:A->C`; `tt:C`;
                 `(h:real->A) t0`; `(h:real->A) a`; `(h:real->A) b`;
                 `u0:A`; `(h:real->A) l`; `c:A`; `z:A`] MTI_EVAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O1:C->bool` (X_CHOOSE_THEN `ev1:C->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `~(rs_den L ((iota:A->C) u0) (iota((h:real->A) l)) tt = ring_0 L) /\
    ~(rs_klein_vhom L (rs_num L ((iota:A->C) u0) (iota((h:real->A) l)) tt)
                      (rs_den L (iota u0) (iota(h l)) tt) = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(rs_den k u0 ((h:real->A) l) (ring_0 k) = ring_0 k)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) =
        `(ev0:C->A)(rs_den L ((iota:A->C) u0) (iota((h:real->A) l)) tt)`));
      UNDISCH_TAC
       `~(rs_klein_vhom k (rs_num k u0 ((h:real->A) l) (ring_0 k))
                          (rs_den k u0 (h l) (ring_0 k)) = ring_0 k)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) =
        `(ev0:C->A)(rs_klein_vhom L
           (rs_num L ((iota:A->C) u0) (iota((h:real->A) l)) tt)
           (rs_den L (iota u0) (iota(h l)) tt))`))] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `iota:A->C`; `(h:real->A) a`;
                 `(h:real->A) b`; `u0:A`; `z:A`] MTI_IOTA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(iota:A->C) ((h:real->A) a) IN ring_carrier L /\
    iota (h b) IN ring_carrier L /\ iota u0 IN ring_carrier L /\
    iota (h l) IN ring_carrier L /\ iota c IN ring_carrier L /\
    iota z IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `iota:A->C`; `(h:real->A) a`;
                 `(h:real->A) b`; `u0:A`; `c:A`] MTI_C2_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "c2L") THEN
  MP_TAC(ISPECL [`L:C ring`; `(iota:A->C)((h:real->A) a)`;
                 `(iota:A->C)((h:real->A) b)`; `(iota:A->C) u0`;
                 `(iota:A->C)((h:real->A) l)`; `tt:C`; `(iota:A->C) c`;
                 `(iota:A->C) z`] MTI_MEMBER_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "P1T")
   (CONJUNCTS_THEN2 (LABEL_TAC "P2T") (CONJUNCTS_THEN2 (LABEL_TAC "indT")
    (LABEL_TAC "spanT"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a`; `(h:real->A) b`; `u0:A`;
                 `(h:real->A) l`; `ring_0 (k:A ring)`; `c:A`; `z:A`]
    MTI_MEMBER_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "P10")
   (CONJUNCTS_THEN2 (LABEL_TAC "P20") (CONJUNCTS_THEN2 (LABEL_TAC "ind0")
    (LABEL_TAC "span0"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a`; `(h:real->A) b`; `u0:A`;
                 `(h:real->A) l`; `(h:real->A) t0`; `c:A`; `z:A`]
    MTI_MEMBER_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "P11")
   (CONJUNCTS_THEN2 (LABEL_TAC "P21") (CONJUNCTS_THEN2 (LABEL_TAC "ind1")
    (LABEL_TAC "span1"))))) THEN
  REMOVE_THEN "c2k" (K ALL_TAC) THEN REMOVE_THEN "c2L" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a`; `(h:real->A) b`; `u0:A`;
                 `(h:real->A) l`] RS_MEMBER_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[rs_member; PAIR_EQ] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[rs_member]) THEN
                       RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                       ASSUME_TAC th) THEN
  MAP_EVERY (fun lab -> USE_THEN lab
    (STRIP_ASSUME_TAC o REWRITE_RULE[ec_tors; IN_ELIM_THM]))
   ["P1T"; "P2T"; "P10"; "P20"; "P11"; "P21"] THEN
  SUBGOAL_THEN
   `rs_family_a L ((iota:A->C)((h:real->A) a)) (iota u0) (iota (h l)) tt
    IN ring_carrier L /\
    rs_family_b L ((iota:A->C)((h:real->A) b)) (iota u0) (iota (h l)) tt
    IN ring_carrier L /\
    rs_family_a k ((h:real->A) a) u0 (h l) (h t0) IN ring_carrier k /\
    rs_family_b k ((h:real->A) b) u0 (h l) (h t0) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MTI_RS_CARRIER]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let pt lab = lhand(concl(assoc lab asl)) in
    let tmpl =
     `!g. g IN group_carrier(galois_group(subfield_generated k {},k)
                              (I:A->A))
          ==> group_homomorphism
               (ec_group(k,ring_0 k,ring_0 k,ring_0 k,(h:real->A) a,h b),
                ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,h b)) (ec_map g) /\
              group_homomorphism
               (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                         rs_family_a k (h a) u0 (h l) (h t0),
                         rs_family_b k (h b) u0 (h l) (h t0)),
                ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                         rs_family_a k (h a) u0 (h l) (h t0),
                         rs_family_b k (h b) u0 (h l) (h t0))) (ec_map g) /\
              ?m n m' n'.
                ec_map g PP10 =
                group_mul (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,h b))
                 (group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,h b))
                   PP10 m)
                 (group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,h b))
                   PP20 n) /\
                ec_map g PP20 =
                group_mul (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,h b))
                 (group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,h b))
                   PP10 m')
                 (group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,h a,h b))
                   PP20 n') /\
                ec_map g PP11 =
                group_mul (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                    rs_family_a k (h a) u0 (h l) (h t0),
                                    rs_family_b k (h b) u0 (h l) (h t0)))
                 (group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                      rs_family_a k (h a) u0 (h l) (h t0),
                                      rs_family_b k (h b) u0 (h l) (h t0)))
                   PP11 m)
                 (group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                      rs_family_a k (h a) u0 (h l) (h t0),
                                      rs_family_b k (h b) u0 (h l) (h t0)))
                   PP21 n) /\
                ec_map g PP21 =
                group_mul (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                    rs_family_a k (h a) u0 (h l) (h t0),
                                    rs_family_b k (h b) u0 (h l) (h t0)))
                 (group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                      rs_family_a k (h a) u0 (h l) (h t0),
                                      rs_family_b k (h b) u0 (h l) (h t0)))
                   PP11 m')
                 (group_pow (ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                                      rs_family_a k (h a) u0 (h l) (h t0),
                                      rs_family_b k (h b) u0 (h l) (h t0)))
                   PP21 n')` in
    SUBGOAL_THEN
     (vsubst [pt "P10",`PP10:(A#A)option`; pt "P20",`PP20:(A#A)option`;
              pt "P11",`PP11:(A#A)option`; pt "P21",`PP21:(A#A)option`]
             tmpl)
     (LABEL_TAC "gal")) THENL
   [MTI_GAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(k,ring_0 k,ring_0 k,ring_0 k,(h:real->A) a,h b)) =
    ec_curve(k,ring_0 k,ring_0 k,ring_0 k,h a,h b) /\
    group_carrier(ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                           rs_family_a k ((h:real->A) a) u0 (h l) (h t0),
                           rs_family_b k (h b) u0 (h l) (h t0))) =
    ec_curve(k,ring_0 k,ring_0 k,ring_0 k,
             rs_family_a k (h a) u0 (h l) (h t0),
             rs_family_b k (h b) u0 (h l) (h t0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC EC_GROUP_NONSINGULAR THEN
    ASM_REWRITE_TAC[RING_0; ec_nonsingular];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(k,ring_0 k,ring_0 k,ring_0 k,(h:real->A) a,h b)) /\
    abelian_group(ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                           rs_family_a k ((h:real->A) a) u0 (h l) (h t0),
                           rs_family_b k (h b) u0 (h l) (h t0))) /\
    group_id(ec_group(k,ring_0 k,ring_0 k,ring_0 k,(h:real->A) a,h b)) =
    NONE /\
    group_id(ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                      rs_family_a k ((h:real->A) a) u0 (h l) (h t0),
                      rs_family_b k (h b) u0 (h l) (h t0))) = NONE`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_GROUP; RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 (k:A ring)`; `ring_0 (k:A ring)`;
                 `ring_0 (k:A ring)`; `(h:real->A) a`; `(h:real->A) b`]
    EC_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 (k:A ring)`; `ring_0 (k:A ring)`;
                 `ring_0 (k:A ring)`;
                 `rs_family_a k ((h:real->A) a) u0 (h l) (h t0)`;
                 `rs_family_b k ((h:real->A) b) u0 (h l) (h t0)`]
    EC_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(fun m1 -> DISCH_THEN(fun m0 ->
  W(fun (asl,w) ->
    let pt lab = lhand(concl(assoc lab asl)) in
    MP_TAC(ISPECL
     [`ec_group(k,ring_0 k,ring_0 k,ring_0 k,(h:real->A) a,h b)`;
      `ec_group(k,ring_0 k,ring_0 k,ring_0 k,
                rs_family_a k ((h:real->A) a) u0 (h l) (h t0),
                rs_family_b k (h b) u0 (h l) (h t0))`;
      pt "P10"; pt "P20"; pt "P11"; pt "P21";
      `ec_tors(k,ring_0 k,ring_0 k,ring_0 k,(h:real->A) a,h b) 5`;
      `ec_tors(k,ring_0 k,ring_0 k,ring_0 k,
               rs_family_a k ((h:real->A) a) u0 (h l) (h t0),
               rs_family_b k (h b) u0 (h l) (h t0)) 5`;
      `group_carrier(galois_group(subfield_generated k {},k)
                      (I:A->A))`;
      `ec_map:(A->A)->(A#A)option->(A#A)option`;
      `ec_map:(A->A)->(A#A)option->(A#A)option`] MTI_TORS_ISO)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[m0; m1] THEN DISCH_THEN ACCEPT_TAC])));;

let RS_MEMBER_TORSION_GALOIS_ISO = prove
 ( `!(k:A ring) h a b l t0 u0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\ rational a /\ rational b /\
        rational l /\ rational t0 /\ ~(a = &0) /\ ~(b = &0) /\
        u0 IN ring_carrier k /\ rs_klein_datum k (h a) (h b) u0 /\
        ~(ec_disc(rs_member k (h a) (h b) u0 (h l) (h t0)) = ring_0 k)
        ==> ?iso. IMAGE iso (ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b)
                              5) =
            ec_tors (rs_member k (h a) (h b) u0 (h l) (h t0)) 5 /\
            (!R1 R2. R1 IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) 5 /\
             R2 IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) 5 ==>
             iso (ec_add (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) R1 R2) =
             ec_add (rs_member k (h a) (h b) u0 (h l) (h t0))
              (iso R1)
              (iso R2)) /\
            (!R1 R2. R1 IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) 5 /\
             R2 IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b)
                    5 /\ iso R1 = iso R2 ==> R1 = R2) /\
            (!g R. g IN group_carrier
                         (galois_group(subfield_generated k {},k) I) /\
             R IN ec_tors (k,ring_0 k,ring_0 k,ring_0 k,h a,h b) 5 ==>
             iso (ec_map g R) = ec_map g (iso R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RS_GENERIC_FIELD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
                  ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:((((1->num)->A)#((1->num)->A))->bool) ring`
   (X_CHOOSE_THEN `iota:A->(((1->num)->A)#((1->num)->A))->bool`
   (X_CHOOSE_THEN `tt:(((1->num)->A)#((1->num)->A))->bool`
    STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `L:((((1->num)->A)#((1->num)->A))->bool) ring`;
                 `iota:A->(((1->num)->A)#((1->num)->A))->bool`;
                 `tt:(((1->num)->A)#((1->num)->A))->bool`;
                 `h:real->A`; `a:real`; `b:real`; `l:real`; `t0:real`;
                 `u0:A`] MTI_MAIN_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_rsgeneric_iface;;
type_invention_error := ellport_rsgeneric_tie;;
