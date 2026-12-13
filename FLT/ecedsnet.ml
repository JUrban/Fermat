(* ========================================================================= *)
(* Elliptic divisibility sequences: the EDS core (the two recursions imply   *)
(* the elliptic relations).                                                  *)
(*                                                                           *)
(* A sequence W:int->A in a ring r with W 0 = 0, W 1 = 1, W(--n) = --W n,    *)
(* W 2 cancellable and the recursions                                        *)
(*   W(2m+1) = W(m+2) W(m)^3 - W(m-1) W(m+1)^3                (m >= 2),      *)
(*   W(2m) W(2) = W(m) (W(m-1)^2 W(m+2) - W(m-2) W(m+1)^2)    (m >= 3)       *)
(* satisfies the net relation EDS_NET and the elliptic sequence relation     *)
(* EDS_ELLSEQ. No new constants: M a b is a pair function and the relation   *)
(* is written out, R4 a b c d = M a b M c d - M a c M b d + M a d M b c. The *)
(* induction (EDS_FIX, EDS_FIX_GEN, EDS_MIN2, EDS_ANTI) has the identities   *)
(* rel6 (EDS_REL6_EQ3, EDS_REL6_EQ3B, EDS_REL6_EQ10); EDS_SAME4 drops the    *)
(* order and sign conditions (by the sorting lemma EDS_SORT4, EDS_R4_SWAPS   *)
(* and EDS_R4_SAME). M is then U(a+b) U(a-b) for a doubled sequence U with   *)
(* U(2k) = W k (EDS_HALF_SEQ, EDS_U_CORE).                                   *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* Tactics: carrier goals, ring identities, parity side goals.               *)
(* ------------------------------------------------------------------------- *)

let EDS_CARRIER_THMS asl =
  let ok th =
    let t = snd(strip_forall(concl th)) in
    try let _,c = dest_comb t in fst(dest_const(rator c)) = "ring_carrier"
    with Failure _ -> false in
  filter ok (map snd asl);;

let EDS_CARRIER_TAC : tactic = fun (asl,w) ->
  SIMP_TAC(EDS_CARRIER_THMS asl @
           [RING_ADD; RING_SUB; RING_MUL; RING_NEG; RING_POW; RING_0; RING_1])
   (asl,w);;

let EDS_ZERO_TAC : tactic = fun (asl,w) ->
  SIMP_TAC(EDS_CARRIER_THMS asl @
           [RING_MUL_RZERO; RING_MUL_LZERO; RING_SUB_REFL; RING_ADD_LZERO;
            RING_ADD_RZERO; RING_SUB_RZERO; RING_NEG_0; RING_0; RING_ADD;
            RING_SUB; RING_MUL; RING_NEG]) (asl,w);;

let EDS_RING_TAC : tactic =
  W(fun (asl,w) ->
     let th = RING_RULE w in
     MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN EDS_CARRIER_TAC));;

let EDS_IS_DIV2 tm =
  try let l,_ = dest_comb tm in
      let f,two = dest_comb l in
      fst(dest_const f) = "int_divides" && two = `&2:int`
  with Failure _ -> false;;

let EDS_IS_INTEQ tm =
  is_eq tm && type_of(lhs tm) = `:int`;;

(* Halve an even linear form in INT_POLY_CONV normal form (fails if odd).   *)
let rec EDS_HALVE tm =
  let two = dest_intconst `&2:int` and zero = dest_intconst `&0:int` in
  let half n =
    if mod_num n two =/ zero then quo_num n two
    else failwith "EDS_HALVE" in
  if is_intconst tm then mk_intconst(half(dest_intconst tm)) else
  match tm with
    Comb(Comb(Const("int_add",_),a),b) ->
      mk_binop `(+):int->int->int` (EDS_HALVE a) (EDS_HALVE b)
  | Comb(Comb(Const("int_mul",_),c),x) when is_intconst c ->
      mk_binop `( * ):int->int->int` (mk_intconst(half(dest_intconst c))) x
  | _ -> failwith "EDS_HALVE";;

(* Parity side goals &2 divides s from the assumptions &2 divides t_i: find *)
(* a subset S with s - sum S even as a linear form, then give the witness.  *)
(* (INTEGER_TAC is not used: it fails in sessions with the Elliptic stack.) *)
let EDS_DIV2_TAC : tactic = fun (asl,w) ->
  let hyps = filter (fun (_,th) -> EDS_IS_DIV2(concl th)) asl in
  let ths = map snd hyps in
  let s = rand w in
  let isub a b = mk_binop `(-):int->int->int` a b in
  let even_part tm =
    try Some(EDS_HALVE(rand(concl(INT_POLY_CONV tm)))) with Failure _ -> None in
  let rec subsets l =
    match l with
      [] -> [[]]
    | h::t -> let r = subsets t in r @ map (fun x -> h::x) r in
  let cands = sort (fun a b -> length a < length b) (subsets ths) in
  let rec search l =
    match l with
      [] -> failwith "EDS_DIV2_TAC"
    | sub::rest ->
        let d = itlist (fun th acc -> isub acc (rand(concl th))) sub s in
        match even_part d with Some h -> (sub,h) | None -> search rest in
  let sub,h = search cands in
  let ks = map (fun i -> mk_var("eds_k"^string_of_int i,`:int`))
               (1--length sub) in
  let wit = itlist (fun k acc -> mk_binop `(+):int->int->int` k acc) ks h in
  (REWRITE_TAC[int_divides] THEN
   MAP_EVERY (fun (th,k) ->
      MP_TAC(REWRITE_RULE[int_divides] th) THEN DISCH_THEN(X_CHOOSE_TAC k))
     (zip sub ks) THEN
   EXISTS_TAC wit THEN
   REPEAT(FIRST_X_ASSUM(MP_TAC o check (EDS_IS_INTEQ o concl))) THEN
   INT_ARITH_TAC) (asl,w);;

let EDS_SIDE_TAC : tactic =
  REPEAT CONJ_TAC THEN
  W(fun (_,w) -> if EDS_IS_DIV2 w then EDS_DIV2_TAC else ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Parity of integers.                                                       *)
(* ------------------------------------------------------------------------- *)

let EDS_INT_PARITY = prove
 (`!x:int. &2 divides x \/ &2 divides (x - &1)`,
  GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_EQ; ARITH_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x rem &2 = &0 \/ x rem &2 = &1` MP_TAC THENL
   [ASM_INT_ARITH_TAC; STRIP_TAC] THENL
   [DISJ1_TAC; DISJ2_TAC] THEN EXISTS_TAC `x div &2` THEN ASM_INT_ARITH_TAC);;

let EDS_INT_EVEN_SMALL = prove
 (`!x:int. &2 divides x /\ --(&2) < x /\ x < &2 ==> x = &0`,
  GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `k:int`) MP_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(INT_ARITH `k:int <= -- &1 \/ k = &0 \/ &1 <= k`) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The identities rel6.                                                      *)
(* ------------------------------------------------------------------------- *)

let EDS_REL6_EQ3 = prove
 (`!(r:A ring) (M:int->int->A) (c:int) (d:int) (m:int) (n:int) (s:int).
     (!x y. M x y IN ring_carrier r)
     ==> ring_mul r (M c d)
          (ring_add r
            (ring_sub r (ring_mul r (M m n) (M s c))
                        (ring_mul r (M m s) (M n c)))
            (ring_mul r (M m c) (M n s))) =
         ring_add r
          (ring_sub r
            (ring_mul r (M m c)
              (ring_add r
                (ring_sub r (ring_mul r (M n s) (M c d))
                            (ring_mul r (M n c) (M s d)))
                (ring_mul r (M n d) (M s c))))
            (ring_mul r (M n c)
              (ring_add r
                (ring_sub r (ring_mul r (M m s) (M c d))
                            (ring_mul r (M m c) (M s d)))
                (ring_mul r (M m d) (M s c)))))
          (ring_mul r (M s c)
            (ring_add r
              (ring_sub r (ring_mul r (M m n) (M c d))
                          (ring_mul r (M m c) (M n d)))
              (ring_mul r (M m d) (M n c))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EDS_RING_TAC);;

let EDS_REL6_EQ3B = prove
 (`!(r:A ring) (M:int->int->A) (c:int) (d:int) (m:int) (n:int) (s:int).
     (!x y. M x y IN ring_carrier r)
     ==> ring_mul r (M c d)
          (ring_add r
            (ring_sub r (ring_mul r (M m n) (M s d))
                        (ring_mul r (M m s) (M n d)))
            (ring_mul r (M m d) (M n s))) =
         ring_add r
          (ring_sub r
            (ring_mul r (M m d)
              (ring_add r
                (ring_sub r (ring_mul r (M n s) (M c d))
                            (ring_mul r (M n c) (M s d)))
                (ring_mul r (M n d) (M s c))))
            (ring_mul r (M n d)
              (ring_add r
                (ring_sub r (ring_mul r (M m s) (M c d))
                            (ring_mul r (M m c) (M s d)))
                (ring_mul r (M m d) (M s c)))))
          (ring_mul r (M s d)
            (ring_add r
              (ring_sub r (ring_mul r (M m n) (M c d))
                          (ring_mul r (M m c) (M n d)))
              (ring_mul r (M m d) (M n c))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EDS_RING_TAC);;

let EDS_REL6_EQ10 = prove
 (`!(r:A ring) (M:int->int->A) (c:int) (d:int) (m:int) (n:int) (u:int) (v:int).
     (!x y. M x y IN ring_carrier r)
     ==> ring_mul r (M c d)
          (ring_add r
            (ring_sub r (ring_mul r (M m n) (M u v))
                        (ring_mul r (M m u) (M n v)))
            (ring_mul r (M m v) (M n u))) =
         ring_sub r
          (ring_sub r
           (ring_add r
            (ring_sub r
             (ring_add r
              (ring_add r
               (ring_sub r
                (ring_add r
                 (ring_add r
                  (ring_sub r
                   (ring_mul r (M n d)
                     (ring_add r
                       (ring_sub r (ring_mul r (M m u) (M v c))
                                   (ring_mul r (M m v) (M u c)))
                       (ring_mul r (M m c) (M u v))))
                   (ring_mul r (M u d)
                     (ring_add r
                       (ring_sub r (ring_mul r (M m n) (M v c))
                                   (ring_mul r (M m v) (M n c)))
                       (ring_mul r (M m c) (M n v)))))
                  (ring_mul r (M v d)
                    (ring_add r
                      (ring_sub r (ring_mul r (M m n) (M u c))
                                  (ring_mul r (M m u) (M n c)))
                      (ring_mul r (M m c) (M n u)))))
                 (ring_mul r (M n c)
                   (ring_add r
                     (ring_sub r (ring_mul r (M m u) (M v d))
                                 (ring_mul r (M m v) (M u d)))
                     (ring_mul r (M m d) (M u v)))))
                (ring_mul r (M u c)
                  (ring_add r
                    (ring_sub r (ring_mul r (M m n) (M v d))
                                (ring_mul r (M m v) (M n d)))
                    (ring_mul r (M m d) (M n v)))))
               (ring_mul r (M v c)
                 (ring_add r
                   (ring_sub r (ring_mul r (M m n) (M u d))
                               (ring_mul r (M m u) (M n d)))
                   (ring_mul r (M m d) (M n u)))))
              (ring_mul r (M n u)
                (ring_add r
                  (ring_sub r (ring_mul r (M m v) (M c d))
                              (ring_mul r (M m c) (M v d)))
                  (ring_mul r (M m d) (M v c)))))
             (ring_mul r (M n v)
               (ring_add r
                 (ring_sub r (ring_mul r (M m u) (M c d))
                             (ring_mul r (M m c) (M u d)))
                 (ring_mul r (M m d) (M u c)))))
            (ring_mul r (M u v)
              (ring_add r
                (ring_sub r (ring_mul r (M m n) (M c d))
                            (ring_mul r (M m c) (M n d)))
                (ring_mul r (M m d) (M n c)))))
           (ring_mul r (M m d)
               (ring_add r
                 (ring_sub r (ring_mul r (M n u) (M v c))
                             (ring_mul r (M n v) (M u c)))
                 (ring_mul r (M n c) (M u v)))))
          (ring_mul r (M m d)
               (ring_add r
                 (ring_sub r (ring_mul r (M n u) (M v c))
                             (ring_mul r (M n v) (M u c)))
                 (ring_mul r (M n c) (M u v))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EDS_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Fixing the last two indices.                                              *)
(* ------------------------------------------------------------------------- *)

let EDS_FIX = prove
 (`!(r:A ring) (M:int->int->A) (a:int) (c0:int) (d0:int).
     (!x y. M x y IN ring_carrier r) /\
     (!z. z IN ring_carrier r /\ ring_mul r (M c0 d0) z = ring_0 r
          ==> z = ring_0 r) /\
     &2 divides (c0 - d0) /\ &0 <= d0 /\ d0 < c0 /\
     (!u v. u <= a /\ &2 divides (u - v) /\ &2 divides (v - c0) /\
            c0 < v /\ v < u
            ==> ring_add r
                 (ring_sub r (ring_mul r (M u v) (M c0 d0))
                             (ring_mul r (M u c0) (M v d0)))
                 (ring_mul r (M u d0) (M v c0)) = ring_0 r)
     ==> !b c. &2 divides (a - b) /\ &2 divides (b - c) /\
               &2 divides (c - c0) /\ c0 < c /\ c < b /\ b < a
               ==> ring_add r
                   (ring_sub r (ring_mul r (M a b) (M c c0))
                               (ring_mul r (M a c) (M b c0)))
                   (ring_mul r (M a c0) (M b c)) = ring_0 r /\
                   ring_add r
                   (ring_sub r (ring_mul r (M a b) (M c d0))
                               (ring_mul r (M a c) (M b d0)))
                   (ring_mul r (M a d0) (M b c)) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
     [hc;hreg;hdiv;hle;hlt;hrel] ->
       MAP_EVERY ASSUME_TAC [hc;hdiv;hle;hlt] THEN LABEL_TAC "rel" hrel THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (r:A ring)
     (ring_sub r (ring_mul r ((M:int->int->A) b c) (M c0 d0))
                 (ring_mul r (M b c0) (M c d0)))
     (ring_mul r (M b d0) (M c c0)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a c) (M c0 d0))
                 (ring_mul r (M a c0) (M c d0)))
     (ring_mul r (M a d0) (M c c0)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a b) (M c0 d0))
                 (ring_mul r (M a c0) (M b d0)))
     (ring_mul r (M a d0) (M b c0)) = ring_0 r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "rel" MATCH_MP_TAC THEN EDS_SIDE_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC hreg THEN
  (CONJ_TAC THENL [EDS_CARRIER_TAC; ALL_TAC]) THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:int->int->A`; `c0:int`; `d0:int`; `a:int`;
                   `b:int`; `c:int`] EDS_REL6_EQ3);
    MP_TAC(ISPECL [`r:A ring`; `M:int->int->A`; `c0:int`; `d0:int`; `a:int`;
                   `b:int`; `c:int`] EDS_REL6_EQ3B)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EDS_ZERO_TAC
   | _ -> failwith "EDS_FIX"));;
let EDS_SPLIT_RULE =
  REWRITE_RULE[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
               FORALL_AND_THM];;

let EDS_FIX_GEN = prove
 (`!(r:A ring) (M:int->int->A) (a:int) (c0:int) (d0:int).
     (!x y. M x y IN ring_carrier r) /\
     (!z. z IN ring_carrier r /\ ring_mul r (M c0 d0) z = ring_0 r
          ==> z = ring_0 r) /\
     &2 divides (c0 - d0) /\ &0 <= d0 /\ d0 < c0 /\
     (!u v. u <= a /\ &2 divides (u - v) /\ &2 divides (v - c0) /\
            c0 < v /\ v < u
            ==> ring_add r
                 (ring_sub r (ring_mul r (M u v) (M c0 d0))
                             (ring_mul r (M u c0) (M v d0)))
                 (ring_mul r (M u d0) (M v c0)) = ring_0 r)
     ==> !b c d. &2 divides (a - b) /\ &2 divides (b - c) /\
                 &2 divides (c - d) /\ &2 divides (d - c0) /\
                 c0 < d /\ d < c /\ c < b /\ b < a
                 ==> ring_add r
                     (ring_sub r (ring_mul r (M a b) (M c d))
                                 (ring_mul r (M a c) (M b d)))
                     (ring_mul r (M a d) (M b c)) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
     [hc;hreg;hdiv;hle;hlt;hrel] ->
       let fx = EDS_SPLIT_RULE
                  (MATCH_MP EDS_FIX th) in
       MAP_EVERY ASSUME_TAC [hc;hdiv;hle;hlt] THEN LABEL_TAC "rel" hrel THEN
       LABEL_TAC "fa1" (CONJUNCT1 fx) THEN LABEL_TAC "fa2" (CONJUNCT2 fx) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:int->int->A`; `b:int`; `c0:int`; `d0:int`]
         EDS_FIX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[hreg] THEN REPEAT STRIP_TAC THEN
    USE_THEN "rel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "fb1" o CONJUNCT1 o
               EDS_SPLIT_RULE)] THEN
  SUBGOAL_THEN
   `ring_add (r:A ring)
     (ring_sub r (ring_mul r ((M:int->int->A) a c) (M d c0))
                 (ring_mul r (M a d) (M c c0)))
     (ring_mul r (M a c0) (M c d)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a b) (M d c0))
                 (ring_mul r (M a d) (M b c0)))
     (ring_mul r (M a c0) (M b d)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a b) (M c c0))
                 (ring_mul r (M a c) (M b c0)))
     (ring_mul r (M a c0) (M b c)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a c) (M d d0))
                 (ring_mul r (M a d) (M c d0)))
     (ring_mul r (M a d0) (M c d)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a b) (M d d0))
                 (ring_mul r (M a d) (M b d0)))
     (ring_mul r (M a d0) (M b d)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a b) (M c d0))
                 (ring_mul r (M a c) (M b d0)))
     (ring_mul r (M a d0) (M b c)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a d) (M c0 d0))
                 (ring_mul r (M a c0) (M d d0)))
     (ring_mul r (M a d0) (M d c0)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a c) (M c0 d0))
                 (ring_mul r (M a c0) (M c d0)))
     (ring_mul r (M a d0) (M c c0)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M a b) (M c0 d0))
                 (ring_mul r (M a c0) (M b d0)))
     (ring_mul r (M a d0) (M b c0)) = ring_0 r /\
    ring_add r
     (ring_sub r (ring_mul r (M b c) (M d c0))
                 (ring_mul r (M b d) (M c c0)))
     (ring_mul r (M b c0) (M c d)) = ring_0 r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST (map (fun l -> USE_THEN l MATCH_MP_TAC THEN EDS_SIDE_TAC)
               ["fa1"; "fa2"; "rel"; "fb1"]);
    ALL_TAC] THEN
  MATCH_MP_TAC hreg THEN CONJ_TAC THENL [EDS_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:int->int->A`; `c0:int`; `d0:int`; `a:int`;
                 `b:int`; `c:int`; `d:int`] EDS_REL6_EQ10) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EDS_ZERO_TAC
   | _ -> failwith "EDS_FIX_GEN"));;

(* ------------------------------------------------------------------------- *)
(* EDS_MIN2 and the strong induction.                                        *)
(* ------------------------------------------------------------------------- *)

let EDS_MIN2 = prove
 (`!(r:A ring) (M:int->int->A) (a:int) (c0:int) (d0:int).
     (!x y. M x y IN ring_carrier r) /\
     (!z. z IN ring_carrier r /\ ring_mul r (M c0 d0) z = ring_0 r
          ==> z = ring_0 r) /\
     (d0 = &0 \/ d0 = &1) /\ c0 = d0 + &2 /\ &2 divides (a - d0) /\
     (!u v. u <= a /\ &2 divides (u - v) /\ &2 divides (v - c0) /\
            c0 < v /\ v < u
            ==> ring_add r
                 (ring_sub r (ring_mul r (M u v) (M c0 d0))
                             (ring_mul r (M u c0) (M v d0)))
                 (ring_mul r (M u d0) (M v c0)) = ring_0 r)
     ==> !b c d. &2 divides (a - b) /\ &2 divides (b - c) /\
                 &2 divides (c - d) /\ &0 <= d /\ d < c /\ c < b /\ b < a
                 ==> ring_add r
                     (ring_sub r (ring_mul r (M a b) (M c d))
                                 (ring_mul r (M a c) (M b d)))
                     (ring_mul r (M a d) (M b c)) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
     [hc;hreg;hd0;hc0;hpa;hrel] ->
       let hreg' = SUBS[hc0] hreg and hrel' = SUBS[hc0] hrel in
       MAP_EVERY ASSUME_TAC [hc;hd0;hpa] THEN
  SUBGOAL_THEN
   `&2 divides ((d0 + &2) - d0:int) /\ &0 <= d0:int /\ d0 < d0 + &2:int`
   STRIP_ASSUME_TAC THENL [EDS_SIDE_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:int->int->A`; `a:int`; `d0 + &2:int`; `d0:int`]
         EDS_FIX) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:int->int->A`; `a:int`; `d0 + &2:int`; `d0:int`]
         EDS_FIX_GEN) THEN
  ASM_REWRITE_TAC[hreg'; hrel'] THEN DISCH_THEN(LABEL_TAC "gen") THEN
  DISCH_THEN(fun fx ->
    let fx' = EDS_SPLIT_RULE fx in
    LABEL_TAC "f1" (CONJUNCT1 fx') THEN LABEL_TAC "f2" (CONJUNCT2 fx')) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `d0 + &2 < d:int` THENL
   [USE_THEN "gen" MATCH_MP_TAC THEN EDS_SIDE_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `d:int = d0 + &2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "f1" MATCH_MP_TAC THEN
    EDS_SIDE_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `d:int = d0` SUBST_ALL_TAC THENL
   [ONCE_REWRITE_TAC[GSYM INT_SUB_0] THEN MATCH_MP_TAC EDS_INT_EVEN_SMALL THEN
    EDS_SIDE_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `c:int = d0 + &2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC hrel' THEN EDS_SIDE_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `d0 + &2 < c:int` ASSUME_TAC THENL
   [ASM_CASES_TAC `c - d0 < &2:int` THENL
     [MP_TAC(SPEC `c - d0:int` EDS_INT_EVEN_SMALL) THEN
      ANTS_TAC THENL [EDS_SIDE_TAC; ASM_INT_ARITH_TAC];
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "f2" MATCH_MP_TAC THEN EDS_SIDE_TAC
   | _ -> failwith "EDS_MIN2"));;

(* v + &2 <= u from &2 divides (u - v) and v < u (and the like).           *)
let EDS_GAP_TAC (x:term) : tactic =
  ASM_CASES_TAC (mk_binop `(<):int->int->bool` x `&2:int`) THENL
   [MP_TAC(SPEC x EDS_INT_EVEN_SMALL) THEN
    ANTS_TAC THENL [EDS_SIDE_TAC; ASM_INT_ARITH_TAC];
    ASM_INT_ARITH_TAC];;

let EDS_DIV2_TERM (t:term) =
  mk_comb(mk_comb(mk_const("int_divides",[]),`&2:int`),t);;

(* The relation at (u,v,c0,d0) for u <= a, from the induction hypothesis   *)
(* "ih", the transformation htr and the base case hb.                      *)
let EDS_REL_STEP_TAC c0 d0 htr hb uform vform : tactic =
  let isub a b = mk_binop `(-):int->int->int` a b in
  let iadd a b = mk_binop `(+):int->int->int` a b in
  let u = `u:int` and v = `v:int` and e = `e:int` and k = `k:int` in
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `u:int <= &n` THENL
   [USE_THEN "ih" MATCH_MP_TAC THEN EDS_SIDE_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `v + &2 <= u:int` ASSUME_TAC THENL
   [EDS_GAP_TAC `u - v:int`; ALL_TAC] THEN
  ASM_CASES_TAC `u:int = v + &2` THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[int_divides] o
      check (fun th -> concl th = EDS_DIV2_TERM(isub v c0))) THEN
    DISCH_THEN(X_CHOOSE_TAC k) THEN
    SUBGOAL_THEN (mk_conj(mk_eq(u,uform),mk_eq(v,vform)))
     (CONJUNCTS_THEN SUBST_ALL_TAC) THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC hb THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `v + &4 <= u:int` ASSUME_TAC THENL
   [EDS_GAP_TAC `u - v - &2:int`; ALL_TAC] THEN
  SUBGOAL_THEN (EDS_DIV2_TERM(iadd u (iadd v (iadd c0 d0)))) MP_TAC THENL
   [EDS_SIDE_TAC; ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC e) THEN
  MP_TAC(SPECL [u; v; c0; d0; e] htr) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `abs(e - u:int) = u - e` SUBST1_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN EDS_SIDE_TAC;;

let EDS_ANTI = prove
 (`!(r:A ring) (M:int->int->A).
     (!x y. M x y IN ring_carrier r) /\
     (!z. z IN ring_carrier r /\ ring_mul r (M (&2) (&0)) z = ring_0 r
          ==> z = ring_0 r) /\
     (!z. z IN ring_carrier r /\ ring_mul r (M (&3) (&1)) z = ring_0 r
          ==> z = ring_0 r) /\
     (!a b c d e.
        &2 * e = a + b + c + d
        ==> ring_add r
             (ring_sub r
               (ring_mul r (M (e - d) (e - c))
                           (M (e - b) (abs(e - a))))
               (ring_mul r (M (e - d) (e - b))
                           (M (e - c) (abs(e - a)))))
             (ring_mul r (M (e - d) (abs(e - a)))
                         (M (e - c) (e - b))) =
            ring_add r
             (ring_sub r (ring_mul r (M a b) (M c d))
                         (ring_mul r (M a c) (M b d)))
             (ring_mul r (M a d) (M b c))) /\
     (!m. &2 <= m
          ==> ring_add r
               (ring_sub r
                 (ring_mul r (M (&2 * m + &2) (&2 * m))
                             (M (&2) (&0)))
                 (ring_mul r (M (&2 * m + &2) (&2))
                             (M (&2 * m) (&0))))
               (ring_mul r (M (&2 * m + &2) (&0))
                           (M (&2 * m) (&2))) =
              ring_0 r) /\
     (!m. &2 <= m
          ==> ring_add r
               (ring_sub r
                 (ring_mul r (M (&2 * m + &3) (&2 * m + &1))
                             (M (&3) (&1)))
                 (ring_mul r (M (&2 * m + &3) (&3))
                             (M (&2 * m + &1) (&1))))
               (ring_mul r (M (&2 * m + &3) (&1))
                           (M (&2 * m + &1) (&3))) =
              ring_0 r)
     ==> !a b c d. &2 divides (a - b) /\ &2 divides (b - c) /\
                   &2 divides (c - d) /\ &0 <= d /\ d < c /\ c < b /\ b < a
                   ==> ring_add r
                       (ring_sub r (ring_mul r (M a b) (M c d))
                                   (ring_mul r (M a c) (M b d)))
                       (ring_mul r (M a d) (M b c)) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
     [hc;hr2;hr3;htr;hb1;hb2] ->
  ASSUME_TAC hc THEN
  SUBGOAL_THEN
   `!n a b c d. a <= &n /\ &2 divides (a - b) /\ &2 divides (b - c) /\
                &2 divides (c - d) /\ &0 <= d /\ d < c /\ c < b /\ b < a
                ==> ring_add (r:A ring)
                     (ring_sub r (ring_mul r ((M:int->int->A) a b) (M c d))
                                 (ring_mul r (M a c) (M b d)))
                     (ring_mul r (M a d) (M b c)) = ring_0 r`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `num_of_int a`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= a:int`
     (fun h -> REWRITE_TAC[MATCH_MP INT_OF_NUM_OF_INT h; INT_LE_REFL]) THEN
    ASM_INT_ARITH_TAC] THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `F ==> p`) THEN ASM_INT_ARITH_TAC;
    FIRST_X_ASSUM(LABEL_TAC "ih")] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN STRIP_TAC THEN
  ASM_CASES_TAC `a:int <= &n` THENL
   [USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ_CASES_TAC(SPEC `a:int` EDS_INT_PARITY) THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:int->int->A`; `a:int`; `&2:int`; `&0:int`]
           EDS_MIN2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[hr2; INT_SUB_RZERO] THEN
      CONV_TAC INT_REDUCE_CONV THEN
      EDS_REL_STEP_TAC `&2:int` `&0:int` htr hb1
        `&2 * (k + &1) + &2:int` `&2 * (k + &1):int`;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `M:int->int->A`; `a:int`; `&3:int`; `&1:int`]
           EDS_MIN2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[hr3] THEN
      CONV_TAC INT_REDUCE_CONV THEN
      EDS_REL_STEP_TAC `&3:int` `&1:int` htr hb2
        `&2 * (k + &1) + &3:int` `&2 * (k + &1) + &1:int`;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]
   | _ -> failwith "EDS_ANTI"));;

(* ------------------------------------------------------------------------- *)
(* Order and signs.                                                          *)
(* ------------------------------------------------------------------------- *)

let EDS_SORT4 = prove
 (`!P:int->int->int->int->bool.
     (!a b c d. P b a c d ==> P a b c d) /\
     (!a b c d. P a c b d ==> P a b c d) /\
     (!a b c d. P a b d c ==> P a b c d) /\
     (!a b c d. d <= c /\ c <= b /\ b <= a ==> P a b c d)
     ==> !a b c d. P a b c d`,
  GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [s01;s12;s23;srt] ->
    SUBGOAL_THEN
     `!a b c d. d <= c /\ c <= b ==> (P:int->int->int->int->bool) a b c d`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_CASES_TAC `b:int <= a` THENL
       [MATCH_MP_TAC srt THEN ASM_INT_ARITH_TAC; MATCH_MP_TAC s01] THEN
      ASM_CASES_TAC `c:int <= a` THENL
       [MATCH_MP_TAC srt THEN ASM_INT_ARITH_TAC; MATCH_MP_TAC s12] THEN
      ASM_CASES_TAC `d:int <= a` THENL
       [MATCH_MP_TAC srt THEN ASM_INT_ARITH_TAC; MATCH_MP_TAC s23] THEN
      MATCH_MP_TAC srt THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b c d. d <= c ==> (P:int->int->int->int->bool) a b c d`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_CASES_TAC `c:int <= b` THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
        MATCH_MP_TAC s12] THEN
      ASM_CASES_TAC `d:int <= b` THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
        MATCH_MP_TAC s23] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN ASM_CASES_TAC `d:int <= c` THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC s23 THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC]
   | _ -> failwith "EDS_SORT4"));;

let EDS_R4_SWAPS = prove
 (`!(r:A ring) (M:int->int->A).
     (!x y. M x y IN ring_carrier r) /\
     (!x y. M y x = ring_neg r (M x y))
     ==> !a b c d.
           ring_add r
            (ring_sub r (ring_mul r (M b a) (M c d))
                        (ring_mul r (M b c) (M a d)))
            (ring_mul r (M b d) (M a c)) =
           ring_neg r (ring_add r
                        (ring_sub r (ring_mul r (M a b) (M c d))
                                    (ring_mul r (M a c) (M b d)))
                        (ring_mul r (M a d) (M b c))) /\
           ring_add r
            (ring_sub r (ring_mul r (M a c) (M b d))
                        (ring_mul r (M a b) (M c d)))
            (ring_mul r (M a d) (M c b)) =
           ring_neg r (ring_add r
                        (ring_sub r (ring_mul r (M a b) (M c d))
                                    (ring_mul r (M a c) (M b d)))
                        (ring_mul r (M a d) (M b c))) /\
           ring_add r
            (ring_sub r (ring_mul r (M a b) (M d c))
                        (ring_mul r (M a d) (M b c)))
            (ring_mul r (M a c) (M b d)) =
           ring_neg r (ring_add r
                        (ring_sub r (ring_mul r (M a b) (M c d))
                                    (ring_mul r (M a c) (M b d)))
                        (ring_mul r (M a d) (M b c)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [hc;hsw] ->
    ASSUME_TAC hc THEN REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
     [SUBST1_TAC(SPECL [`a:int`; `b:int`] hsw);
      SUBST1_TAC(SPECL [`b:int`; `c:int`] hsw);
      SUBST1_TAC(SPECL [`c:int`; `d:int`] hsw)] THEN
    EDS_RING_TAC
   | _ -> failwith "EDS_R4_SWAPS"));;

let EDS_R4_SAME = prove
 (`!(r:A ring) (M:int->int->A).
     (!x y. M x y IN ring_carrier r) /\ (!x. M x x = ring_0 r)
     ==> !a b c d.
           ring_add r
            (ring_sub r (ring_mul r (M a a) (M c d))
                        (ring_mul r (M a c) (M a d)))
            (ring_mul r (M a d) (M a c)) = ring_0 r /\
           ring_add r
            (ring_sub r (ring_mul r (M a b) (M b d))
                        (ring_mul r (M a b) (M b d)))
            (ring_mul r (M a d) (M b b)) = ring_0 r /\
           ring_add r
            (ring_sub r (ring_mul r (M a b) (M c c))
                        (ring_mul r (M a c) (M b c)))
            (ring_mul r (M a c) (M b c)) = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN EDS_RING_TAC);;

let EDS_SAME4 = prove
 (`!(r:A ring) (M:int->int->A).
     (!x y. M x y IN ring_carrier r) /\
     (!x y. M y x = ring_neg r (M x y)) /\
     (!x y. M x (--y) = M x y) /\
     (!x. M x x = ring_0 r) /\
     (!z. z IN ring_carrier r /\ ring_mul r (M (&2) (&0)) z = ring_0 r
          ==> z = ring_0 r) /\
     (!z. z IN ring_carrier r /\ ring_mul r (M (&3) (&1)) z = ring_0 r
          ==> z = ring_0 r) /\
     (!a b c d e.
        &2 * e = a + b + c + d
        ==> ring_add r
             (ring_sub r
               (ring_mul r (M (e - d) (e - c))
                           (M (e - b) (abs(e - a))))
               (ring_mul r (M (e - d) (e - b))
                           (M (e - c) (abs(e - a)))))
             (ring_mul r (M (e - d) (abs(e - a)))
                         (M (e - c) (e - b))) =
            ring_add r
             (ring_sub r (ring_mul r (M a b) (M c d))
                         (ring_mul r (M a c) (M b d)))
             (ring_mul r (M a d) (M b c))) /\
     (!m. &2 <= m
          ==> ring_add r
               (ring_sub r
                 (ring_mul r (M (&2 * m + &2) (&2 * m))
                             (M (&2) (&0)))
                 (ring_mul r (M (&2 * m + &2) (&2))
                             (M (&2 * m) (&0))))
               (ring_mul r (M (&2 * m + &2) (&0))
                           (M (&2 * m) (&2))) =
              ring_0 r) /\
     (!m. &2 <= m
          ==> ring_add r
               (ring_sub r
                 (ring_mul r (M (&2 * m + &3) (&2 * m + &1))
                             (M (&3) (&1)))
                 (ring_mul r (M (&2 * m + &3) (&3))
                             (M (&2 * m + &1) (&1))))
               (ring_mul r (M (&2 * m + &3) (&1))
                           (M (&2 * m + &1) (&3))) =
              ring_0 r)
     ==> !a b c d. &2 divides (a - b) /\ &2 divides (b - c) /\
                   &2 divides (c - d)
                   ==> ring_add r
                       (ring_sub r (ring_mul r (M a b) (M c d))
                                   (ring_mul r (M a c) (M b d)))
                       (ring_mul r (M a d) (M b c)) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [hc;hsw;hng;hdg;hr2;hr3;htr;hb1;hb2] ->
    let anti = MATCH_MP EDS_ANTI (end_itlist CONJ [hc;hr2;hr3;htr;hb1;hb2]) in
    let sw = MATCH_MP EDS_R4_SWAPS (CONJ hc hsw) in
    let sm = MATCH_MP EDS_R4_SAME (CONJ hc hdg) in
    let swl = [CONJUNCT1; CONJUNCT1 o CONJUNCT2; CONJUNCT2 o CONJUNCT2] in
    ASSUME_TAC hc THEN
    SUBGOAL_THEN `!x y. (M:int->int->A) (--x) y = M x y` ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN SUBST1_TAC(SPECL [`y:int`; `--x:int`] hsw) THEN
      REWRITE_TAC[hng] THEN SUBST1_TAC(SPECL [`x:int`; `y:int`] hsw) THEN
      ASM_SIMP_TAC[RING_NEG_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x y. (M:int->int->A) (abs x) (abs y) = M x y`
     ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      DISJ_CASES_TAC(INT_ARITH `abs(x:int) = x \/ abs x = --x`) THEN
      DISJ_CASES_TAC(INT_ARITH `abs(y:int) = y \/ abs y = --y`) THEN
      ASM_REWRITE_TAC[hng];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:int. &2 divides (abs x - x)` ASSUME_TAC THENL
     [GEN_TAC THEN
      DISJ_CASES_TAC(INT_ARITH `abs(x:int) = x \/ abs x = --x`) THEN
      ASM_REWRITE_TAC[] THEN EDS_DIV2_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b c d. &0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= d /\
                &2 divides (a - b) /\ &2 divides (b - c) /\ &2 divides (c - d)
                ==> ring_add (r:A ring)
                     (ring_sub r (ring_mul r ((M:int->int->A) a b) (M c d))
                                 (ring_mul r (M a c) (M b d)))
                     (ring_mul r (M a d) (M b c)) = ring_0 r`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EDS_SORT4 THEN REPEAT CONJ_TAC THENL
       (map (fun swf ->
          REPEAT GEN_TAC THEN
          DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN EDS_SIDE_TAC; ALL_TAC] THEN
          SUBST1_TAC(swf(SPECL [`a:int`; `b:int`; `c:int`; `d:int`] sw)) THEN
          MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
          MATCH_MP_TAC RING_NEG_EQ_0 THEN EDS_CARRIER_TAC) swl @
        [REPEAT STRIP_TAC THEN
         ASM_CASES_TAC `a:int = b` THENL
          [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[sm]; ALL_TAC] THEN
         ASM_CASES_TAC `b:int = c` THENL
          [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[sm]; ALL_TAC] THEN
         ASM_CASES_TAC `c:int = d` THENL
          [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[sm]; ALL_TAC] THEN
         MATCH_MP_TAC anti THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC]);
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add (r:A ring)
       (ring_sub r (ring_mul r ((M:int->int->A) a b) (M c d))
                   (ring_mul r (M a c) (M b d)))
       (ring_mul r (M a d) (M b c)) =
      ring_add r
       (ring_sub r (ring_mul r (M (abs a) (abs b)) (M (abs c) (abs d)))
                   (ring_mul r (M (abs a) (abs c)) (M (abs b) (abs d))))
       (ring_mul r (M (abs a) (abs d)) (M (abs b) (abs c)))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[INT_ABS_POS] THEN
    FIRST_ASSUM(fun h3 -> MAP_EVERY (fun t -> ASSUME_TAC(SPEC t h3))
      [`a:int`; `b:int`; `c:int`; `d:int`]) THEN
    EDS_SIDE_TAC
   | _ -> failwith "EDS_SAME4"));;

(* ------------------------------------------------------------------------- *)
(* The doubled sequence and the elliptic sequence relations.                 *)
(* ------------------------------------------------------------------------- *)

let EDS_ARG_CONV (f:term) : conv =
  ONCE_DEPTH_CONV(fun tm ->
    if is_comb tm && rator tm = f then RAND_CONV INT_POLY_CONV tm
    else failwith "EDS_ARG_CONV");;

(* From |- !k. U(&2 * k) = W k: rewrite U e to W (e/2) for even linear e.   *)
let EDS_HALF_CONV (hu:thm) : conv =
  let u = rator(lhs(snd(strip_forall(concl hu)))) in
  ONCE_DEPTH_CONV(fun tm ->
    if is_comb tm && rator tm = u then
      let e = rand tm in
      let t = EDS_HALVE(rand(concl(INT_POLY_CONV e))) in
      let eq = INT_ARITH(mk_eq(e,mk_binop `( * ):int->int->int` `&2:int` t))
      in
      TRANS (AP_TERM u eq) (SPEC t hu)
    else failwith "EDS_HALF_CONV");;

let EDS_U_CORE = prove
 (`!(r:A ring) (U:int->A).
     (!x. U x IN ring_carrier r) /\ U(&0) = ring_0 r /\
     (!x. U(--x) = ring_neg r (U x)) /\ U(&2) = ring_1 r /\
     (!z. z IN ring_carrier r /\ ring_mul r (U(&4)) z = ring_0 r
          ==> z = ring_0 r) /\
     (!m. &2 <= m
          ==> U(&4 * m + &2) =
              ring_sub r
               (ring_mul r (U(&2 * m + &4)) (ring_pow r (U(&2 * m)) 3))
               (ring_mul r (U(&2 * m - &2)) (ring_pow r (U(&2 * m + &2)) 3))) /\
     (!m. &2 <= m
          ==> ring_mul r (U(&4 * m + &4)) (U(&4)) =
              ring_mul r (U(&2 * m + &2))
               (ring_sub r
                 (ring_mul r (ring_pow r (U(&2 * m)) 2) (U(&2 * m + &6)))
                 (ring_mul r (U(&2 * m - &2)) (ring_pow r (U(&2 * m + &4)) 2))))
     ==> !a b c d. &2 divides (a - b) /\ &2 divides (b - c) /\
                   &2 divides (c - d)
                   ==> ring_add r
                       (ring_sub r
                         (ring_mul r (ring_mul r (U(a + b)) (U(a - b)))
                                     (ring_mul r (U(c + d)) (U(c - d))))
                         (ring_mul r (ring_mul r (U(a + c)) (U(a - c)))
                                     (ring_mul r (U(b + d)) (U(b - d)))))
                       (ring_mul r (ring_mul r (U(a + d)) (U(a - d)))
                                   (ring_mul r (U(b + c)) (U(b - c)))) =
                       ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [hc;h0;hodd;h2;hreg;hor;her] ->
    ASSUME_TAC hc THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `\x y. ring_mul (r:A ring) ((U:int->A)(x + y)) (U(x - y))`]
           EDS_SAME4) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT GEN_TAC THEN EDS_CARRIER_TAC;
        REPEAT GEN_TAC THEN
        SUBGOAL_THEN `y + x:int = x + y /\ y - x = --(x - y)`
         (CONJUNCTS_THEN SUBST1_TAC) THENL [INT_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[hodd] THEN EDS_RING_TAC;
        REPEAT GEN_TAC THEN
        SUBGOAL_THEN `x + --y:int = x - y /\ x - --y = x + y`
         (CONJUNCTS_THEN SUBST1_TAC) THENL [INT_ARITH_TAC; ALL_TAC] THEN
        EDS_RING_TAC;
        GEN_TAC THEN REWRITE_TAC[INT_SUB_REFL; h0] THEN
        SIMP_TAC[RING_MUL_RZERO; hc];
        GEN_TAC THEN REWRITE_TAC[INT_ADD_RID; INT_SUB_RZERO; h2] THEN
        STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_1];
        GEN_TAC THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[h2] THEN
        SIMP_TAC[RING_MUL_RID; hc] THEN ACCEPT_TAC(SPEC `z:A` hreg);
        REPEAT GEN_TAC THEN DISCH_TAC THEN
        DISJ_CASES_TAC(INT_ARITH `abs(e - a:int) = e - a \/
                                  abs(e - a) = --(e - a)`) THEN
        FIRST_X_ASSUM SUBST1_TAC THEN
        FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (INT_ARITH
         `&2 * e = a + b + c + d ==> d:int = &2 * e - a - b - c`)) THEN
        CONV_TAC(EDS_ARG_CONV `U:int->A`) THEN EDS_RING_TAC;
        GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP hor) THEN
        CONV_TAC(EDS_ARG_CONV `U:int->A`) THEN REWRITE_TAC[h2] THEN
        EDS_RING_TAC;
        GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP her) THEN
        CONV_TAC(EDS_ARG_CONV `U:int->A`) THEN REWRITE_TAC[h2] THEN
        EDS_RING_TAC];
      REWRITE_TAC[]]
   | _ -> failwith "EDS_U_CORE"));;

let EDS_HALF_SEQ = prove
 (`!(r:A ring) (W:int->A).
     (!n. W n IN ring_carrier r) /\ (!n. W(--n) = ring_neg r (W n))
     ==> ?U. (!x. U x IN ring_carrier r) /\ (!k. U(&2 * k) = W k) /\
             (!x. U(--x) = ring_neg r (U x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `\x. if &2 divides x then (W:int->A)(x div &2) else ring_0 r` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
    GEN_TAC THEN
    SUBGOAL_THEN `(&2:int) divides &2 * k` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[int_divides] THEN MESON_TAC[]; ALL_TAC] THEN
    SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ];
    GEN_TAC THEN
    SUBGOAL_THEN `(&2:int) divides --x <=> &2 divides x` SUBST1_TAC THENL
     [REWRITE_TAC[int_divides] THEN EQ_TAC THEN
      DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN EXISTS_TAC `--k:int` THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST1_TAC o
        REWRITE_RULE[int_divides]) THEN
      REWRITE_TAC[GSYM INT_MUL_RNEG] THEN
      ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ];
      SIMP_TAC[RING_NEG_0]]]);;

let EDS_NET = prove
 (`!(r:A ring) (W:int->A).
     (!n. W n IN ring_carrier r) /\ W(&0) = ring_0 r /\ W(&1) = ring_1 r /\
     (!n. W(--n) = ring_neg r (W n)) /\
     (!z. z IN ring_carrier r /\ ring_mul r (W(&2)) z = ring_0 r
          ==> z = ring_0 r) /\
     (!m. &2 <= m
          ==> W(&2 * m + &1) =
              ring_sub r (ring_mul r (W(m + &2)) (ring_pow r (W m) 3))
                         (ring_mul r (W(m - &1)) (ring_pow r (W(m + &1)) 3))) /\
     (!m. &3 <= m
          ==> ring_mul r (W(&2 * m)) (W(&2)) =
              ring_mul r (W m)
               (ring_sub r (ring_mul r (ring_pow r (W(m - &1)) 2) (W(m + &2)))
                           (ring_mul r (W(m - &2)) (ring_pow r (W(m + &1)) 2))))
     ==> !p q s t.
           ring_add r
            (ring_sub r
              (ring_mul r (ring_mul r (W(p + q + t)) (W(p - q)))
                          (ring_mul r (W(s + t)) (W s)))
              (ring_mul r (ring_mul r (W(p + s + t)) (W(p - s)))
                          (ring_mul r (W(q + t)) (W q))))
            (ring_mul r (ring_mul r (W(q + s + t)) (W(q - s)))
                        (ring_mul r (W(p + t)) (W p))) =
           ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
   [hc;h0;h1;hodd;hreg;hor;her] ->
    ASSUME_TAC hc THEN
    MP_TAC(ISPECL [`r:A ring`; `W:int->A`] EDS_HALF_SEQ) THEN
    ASM_REWRITE_TAC[hodd] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:int->A` (fun hu -> match CONJUNCTS hu with
     [huc;hu2;huodd] ->
      MP_TAC(ISPECL [`r:A ring`; `U:int->A`] EDS_U_CORE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[huc; huodd] THEN REPEAT CONJ_TAC THENL
         [CONV_TAC(EDS_HALF_CONV hu2) THEN REWRITE_TAC[h0];
          CONV_TAC(EDS_HALF_CONV hu2) THEN REWRITE_TAC[h1];
          CONV_TAC(EDS_HALF_CONV hu2) THEN ACCEPT_TAC hreg;
          GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP hor) THEN
          CONV_TAC(EDS_HALF_CONV hu2) THEN
          CONV_TAC(EDS_ARG_CONV `W:int->A`) THEN EDS_RING_TAC;
          GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `m + &1:int` her) THEN
          ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
          CONV_TAC(EDS_HALF_CONV hu2) THEN
          CONV_TAC(EDS_ARG_CONV `W:int->A`) THEN EDS_RING_TAC];
        DISCH_THEN(fun hcore -> REPEAT GEN_TAC THEN
          MP_TAC(SPECL [`&2 * p + t:int`; `&2 * q + t:int`;
                        `&2 * s + t:int`; `t:int`] hcore)) THEN
        ANTS_TAC THENL [EDS_SIDE_TAC; ALL_TAC] THEN
        CONV_TAC(EDS_HALF_CONV hu2) THEN CONV_TAC(EDS_ARG_CONV `W:int->A`) THEN
        EDS_RING_TAC]
     | _ -> failwith "EDS_NET"))
   | _ -> failwith "EDS_NET"));;

let EDS_ELLSEQ = prove
 (`!(r:A ring) (W:int->A).
     (!n. W n IN ring_carrier r) /\ W(&0) = ring_0 r /\ W(&1) = ring_1 r /\
     (!n. W(--n) = ring_neg r (W n)) /\
     (!z. z IN ring_carrier r /\ ring_mul r (W(&2)) z = ring_0 r
          ==> z = ring_0 r) /\
     (!m. &2 <= m
          ==> W(&2 * m + &1) =
              ring_sub r (ring_mul r (W(m + &2)) (ring_pow r (W m) 3))
                         (ring_mul r (W(m - &1)) (ring_pow r (W(m + &1)) 3))) /\
     (!m. &3 <= m
          ==> ring_mul r (W(&2 * m)) (W(&2)) =
              ring_mul r (W m)
               (ring_sub r (ring_mul r (ring_pow r (W(m - &1)) 2) (W(m + &2)))
                           (ring_mul r (W(m - &2)) (ring_pow r (W(m + &1)) 2))))
     ==> !m n s.
           ring_mul r (ring_mul r (W(m + n)) (W(m - n))) (ring_pow r (W s) 2) =
           ring_sub r
            (ring_mul r (ring_mul r (W(m + s)) (W(m - s)))
                        (ring_pow r (W n) 2))
            (ring_mul r (ring_mul r (W(n + s)) (W(n - s)))
                        (ring_pow r (W m) 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let net = MATCH_MP EDS_NET th in
    ASSUME_TAC(CONJUNCT1 th) THEN REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`m:int`; `n:int`; `s:int`; `&0:int`] net) THEN
    REWRITE_TAC[INT_ADD_RID] THEN EDS_RING_TAC));;
