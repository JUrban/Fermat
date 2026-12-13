(* ========================================================================= *)
(* The formal group at O, unramified [m] and duals, and isogenies            *)
(* determined by their kernels.                                              *)
(*                                                                           *)
(* Let f be algebraically closed.                                            *)
(* - Points of E over F(E) with a pole of x at O have ord x = -2n,           *)
(*   ord y = -3n, and t = x/y of order n (EC_FORMAL_POINT); for two such     *)
(*   points the sum has a pole of x at O and t3 - t1 - t2 has order at       *)
(*   least 2 min(ord t1, ord t2) (EC_FORMAL_ADD). The proofs work over any   *)
(*   field with a valuation, in the coordinates t = x/y, w = 1/y.            *)
(* - So t(m xi) = m t(xi) up to order 2, and for m prime to the              *)
(*   characteristic [m] is unramified: ord_P(z o [m]) = ord_(mP)(z)          *)
(*   (EC_MUL_PULL_ORD). The dual of a Velu isogeny of degree prime to the    *)
(*   characteristic has an order-preserving pullback (VELU_DUAL_PULL).       *)
(* - A point (al x + be, ga y + de x + ep) of E2 over F(E1) with al and ga   *)
(*   nonzero is a change of variables (EC_FFIELD_COV). Hence a surjective    *)
(*   homomorphism E1 -> E2 with finite kernel K and an order-preserving      *)
(*   pullback is a change of variables composed with phi_K                   *)
(*   (EC_ISOGENY_FACTOR): the kernel determines the isogeny.                 *)
(* - Applications: (E/G)/ker(phi-hat) is isomorphic to E for #G prime to     *)
(*   the characteristic (EC_VELU_DUAL_REVERSE); E/E[m] is isomorphic to E    *)
(*   (EC_VELU_TORSION_QUOTIENT); (E/G)/phi_G(H) is isomorphic to E/H for G   *)
(*   inside H (EC_VELU_COMPOSE); and every l-isogeny has a reverse           *)
(*   l-isogeny (EC_ISOGENY_REVERSE_EDGE), so the supersingular l-isogeny     *)
(*   graph of frobtate.ml is symmetric.                                      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/weilisog.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_isogkernel_iface = !the_interface;;
let ellport_isogkernel_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field, removed at the      *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* The formal group at O to first order.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Valuations on an abstract field: strict triangle inequality, powers.      *)
(* ------------------------------------------------------------------------- *)

let FGA_V_ADD_LT = prove
 (`!K (v:A->int) z w.
        field K /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z) /\
        z IN ring_carrier K /\ w IN ring_carrier K /\ ~(z = ring_0 K) /\
        (w = ring_0 K \/ v z < v w)
        ==> ~(ring_add K z w = ring_0 K) /\ v(ring_add K z w) = v z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  ASM_CASES_TAC `w:A = ring_0 K` THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add K z w = ring_0 K:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD_EQ_0] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `(v:A->int) z < v(ring_neg K z)` THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`z:A`; `w:A`] th) THEN
    MP_TAC(SPECL [`ring_add K z w:A`; `ring_neg K w:A`] th)) THEN
  ASM_SIMP_TAC[RING_ADD; RING_NEG; RING_NEG_EQ_0] THEN
  ASM_SIMP_TAC[GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_RNEG;
               RING_ADD_RZERO] THEN
  UNDISCH_TAC `(v:A->int) z < v w` THEN INT_ARITH_TAC);;

let FGA_V_POW = prove
 (`!K (v:A->int) z.
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        z IN ring_carrier K /\ ~(z = ring_0 K)
        ==> !n. ~(ring_pow K z n = ring_0 K) /\
                v(ring_pow K z n) = &n * v z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; INT_MUL_LZERO; FIELD_NONTRIVIAL] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Order bounds: "z IN carrier /\ (z = 0 \/ k <= v z)" is closed under the   *)
(* ring operations, and 1 + z is a unit of order 0 when k > 0.               *)
(* ------------------------------------------------------------------------- *)

let FGA_OB_MONO = prove
 (`!K (v:A->int) k l z.
        (z IN ring_carrier K /\ (z = ring_0 K \/ k <= v z)) /\ l <= k
        ==> z IN ring_carrier K /\ (z = ring_0 K \/ l <= v z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_INT_ARITH_TAC);;

let FGA_OB_ADD = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !k z w.
              (z IN ring_carrier K /\ (z = ring_0 K \/ k <= v z)) /\
              (w IN ring_carrier K /\ (w = ring_0 K \/ k <= v w))
              ==> ring_add K z w IN ring_carrier K /\
                  (ring_add K z w = ring_0 K \/ k <= v(ring_add K z w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `z:A`; `w:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  ASM_CASES_TAC `z:A = ring_0 K` THEN ASM_SIMP_TAC[RING_ADD_LZERO] THEN
  ASM_CASES_TAC `w:A = ring_0 K` THEN ASM_SIMP_TAC[RING_ADD_RZERO] THEN
  REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `ring_add K z w:A = ring_0 K` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`z:A`; `w:A`] o check
    (fun th -> can (find_term ((=) `min:int->int->int`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let FGA_OB_NEG = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !k z.
              (z IN ring_carrier K /\ (z = ring_0 K \/ k <= v z))
              ==> ring_neg K z IN ring_carrier K /\
                  (ring_neg K z = ring_0 K \/ k <= v(ring_neg K z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `z:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
  ASM_CASES_TAC `z:A = ring_0 K` THEN ASM_SIMP_TAC[]);;

let FGA_OB_SUB = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !k z w.
              (z IN ring_carrier K /\ (z = ring_0 K \/ k <= v z)) /\
              (w IN ring_carrier K /\ (w = ring_0 K \/ k <= v w))
              ==> ring_sub K z w IN ring_carrier K /\
                  (ring_sub K z w = ring_0 K \/ k <= v(ring_sub K z w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ring_sub] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP FGA_OB_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP FGA_OB_NEG) THEN
  ASM_REWRITE_TAC[]);;

let FGA_OB_MUL = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !k l z w.
              (z IN ring_carrier K /\ (z = ring_0 K \/ k <= v z)) /\
              (w IN ring_carrier K /\ (w = ring_0 K \/ l <= v w))
              ==> ring_mul K z w IN ring_carrier K /\
                  (ring_mul K z w = ring_0 K \/ k + l <= v(ring_mul K z w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `l:int`; `z:A`; `w:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  ASM_CASES_TAC `z:A = ring_0 K` THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
  ASM_CASES_TAC `w:A = ring_0 K` THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

let FGA_OB_POW = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !k z.
              (z IN ring_carrier K /\ (z = ring_0 K \/ k <= v z))
              ==> !n. ring_pow K z n IN ring_carrier K /\
                      (ring_pow K z n = ring_0 K \/
                       &n * k <= v(ring_pow K z n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FGA_OB_MUL) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; RING_1; INT_MUL_LZERO] THEN DISJ2_TAC THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `&(SUC n) * k:int = k + &n * k` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let FGA_OB_NUM = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !N n. ring_of_num K n IN ring_carrier K /\
                  (ring_of_num K n = ring_0 K \/
                   &0 * N <= v(ring_of_num K n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FGA_OB_ADD) THEN
  GEN_TAC THEN REWRITE_TAC[INT_MUL_LZERO] THEN
  INDUCT_TAC THEN REWRITE_TAC[ring_of_num; RING_0] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[RING_1; INT_LE_REFL]);;

let FGA_OB_UNIT = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !k z.
              (z IN ring_carrier K /\ (z = ring_0 K \/ k <= v z)) /\ &0 < k
              ==> ring_add K (ring_1 K) z IN ring_carrier K /\
                  ~(ring_add K (ring_1 K) z = ring_0 K) /\
                  v(ring_add K (ring_1 K) z) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `z:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_ADD; RING_1] THEN
  ASM_CASES_TAC `z:A = ring_0 K` THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_1; FIELD_NONTRIVIAL] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `ring_1 K:A`; `z:A`]
    FGA_V_ADD_LT) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_INT_ARITH_TAC);;

let FGA_OB_CANCEL = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !k z u w.
              z IN ring_carrier K /\ u IN ring_carrier K /\
              ~(u = ring_0 K) /\ v u = &0 /\ ring_mul K z u = w /\
              (w IN ring_carrier K /\ (w = ring_0 K \/ k <= v w))
              ==> z IN ring_carrier K /\ (z = ring_0 K \/ k <= v z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`k:int`; `z:A`; `u:A`; `w:A`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `z:A = ring_0 K` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) && is_var(rand(concl th)) &&
              rand(concl th) = `w:A`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  INT_ARITH_TAC);;

let FGA_NMUL_ADD = prove
 (`!c1 c2 (N:int). c1 * N + c2 * N = (c1 + c2) * N`,
  REWRITE_TAC[INT_ADD_RDISTRIB]);;

let FGA_NMUL_POW = prove
 (`!n c (N:int). &n * c * N = (&n * c) * N`,
  REWRITE_TAC[INT_MUL_ASSOC]);;

let FGA_NMUL_LE = prove
 (`!c1 c2 (N:int). &0 <= N /\ c1 <= c2 ==> c1 * N <= c2 * N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_RMUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Forward bounds "z = 0 or c * N <= v z" for ring expressions, from bounds  *)
(* for the atoms, with c an integer numeral; vth is the valuation hypothesis *)
(* and nth the fact &0 <= N.                                                 *)
(* ------------------------------------------------------------------------- *)

let FGA_OB_LEVEL (th:thm) = dest_intconst(lhand(lhand(rand(rand(concl th)))));;

let FGA_OB_LOWER (nth:thm) (c:num) (th:thm) =
  let k = lhand(lhand(rand(rand(concl th)))) in
  if dest_intconst k =/ c then th else
  let le = MATCH_MP FGA_NMUL_LE
    (CONJ nth (EQT_ELIM(INT_REDUCE_CONV
       (mk_binop `(<=):int->int->bool` (mk_intconst c) k)))) in
  MATCH_MP FGA_OB_MONO (CONJ th le);;

let FGA_OB_NORM =
  CONV_RULE(RAND_CONV(RAND_CONV(LAND_CONV
    ((REWR_CONV FGA_NMUL_ADD ORELSEC REWR_CONV FGA_NMUL_POW) THENC
     LAND_CONV INT_REDUCE_CONV))));;

let FGA_OB_RULE (vth:thm) (nth:thm) (atoms:thm list) =
  let radd = MATCH_MP FGA_OB_ADD vth and rsub = MATCH_MP FGA_OB_SUB vth
  and rneg = MATCH_MP FGA_OB_NEG vth and rmul = MATCH_MP FGA_OB_MUL vth
  and rpow = MATCH_MP FGA_OB_POW vth and rnum = MATCH_MP FGA_OB_NUM vth in
  let nn = rand(concl nth) in
  let subj th = lhand(lhand(concl th)) in
  let lmin a b = if a <=/ b then a else b in
  let rec ob tm =
    try find (fun th -> aconv (subj th) tm) atoms with Failure _ ->
    match tm with
      Comb(Comb(Comb(Const("ring_add",_),_),s),t) ->
        let th1 = ob s and th2 = ob t in
        let c = lmin (FGA_OB_LEVEL th1) (FGA_OB_LEVEL th2) in
        MATCH_MP radd (CONJ (FGA_OB_LOWER nth c th1) (FGA_OB_LOWER nth c th2))
    | Comb(Comb(Comb(Const("ring_sub",_),_),s),t) ->
        let th1 = ob s and th2 = ob t in
        let c = lmin (FGA_OB_LEVEL th1) (FGA_OB_LEVEL th2) in
        MATCH_MP rsub (CONJ (FGA_OB_LOWER nth c th1) (FGA_OB_LOWER nth c th2))
    | Comb(Comb(Comb(Const("ring_mul",_),_),s),t) ->
        FGA_OB_NORM(MATCH_MP rmul (CONJ (ob s) (ob t)))
    | Comb(Comb(Comb(Const("ring_pow",_),_),s),n) ->
        FGA_OB_NORM(SPEC n (MATCH_MP rpow (ob s)))
    | Comb(Comb(Const("ring_neg",_),_),s) -> MATCH_MP rneg (ob s)
    | Comb(Comb(Const("ring_of_num",_),_),n) -> SPECL [nn; n] rnum
    | _ -> failwith ("FGA_OB_RULE: " ^ string_of_term tm) in
  ob;;

let FGA_IS_OB (nn:term) (th:thm) =
  try let l,r = dest_conj(concl th) in
      let e,_ = dest_eq(lhand r) in
      let b = lhand(rand r) in
      rand b = nn && lhand l = e && is_intconst(lhand b)
  with Failure _ -> false;;

(* Proves a goal "z IN carrier /\ (z = 0 \/ c * N <= v z)" using the      *)
(* assumptions labelled "V" (valuation) and "N" (&0 <= N) and all bound   *)
(* facts among the assumptions.                                           *)

let FGA_OB_TAC : tactic =
  fun (asl,w as gl) ->
    let vth = assoc "V" asl and nth = assoc "N" asl in
    let nn = rand(concl nth) in
    let atoms = filter (FGA_IS_OB nn) (map snd asl) in
    let z = lhand(lhand w) and c = dest_intconst(lhand(lhand(rand(rand w)))) in
    ACCEPT_TAC (FGA_OB_LOWER nth c (FGA_OB_RULE vth nth atoms z)) gl;;

(* The bound statement for z at level c, for the fixed names K, v, N.     *)

let FGA_OB_TERM (z:term) (c:term) =
  subst [z,`z:A`; c,`c:int`]
   `(z:A) IN ring_carrier (K:A ring) /\
    (z = ring_0 K \/ (c:int) * (N:int) <= (v:A->int) z)`;;

(* ------------------------------------------------------------------------- *)
(* Inverses and quotients over a valued field.                               *)
(* ------------------------------------------------------------------------- *)

let FGA_V_INV = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !w. w IN ring_carrier K /\ ~(w = ring_0 K)
                ==> ring_inv K w IN ring_carrier K /\
                    ~(ring_inv K w = ring_0 K) /\
                    ring_mul K w (ring_inv K w) = ring_1 K /\
                    v(ring_inv K w) = --(v w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `w:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv K w IN ring_carrier K /\ ring_mul K w (ring_inv K w) = ring_1 K:A`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(ring_inv K w:A = ring_0 K)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul K w (ring_inv K w):A = ring_1 K` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:A`; `ring_inv K w:A`] o check
    (fun th -> can (find_term ((=) `ring_mul:A ring->A->A->A`)) (concl th) &&
               is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let FGA_V_DIV = prove
 (`!K (v:A->int).
        field K /\ v(ring_1 K) = &0 /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K)
               ==> v(ring_mul K z w) = v z + v w) /\
        (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
               ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
               ~(ring_add K z w = ring_0 K)
               ==> min (v z) (v w) <= v(ring_add K z w)) /\
        (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
             ==> v(ring_neg K z) = v z)
        ==> !z w. z IN ring_carrier K /\ w IN ring_carrier K /\
                  ~(z = ring_0 K) /\ ~(w = ring_0 K)
                  ==> ring_div K z w IN ring_carrier K /\
                      ~(ring_div K z w = ring_0 K) /\
                      v(ring_div K z w) = v z - v w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FGA_V_INV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  INT_ARITH_TAC);;

let FGA_CURVE_FACTOR = prove
 (`!r b1 b3 x y:A.
        b1 IN ring_carrier r /\ b3 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r (ring_pow r y 2)
             (ring_add r (ring_mul r b1 (ring_mul r x y)) (ring_mul r b3 y)) =
            ring_mul r y (ring_add r y (ring_add r (ring_mul r b1 x) b3))`,
  REPEAT STRIP_TAC THEN RING_TAC);;
let FGA_OB_NZ = prove
 (`!K (v:A->int) k z.
        (z IN ring_carrier K /\ (z = ring_0 K \/ k <= v z)) /\
        ~(z = ring_0 K)
        ==> k <= v z`,
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic identities for the chord and tangent construction, in the       *)
(* parametrization of EC_ADD_PARAM (a4, a6 and y2 solved in terms of the     *)
(* slope l), with t = x w and w the inverse of y.                            *)
(* ------------------------------------------------------------------------- *)

let FGA_SLOPE_ID = prove
 (`!r b1 b2 b3 b4 b6 x1 y1 x2 y2 l w1 w2 t1 t2:A.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\ b3 IN ring_carrier r /\
        x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        l IN ring_carrier r /\ w1 IN ring_carrier r /\ w2 IN ring_carrier r /\
        b6 = ring_sub r
              (ring_add r (ring_pow r y1 2)
                (ring_add r (ring_mul r b1 (ring_mul r x1 y1))
                            (ring_mul r b3 y1)))
              (ring_add r (ring_pow r x1 3)
                (ring_add r (ring_mul r b2 (ring_pow r x1 2))
                            (ring_mul r b4 x1))) /\
        b4 = ring_sub r
              (ring_add r (ring_mul r l (ring_add r y1 y2))
                (ring_add r
                  (ring_mul r b1 (ring_add r y1 (ring_mul r l x2)))
                  (ring_mul r b3 l)))
              (ring_add r
                (ring_add r (ring_pow r x1 2)
                  (ring_add r (ring_mul r x1 x2) (ring_pow r x2 2)))
                (ring_mul r b2 (ring_add r x1 x2))) /\
        y2 = ring_add r y1 (ring_mul r l (ring_sub r x2 x1)) /\
        ring_mul r y1 w1 = ring_1 r /\ ring_mul r y2 w2 = ring_1 r /\
        t1 = ring_mul r x1 w1 /\ t2 = ring_mul r x2 w2
        ==> ring_add r
             (ring_mul r l
               (ring_add r (ring_1 r)
                 (ring_sub r
                   (ring_add r (ring_mul r b1 t1)
                               (ring_mul r b3 (ring_add r w1 w2)))
                   (ring_add r (ring_mul r b2 (ring_pow r t1 2))
                     (ring_add r
                       (ring_mul r b4 (ring_mul r t1 (ring_add r w1 w2)))
                       (ring_mul r b6
                         (ring_add r (ring_pow r w1 2)
                           (ring_add r (ring_mul r w1 w2)
                                       (ring_pow r w2 2)))))))))
             (ring_mul r (ring_sub r y1 (ring_mul r l x1))
               (ring_sub r
                 (ring_add r (ring_pow r t1 2)
                   (ring_add r (ring_mul r t1 t2)
                     (ring_add r (ring_pow r t2 2)
                       (ring_add r
                         (ring_mul r b2 (ring_mul r w2 (ring_add r t1 t2)))
                         (ring_mul r b4 (ring_pow r w2 2))))))
                 (ring_mul r b1 w2))) =
            ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RING_TAC);;

let FGA_LEAD_ID = prove
 (`!r b1 b2 b3 b4 b6 x1 y1 x2 y2 l x3 nu y3p c m:A.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\ b3 IN ring_carrier r /\
        x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        l IN ring_carrier r /\ c IN ring_carrier r /\
        b6 = ring_sub r
              (ring_add r (ring_pow r y1 2)
                (ring_add r (ring_mul r b1 (ring_mul r x1 y1))
                            (ring_mul r b3 y1)))
              (ring_add r (ring_pow r x1 3)
                (ring_add r (ring_mul r b2 (ring_pow r x1 2))
                            (ring_mul r b4 x1))) /\
        b4 = ring_sub r
              (ring_add r (ring_mul r l (ring_add r y1 y2))
                (ring_add r
                  (ring_mul r b1 (ring_add r y1 (ring_mul r l x2)))
                  (ring_mul r b3 l)))
              (ring_add r
                (ring_add r (ring_pow r x1 2)
                  (ring_add r (ring_mul r x1 x2) (ring_pow r x2 2)))
                (ring_mul r b2 (ring_add r x1 x2))) /\
        y2 = ring_add r y1 (ring_mul r l (ring_sub r x2 x1)) /\
        x3 = ring_sub r (ring_add r (ring_pow r l 2) (ring_mul r b1 l))
                        (ring_add r b2 (ring_add r x1 x2)) /\
        nu = ring_sub r y1 (ring_mul r l x1) /\
        y3p = ring_add r (ring_mul r l x3) nu /\
        ring_mul r nu c = ring_1 r /\
        m = ring_neg r (ring_mul r l c)
        ==> ring_mul r
             (ring_add r (ring_1 r)
               (ring_add r (ring_mul r b2 m)
                 (ring_add r (ring_mul r b4 (ring_pow r m 2))
                             (ring_mul r b6 (ring_pow r m 3)))))
             (ring_pow r nu 3) =
            ring_mul r y1 (ring_mul r y2 y3p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RING_TAC);;

(* The coefficient identity behind t1 + t2 + t3 = -B/A, denominators      *)
(* cleared.                                                                *)

let FGA_P2_ID = prove
 (`!r b1 b2 b3 b4 b6 x1 y1 x2 y2 l x3 nu y3p:A.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\ b3 IN ring_carrier r /\
        x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        l IN ring_carrier r /\
        b6 = ring_sub r
              (ring_add r (ring_pow r y1 2)
                (ring_add r (ring_mul r b1 (ring_mul r x1 y1))
                            (ring_mul r b3 y1)))
              (ring_add r (ring_pow r x1 3)
                (ring_add r (ring_mul r b2 (ring_pow r x1 2))
                            (ring_mul r b4 x1))) /\
        b4 = ring_sub r
              (ring_add r (ring_mul r l (ring_add r y1 y2))
                (ring_add r
                  (ring_mul r b1 (ring_add r y1 (ring_mul r l x2)))
                  (ring_mul r b3 l)))
              (ring_add r
                (ring_add r (ring_pow r x1 2)
                  (ring_add r (ring_mul r x1 x2) (ring_pow r x2 2)))
                (ring_mul r b2 (ring_add r x1 x2))) /\
        y2 = ring_add r y1 (ring_mul r l (ring_sub r x2 x1)) /\
        x3 = ring_sub r (ring_add r (ring_pow r l 2) (ring_mul r b1 l))
                        (ring_add r b2 (ring_add r x1 x2)) /\
        nu = ring_sub r y1 (ring_mul r l x1) /\
        y3p = ring_add r (ring_mul r l x3) nu
        ==> ring_add r
             (ring_add r (ring_mul r x1 (ring_mul r y2 y3p))
               (ring_add r (ring_mul r x2 (ring_mul r y1 y3p))
                           (ring_mul r x3 (ring_mul r y1 y2))))
             (ring_sub r
               (ring_add r (ring_mul r b2 (ring_pow r nu 2))
                 (ring_add r (ring_mul r (ring_of_num r 3)
                                (ring_mul r b6 (ring_pow r l 2)))
                   (ring_mul r b1 (ring_mul r l (ring_pow r nu 2)))))
               (ring_add r (ring_mul r (ring_of_num r 2)
                              (ring_mul r b4 (ring_mul r l nu)))
                 (ring_mul r b3 (ring_mul r (ring_pow r l 2) nu)))) =
            ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RING_TAC);;

(* nu^3 (A s + B) in terms of l and nu, where m = -l c and nu c = 1.      *)

let FGA_V1_ID = prove
 (`!r b1 b2 b3 b4 b6 l nu c m s:A.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\ b3 IN ring_carrier r /\
        b4 IN ring_carrier r /\ b6 IN ring_carrier r /\
        l IN ring_carrier r /\ c IN ring_carrier r /\ nu IN ring_carrier r /\
        s IN ring_carrier r /\
        ring_mul r nu c = ring_1 r /\
        m = ring_neg r (ring_mul r l c)
        ==> ring_mul r (ring_pow r nu 3)
             (ring_add r
              (ring_mul r
               (ring_add r (ring_1 r)
                 (ring_add r (ring_mul r b2 m)
                   (ring_add r (ring_mul r b4 (ring_pow r m 2))
                               (ring_mul r b6 (ring_pow r m 3)))))
               s)
              (ring_sub r
               (ring_mul r c
                 (ring_add r b2
                   (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r b4 m))
                     (ring_mul r (ring_of_num r 3)
                       (ring_mul r b6 (ring_pow r m 2))))))
               (ring_mul r m (ring_add r b1 (ring_mul r b3 m))))) =
            ring_add r
             (ring_mul r
               (ring_add r
                  (ring_sub r (ring_pow r nu 3)
                     (ring_mul r b2 (ring_mul r l (ring_pow r nu 2))))
                  (ring_sub r (ring_mul r b4 (ring_mul r (ring_pow r l 2) nu))
                              (ring_mul r b6 (ring_pow r l 3))))
               s)
             (ring_sub r
               (ring_add r (ring_mul r b2 (ring_pow r nu 2))
                 (ring_add r (ring_mul r (ring_of_num r 3)
                                (ring_mul r b6 (ring_pow r l 2)))
                   (ring_mul r b1 (ring_mul r l (ring_pow r nu 2)))))
               (ring_add r (ring_mul r (ring_of_num r 2)
                              (ring_mul r b4 (ring_mul r l nu)))
                 (ring_mul r b3 (ring_mul r (ring_pow r l 2) nu))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RING_TAC);;

(* Clearing the denominators of t1 + t2 + t3 with ti = xi wi, yi wi = 1. *)

let FGA_V2_ID = prove
 (`!r x1 y1 x2 y2 x3 y3p w1 w2 ww:A.
        x1 IN ring_carrier r /\ y1 IN ring_carrier r /\
        x2 IN ring_carrier r /\ y2 IN ring_carrier r /\
        x3 IN ring_carrier r /\ y3p IN ring_carrier r /\
        w1 IN ring_carrier r /\ w2 IN ring_carrier r /\ ww IN ring_carrier r /\
        ring_mul r y1 w1 = ring_1 r /\ ring_mul r y2 w2 = ring_1 r /\
        ring_mul r y3p ww = ring_1 r
        ==> ring_mul r (ring_mul r y1 (ring_mul r y2 y3p))
             (ring_add r (ring_mul r x1 w1)
               (ring_add r (ring_mul r x2 w2) (ring_mul r x3 ww))) =
            ring_add r (ring_mul r x1 (ring_mul r y2 y3p))
               (ring_add r (ring_mul r x2 (ring_mul r y1 y3p))
                           (ring_mul r x3 (ring_mul r y1 y2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC);;

let FGA_P3_ID = prove
 (`!r b1 b2 b3 b4 b6 x1 y1 x2 y2 l x3 nu y3p:A.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\ b3 IN ring_carrier r /\
        x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        l IN ring_carrier r /\
        b6 = ring_sub r
              (ring_add r (ring_pow r y1 2)
                (ring_add r (ring_mul r b1 (ring_mul r x1 y1))
                            (ring_mul r b3 y1)))
              (ring_add r (ring_pow r x1 3)
                (ring_add r (ring_mul r b2 (ring_pow r x1 2))
                            (ring_mul r b4 x1))) /\
        b4 = ring_sub r
              (ring_add r (ring_mul r l (ring_add r y1 y2))
                (ring_add r
                  (ring_mul r b1 (ring_add r y1 (ring_mul r l x2)))
                  (ring_mul r b3 l)))
              (ring_add r
                (ring_add r (ring_pow r x1 2)
                  (ring_add r (ring_mul r x1 x2) (ring_pow r x2 2)))
                (ring_mul r b2 (ring_add r x1 x2))) /\
        y2 = ring_add r y1 (ring_mul r l (ring_sub r x2 x1)) /\
        x3 = ring_sub r (ring_add r (ring_pow r l 2) (ring_mul r b1 l))
                        (ring_add r b2 (ring_add r x1 x2)) /\
        nu = ring_sub r y1 (ring_mul r l x1) /\
        y3p = ring_add r (ring_mul r l x3) nu
        ==> ring_add r (ring_sub r (ring_pow r nu 3)
                          (ring_mul r b2 (ring_mul r l (ring_pow r nu 2))))
              (ring_sub r (ring_mul r b4 (ring_mul r (ring_pow r l 2) nu))
                          (ring_mul r b6 (ring_pow r l 3))) =
            ring_mul r y1 (ring_mul r y2 y3p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RING_TAC);;

let FGA_CANCEL3 = prove
 (`!r nu c s:A.
        nu IN ring_carrier r /\ c IN ring_carrier r /\ s IN ring_carrier r /\
        ring_mul r nu c = ring_1 r /\
        ring_mul r (ring_pow r nu 3) s = ring_0 r
        ==> s = ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s = ring_mul r (ring_pow r c 3)
                     (ring_mul r (ring_pow r nu 3) s):A` SUBST1_TAC THENL
   [UNDISCH_TAC `ring_mul r nu c:A = ring_1 r` THEN RING_TAC;
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]]);;

let FGA_SLOPE_M = prove
 (`!r l nu c d e:A.
        l IN ring_carrier r /\ nu IN ring_carrier r /\ c IN ring_carrier r /\
        d IN ring_carrier r /\ e IN ring_carrier r /\
        ring_mul r nu c = ring_1 r /\
        ring_add r (ring_mul r l d) (ring_mul r nu e) = ring_0 r
        ==> ring_mul r (ring_neg r (ring_mul r l c)) d = e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `e = ring_mul r (ring_mul r nu c) e:A` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r nu e = ring_neg r (ring_mul r l d):A`
  MP_TAC THENL
   [UNDISCH_TAC
     `ring_add r (ring_mul r l d) (ring_mul r nu e) = ring_0 r:A` THEN
    RING_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `ring_mul r (ring_mul r nu c) e =
                ring_mul r c (ring_mul r nu e):A` SUBST1_TAC THENL
   [RING_TAC; ASM_REWRITE_TAC[]] THEN
  RING_TAC);;

let FGA_C_ID = prove
 (`!r x1 y1 l c w1:A.
        x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ l IN ring_carrier r /\
        c IN ring_carrier r /\ w1 IN ring_carrier r /\
        ring_mul r (ring_sub r y1 (ring_mul r l x1)) c = ring_1 r /\
        ring_mul r y1 w1 = ring_1 r
        ==> ring_sub r w1 (ring_mul r (ring_neg r (ring_mul r l c))
                                     (ring_mul r x1 w1)) = c`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_mul r (ring_sub r y1 (ring_mul r l x1)) c = ring_1 r:A`;
    `ring_mul r y1 w1 = ring_1 r:A`] THEN
  RING_TAC);;

let FGA_W_ID = prove
 (`!r x1 y1 l c x3 ww:A.
        x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ l IN ring_carrier r /\
        c IN ring_carrier r /\ x3 IN ring_carrier r /\ ww IN ring_carrier r /\
        ring_mul r (ring_sub r y1 (ring_mul r l x1)) c = ring_1 r /\
        ring_mul r (ring_add r (ring_mul r l x3)
                               (ring_sub r y1 (ring_mul r l x1))) ww =
        ring_1 r
        ==> ring_add r (ring_mul r (ring_neg r (ring_mul r l c))
                                   (ring_mul r x3 ww)) c = ww`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_mul r (ring_sub r y1 (ring_mul r l x1)) c = ring_1 r:A`;
    `ring_mul r (ring_add r (ring_mul r l x3)
                            (ring_sub r y1 (ring_mul r l x1))) ww =
     ring_1 r:A`] THEN
  RING_TAC);;

let FGA_Y3P_ID = prove
 (`!r b1 b3 x1 y1 l x3:A.
        b1 IN ring_carrier r /\ b3 IN ring_carrier r /\
        x1 IN ring_carrier r /\ y1 IN ring_carrier r /\
        l IN ring_carrier r /\ x3 IN ring_carrier r
        ==> ring_neg r
             (ring_add r
               (ring_sub r
                 (ring_neg r (ring_add r (ring_mul r (ring_add r l b1) x3)
                                         (ring_sub r y1 (ring_mul r l x1))))
                 b3)
               (ring_add r (ring_mul r b1 x3) b3)) =
            ring_add r (ring_mul r l x3) (ring_sub r y1 (ring_mul r l x1))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FGA_TW_CURVE = prove
 (`!r b1 b2 b3 b4 b6 x y w:A.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\ b3 IN ring_carrier r /\
        b4 IN ring_carrier r /\ b6 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ w IN ring_carrier r /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r b1 (ring_mul r x y)) (ring_mul r b3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r b2 (ring_pow r x 2))
                      (ring_add r (ring_mul r b4 x) b6)) /\
        ring_mul r y w = ring_1 r
        ==> ring_mul r w
             (ring_add r (ring_1 r)
               (ring_sub r
                 (ring_add r (ring_mul r b1 (ring_mul r x w))
                             (ring_mul r b3 w))
                 (ring_add r (ring_mul r b2 (ring_pow r (ring_mul r x w) 2))
                   (ring_add r (ring_mul r b4 (ring_mul r (ring_mul r x w) w))
                               (ring_mul r b6 (ring_pow r w 2)))))) =
            ring_pow r (ring_mul r x w) 3`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_add r (ring_pow r y 2)
      (ring_add r (ring_mul r b1 (ring_mul r x y)) (ring_mul r b3 y)) =
     ring_add r (ring_pow r x 3)
      (ring_add r (ring_mul r b2 (ring_pow r x 2))
                  (ring_add r (ring_mul r b4 x) b6)):A`;
    `ring_mul r y w = ring_1 r:A`] THEN
  RING_TAC);;

let FGA_Y3_ID = prove
 (`!r b1 b3 x3 y3 y3p ww:A.
        b1 IN ring_carrier r /\ b3 IN ring_carrier r /\
        x3 IN ring_carrier r /\ y3 IN ring_carrier r /\
        y3p IN ring_carrier r /\ ww IN ring_carrier r /\
        ring_mul r y3p ww = ring_1 r /\
        ring_neg r (ring_add r y3 (ring_add r (ring_mul r b1 x3) b3)) = y3p
        ==> y3 = ring_neg r
                  (ring_mul r y3p
                    (ring_add r (ring_1 r)
                      (ring_add r (ring_mul r b1 (ring_mul r x3 ww))
                                  (ring_mul r b3 ww))))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC
   `ring_mul r (ring_neg r (ring_add r y3 (ring_add r (ring_mul r b1 x3) b3)))
     ww = ring_1 r:A` THEN
  RING_TAC);;

let FGA_VIETA_ID = prove
 (`!r b1 b2 b3 b4 b6 x1 y1 x2 y2 l x3 nu y3p c m w1 w2 ww t1 t2 tt:A.
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\ b3 IN ring_carrier r /\
        b4 IN ring_carrier r /\ b6 IN ring_carrier r /\
        x1 IN ring_carrier r /\ y1 IN ring_carrier r /\ x2 IN ring_carrier r /\
        l IN ring_carrier r /\ c IN ring_carrier r /\
        w1 IN ring_carrier r /\ w2 IN ring_carrier r /\ ww IN ring_carrier r /\
        b6 = ring_sub r
              (ring_add r (ring_pow r y1 2)
                (ring_add r (ring_mul r b1 (ring_mul r x1 y1))
                            (ring_mul r b3 y1)))
              (ring_add r (ring_pow r x1 3)
                (ring_add r (ring_mul r b2 (ring_pow r x1 2))
                            (ring_mul r b4 x1))) /\
        b4 = ring_sub r
              (ring_add r (ring_mul r l (ring_add r y1 y2))
                (ring_add r
                  (ring_mul r b1 (ring_add r y1 (ring_mul r l x2)))
                  (ring_mul r b3 l)))
              (ring_add r
                (ring_add r (ring_pow r x1 2)
                  (ring_add r (ring_mul r x1 x2) (ring_pow r x2 2)))
                (ring_mul r b2 (ring_add r x1 x2))) /\
        y2 = ring_add r y1 (ring_mul r l (ring_sub r x2 x1)) /\
        x3 = ring_sub r (ring_add r (ring_pow r l 2) (ring_mul r b1 l))
                        (ring_add r b2 (ring_add r x1 x2)) /\
        nu = ring_sub r y1 (ring_mul r l x1) /\
        y3p = ring_add r (ring_mul r l x3) nu /\
        ring_mul r nu c = ring_1 r /\
        m = ring_neg r (ring_mul r l c) /\
        ring_mul r y1 w1 = ring_1 r /\ ring_mul r y2 w2 = ring_1 r /\
        ring_mul r y3p ww = ring_1 r /\
        t1 = ring_mul r x1 w1 /\ t2 = ring_mul r x2 w2 /\
        tt = ring_mul r x3 ww
        ==> ring_add r
             (ring_mul r
               (ring_add r (ring_1 r)
                 (ring_add r (ring_mul r b2 m)
                   (ring_add r (ring_mul r b4 (ring_pow r m 2))
                               (ring_mul r b6 (ring_pow r m 3)))))
               (ring_add r t1 (ring_add r t2 tt)))
             (ring_sub r
               (ring_mul r c
                 (ring_add r b2
                   (ring_add r (ring_mul r (ring_of_num r 2) (ring_mul r b4 m))
                     (ring_mul r (ring_of_num r 3)
                       (ring_mul r b6 (ring_pow r m 2))))))
               (ring_mul r m (ring_add r b1 (ring_mul r b3 m)))) =
            ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nu IN ring_carrier r /\ y2 IN ring_carrier r /\
                x3 IN ring_carrier r /\ y3p IN ring_carrier r /\
                m IN ring_carrier r /\ t1 IN ring_carrier r /\
                t2 IN ring_carrier r /\ (tt:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  MATCH_MP_TAC FGA_CANCEL3 THEN
  MAP_EVERY EXISTS_TAC [`nu:A`; `c:A`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; RING_CARRIER_TAC;
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `l:A`; `nu:A`; `c:A`; `m:A`;
                 `ring_add r t1 (ring_add r t2 tt):A`] FGA_V1_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`; `x3:A`; `nu:A`;
                 `y3p:A`] FGA_P3_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`;
                 `y3p:A`; `w1:A`; `w2:A`; `ww:A`] FGA_V2_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add r t1 (ring_add r t2 tt) =
                ring_add r (ring_mul r x1 w1)
                  (ring_add r (ring_mul r x2 w2) (ring_mul r x3 ww)):A`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC FGA_P2_ID THEN ASM_REWRITE_TAC[]);;

let FGA_NU_NZ = prove
 (`!r l x1 y1 d e:A.
        integral_domain r /\
        l IN ring_carrier r /\ x1 IN ring_carrier r /\ y1 IN ring_carrier r /\
        d IN ring_carrier r /\ e IN ring_carrier r /\
        ~(d = ring_0 r) /\ ~(y1 = ring_0 r) /\
        ring_add r (ring_mul r l d)
          (ring_mul r (ring_sub r y1 (ring_mul r l x1)) e) = ring_0 r
        ==> ~(ring_sub r y1 (ring_mul r l x1) = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC
   `ring_add r (ring_mul r l d)
      (ring_mul r (ring_sub r y1 (ring_mul r l x1)) e) = ring_0 r:A` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_MUL;
               INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_sub r y1 (ring_mul r (ring_0 r) x1) = ring_0 r:A` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_RZERO]);;

let FGA_TT_ID = prove
 (`!r a b q t1 t2 tt:A.
        integral_domain r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ q IN ring_carrier r /\
        t1 IN ring_carrier r /\ t2 IN ring_carrier r /\ tt IN ring_carrier r /\
        ~(a = ring_0 r) /\ ring_mul r q a = b /\
        ring_add r (ring_mul r a (ring_add r t1 (ring_add r t2 tt))) b =
        ring_0 r
        ==> tt = ring_neg r (ring_add r q (ring_add r t1 t2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add r tt (ring_add r q (ring_add r t1 t2)) = ring_0 r:A`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `a:A`;
                   `ring_add r tt (ring_add r q (ring_add r t1 t2)):A`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_mul r q a = b:A`;
      `ring_add r (ring_mul r a (ring_add r t1 (ring_add r t2 tt))) b =
       ring_0 r:A`] THEN
    RING_TAC;
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
      (fun th -> is_eq(concl th) || is_neg(concl th)))) THEN
    RING_TAC]);;

let FGA_Z_ID = prove
 (`!r t1 t2 t3 x3 y3 y3p tt q e g:A.
        integral_domain r /\
        t1 IN ring_carrier r /\ t2 IN ring_carrier r /\ t3 IN ring_carrier r /\
        y3p IN ring_carrier r /\ q IN ring_carrier r /\ g IN ring_carrier r /\
        ~(y3p = ring_0 r) /\
        ring_mul r t3 y3 = x3 /\
        y3 = ring_neg r (ring_mul r y3p e) /\
        x3 = ring_mul r tt y3p /\
        tt = ring_neg r (ring_add r q (ring_add r t1 t2)) /\
        e = ring_add r (ring_1 r) g
        ==> ring_mul r (ring_sub r t3 (ring_add r t1 t2)) e =
            ring_sub r q (ring_mul r (ring_add r t1 t2) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `ring_add r (ring_mul r t3 (ring_add r (ring_1 r) g))
               (ring_neg r (ring_add r q (ring_add r t1 t2))) IN
    ring_carrier r:A->bool`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r y3p
      (ring_add r (ring_mul r t3 (ring_add r (ring_1 r) g))
                  (ring_neg r (ring_add r q (ring_add r t1 t2)))) =
    ring_0 r:A`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN RING_TAC]);;
let FGA_MUL_INV_ID = prove
 (`!r x y w:A.
        x IN ring_carrier r /\ y IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r y w = ring_1 r
        ==> ring_mul r (ring_mul r x w) y = x`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `ring_mul r y w = ring_1 r:A` THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A point with a pole of x at O over a valued field.                        *)
(* ------------------------------------------------------------------------- *)

let FGA_POINT_ABS = prove
 (`!K (v:A->int) b1 b2 b3 b4 b6 x y.
        (field K /\ v(ring_1 K) = &0 /\
         (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
                ~(z = ring_0 K) /\ ~(w = ring_0 K)
                ==> v(ring_mul K z w) = v z + v w) /\
         (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
                ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
                ~(ring_add K z w = ring_0 K)
                ==> min (v z) (v w) <= v(ring_add K z w)) /\
         (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
              ==> v(ring_neg K z) = v z)) /\
        b1 IN ring_carrier K /\ b2 IN ring_carrier K /\ b3 IN ring_carrier K /\
        b4 IN ring_carrier K /\ b6 IN ring_carrier K /\
        (b1 = ring_0 K \/ &0 <= v b1) /\ (b2 = ring_0 K \/ &0 <= v b2) /\
        (b3 = ring_0 K \/ &0 <= v b3) /\ (b4 = ring_0 K \/ &0 <= v b4) /\
        (b6 = ring_0 K \/ &0 <= v b6) /\
        ec_curve(K,b1,b2,b3,b4,b6) (SOME(x,y)) /\
        ~(x = ring_0 K) /\ v x < &0
        ==> ~(y = ring_0 K) /\
            ?n. 1 <= n /\ v x = --(&2 * &n) /\ v y = --(&3 * &n) /\
                v(ring_div K x y) = &n`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "V") MP_TAC) THEN
  REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  USE_THEN "V" STRIP_ASSUME_TAC THEN
  ABBREV_TAC `N = --((v:A->int) x)` THEN
  SUBGOAL_THEN `&0 < N:int` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(v:A->int) x < &0`; `--((v:A->int) x) = N`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= N:int` (LABEL_TAC "N") THENL
   [ASM_SIMP_TAC[INT_LT_IMP_LE]; ALL_TAC] THEN
  MAP_EVERY (fun b -> SUBGOAL_THEN (FGA_OB_TERM b `&0:int`) ASSUME_TAC THENL
                       [ASM_REWRITE_TAC[INT_MUL_LZERO]; ALL_TAC])
    [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  SUBGOAL_THEN (FGA_OB_TERM `x:A` `--(&1):int`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `--((v:A->int) x) = N` THEN
    INT_ARITH_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN (FGA_OB_TERM
    `ring_add K (ring_mul K b2 (ring_pow K x 2))
                (ring_add K (ring_mul K b4 x) b6):A` `--(&2):int`)
  ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC]) THEN
  (ABBREV_TAC `R = ring_add K (ring_mul K b2 (ring_pow K x 2))
                             (ring_add K (ring_mul K b4 x) b6):A`) THEN
  (MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `x:A`] FGA_V_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `3`) THEN STRIP_TAC) THEN
  (MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `ring_pow K x 3:A`; `R:A`]
    FGA_V_ADD_LT) THEN
  ASM_SIMP_TAC[RING_POW] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o check (fun th -> is_conj(concl th) &&
      lhand(lhand(concl th)) = `R:A`)) THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
    UNDISCH_TAC `--((v:A->int) x) = N` THEN UNDISCH_TAC `&0 < N:int` THEN
    INT_ARITH_TAC;
    STRIP_TAC]) THEN
  (MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b3:A`; `x:A`; `y:A`]
    FGA_CURVE_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN
   `ring_add K y (ring_add K (ring_mul K b1 x) b3) IN ring_carrier K:A->bool`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul K y (ring_add K y (ring_add K (ring_mul K b1 x) b3)) =
      ring_0 K:A)`
  MP_TAC THENL
   [UNDISCH_TAC `~(ring_add K (ring_pow K x 3) R = ring_0 K:A)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               DE_MORGAN_THM] THEN
  STRIP_TAC) THEN
  (SUBGOAL_THEN
   `(v:A->int) y + v(ring_add K y (ring_add K (ring_mul K b1 x) b3)) =
    &3 * v x`
  ASSUME_TAC THENL
   [UNDISCH_TAC `v(ring_add K (ring_pow K x 3) R) = &3 * (v:A->int) x` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&2 * (v:A->int) y = &3 * v x` ASSUME_TAC THENL
   [ASM_CASES_TAC `(v:A->int) y < v x` THENL
     [SUBGOAL_THEN (FGA_OB_TERM `ring_add K (ring_mul K b1 x) b3:A`
                                `--(&1):int`) ASSUME_TAC THENL
       [FGA_OB_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `y:A`;
                     `ring_add K (ring_mul K b1 x) b3:A`] FGA_V_ADD_LT) THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN ANTS_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o check (fun th ->
          is_conj(concl th) &&
          lhand(lhand(concl th)) = `ring_add K (ring_mul K b1 x) b3:A`)) THEN
        MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
        UNDISCH_TAC `--((v:A->int) x) = N` THEN
        UNDISCH_TAC `(v:A->int) y < v x` THEN INT_ARITH_TAC;
        STRIP_TAC THEN
        UNDISCH_TAC
         `(v:A->int) y + v(ring_add K y (ring_add K (ring_mul K b1 x) b3)) =
          &3 * v x` THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      MATCH_MP_TAC(TAUT `F ==> p`) THEN
      SUBGOAL_THEN (FGA_OB_TERM `y:A` `--(&1):int`) ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `--((v:A->int) x) = N` THEN
        UNDISCH_TAC `~((v:A->int) y < v x)` THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN (FGA_OB_TERM
        `ring_add K y (ring_add K (ring_mul K b1 x) b3):A` `--(&1):int`)
      MP_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(v:A->int) y + v(ring_add K y (ring_add K (ring_mul K b1 x) b3)) =
        &3 * v x` THEN
      UNDISCH_TAC `--((v:A->int) x) = N` THEN
      UNDISCH_TAC `~((v:A->int) y < v x)` THEN
      UNDISCH_TAC `&0 < N:int` THEN INT_ARITH_TAC];
    ALL_TAC]) THEN
  (ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `num_of_int((v:A->int) x - v y)` THEN
  SUBGOAL_THEN `&1 <= (v:A->int) x - v y` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`&2 * (v:A->int) y = &3 * v x`; `(v:A->int) x < &0`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_LE; INT_OF_NUM_OF_INT;
               INT_ARITH `&1 <= x:int ==> &0 <= x`] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`] FGA_V_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&2 * (v:A->int) y = &3 * v x` THEN INT_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* The formal group law to first order over a valued field.                  *)
(* ------------------------------------------------------------------------- *)

let FGA_ADD_ABS = prove
 (`!K (v:A->int) b1 b2 b3 b4 b6 x1 y1 x2 y2 x3 y3.
        (field K /\ v(ring_1 K) = &0 /\
         (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
                ~(z = ring_0 K) /\ ~(w = ring_0 K)
                ==> v(ring_mul K z w) = v z + v w) /\
         (!z w. z IN ring_carrier K /\ w IN ring_carrier K /\
                ~(z = ring_0 K) /\ ~(w = ring_0 K) /\
                ~(ring_add K z w = ring_0 K)
                ==> min (v z) (v w) <= v(ring_add K z w)) /\
         (!z. z IN ring_carrier K /\ ~(z = ring_0 K)
              ==> v(ring_neg K z) = v z)) /\
        b1 IN ring_carrier K /\ b2 IN ring_carrier K /\ b3 IN ring_carrier K /\
        b4 IN ring_carrier K /\ b6 IN ring_carrier K /\
        (b1 = ring_0 K \/ &0 <= v b1) /\ (b2 = ring_0 K \/ &0 <= v b2) /\
        (b3 = ring_0 K \/ &0 <= v b3) /\ (b4 = ring_0 K \/ &0 <= v b4) /\
        (b6 = ring_0 K \/ &0 <= v b6) /\
        ec_curve(K,b1,b2,b3,b4,b6) (SOME(x1,y1)) /\
        ec_curve(K,b1,b2,b3,b4,b6) (SOME(x2,y2)) /\
        ~(x1 = ring_0 K) /\ ~(x2 = ring_0 K) /\ v x1 < &0 /\ v x2 < &0 /\
        ec_add(K,b1,b2,b3,b4,b6) (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)
        ==> ~(x3 = ring_0 K) /\ v x3 < &0 /\
            (ring_sub K (ring_div K x3 y3)
               (ring_add K (ring_div K x1 y1) (ring_div K x2 y2)) =
             ring_0 K \/
             &2 * int_min (v(ring_div K x1 y1)) (v(ring_div K x2 y2)) <=
             v(ring_sub K (ring_div K x3 y3)
                 (ring_add K (ring_div K x1 y1) (ring_div K x2 y2))))`,
  (REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "V") MP_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  USE_THEN "V" STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `x1 IN ring_carrier K /\ y1 IN ring_carrier K /\
    x2 IN ring_carrier K /\ (y2:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(K,b1,b2,b3,b4,b6) (SOME(x1:A,y1))`;
      `ec_curve(K,b1,b2,b3,b4,b6) (SOME(x2:A,y2))`] THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                 `b6:A`; `x1:A`; `y1:A`] FGA_POINT_ABS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                 `b6:A`; `x2:A`; `y2:A`] FGA_POINT_ABS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC))) THEN
  (MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_PARAM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EQ_NONE) THEN
    ASM_REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)))))) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM))) THEN
  (MP_TAC(ISPECL [`K:A ring`; `v:A->int`] FGA_V_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y1:A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y2:A`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC)) THEN
  (REWRITE_TAC[ring_div] THEN RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN
  ABBREV_TAC `w1 = ring_inv K y1:A` THEN
  ABBREV_TAC `w2 = ring_inv K y2:A` THEN
  ABBREV_TAC `t1 = ring_mul K x1 w1:A` THEN
  ABBREV_TAC `t2 = ring_mul K x2 w2:A`) THEN
  (FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `y3:A`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_NEG_NEG])) THEN
  (ABBREV_TAC `N = int_min (&n1) (&n2):int` THEN
  SUBGOAL_THEN `&1 <= N:int /\ N <= &n1 /\ N <= &n2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN
    ASM_REWRITE_TAC[INT_LE_MIN; INT_MIN_LE; INT_OF_NUM_LE; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= N:int` (LABEL_TAC "N") THENL
   [UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC; ALL_TAC]) THEN
  (MAP_EVERY (fun b -> SUBGOAL_THEN (FGA_OB_TERM b `&0:int`) ASSUME_TAC THENL
                       [ASM_REWRITE_TAC[INT_MUL_LZERO]; ALL_TAC])
    [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  SUBGOAL_THEN `t1 IN ring_carrier K /\ (t2:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "t2"] THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `t1:A` `&1:int`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(N:int) <= &n1` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `t2:A` `&1:int`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(N:int) <= &n2` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `w1:A` `&3:int`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(N:int) <= &n1` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `w2:A` `&3:int`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(N:int) <= &n2` THEN INT_ARITH_TAC;
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`; `w1:A`; `w2:A`;
                 `t1:A`; `t2:A`] FGA_SLOPE_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  (SUBGOAL_THEN (FGA_OB_TERM
   `ring_sub K
     (ring_add K (ring_mul K b1 t1) (ring_mul K b3 (ring_add K w1 w2)))
     (ring_add K (ring_mul K b2 (ring_pow K t1 2))
       (ring_add K (ring_mul K b4 (ring_mul K t1 (ring_add K w1 w2)))
         (ring_mul K b6 (ring_add K (ring_pow K w1 2)
            (ring_add K (ring_mul K w1 w2) (ring_pow K w2 2)))))):A`
   `&1:int`) ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM
   `ring_sub K
     (ring_add K (ring_pow K t1 2)
       (ring_add K (ring_mul K t1 t2)
         (ring_add K (ring_pow K t2 2)
           (ring_add K (ring_mul K b2 (ring_mul K w2 (ring_add K t1 t2)))
             (ring_mul K b4 (ring_pow K w2 2))))))
     (ring_mul K b1 w2):A`
   `&2:int`) ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `d1 = ring_sub K
     (ring_add K (ring_mul K b1 t1) (ring_mul K b3 (ring_add K w1 w2)))
     (ring_add K (ring_mul K b2 (ring_pow K t1 2))
       (ring_add K (ring_mul K b4 (ring_mul K t1 (ring_add K w1 w2)))
         (ring_mul K b6 (ring_add K (ring_pow K w1 2)
            (ring_add K (ring_mul K w1 w2) (ring_pow K w2 2)))))):A` THEN
  ABBREV_TAC
   `mm = ring_sub K
     (ring_add K (ring_pow K t1 2)
       (ring_add K (ring_mul K t1 t2)
         (ring_add K (ring_pow K t2 2)
           (ring_add K (ring_mul K b2 (ring_mul K w2 (ring_add K t1 t2)))
             (ring_mul K b4 (ring_pow K w2 2))))))
     (ring_mul K b1 w2):A`) THEN
  (USE_THEN "V" (MP_TAC o SPECL [`&1 * N:int`; `d1:A`] o
                MATCH_MP FGA_OB_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  ABBREV_TAC `dd = ring_add K (ring_1 K) d1:A` THEN
  ABBREV_TAC `nu = ring_sub K y1 (ring_mul K l x1):A` THEN
  SUBGOAL_THEN `~(nu = ring_0 K:A)` ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN
    MP_TAC(ISPECL [`K:A ring`; `l:A`; `x1:A`; `y1:A`; `dd:A`; `mm:A`]
      FGA_NU_NZ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `nu IN ring_carrier K:A->bool` ASSUME_TAC THENL
   [EXPAND_TAC "nu" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC]) THEN
  (MP_TAC(ISPECL [`K:A ring`; `v:A->int`] FGA_V_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `nu:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c = ring_inv K nu:A` THEN
  ABBREV_TAC `m = ring_neg K (ring_mul K l c):A` THEN
  SUBGOAL_THEN `m IN ring_carrier K:A->bool` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K m dd = mm:A` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC FGA_SLOPE_M THEN
    EXISTS_TAC `nu:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `m:A` `&2:int`) ASSUME_TAC THENL
   [USE_THEN "V" (MATCH_MP_TAC o MATCH_MP FGA_OB_CANCEL) THEN
    MAP_EVERY EXISTS_TAC [`dd:A`; `mm:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_sub K w1 (ring_mul K m t1) = c:A` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "t1"] THEN MATCH_MP_TAC FGA_C_ID THEN
    EXISTS_TAC `y1:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `c:A` `&3:int`) ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_sub K w1 (ring_mul K m t1) = c:A`)) THEN
    FGA_OB_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN (FGA_OB_TERM
   `ring_add K (ring_mul K b2 m)
      (ring_add K (ring_mul K b4 (ring_pow K m 2))
                  (ring_mul K b6 (ring_pow K m 3))):A` `&2:int`)
  ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
  ABBREV_TAC `a1 = ring_add K (ring_mul K b2 m)
      (ring_add K (ring_mul K b4 (ring_pow K m 2))
                  (ring_mul K b6 (ring_pow K m 3))):A` THEN
  USE_THEN "V" (MP_TAC o SPECL [`&2 * N:int`; `a1:A`] o
                MATCH_MP FGA_OB_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  ABBREV_TAC `aa = ring_add K (ring_1 K) a1:A` THEN
  ABBREV_TAC `y3p = ring_add K (ring_mul K l x3) nu:A`) THEN
  (SUBGOAL_THEN
   `ring_mul K aa (ring_pow K nu 3) = ring_mul K y1 (ring_mul K y2 y3p):A`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`; `x3:A`; `nu:A`;
                   `y3p:A`; `c:A`; `m:A`] FGA_LEAD_ID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(y3p = ring_0 K:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul K aa (ring_pow K nu 3) =
      ring_mul K y1 (ring_mul K y2 y3p):A` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; ARITH_EQ];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `x3 IN ring_carrier K /\ (y3:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `x3:A`));
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `y3:A`))] THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `y3p IN ring_carrier K:A->bool` ASSUME_TAC THENL
   [EXPAND_TAC "y3p" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`] FGA_V_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y3p:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `ww = ring_inv K y3p:A` THEN
  ABBREV_TAC `tt = ring_mul K x3 ww:A` THEN
  SUBGOAL_THEN `tt IN ring_carrier K:A->bool` ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC]) THEN
  (SUBGOAL_THEN (FGA_OB_TERM
   `ring_sub K
     (ring_mul K c
       (ring_add K b2
         (ring_add K (ring_mul K (ring_of_num K 2) (ring_mul K b4 m))
           (ring_mul K (ring_of_num K 3) (ring_mul K b6 (ring_pow K m 2))))))
     (ring_mul K m (ring_add K b1 (ring_mul K b3 m))):A` `&2:int`)
  ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `bb = ring_sub K
     (ring_mul K c
       (ring_add K b2
         (ring_add K (ring_mul K (ring_of_num K 2) (ring_mul K b4 m))
           (ring_mul K (ring_of_num K 3) (ring_mul K b6 (ring_pow K m 2))))))
     (ring_mul K m (ring_add K b1 (ring_mul K b3 m))):A` THEN
  SUBGOAL_THEN
   `ring_add K (ring_mul K aa (ring_add K t1 (ring_add K t2 tt))) bb =
    ring_0 K:A`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`; `x3:A`; `nu:A`;
                   `y3p:A`; `c:A`; `m:A`; `w1:A`; `w2:A`; `ww:A`;
                   `t1:A`; `t2:A`; `tt:A`] FGA_VIETA_ID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (ABBREV_TAC `q = ring_div K bb aa:A` THEN
  SUBGOAL_THEN `q IN ring_carrier K /\ ring_mul K q aa = bb:A`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[RING_DIV; FIELD_DIV_RMUL]; ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `q:A` `&2:int`) ASSUME_TAC THENL
   [USE_THEN "V" (MATCH_MP_TAC o MATCH_MP FGA_OB_CANCEL) THEN
    MAP_EVERY EXISTS_TAC [`aa:A`; `bb:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `aa:A`; `bb:A`; `q:A`; `t1:A`; `t2:A`; `tt:A`]
    FGA_TT_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o SYM)] THEN
  SUBGOAL_THEN (FGA_OB_TERM `tt:A` `&1:int`) ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `tt:A` &&
      fst(dest_const(fst(strip_comb(lhand(concl th))))) = "ring_neg")) THEN
    FGA_OB_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_add K (ring_mul K m tt) c = ww:A` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul K x3 ww = tt:A`)) THEN
    EXPAND_TAC "m" THEN MATCH_MP_TAC FGA_W_ID THEN
    MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `ww:A` `&3:int`) ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_add K (ring_mul K m tt) c = ww:A`)) THEN
    FGA_OB_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_neg K (ring_add K y3 (ring_add K (ring_mul K b1 x3) b3)) = y3p:A`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b3:A`; `x1:A`; `y1:A`; `l:A`;
                   `x3:A`] FGA_Y3P_ID) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(K,b1,b2,b3,b4,b6) (SOME(x3:A,y3p))` MP_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`] EC_CURVE_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `SOME(x3:A,y3:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[ec_neg];
    REWRITE_TAC[ec_curve] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K ww
     (ring_add K (ring_1 K)
       (ring_sub K
         (ring_add K (ring_mul K b1 tt) (ring_mul K b3 ww))
         (ring_add K (ring_mul K b2 (ring_pow K tt 2))
           (ring_add K (ring_mul K b4 (ring_mul K tt ww))
                       (ring_mul K b6 (ring_pow K ww 2)))))) =
    ring_pow K tt 3:A`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `x3:A`; `y3p:A`; `ww:A`] FGA_TW_CURVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC]) THEN
  (SUBGOAL_THEN (FGA_OB_TERM
   `ring_sub K
     (ring_add K (ring_mul K b1 tt) (ring_mul K b3 ww))
     (ring_add K (ring_mul K b2 (ring_pow K tt 2))
       (ring_add K (ring_mul K b4 (ring_mul K tt ww))
                   (ring_mul K b6 (ring_pow K ww 2)))):A` `&1:int`)
  ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `f1 = ring_sub K
     (ring_add K (ring_mul K b1 tt) (ring_mul K b3 ww))
     (ring_add K (ring_mul K b2 (ring_pow K tt 2))
       (ring_add K (ring_mul K b4 (ring_mul K tt ww))
                   (ring_mul K b6 (ring_pow K ww 2)))):A` THEN
  USE_THEN "V" (MP_TAC o SPECL [`&1 * N:int`; `f1:A`] o
                MATCH_MP FGA_OB_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  ABBREV_TAC `ff = ring_add K (ring_1 K) f1:A`) THEN
  (SUBGOAL_THEN `~(tt = ring_0 K:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul K ww ff = ring_pow K tt 3:A` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `v:A->int`; `tt:A`] FGA_V_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `3`) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A->int) ww = &3 * v tt` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o AP_TERM `v:A->int` o check (fun th ->
      concl th = `ring_mul K ww ff = ring_pow K tt 3:A`)) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K tt y3p = x3:A` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul K x3 ww = tt:A`)) THEN
    MATCH_MP_TAC FGA_MUL_INV_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 * N <= (v:A->int) tt` ASSUME_TAC THENL
   [MATCH_MP_TAC FGA_OB_NZ THEN EXISTS_TAC `K:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x3 = ring_0 K:A) /\ (v:A->int) x3 < &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul K tt y3p = x3:A`)) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    MAP_EVERY UNDISCH_TAC
     [`(v:A->int) ww = --v y3p`; `(v:A->int) ww = &3 * v tt`;
      `&1 * N <= (v:A->int) tt`; `&1 <= N:int`] THEN
    INT_ARITH_TAC;
    ASM_REWRITE_TAC[]]) THEN
  (SUBGOAL_THEN
   `ring_neg K (ring_mul K y3p (ring_add K (ring_1 K)
      (ring_add K (ring_mul K b1 tt) (ring_mul K b3 ww)))) = y3:A`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `b1:A`; `b3:A`; `x3:A`; `y3:A`; `y3p:A`;
                   `ww:A`] FGA_Y3_ID) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM
   `ring_add K (ring_mul K b1 tt) (ring_mul K b3 ww):A` `&1:int`)
  ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
  ABBREV_TAC `g = ring_add K (ring_mul K b1 tt) (ring_mul K b3 ww):A` THEN
  USE_THEN "V" (MP_TAC o SPECL [`&1 * N:int`; `g:A`] o
                MATCH_MP FGA_OB_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&1 <= N:int` THEN INT_ARITH_TAC;
    STRIP_TAC] THEN
  ABBREV_TAC `ee = ring_add K (ring_1 K) g:A`) THEN
  (SUBGOAL_THEN `~(y3 = ring_0 K:A)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_neg K (ring_mul K y3p ee) = y3:A`)) THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K x3 (ring_inv K y3) IN ring_carrier K /\
    ring_mul K (ring_mul K x3 (ring_inv K y3)) y3 = x3:A`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`K:A ring`; `x3:A`; `y3:A`] FIELD_DIV_RMUL) THEN
    ASM_REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  ABBREV_TAC `t3 = ring_mul K x3 (ring_inv K y3):A`) THEN
  (MP_TAC(ISPECL [`K:A ring`; `t1:A`; `t2:A`; `t3:A`; `x3:A`; `y3:A`;
                 `y3p:A`; `tt:A`; `q:A`; `ee:A`; `g:A`] FGA_Z_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM
   `ring_sub K q (ring_mul K (ring_add K t1 t2) g):A` `&2:int`)
  ASSUME_TAC THENL [FGA_OB_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (FGA_OB_TERM `ring_sub K t3 (ring_add K t1 t2):A` `&2:int`)
  MP_TAC THENL
   [USE_THEN "V" (MATCH_MP_TAC o MATCH_MP FGA_OB_CANCEL) THEN
    MAP_EVERY EXISTS_TAC
     [`ee:A`; `ring_sub K q (ring_mul K (ring_add K t1 t2) g):A`] THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD];
    SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The order at O on the function field satisfies the valuation             *)
(* hypotheses, and the curve coefficients are constants.                     *)
(* ------------------------------------------------------------------------- *)

let FGA_FFIELD_VAL = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> field(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ring_1(ec_ffield(f,a1,a2,a3,a4,a6))) = &0 /\
            (!z w. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                   w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                   ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                   ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
                   ==> ec_ford(f,a1,a2,a3,a4,a6) NONE
                         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6)) z w) =
                       ec_ford(f,a1,a2,a3,a4,a6) NONE z +
                       ec_ford(f,a1,a2,a3,a4,a6) NONE w) /\
            (!z w. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                   w IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                   ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                   ~(w = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                   ~(ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w =
                     ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
                   ==> min (ec_ford(f,a1,a2,a3,a4,a6) NONE z)
                           (ec_ford(f,a1,a2,a3,a4,a6) NONE w) <=
                       ec_ford(f,a1,a2,a3,a4,a6) NONE
                         (ring_add (ec_ffield(f,a1,a2,a3,a4,a6)) z w)) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
                 ==> ec_ford(f,a1,a2,a3,a4,a6) NONE
                       (ring_neg (ec_ffield(f,a1,a2,a3,a4,a6)) z) =
                     ec_ford(f,a1,a2,a3,a4,a6) NONE z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EC_FORD_1; EC_FORD_MUL; EC_FORD_ADD; EC_FORD_NEG;
               CONJUNCT1 ec_curve]);;

let EC_FORMAL_POINT = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
        ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE x < &0
        ==> ~(y = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ?n. 1 <= n /\
                ec_ford(f,a1,a2,a3,a4,a6) NONE x = --(&2 * &n) /\
                ec_ford(f,a1,a2,a3,a4,a6) NONE y = --(&3 * &n) /\
                ec_ford(f,a1,a2,a3,a4,a6) NONE
                  (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y) = &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `x:ecL`; `y:ecL`] FGA_POINT_ABS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    FGA_FFIELD_VAL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VOR_QCONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))` THEN
  REWRITE_TAC[ec_fcurve] THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let EC_FORMAL_ADD = prove
 (`!f a1 a2 a3 a4 a6:A x1 y1 x2 y2 x3 y3.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x1,y1)) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x2,y2)) /\
        ~(x1 = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(x2 = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE x1 < &0 /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE x2 < &0 /\
        ec_add(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x1,y1)) (SOME(x2,y2)) =
        SOME(x3,y3)
        ==> ~(x3 = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE x3 < &0 /\
            (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
               (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x3 y3)
               (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x1 y1)
                  (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x2 y2)) =
             ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
             &2 * int_min
                    (ec_ford(f,a1,a2,a3,a4,a6) NONE
                       (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x1 y1))
                    (ec_ford(f,a1,a2,a3,a4,a6) NONE
                       (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x2 y2)) <=
             ec_ford(f,a1,a2,a3,a4,a6) NONE
               (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x3 y3)
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x1 y1)
                     (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x2 y2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`;
    `x1:ecL`; `y1:ecL`; `x2:ecL`; `y2:ecL`; `x3:ecL`; `y3:ecL`]
   FGA_ADD_ABS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    FGA_FFIELD_VAL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VOR_QCONST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x1,y1))`;
    `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x2,y2))`;
    `ec_add(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x1,y1)) (SOME(x2,y2)) =
     SOME(x3,y3)`] THEN
  REWRITE_TAC[ec_fcurve] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by m prime to the characteristic is unramified.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Ring identities for the induction t_(k+1) - (k+1) t_1 = A + (t_k - k t_1) *)
(* and an order bound for sums.                                              *)
(* ------------------------------------------------------------------------- *)

let FGB_RING_STEP = prove
 (`!(r:B ring) a b c n.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        n IN ring_carrier r
        ==> ring_sub r c (ring_mul r (ring_add r n (ring_1 r)) a) =
            ring_add r (ring_sub r c (ring_add r a b))
                       (ring_sub r b (ring_mul r n a))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FGB_RING_SPLIT = prove
 (`!(r:B ring) a b n.
        a IN ring_carrier r /\ b IN ring_carrier r /\ n IN ring_carrier r
        ==> b = ring_add r (ring_mul r n a) (ring_sub r b (ring_mul r n a))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The formal group along the multiples of the generic point: for k >= 1,    *)
(* k xi = (x_k,y_k) with a pole of x_k at O, and t_k - k t_1 is 0 or has     *)
(* order >= 2 at O, where t = x/y.                                           *)
(* ------------------------------------------------------------------------- *)

let FGB_GENERIC_FORMAL = prove
 (`!f a1 a2 a3 a4 a6:A k.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ 1 <= k
        ==> ?x y. group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                    (ec_generic(f,a1,a2,a3,a4,a6)) k = SOME(x,y) /\
                  ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                  ec_ford(f,a1,a2,a3,a4,a6) NONE x < &0 /\
                  (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) k)
                        (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))) =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) \/
                   &2 <= ec_ford(f,a1,a2,a3,a4,a6) NONE
                     (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_div (ec_ffield(f,a1,a2,a3,a4,a6)) x y)
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) k)
                          (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE
     (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) = &1 /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)) < &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FORD_GENERIC_NONE) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`]
      EC_FORD_DIV) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
      (SOME(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f),
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM ec_generic]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))
          (group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                     (ec_generic(f,a1,a2,a3,a4,a6)) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                   `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `n:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  UNDISCH_TAC `1 <= k` THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL [REWRITE_TAC[ARITH]; ALL_TAC] THEN
  DISCH_THEN(K ALL_TAC) THEN
  ASM_CASES_TAC `k = 0` THENL
   [ASM_REWRITE_TAC[GSYM ONE] THEN
    MAP_EVERY EXISTS_TAC
     [`ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
      `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`] THEN
    MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                   `ec_generic(f:A ring,a1,a2,a3,a4,a6)`] GROUP_POW_1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ec_generic; RING_OF_NUM_1; RING_MUL_LID; RING_SUB_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(k = 0)` THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `x:ecL` (X_CHOOSE_THEN `y:ecL`
      (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SUC k`] EC_GENERIC_POW_X) THEN
  ASM_REWRITE_TAC[NOT_SUC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:ecL` (X_CHOOSE_THEN `y3:ecL`
   (X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
     (ASSUME_TAC o CONJUNCT1))))) THEN
  SUBGOAL_THEN
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
    ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x3,y3)) /\
    ec_add(ec_fcurve(f,a1,a2,a3,a4,a6))
      (SOME(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f),
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
      (SOME(x,y)) = SOME(x3,y3)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `group_pow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
          (ec_generic(f,a1,a2,a3,a4,a6)) (SUC k) = SOME(x3,y3)` THEN
      REWRITE_TAC[group_pow] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ec_generic]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    x3 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y3 IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))`;
      `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x3,y3))`] THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FORMAL_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
                 `x:ecL`; `y:ecL`; `x3:ecL`; `y3:ecL`] EC_FORMAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `&2 * min (&1) (&n:int) = &2` SUBST1_TAC THENL
   [UNDISCH_TAC `1 <= n` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    INT_ARITH_TAC;
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x3:ecL`; `y3:ecL`] THEN
  ASM_REWRITE_TAC[ring_of_num] THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`;
                 `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y`;
                 `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x3 y3`;
                 `ring_of_num (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) k`]
    FGB_RING_STEP) THEN
  ASM_SIMP_TAC[RING_DIV; RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VIN_FORD_GE_ADD THEN
  ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_SUB; RING_ADD; RING_DIV; RING_MUL;
               RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* If the characteristic does not divide m, then m xi = (x,y) with           *)
(* ord_O x = -2 and ord_O y = -3, since t_m = m t_1 + (order >= 2).          *)
(* ------------------------------------------------------------------------- *)

let FGB_MUL_FORD = prove
 (`!f a1 a2 a3 a4 a6:A m x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides m) /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) m = SOME(x,y)
        ==> ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
            x IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            y IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(x = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ~(y = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE x = --(&2) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE y = --(&3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= m <=> ~(m = 0)`] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_char (f:A ring) divides 0)` THEN
    REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `m:num`]
    FGB_GENERIC_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':ecL` (X_CHOOSE_THEN `y':ecL`
    (CONJUNCTS_THEN2 MP_TAC (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                   `ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `m:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))` THEN
    REWRITE_TAC[ec_fcurve; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE
     (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FORD_GENERIC_NONE) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                   `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`]
      EC_FORD_DIV) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_DIV; FIELD_DIV_EQ_0] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) m IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
    ~(ring_of_num (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) m =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE
      (ring_of_num (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) m) = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE o SPEC `m:num`) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `poly_const f (ring_of_num f m):(1->num)->A`]
      EC_FPOLY_NONZERO) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `ring_of_num f m:A`] EC_FORD_CONST) THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_CONST_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0;
                 CONJUNCT1 ec_curve];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
          (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) m)
          (ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))` THEN
  SUBGOAL_THEN
   `u IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ~(u = ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE u = &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`;
                   `ring_of_num (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) m`;
                   `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
                      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`]
      EC_FORD_MUL) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_ford(f,a1,a2,a3,a4,a6) NONE
      (ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y) = &1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ring_div (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f))
                      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))`;
                   `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y`;
                   `ring_of_num (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) m`]
      FGB_RING_SPLIT) THEN
    ASM_SIMP_TAC[RING_DIV; RING_OF_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC
     `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
        (ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y) u =
      ring_0(ec_ffield(f,a1,a2,a3,a4,a6))` THENL
     [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `u:ecL`;
                   `ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                      (ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) x y)
                      u`] EC_FORD_ADD_LT) THEN
    ASM_SIMP_TAC[CONJUNCT1 ec_curve; RING_SUB; RING_DIV] THEN
    ANTS_TAC THENL [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FORMAL_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `n = 1` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&1:int = &n` THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The pullback [m]^* = ec_fsubst E (x_m,y_m) is a monomorphism fixing the   *)
(* constants and preserves orders at O.                                      *)
(* ------------------------------------------------------------------------- *)

let FGB_MUL_SUBST = prove
 (`!f a1 a2 a3 a4 a6:A m x y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides m) /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) m = SOME(x,y)
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)) /\
            (!c. c IN ring_carrier f
                 ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y))
                   (ec_generic(f,a1,a2,a3,a4,a6)) = SOME(x,y) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                 ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
                 ==> ec_ford(f,a1,a2,a3,a4,a6) NONE
                       (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) z) =
                     ec_ford(f,a1,a2,a3,a4,a6) NONE z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:num`; `x:ecL`; `y:ecL`] FGB_MUL_FORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FSUBST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
    X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `NONE:(A#A)option`; `x:ecL`; `q:(1->num)->A`]
      WVB_FORD_RATFUN) THEN
    ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN
    ANTS_TAC THENL [INT_ARITH_TAC; SIMP_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
              (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)) =
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_CONST] THEN MATCH_MP_TAC RATFUN_EVAL_CONST THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)) = x /\
    ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
      (ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)) = y`
  STRIP_ASSUME_TAC THENL
   [FIND_ASSUM MP_TAC
     `ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y))
             (ec_generic(f:A ring,a1,a2,a3,a4,a6)) = SOME(x,y)` THEN
    REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:ecL` THEN STRIP_TAC THEN
  MATCH_MP_TAC WVB_HOM_FORD_NONE THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* [m]^* commutes with translations: tau_P o [m]^* = [m]^* o tau_(mP).       *)
(* ------------------------------------------------------------------------- *)

(* Group bookkeeping: if t(xi) = xi c(p), then t(xi^m) = xi^m c(p^m), and   *)
(* s(xi c(p^m)) = s(xi) c(p^m) when s fixes the image of c.                 *)

let FGB_GROUP_SHIFT = prove
 (`!G H (c:B->A) s t xi p m.
        abelian_group G /\ group_homomorphism(H,G) c /\
        group_homomorphism(G,G) s /\ group_homomorphism(G,G) t /\
        xi IN group_carrier G /\ p IN group_carrier H /\
        t xi = group_mul G xi (c p) /\
        (!q. q IN group_carrier H ==> s(c q) = c q)
        ==> t(group_pow G xi m) =
            group_mul G (group_pow G xi m) (c(group_pow H p m)) /\
            s(group_mul G xi (c(group_pow H p m))) =
            group_mul G (s xi) (c(group_pow H p m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q:B. q IN group_carrier H ==> (c:B->A) q IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `c:B->A`)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`xi:A`; `m:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW o
      check (fun th -> rand(concl th) = `t:A->A`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW] THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`p:B`; `m:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW o
      check (fun th -> rand(concl th) = `c:B->A`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    FIRST_ASSUM(MP_TAC o SPECL [`xi:A`; `(c:B->A)(group_pow H p m)`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL o
      check (fun th -> rand(concl th) = `s:A->A`)) THEN
    ASM_SIMP_TAC[GROUP_POW]]);;

let FGB_MUL_TRANS = prove
 (`!f a1 a2 a3 a4 a6:A m x y p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides m) /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) m = SOME(x,y) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) p
              (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) z) =
            ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
              (ec_ftrans(f,a1,a2,a3,a4,a6)
                 (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:num`; `x:ecL`; `y:ecL`] FGB_MUL_SUBST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6)
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) p m`]
    EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCURVE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FCONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p:(A#A)option`] EC_FTRANS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y)`]
    EC_FCURVE_MAP_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`;
                 `ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fconst(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_map(ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y))`;
                 `ec_map(ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p)`;
                 `ec_generic(f:A ring,a1,a2,a3,a4,a6)`;
                 `p:(A#A)option`; `m:num`] FGB_GROUP_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DVB_EC_GROUP_CARRIER; ECFTRANS_MAP_FCONST]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) p o
                  ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)`;
                 `ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y) o
                  ec_ftrans(f,a1,a2,a3,a4,a6)
                    (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m)`;
                 `z:ecL`] ECFTRANS_HOM_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM EC_MAP_COMPOSE] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* [m] is unramified: ord_P([m]^* z) = ord_(mP)(z) for m prime to the        *)
(* characteristic.                                                           *)
(* ------------------------------------------------------------------------- *)

let EC_MUL_PULL_ORD = prove
 (`!f a1 a2 a3 a4 a6:A m x y p z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides m) /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) m = SOME(x,y) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
        ==> ec_ford(f,a1,a2,a3,a4,a6) p
              (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) z) =
            ec_ford(f,a1,a2,a3,a4,a6)
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:num`; `x:ecL`; `y:ecL`] FGB_MUL_SUBST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6)
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) z IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`; `p:(A#A)option`;
                 `ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y) z`]
    EC_FORD_TRANS) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:num`; `x:ecL`; `y:ecL`; `p:(A#A)option`; `z:ecL`]
    FGB_MUL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) p m`]
    EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ec_ftrans(f,a1,a2,a3,a4,a6)
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m) z IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ~(ec_ftrans(f,a1,a2,a3,a4,a6)
        (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m) z =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ftrans(f:A ring,a1,a2,a3,a4,a6)
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p m)`;
                   `z:ecL`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `NONE:(A#A)option`;
                 `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) p m`;
                 `z:ecL`] EC_FORD_TRANS) THEN
  ASM_REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 ec_add]);;

(* ------------------------------------------------------------------------- *)
(* The dual of a Velu isogeny is unramified.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A homomorphism l -> l' fixing constants commutes with evaluation of       *)
(* polynomials over f.                                                       *)
(* ------------------------------------------------------------------------- *)

let FGC_RATFUN_EVAL_IMAGE = prove
 (`!(f:A ring) (l:B ring) (l':C ring) iota iota' h w p.
        ring_homomorphism(poly_ring f (:1),l) iota /\
        ring_homomorphism(l,l') h /\ w IN ring_carrier l /\
        (!c. c IN ring_carrier f
             ==> h(iota(poly_const f c)) = iota'(poly_const f c)) /\
        p IN ring_carrier(poly_ring f (:1))
        ==> h(ratfun_eval f l iota p w) = ratfun_eval f l' iota' p (h w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(f,l) (\c. (iota:((1->num)->A)->B) (poly_const f c))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\c. (iota:((1->num)->A)->B) (poly_const f c)) = iota o poly_const f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (f:A ring) (:1)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:B->C) w IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[ratfun_eval] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `l':C ring`;
                 `\c. (iota:((1->num)->A)->B) (poly_const f c)`; `(:1)`;
                 `\v:1. (w:B)`; `h:B->C`; `p:(1->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
  ASM_SIMP_TAC[o_THM; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* For n <> 0 the x-coordinate of n xi is transcendental over f.             *)
(* ------------------------------------------------------------------------- *)

let FGC_GENERIC_POW_TRANSC = prove
 (`!f a1 a2 a3 a4 a6:A n xn yn p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) n = SOME(xn,yn) /\
        p IN ring_carrier(poly_ring f (:1)) /\
        ~(p = ring_0(poly_ring f (:1)))
        ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)) p xn =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`] DLE_GENERIC_POW_CURVE) THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_curve] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`] EC_GENERIC_POW_X) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`x:ecL`; `y:ecL`; `a:(1->num)->A`; `b:(1->num)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) THEN
  MATCH_MP_TAC RATFUN_EVAL_NONZERO THEN ASM_REWRITE_TAC[ratfun] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_coprime]) THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:(1->num)->A`; `b:(1->num)->A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `xn:ecL`;
                 `a:(1->num)->A`; `b:(1->num)->A`] RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; EXP_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The substitution F(E) -> l for a point (x,y) of E over a field l with x  *)
(* transcendental over f.                                                    *)
(* ------------------------------------------------------------------------- *)

let FGC_SUBST_EXISTS = prove
 (`!f a1 a2 a3 a4 a6:A (l:B ring) iota x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        field l /\ ring_homomorphism(poly_ring f (:1),l) iota /\
        ec_curve(l,iota(poly_const f a1),iota(poly_const f a2),
                 iota(poly_const f a3),iota(poly_const f a4),
                 iota(poly_const f a6)) (SOME(x,y)) /\
        (!p. p IN ring_carrier(poly_ring f (:1)) /\
             ~(p = ring_0(poly_ring f (:1)))
             ==> ~(ratfun_eval f l iota p x = ring_0 l))
        ==> ?th. ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),l) th /\
                 (!c. c IN ring_carrier f
                      ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                          iota(poly_const f c)) /\
                 th(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) = x /\
                 th(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:B`; `y:B`]
   ECFSUBST_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `th:ecL->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x:B`]
    RATFUN_EVAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(iota:((1->num)->A)->B) (poly_const f c) IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_CONST]; ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ec_fpoly] THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; POLY_CONST; POLY_0_1_IN_RING;
                 RING_MUL_LZERO; RING_ADD_RZERO];
    REWRITE_TAC[ec_X] THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; POLY_VAR_UNIV; POLY_0_1_IN_RING;
                 RING_MUL_LZERO; RING_ADD_RZERO];
    REWRITE_TAC[ec_Y] THEN
    ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER; POLY_0_1_IN_RING;
                 RING_MUL_LID; RING_ADD_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Small set lemmas.                                                         *)
(* ------------------------------------------------------------------------- *)

let FGC_COFINITE_PAIRS = prove
 (`!P Q. FINITE {(x:A,y:B) | P x y /\ ~Q x y}
         ==> ?s. FINITE s /\ !x y. P x y /\ ~((x,y) IN s) ==> Q x y`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `{(x:A,y:B) | P x y /\ ~Q x y}` THEN
  ASM_REWRITE_TAC[IN_ELIM_PAIR_THM] THEN MESON_TAC[]);;

let FGC_SOME_IN_IMAGE = prove
 (`!(s:A->bool) x. SOME x IN IMAGE SOME s <=> x IN s`,
  REWRITE_TAC[IN_IMAGE; option_INJ] THEN MESON_TAC[]);;

let FGC_FINITE_PREIMAGE = prove
 (`!(P:A->bool) (h:A->B) w.
        FINITE w /\ (!q. FINITE {p | P p /\ h p = q})
        ==> FINITE {p | P p /\ h p IN w}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\q. {p | (P:A->bool) p /\ (h:A->B) p = q}) w)` THEN
  ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* phi^* maps the point (u,v) of VELU_DUAL_RATIONAL to m xi, m = #G: the     *)
(* values agree at all but finitely many points.                             *)
(* ------------------------------------------------------------------------- *)

let FGC_PULL_DUAL_POINT = prove
 (`!f a1 a2 a3 a4 a6:A g xm ym u v.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) (CARD g) = SOME(xm,ym) /\
        u IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
        v IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
        FINITE {(x,y) | ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) (SOME(x,y)) /\
                        ~(ec_fdef(ec_velu(f,a1,a2,a3,a4,a6) g) (x,y)
                            (SOME(u,v)) /\
                          ec_fspec(ec_velu(f,a1,a2,a3,a4,a6) g) (x,y)
                            (SOME(u,v)) =
                          ec_velu_dual(f,a1,a2,a3,a4,a6) g (SOME(x,y)))}
        ==> ec_velu_pull(f,a1,a2,a3,a4,a6) g u = xm /\
            ec_velu_pull(f,a1,a2,a3,a4,a6) g v = ym`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `bd:A#A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")) o
   MATCH_MP FGC_COFINITE_PAIRS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `CARD(g:(A#A)option->bool)`] EC_FSPEC_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cd:A#A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd")) o
   MATCH_MP FGC_COFINITE_PAIRS) THEN
  ABBREV_TAC
   `b = (g:(A#A)option->bool) UNION IMAGE SOME (cd:A#A->bool) UNION
        {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
             ec_velu_map(f,a1,a2,a3,a4,a6) g p IN
             IMAGE SOME (bd:A#A->bool)}` THEN
  SUBGOAL_THEN `FINITE(b:(A#A)option->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    MATCH_MP_TAC FGC_FINITE_PREIMAGE THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    GEN_TAC THEN MATCH_MP_TAC VELU_MAP_FIBRE_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b:(A#A)option->bool`] WVA_AFFINE_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x0 y0. (x0,y0) IN
            {(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                     ~(SOME(x,y) IN b)}
            ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
                ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_velu_pull(f,a1,a2,a3,a4,a6) g u)
                  (ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) xm) /\
                ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) xm
                  (ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) xm) /\
                ec_fat(f,a1,a2,a3,a4,a6) (x0,y0)
                  (ec_velu_pull(f,a1,a2,a3,a4,a6) g v)
                  (ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) ym) /\
                ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) ym
                  (ec_fval(f,a1,a2,a3,a4,a6) (x0,y0) ym)`
  (LABEL_TAC "pt") THENL
   [REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(SOME(x0:A,y0:A) IN (b:(A#A)option->bool))` THEN
    EXPAND_TAC "b" THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; FGC_SOME_IN_IMAGE; DE_MORGAN_THM] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) =
      SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0)),
           ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[ec_velu_map]; ALL_TAC] THEN
    ABBREV_TAC `px = ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0))` THEN
    ABBREV_TAC `py = ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0:A,y0))` THEN
    SUBGOAL_THEN `~((px:A,py:A) IN (bd:A#A->bool))` ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) IN
          IMAGE SOME (bd:A#A->bool))` THEN
      ASM_REWRITE_TAC[FGC_SOME_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `SOME(x0:A,y0:A)`]
      VELU_MAP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ec_curve(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
               ec_velu_a6(f,a1,a2,a3,a4,a6) g) (SOME(px:A,py))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM ec_velu]; ALL_TAC] THEN
    USE_THEN "bd" (MP_TAC o SPECL [`px:A`; `py:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VELU_DUAL_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `SOME(x0:A,y0:A)` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "cd" (MP_TAC o SPECL [`x0:A`; `y0:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_velu; ec_fdef; ec_fspec] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `xm:ecL`] EC_FREG) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `ym:ecL`] EC_FREG) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                   `px:A`; `py:A`; `u:ecL`] EC_FREG) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                   `px:A`; `py:A`; `v:ecL`] EC_FREG) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `u:ecL`; `x0:A`; `y0:A`;
                   `px:A`; `py:A`;
                   `ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) xm`]
      VELU_PULL_VALUES) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `v:ecL`; `x0:A`; `y0:A`;
                   `px:A`; `py:A`;
                   `ec_fval(f:A ring,a1,a2,a3,a4,a6) (x0,y0) ym`]
      VELU_PULL_VALUES) THEN
    ASM_REWRITE_TAC[ec_velu] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g),
                      ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VELU_PULL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `CARD(g:(A#A)option->bool)`] DLE_GENERIC_POW_CURVE) THEN
  ASM_REWRITE_TAC[ec_fcurve; ec_curve] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g u`; `xm:ecL`;
                   `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                             ~(SOME(x,y) IN b)}`] WVA_FAT_EQ);
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g v`; `ym:ecL`;
                   `{(x,y) | ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                             ~(SOME(x,y) IN b)}`] WVA_FAT_EQ)] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [FIRST_ASSUM(MATCH_MP_TAC o
       MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o
       MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
     ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> USE_THEN "pt" (fun pt -> MP_TAC(MATCH_MP pt th))) THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dual of a Velu isogeny of degree prime to the characteristic has an  *)
(* order-preserving pullback th : F(E) -> F(E/G), the substitution for the  *)
(* point (u,v) of VELU_DUAL_RATIONAL: phi^* o th = [m]^* with m = #G, so    *)
(* ord_(phi P)(th z) = ord_P(phi^* th z) = ord_(mP)(z), and every point of  *)
(* E/G is phi(P) with phi-hat(phi P) = mP.                                  *)
(* ------------------------------------------------------------------------- *)

let VELU_DUAL_PULL = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ~(ring_char f divides CARD g)
        ==> ?th. ring_monomorphism
                   (ec_ffield(f,a1,a2,a3,a4,a6),
                    ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) th /\
                 (!c. c IN ring_carrier f
                      ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                          ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g)
                            (poly_const f c)) /\
                 (!q z. ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) q /\
                        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                        ~(z = ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))
                        ==> ec_ford(ec_velu(f,a1,a2,a3,a4,a6) g) q (th z) =
                            ec_ford(f,a1,a2,a3,a4,a6)
                              (ec_velu_dual(f,a1,a2,a3,a4,a6) g q) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(CARD(g:(A#A)option->bool) = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_char(f:A ring) divides CARD(g:(A#A)option->bool))` THEN
    ASM_REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The generic multiple m xi = SOME(xm,ym) and [m]^* = ec_fsubst. *)
  SUBGOAL_THEN
   `?xm ym. group_pow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
                      (ec_generic(f,a1,a2,a3,a4,a6))
                      (CARD(g:(A#A)option->bool)) = SOME(xm,ym)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `CARD(g:(A#A)option->bool)`] EC_GENERIC_POW_X) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[GSYM ec_velu] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `CARD(g:(A#A)option->bool)`; `xm:ecL`; `ym:ecL`]
    FGC_GENERIC_POW_TRANSC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "xmtr") THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `xm:ecL`; `ym:ecL`] EC_FSUBST) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `CARD(g:(A#A)option->bool)`] DLE_GENERIC_POW_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_generic; ec_map; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
  (* The point (u,v) of the dual over F(E/G); phi^* u = xm, phi^* v = ym. *)
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_DUAL_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:ecL` (X_CHOOSE_THEN `v:ecL`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `xm:ecL`; `ym:ecL`; `u:ecL`; `v:ecL`]
    FGC_PULL_DUAL_POINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g
      (ring_0(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g))) =
    ring_0(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* u is transcendental over f, so the substitution th exists. *)
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1)) /\
        ~(p = ring_0(poly_ring f (:1)))
        ==> ~(ratfun_eval f (ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g))
                (ec_fpoly(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)) p u =
              ring_0(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN
    USE_THEN "xmtr" (MP_TAC o SPEC `p:(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
      `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_fpoly(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`; `u:ecL`;
      `p:(1->num)->A`] FGC_RATFUN_EVAL_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `ec_fpoly(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `u:ecL`; `v:ecL`] FGC_SUBST_EXISTS) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `th:ecL->ecL` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (* phi^* o th = [m]^*. *)
  SUBGOAL_THEN
   `!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g (th z) =
            ec_fsubst(f,a1,a2,a3,a4,a6) (xm,ym) z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:ecL` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g o (th:ecL->ecL)`;
                   `ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (xm,ym)`]
      DLA_FFIELD_HOM_EQ) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[POLY_CONST] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RATFUN_EVAL_CONST THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  (* The orders. *)
  MAP_EVERY X_GEN_TAC [`q:(A#A)option`; `z:ecL`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `q:(A#A)option`]
    VELU_MAP_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_DUAL_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `p:(A#A)option` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(th:ecL->ecL) z IN
    ring_carrier(ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)) /\
    ~(th z = ring_0(ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                     `th:ecL->ecL`; `z:ecL`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `(th:ecL->ecL) z`]
    VELU_PULL_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g (th z) =
    ec_fsubst(f,a1,a2,a3,a4,a6) (xm,ym) z`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `CARD(g:(A#A)option->bool)`; `xm:ecL`; `ym:ecL`;
                 `p:(A#A)option`; `z:ecL`] EC_MUL_PULL_ORD) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables from functions with poles only at O.                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Coefficients of small polynomials, and independence in F(E).              *)
(* ------------------------------------------------------------------------- *)

let FGD_POLY_CUBIC_EQ_0 = prove
 (`!f c0 c1 c2 c3:A.
        c0 IN ring_carrier f /\ c1 IN ring_carrier f /\
        c2 IN ring_carrier f /\ c3 IN ring_carrier f /\
        ring_add (poly_ring f (:1))
         (ring_add (poly_ring f (:1))
           (ring_add (poly_ring f (:1)) (poly_const f c0)
             (ring_mul (poly_ring f (:1)) (poly_const f c1) (poly_var f one)))
           (ring_mul (poly_ring f (:1)) (poly_const f c2)
             (ring_pow (poly_ring f (:1)) (poly_var f one) 2)))
         (ring_mul (poly_ring f (:1)) (poly_const f c3)
           (ring_pow (poly_ring f (:1)) (poly_var f one) 3)) =
        poly_0 f
        ==> c0 = ring_0 f /\ c1 = ring_0 f /\ c2 = ring_0 f /\
            c3 = ring_0 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN STRIP_TAC THEN
  MAP_EVERY (fun n ->
    FIRST_ASSUM(MP_TAC o AP_TERM
      (mk_comb(`coeff:num->((1->num)->A)->A`,mk_small_numeral n)) o
      check (is_eq o concl))) [3;2;1;0] THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_LMUL; RING_POWERSERIES_VAR;
               RING_POWERSERIES_POW; COEFF_POLY_CONST; COEFF_POLY_VAR;
               COEFF_POLY_VARPOW; COEFF_POLY_0; ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_0; RING_1; RING_MUL; RING_ADD]);;

let FGD_POLY_LINEAR_EQ_0 = prove
 (`!f c0 c1:A.
        c0 IN ring_carrier f /\ c1 IN ring_carrier f /\
        ring_add (poly_ring f (:1)) (poly_const f c0)
          (ring_mul (poly_ring f (:1)) (poly_const f c1) (poly_var f one)) =
        poly_0 f
        ==> c0 = ring_0 f /\ c1 = ring_0 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN STRIP_TAC THEN
  MAP_EVERY (fun n ->
    FIRST_ASSUM(MP_TAC o AP_TERM
      (mk_comb(`coeff:num->((1->num)->A)->A`,mk_small_numeral n)) o
      check (is_eq o concl))) [1;0] THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_LMUL; RING_POWERSERIES_VAR;
               COEFF_POLY_CONST; COEFF_POLY_VAR; COEFF_POLY_0; ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_0; RING_1; RING_MUL; RING_ADD]);;

let FGD_FFIELD_INDEP = prove
 (`!f a1 a2 a3 a4 a6 c0 c1 c2 c3 d0 d1:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        c0 IN ring_carrier f /\ c1 IN ring_carrier f /\
        c2 IN ring_carrier f /\ c3 IN ring_carrier f /\
        d0 IN ring_carrier f /\ d1 IN ring_carrier f /\
        ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
           (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c0))
               (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c1))
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c2))
               (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) 2)))
           (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c3))
             (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) 3)))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
           (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d0))
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d1))
               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) =
        ring_0 (ec_ffield(f,a1,a2,a3,a4,a6))
        ==> c0 = ring_0 f /\ c1 = ring_0 f /\ c2 = ring_0 f /\
            c3 = ring_0 f /\ d0 = ring_0 f /\ d1 = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_const f c0 IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_const f c1 IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_const f c2 IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_const f c3 IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_const f d0 IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_const f d1 IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_var f one IN ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV]; ALL_TAC] THEN
  ABBREV_TAC
   `P = ring_add (poly_ring f (:1))
         (ring_add (poly_ring f (:1))
           (ring_add (poly_ring f (:1)) (poly_const f c0)
             (ring_mul (poly_ring f (:1)) (poly_const f c1) (poly_var f one)))
           (ring_mul (poly_ring f (:1)) (poly_const f c2)
             (ring_pow (poly_ring f (:1)) (poly_var f one) 2)))
         (ring_mul (poly_ring f (:1)) (poly_const f c3)
           (ring_pow (poly_ring (f:A ring) (:1)) (poly_var f one) 3))` THEN
  ABBREV_TAC
   `Q = ring_add (poly_ring f (:1)) (poly_const f d0)
          (ring_mul (poly_ring (f:A ring) (:1)) (poly_const f d1)
            (poly_var f one))` THEN
  SUBGOAL_THEN
   `(P:(1->num)->A) IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    (Q:(1->num)->A) IN ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:(1->num)->A) = poly_0 f /\ (Q:(1->num)->A) = poly_0 f`
  MP_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `c0:A`; `c1:A`; `c2:A`; `c3:A`]
      FGD_POLY_CUBIC_EQ_0) THEN
    MP_TAC(ISPECL [`f:A ring`; `d0:A`; `d1:A`] FGD_POLY_LINEAR_EQ_0) THEN
    ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(P:(1->num)->A,Q:(1->num)->A)`] EC_FEMBED_NONZERO) THEN
  ASM_SIMP_TAC[EC_COORDINATE_RING_CARRIER] THEN
  ASM_SIMP_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES; PAIR_EQ;
               POLY_RING_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  ASM_SIMP_TAC[EC_FEMBED_PAIR] THEN
  MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN
  FIRST_ASSUM((fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV hth))) o
    check (fun th ->
      rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  ASM_REWRITE_TAC[KPC_FPOLY_X]);;

(* ------------------------------------------------------------------------- *)
(* Expanding E2's equation at the point, over any ring receiving the         *)
(* constants.                                                                *)
(* ------------------------------------------------------------------------- *)

let FGD_COEFFS = prove
 (`!f (r:B ring) (h:A->B) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 al be ga de ep X Y.
        ring_homomorphism(f,r) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ga IN ring_carrier f /\
        de IN ring_carrier f /\ ep IN ring_carrier f /\
        ec_curve(r,h a1,h a2,h a3,h a4,h a6) (SOME(X,Y)) /\
        ec_curve(r,h b1,h b2,h b3,h b4,h b6)
          (SOME(ring_add r (ring_mul r (h al) X) (h be),
                ring_add r (ring_add r (ring_mul r (h ga) Y)
                                       (ring_mul r (h de) X))
                           (h ep)))
        ==> ring_add r
             (ring_add r
               (ring_add r
                 (ring_add r
                   (h(ring_add f
                       (ring_sub f
                         (ring_sub f
                           (ring_sub f
                             (ring_sub f
                               (ring_add f
                                 (ring_add f (ring_pow f ep 2)
                                   (ring_mul f b1 (ring_mul f be ep)))
                                 (ring_mul f b3 ep))
                               (ring_pow f be 3))
                             (ring_mul f b2 (ring_pow f be 2)))
                           (ring_mul f b4 be))
                         b6)
                       (ring_mul f (ring_pow f ga 2) a6)))
                   (ring_mul r
                     (h(ring_add f
                         (ring_sub f
                           (ring_sub f
                             (ring_sub f
                               (ring_add f
                                 (ring_add f
                                   (ring_mul f (ring_of_num f 2)
                                     (ring_mul f de ep))
                                   (ring_mul f b1
                                     (ring_add f (ring_mul f al ep)
                                                 (ring_mul f be de))))
                                 (ring_mul f b3 de))
                               (ring_mul f (ring_of_num f 3)
                                 (ring_mul f al (ring_pow f be 2))))
                             (ring_mul f (ring_of_num f 2)
                               (ring_mul f b2 (ring_mul f al be))))
                           (ring_mul f b4 al))
                         (ring_mul f (ring_pow f ga 2) a4)))
                     X))
                 (ring_mul r
                   (h(ring_add f
                       (ring_sub f
                         (ring_sub f
                           (ring_add f (ring_pow f de 2)
                             (ring_mul f b1 (ring_mul f al de)))
                           (ring_mul f (ring_of_num f 3)
                             (ring_mul f (ring_pow f al 2) be)))
                         (ring_mul f b2 (ring_pow f al 2)))
                       (ring_mul f (ring_pow f ga 2) a2)))
                   (ring_pow r X 2)))
               (ring_mul r
                 (h(ring_sub f (ring_pow f ga 2) (ring_pow f al 3)))
                 (ring_pow r X 3)))
             (ring_mul r
               (ring_add r
                 (h(ring_sub f
                     (ring_add f
                       (ring_add f
                         (ring_mul f (ring_of_num f 2) (ring_mul f ga ep))
                         (ring_mul f b1 (ring_mul f ga be)))
                       (ring_mul f b3 ga))
                     (ring_mul f (ring_pow f ga 2) a3)))
                 (ring_mul r
                   (h(ring_sub f
                       (ring_add f
                         (ring_mul f (ring_of_num f 2) (ring_mul f ga de))
                         (ring_mul f b1 (ring_mul f ga al)))
                       (ring_mul f (ring_pow f ga 2) a1)))
                   X))
               Y) =
            ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier r /\ h a2 IN ring_carrier r /\
    h a3 IN ring_carrier r /\ h a4 IN ring_carrier r /\
    h a6 IN ring_carrier r /\ h b1 IN ring_carrier r /\
    h b2 IN ring_carrier r /\ h b3 IN ring_carrier r /\
    h b4 IN ring_carrier r /\ h b6 IN ring_carrier r /\
    h al IN ring_carrier r /\ h be IN ring_carrier r /\
    h ga IN ring_carrier r /\ h de IN ring_carrier r /\
    h ep IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `f:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM((fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV hth))) o
    check (fun th -> rand(concl th) = `h:A->B`)) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coefficient equations give the change of variables.                   *)
(* ------------------------------------------------------------------------- *)

let FGD_UNIT_ROOT = prove
 (`!f al ga:A.
        field f /\ al IN ring_carrier f /\ ga IN ring_carrier f /\
        ~(al = ring_0 f) /\ ~(ga = ring_0 f) /\
        ring_pow f ga 2 = ring_pow f al 3
        ==> ?u. u IN ring_carrier f /\ ~(u = ring_0 f) /\
                ring_pow f u 2 = al /\ ring_pow f u 3 = ga`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `al:A`] FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `al:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv f (al:A)`,`w:A`) THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_mul f ga (w:A)` THEN
  SUBGOAL_THEN
   `ring_pow f (ring_mul f ga w) 2 = (al:A) /\
    ring_pow f (ring_mul f ga w) 3 = ga`
  STRIP_ASSUME_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_mul f ga (w:A)`; `3:num`]
    INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; ARITH_EQ]);;

let FGD_DIV_EQ = prove
 (`!f u x y z:A.
        field f /\ u IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\ z IN ring_carrier f /\
        ~(u = ring_0 f) /\ ~(y = ring_0 f) /\
        ring_mul f (ring_pow f u 6) (ring_sub f (ring_mul f z y) x) =
        ring_0 f
        ==> ring_div f x y = z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_pow f (u:A) 6`;
                 `ring_sub f (ring_mul f z y) (x:A)`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_SUB; RING_MUL;
               INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ; RING_SUB_EQ_0]);;

let FGD_COV_FROM_COEFFS = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 al be ga de ep:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ga IN ring_carrier f /\
        de IN ring_carrier f /\ ep IN ring_carrier f /\
        ~(al = ring_0 f) /\ ~(ga = ring_0 f)
        ==> ring_add f
             (ring_sub f
               (ring_sub f
                 (ring_sub f
                   (ring_sub f
                     (ring_add f
                       (ring_add f (ring_pow f ep 2)
                         (ring_mul f b1 (ring_mul f be ep)))
                       (ring_mul f b3 ep))
                     (ring_pow f be 3))
                   (ring_mul f b2 (ring_pow f be 2)))
                 (ring_mul f b4 be))
               b6)
             (ring_mul f (ring_pow f ga 2) a6) = ring_0 f /\
            ring_add f
             (ring_sub f
               (ring_sub f
                 (ring_sub f
                   (ring_add f
                     (ring_add f
                       (ring_mul f (ring_of_num f 2) (ring_mul f de ep))
                       (ring_mul f b1
                         (ring_add f (ring_mul f al ep) (ring_mul f be de))))
                     (ring_mul f b3 de))
                   (ring_mul f (ring_of_num f 3)
                     (ring_mul f al (ring_pow f be 2))))
                 (ring_mul f (ring_of_num f 2)
                   (ring_mul f b2 (ring_mul f al be))))
               (ring_mul f b4 al))
             (ring_mul f (ring_pow f ga 2) a4) = ring_0 f /\
            ring_add f
             (ring_sub f
               (ring_sub f
                 (ring_add f (ring_pow f de 2)
                   (ring_mul f b1 (ring_mul f al de)))
                 (ring_mul f (ring_of_num f 3)
                   (ring_mul f (ring_pow f al 2) be)))
               (ring_mul f b2 (ring_pow f al 2)))
             (ring_mul f (ring_pow f ga 2) a2) = ring_0 f /\
            ring_sub f (ring_pow f ga 2) (ring_pow f al 3) = ring_0 f /\
            ring_sub f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 2) (ring_mul f ga ep))
                 (ring_mul f b1 (ring_mul f ga be)))
               (ring_mul f b3 ga))
             (ring_mul f (ring_pow f ga 2) a3) = ring_0 f /\
            ring_sub f
             (ring_add f
               (ring_mul f (ring_of_num f 2) (ring_mul f ga de))
               (ring_mul f b1 (ring_mul f ga al)))
             (ring_mul f (ring_pow f ga 2) a1) = ring_0 f
            ==> ?u s. u IN ring_carrier f /\ ~(u = ring_0 f) /\
                      s IN ring_carrier f /\
                      ring_pow f u 2 = al /\ ring_pow f u 3 = ga /\
                      ring_mul f s (ring_pow f u 2) = de /\
                      ec_cov(f,b1,b2,b3,b4,b6) (u,be,s,ep) =
                      (f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(fun th -> EVERY
   (map2 LABEL_TAC ["c0"; "c1"; "c2"; "c3"; "d0"; "d1"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`f:A ring`; `al:A`; `ga:A`] FGD_UNIT_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REMOVE_THEN "c3" MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW];
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `?s. s IN ring_carrier f /\ ring_mul f s (ring_pow f u 2) = (de:A)`
  (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_div f de (al:A)` THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_RMUL];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:A`; `s:A`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> is_eq(concl th) && rhs(concl th) = v)))
   [`de:A`; `ga:A`; `al:A`] THEN
  REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  (let tac l =
     MATCH_MP_TAC FGD_DIV_EQ THEN EXISTS_TAC `u:A` THEN
     ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                  ARITH_EQ; RING_POW] THEN
     REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
     REMOVE_THEN l MP_TAC THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
     RING_TAC in
   REPEAT CONJ_TAC THENL (map tac ["d1"; "c2"; "d0"; "c1"; "c0"])));;

(* ------------------------------------------------------------------------- *)
(* The main result.                                                          *)
(* ------------------------------------------------------------------------- *)

let EC_FFIELD_COV = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A al be ga de ep.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ga IN ring_carrier f /\
        de IN ring_carrier f /\ ep IN ring_carrier f /\
        ~(al = ring_0 f) /\ ~(ga = ring_0 f) /\
        ec_curve(ec_ffield(f,a1,a2,a3,a4,a6),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b1),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b2),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b3),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b4),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f b6))
          (SOME(ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al))
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be)),
                ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ga))
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                     (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f de))
                        (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ep))))
        ==> ?u s. u IN ring_carrier f /\ ~(u = ring_0 f) /\
                  s IN ring_carrier f /\
                  ring_pow f u 2 = al /\ ring_pow f u 3 = ga /\
                  ring_mul f s (ring_pow f u 2) = de /\
                  ec_cov(f,b1,b2,b3,b4,b6) (u,be,s,ep) = (f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FPOLY_CONST_HOM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] FGD_COV_FROM_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FGD_FFIELD_INDEP THEN
  MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\c:A. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
    `al:A`; `be:A`; `ga:A`; `de:A`; `ep:A`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`] FGD_COEFFS)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Isogenies are determined by their kernels.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Linear polynomials, a fixed-point lemma in a field, factoring a ring      *)
(* homomorphism through a monomorphism, and nonconstancy of x and y.         *)
(* ------------------------------------------------------------------------- *)

let FGE_POLY_LINEAR = prove
 (`!f u:(1->num)->A.
        u IN ring_carrier(poly_ring f (:1)) /\ poly_deg f u <= 1
        ==> u = ring_add (poly_ring f (:1))
                  (ring_mul (poly_ring f (:1))
                     (poly_const f (coeff 1 u)) (poly_var f one))
                  (poly_const f (coeff 0 u))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ONCE_REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
  SUBGOAL_THEN `ring_powerseries f (u:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL; ring_polynomial]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries f (poly_const f (coeff 1 (u:(1->num)->A)):
                        (1->num)->A)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL; ring_polynomial; POLY_CONST;
                  COEFF_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_CONST; COEFF_POLY_MUL_VAR] THEN
  SUBGOAL_THEN
   `coeff 0 (u:(1->num)->A) IN ring_carrier f /\
    coeff 1 u IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[COEFF_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `d = 0` THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_0] THEN
  ASM_CASES_TAC `d = 1` THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; RING_0; ARITH] THEN
  SUBGOAL_THEN `~(d - 1 = 0) /\ poly_deg f (u:(1->num)->A) < d`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
  MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[RING_POLYNOMIAL]);;

let FGE_FPOLY_LINEAR = prove
 (`!f a1 a2 a3 a4 a6 u:(1->num)->A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier(poly_ring f (:1)) /\ poly_deg f u <= 1
        ==> ec_fpoly(f,a1,a2,a3,a4,a6) u =
            ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (coeff 1 u)))
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (coeff 0 u)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `u:(1->num)->A`] FGE_POLY_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    last o CONJUNCTS) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_const f (coeff 0 (u:(1->num)->A)) IN
    ring_carrier(poly_ring f (:1)) /\
    poly_const f (coeff 1 (u:(1->num)->A)) IN
    ring_carrier(poly_ring f (:1)) /\
    poly_var f one IN ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[POLY_CONST; POLY_VAR_UNIV] THEN
    ASM_SMT_TAC[COEFF_IN_CARRIER; RING_POLYNOMIAL; ring_polynomial];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL;
    MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  REWRITE_TAC[ec_fpoly; ec_X]);;

(* If kappa(c) w - 1 = kappa(d) (w - 1) for a nonconstant w (kappa the       *)
(* embedding of the constants), then kappa(c) w = w, i.e. kappa(c) = 1.      *)

let FGE_FIELD_FIX = prove
 (`!(f:A ring) (l:B ring) kappa w c d.
        field f /\ field l /\ ring_monomorphism(f,l) kappa /\
        w IN ring_carrier l /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        (!e. e IN ring_carrier f ==> ~(w = kappa e)) /\
        ring_sub l (ring_mul l (kappa c) w) (ring_1 l) =
        ring_mul l (kappa d) (ring_sub l w (ring_1 l))
        ==> ring_mul l (kappa c) w = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 6 DISCH_TAC THEN DISCH_THEN(LABEL_TAC "nc") THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(kappa:A->B) c IN ring_carrier l /\ kappa d IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `c:A = d` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(kappa:A->B) d = ring_1 l` SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_sub l (ring_mul l ((kappa:A->B) d) w) (ring_1 l) =
        ring_mul l (kappa d) (ring_sub l w (ring_1 l))` THEN
      RING_TAC;
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((kappa:A->B) c = kappa d)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
  REMOVE_THEN "nc" (MP_TAC o SPEC
   `ring_mul f (ring_sub f (ring_1 f) d) (ring_inv f (ring_sub f c d)):A`) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `kappa:A->B`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; RING_INV;
    MATCH_MP RING_HOMOMORPHISM_MUL th; MATCH_MP RING_HOMOMORPHISM_SUB th;
    MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  SUBGOAL_THEN
   `ring_sub l ((kappa:A->B) c) (kappa d) IN ring_carrier l /\
    ~(ring_sub l ((kappa:A->B) c) (kappa d) = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_sub l ((kappa:A->B) c) (kappa d)`]
    FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`l:B ring`; `ring_sub l ((kappa:A->B) c) (kappa d)`]
    RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv l (ring_sub l ((kappa:A->B) c) (kappa d))`, `v:B`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* A map la with pl o la = th, pl a monomorphism and th a homomorphism, is   *)
(* a homomorphism (a monomorphism if th is one).                             *)

let FGE_RING_HOM_FACTOR = prove
 (`!r r1 r2 (th:A->C) (pl:B->C) (la:A->B).
        ring_homomorphism(r,r1) th /\ ring_monomorphism(r2,r1) pl /\
        (!z. z IN ring_carrier r
             ==> la z IN ring_carrier r2 /\ pl(la z) = th z)
        ==> ring_homomorphism(r,r2) la /\
            (ring_monomorphism(r,r1) th ==> ring_monomorphism(r,r2) la)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[ring_monomorphism] THEN ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1; RING_ADD; RING_MUL]);;

let FGE_XY_NONCONST = prove
 (`!f a1 a2 a3 a4 a6:A c.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ c IN ring_carrier f
        ==> ~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
              ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
            ~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) =
              ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) =
                ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_const f c)`
  SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_const]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6)`]
    (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_INJECTIVE_EQ)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[ec_X; ec_Y; ec_const; PAIR_EQ] THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `coeff 1:((1->num)->A)->A`);
    DISCH_THEN(MP_TAC o AP_TERM `coeff 0:((1->num)->A)->A` o CONJUNCT2)] THEN
  REWRITE_TAC[COEFF_POLY_VAR; COEFF_POLY_CONST; COEFF_POLY_1; COEFF_POLY_0;
              ARITH] THEN
  ASM_SMT_TAC[FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Functions th z are invariant under translation by the kernel of psi.      *)
(* ------------------------------------------------------------------------- *)

let FGE_KERNEL_INVARIANT = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A psi th k z.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                           ec_group(f,b1,b2,b3,b4,b6)) psi /\
        ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        (!p z. ec_curve(f,a1,a2,a3,a4,a6) p /\
               z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
               ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
               ==> ec_ford(f,a1,a2,a3,a4,a6) p (th z) =
                   ec_ford(f,b1,b2,b3,b4,b6) (psi p) z) /\
        ec_curve(f,a1,a2,a3,a4,a6) k /\ psi k = NONE /\
        z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6))
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) k (th z) = th z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `k:(A#A)option`] EC_FTRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!p. ec_curve(f,a1,a2,a3,a4,a6) p
        ==> (psi:(A#A)option->(A#A)option)
              (ec_add(f,a1,a2,a3,a4,a6) p k) = psi p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GROUP) THEN
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`p:(A#A)option`; `k:(A#A)option`] o
      MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[ec_add];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
        ~(w = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
        ==> ?c. c IN ring_carrier f /\ ~(c = ring_0 f) /\
                ec_ftrans(f,a1,a2,a3,a4,a6) k ((th:ecL->ecL) w) =
                ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) (th w)`
  (LABEL_TAC "eqc") THENL
   [X_GEN_TAC `w:ecL` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`th:ecL->ecL`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `w:ecL`]
      WVF_MONO_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_ftrans(f:A ring,a1,a2,a3,a4,a6) k`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `(th:ecL->ecL) w`]
      WVF_MONO_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_FORD_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`; `k:(A#A)option`; `(th:ecL->ecL) w`]
      EC_FORD_TRANS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[EC_CURVE_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
        (!e. e IN ring_carrier f
             ==> ~(w = ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f e)))
        ==> ec_ftrans(f,a1,a2,a3,a4,a6) k ((th:ecL->ecL) w) = th w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:ecL` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nc")) THEN
    SUBGOAL_THEN
     `ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f (ring_0 f)) =
      ring_0(ec_ffield(f:A ring,b1,b2,b3,b4,b6)) /\
      ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f (ring_1 f)) =
      ring_1(ec_ffield(f:A ring,b1,b2,b3,b4,b6))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
         `\c. ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f c)`]
         RING_HOMOMORPHISM_0) THEN
      MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
         `\c. ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f c)`]
         RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(w = ring_0(ec_ffield(f:A ring,b1,b2,b3,b4,b6))) /\
      ~(w = ring_1(ec_ffield(f:A ring,b1,b2,b3,b4,b6)))`
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "nc" (fun th ->
        MP_TAC(SPEC `ring_0 f:A` th) THEN MP_TAC(SPEC `ring_1 f:A` th)) THEN
      ASM_SIMP_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (ec_ffield(f,b1,b2,b3,b4,b6)) w
        (ring_1(ec_ffield(f,b1,b2,b3,b4,b6))) IN
      ring_carrier(ec_ffield(f:A ring,b1,b2,b3,b4,b6)) /\
      ~(ring_sub (ec_ffield(f,b1,b2,b3,b4,b6)) w
          (ring_1(ec_ffield(f,b1,b2,b3,b4,b6))) =
        ring_0(ec_ffield(f:A ring,b1,b2,b3,b4,b6)))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0]; ALL_TAC] THEN
    USE_THEN "eqc" (MP_TAC o SPEC `w:ecL`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "eqc" (MP_TAC o SPEC
     `ring_sub (ec_ffield(f,b1,b2,b3,b4,b6)) w
        (ring_1(ec_ffield(f:A ring,b1,b2,b3,b4,b6)))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`th:ecL->ecL`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `w:ecL`]
      WVF_MONO_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `th(ring_sub (ec_ffield(f,b1,b2,b3,b4,b6)) w
          (ring_1(ec_ffield(f,b1,b2,b3,b4,b6)))) =
      ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) ((th:ecL->ecL) w)
        (ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `th:ecL->ecL`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `th:ecL->ecL`]
        RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_ftrans(f,a1,a2,a3,a4,a6) k
        (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6)) ((th:ecL->ecL) w)
           (ring_1(ec_ffield(f,a1,a2,a3,a4,a6)))) =
      ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
        (ec_ftrans(f,a1,a2,a3,a4,a6) k (th w))
        (ring_1(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) k`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) k`]
        RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_1];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                   `(th:ecL->ecL) w`; `c:A`; `d:A`] FGE_FIELD_FIX) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `e:A` THEN DISCH_TAC THEN
      REMOVE_THEN "nc" (MP_TAC o SPEC `e:A`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `th:ecL->ecL`;
                     `w:ecL`;
                     `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f e)`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC
       `ec_ftrans(f,a1,a2,a3,a4,a6) k
          ((th:ecL->ecL) (ring_sub (ec_ffield(f,b1,b2,b3,b4,b6)) w
              (ring_1(ec_ffield(f,b1,b2,b3,b4,b6))))) =
        ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f d))
          (th(ring_sub (ec_ffield(f,b1,b2,b3,b4,b6)) w
               (ring_1(ec_ffield(f:A ring,b1,b2,b3,b4,b6)))))` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ftrans(f:A ring,a1,a2,a3,a4,a6) k o (th:ecL->ecL)`;
                 `th:ecL->ecL`; `z:ecL`] DLA_FFIELD_HOM_EQ) THEN
  ASM_SIMP_TAC[o_THM; RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    FGE_XY_NONCONST) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_SIMP_TAC[EC_FEMBED_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* th factors through the pullback along phi_K, K the kernel of psi.         *)
(* ------------------------------------------------------------------------- *)

let FGE_PULL_FACTOR = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A psi th g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                           ec_group(f,b1,b2,b3,b4,b6)) psi /\
        (!p. p IN g <=> ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = NONE) /\
        FINITE g /\
        ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        (!p z. ec_curve(f,a1,a2,a3,a4,a6) p /\
               z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
               ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
               ==> ec_ford(f,a1,a2,a3,a4,a6) p (th z) =
                   ec_ford(f,b1,b2,b3,b4,b6) (psi p) z)
        ==> g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
            ?la. ring_monomorphism
                   (ec_ffield(f,b1,b2,b3,b4,b6),
                    ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) la /\
                 (!c. c IN ring_carrier f
                      ==> la(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                          ec_fpoly(ec_velu(f,a1,a2,a3,a4,a6) g)
                            (poly_const f c)) /\
                 (!p z. ec_curve(f,a1,a2,a3,a4,a6) p /\
                        z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
                        ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
                        ==> ec_ford(ec_velu(f,a1,a2,a3,a4,a6) g)
                              (ec_velu_map(f,a1,a2,a3,a4,a6) g p) (la z) =
                            ec_ford(f,b1,b2,b3,b4,b6) (psi p) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(g:(A#A)option->bool) subgroup_of ec_group(f,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_group(f:A ring,b1,b2,b3,b4,b6)`;
                   `psi:(A#A)option->(A#A)option`] SUBGROUP_GROUP_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EC_FORD_HOM_CARRIER o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6))
        ==> ?h. h IN ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
                ec_velu_pull(f,a1,a2,a3,a4,a6) g h = (th:ecL->ecL) z`
  MP_TAC THENL
   [X_GEN_TAC `z:ecL` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `(th:ecL->ecL) z`]
      VELU_INVARIANT_FIELD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    X_GEN_TAC `q:(A#A)option` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC FGE_KERNEL_INVARIANT THEN
    MAP_EVERY EXISTS_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                          `psi:(A#A)option->(A#A)option`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `la:ecL->ecL` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `la:ecL->ecL` THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                 `th:ecL->ecL`; `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`;
                 `la:ecL->ecL`] FGE_RING_HOM_FACTOR) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] DLC_VELU_FFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g`;
                   `(la:ecL->ecL)
                      (ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f c))`;
                   `ec_fpoly(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)
                      (poly_const f c)`]
      RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `z:ecL`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`la:ecL->ecL`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`; `z:ecL`]
    WVF_MONO_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `(la:ecL->ecL) z`]
    VELU_PULL_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Basic facts on x and y, and functions with poles of orders 2 and 3 at O   *)
(* only (L(2O) = <1,x>, L(3O) = <1,x,y>).                                    *)
(* ------------------------------------------------------------------------- *)

let FGE_RING_REARRANGE = prove
 (`!r a b c d e:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        d IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_add r (ring_add r (ring_mul r a b) c) (ring_mul r d e) =
            ring_add r (ring_add r (ring_mul r d e) (ring_mul r a b)) c`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let FGE_XY_FACTS = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) =
              ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) = --(&2) /\
            ec_ford(f,a1,a2,a3,a4,a6) NONE
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) = --(&3) /\
            (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
                 ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) /\
                     &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) /\
            (!c. c IN ring_carrier f
                 ==> ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                       ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
                     ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ~(ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                       ring_0(ec_ffield(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COORDINATE_RING_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    FGE_XY_NONCONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
         `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`]
         RING_HOMOMORPHISM_0) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6))) /\
    ~(ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_X f:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_Y f:((1->num)->A)#((1->num)->A)`] EC_FEMBED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_SIMP_TAC[EC_FORD_GENERIC_NONE; RING_SUB; RING_SUB_EQ_0] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_FORD_EMBED_POS THEN
  ASM_REWRITE_TAC[]);;

let FGE_POLE_FORMS = prove
 (`!f a1 a2 a3 a4 a6:A X Y.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        X IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        Y IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
        ~(X = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        ~(Y = ring_0(ec_ffield(f,a1,a2,a3,a4,a6))) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
             ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p X /\
                 &0 <= ec_ford(f,a1,a2,a3,a4,a6) p Y) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE X = --(&2) /\
        ec_ford(f,a1,a2,a3,a4,a6) NONE Y = --(&3)
        ==> ?al be ga de ep.
              al IN ring_carrier f /\ be IN ring_carrier f /\
              ga IN ring_carrier f /\ de IN ring_carrier f /\
              ep IN ring_carrier f /\ ~(al = ring_0 f) /\ ~(ga = ring_0 f) /\
              X = ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al))
                       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be)) /\
              Y = ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ga))
                          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f de))
                          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ep))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `X:ecL`; `2`] EC_FORD_POLE_O_BASIS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[INT_LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:(1->num)->A`
   (X_CHOOSE_THEN `v1:(1->num)->A` MP_TAC)) THEN
  REWRITE_TAC[ARITH_RULE `~(2 * n + 3 <= 2)`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ec_fpoly]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u1:(1->num)->A`] EC_FPOLY_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u1:(1->num)->A`] EC_FORD_FPOLY_NONE) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES; INT_EQ_NEG2; INT_OF_NUM_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `poly_deg f (u1:(1->num)->A) = 1` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Y:ecL`; `3`] EC_FORD_POLE_O_BASIS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[INT_LE_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:(1->num)->A`
   (X_CHOOSE_THEN `v2:(1->num)->A`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(v2:(1->num)->A = poly_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM ec_fpoly]) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> lhs(concl th) = `Y:ecL`)) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u2:(1->num)->A`] EC_FPOLY_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th])) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u2:(1->num)->A`] EC_FORD_FPOLY_NONE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_EQ_NEG2; INT_OF_NUM_EQ] THEN
    DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN REWRITE_TAC[EVEN_MULT; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg f (v2:(1->num)->A) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[ARITH_RULE `2 * n + 3 <= 3 ==> n = 0`]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `v2:(1->num)->A`] POLY_DEG_EQ_0) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `ga:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[POLY_CONST_EQ_0]) THEN
  REWRITE_TAC[GSYM ec_fpoly] THEN
  MAP_EVERY EXISTS_TAC
   [`coeff 1 (u1:(1->num)->A)`; `coeff 0 (u1:(1->num)->A)`; `ga:A`;
    `coeff 1 (u2:(1->num)->A)`; `coeff 0 (u2:(1->num)->A)`] THEN
  ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL] THEN
  MP_TAC(ISPECL [`f:A ring`; `u1:(1->num)->A`] POLY_TOP_NONZERO) THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FGE_FPOLY_LINEAR THEN ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u2:(1->num)->A`; `poly_const f (ga:A):(1->num)->A`]
    EC_FEMBED_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u2:(1->num)->A`] FGE_FPOLY_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    FGE_XY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FGE_RING_REARRANGE THEN
  ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]);;

(* ------------------------------------------------------------------------- *)
(* An embedding F(E') -> F(E) fixing constants and matching orders along a   *)
(* point correspondence comes from a change of variables.                    *)
(* ------------------------------------------------------------------------- *)

let FGE_COV_POINT_EQ = prove
 (`!f u r s t x y xp yp:A.
        field f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        xp IN ring_carrier f /\ yp IN ring_carrier f /\
        x = ring_add f (ring_mul f (ring_pow f u 2) xp) r /\
        y = ring_add f
             (ring_add f (ring_mul f (ring_pow f u 3) yp)
                         (ring_mul f (ring_mul f s (ring_pow f u 2)) xp)) t
        ==> ec_cov_point f (u,r,s,t) (SOME(x,y)) = SOME(xp,yp)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `SOME(x:A,y) = ec_uncov_point f (u,r,s,t) (SOME(xp,yp))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ec_uncov_point; option_INJ; PAIR_EQ] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    ASM_SIMP_TAC[EC_COV_UNCOV]]);;

(* If la preserves orders between p and q and z vanishes at q, then la z     *)
(* vanishes at p.                                                            *)

let FGE_PQ_ZERO = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A la x0 y0 q z d.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) la /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        (!z. z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
             ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
             ==> ec_ford(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) (la z) =
                 ec_ford(f,b1,b2,b3,b4,b6) q z) /\
        z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
        ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6))) /\
        &0 < ec_ford(f,b1,b2,b3,b4,b6) q z /\
        ec_fat(f,a1,a2,a3,a4,a6) (x0,y0) (la z) d
        ==> d = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`la:ecL->ecL`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `z:ecL`]
    WVF_MONO_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `(la:ecL->ecL) z`; `d:A`] EC_FAT_FORD) THEN
  ASM_SIMP_TAC[]);;

let FGE_ORD_COV = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A la.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) la /\
        (!c. c IN ring_carrier f
             ==> la(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        (!p. ec_curve(f,a1,a2,a3,a4,a6) p
             ==> ?q. ec_curve(f,b1,b2,b3,b4,b6) q /\
                     (q = NONE <=> p = NONE) /\
                     !z. z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
                         ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
                         ==> ec_ford(f,a1,a2,a3,a4,a6) p (la z) =
                             ec_ford(f,b1,b2,b3,b4,b6) q z)
        ==> ?u r s t.
              (u,r,s,t) IN ec_covs f /\
              ec_cov(f,b1,b2,b3,b4,b6) (u,r,s,t) = (f,a1,a2,a3,a4,a6) /\
              !p q. ec_curve(f,a1,a2,a3,a4,a6) p /\
                    ec_curve(f,b1,b2,b3,b4,b6) q /\
                    (q = NONE <=> p = NONE) /\
                    (!z. z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
                         ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
                         ==> ec_ford(f,a1,a2,a3,a4,a6) p (la z) =
                             ec_ford(f,b1,b2,b3,b4,b6) q z)
                    ==> ec_cov_point f (u,r,s,t) q = p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    LABEL_TAC "corr" (last(CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    FGE_XY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    FGE_XY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`la:ecL->ecL`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fembed(f:A ring,b1,b2,b3,b4,b6) (ec_X f)`]
    WVF_MONO_NONZERO) THEN
  MP_TAC(ISPECL [`la:ecL->ecL`; `ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                 `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fembed(f:A ring,b1,b2,b3,b4,b6) (ec_Y f)`]
    WVF_MONO_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!p. ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE)
         ==> &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                     ((la:ecL->ecL) (ec_fembed(f,b1,b2,b3,b4,b6) (ec_X f))) /\
             &0 <= ec_ford(f,a1,a2,a3,a4,a6) p
                     (la (ec_fembed(f,b1,b2,b3,b4,b6) (ec_Y f)))) /\
    ec_ford(f,a1,a2,a3,a4,a6) NONE
      ((la:ecL->ecL) (ec_fembed(f,b1,b2,b3,b4,b6) (ec_X f))) = --(&2) /\
    ec_ford(f:A ring,a1,a2,a3,a4,a6) NONE
      (la (ec_fembed(f,b1,b2,b3,b4,b6) (ec_Y f))) = --(&3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
      USE_THEN "corr" (MP_TAC o SPEC `p:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:(A#A)option`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
      ASM_SIMP_TAC[];
      USE_THEN "corr" (MP_TAC o SPEC `NONE:(A#A)option`) THEN
      ANTS_TAC THENL [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:(A#A)option`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `q:(A#A)option = NONE` SUBST_ALL_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(la:ecL->ecL) (ec_fembed(f:A ring,b1,b2,b3,b4,b6) (ec_X f))`;
                 `(la:ecL->ecL) (ec_fembed(f:A ring,b1,b2,b3,b4,b6) (ec_Y f))`]
    FGE_POLE_FORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` (X_CHOOSE_THEN `be:A` (X_CHOOSE_THEN `ga:A`
   (X_CHOOSE_THEN `de:A` (X_CHOOSE_THEN `ep:A` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `al:A`; `be:A`; `ga:A`; `de:A`; `ep:A`] EC_FFIELD_COV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                   `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `la:ecL->ecL`;
                   `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b1)`;
                   `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b2)`;
                   `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b3)`;
                   `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b4)`;
                   `ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f b6)`;
                   `SOME(ec_fembed(f:A ring,b1,b2,b3,b4,b6) (ec_X f),
                         ec_fembed(f:A ring,b1,b2,b3,b4,b6) (ec_Y f))`]
      EC_CURVE_MAP) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; EC_GENERIC_POINT] THEN
    REWRITE_TAC[ec_map] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`u:A`; `be:A`; `s:A`; `ep:A`] THEN
  ASM_REWRITE_TAC[IN_EC_COVS] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              CONJUNCT1 ec_cov_point] THEN
  MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`; `xq:A`; `yq:A`] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "pq") THEN
  SUBGOAL_THEN
   `(xp:A) IN ring_carrier f /\ (yp:A) IN ring_carrier f /\
    (xq:A) IN ring_carrier f /\ (yq:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add f (ring_mul f al xp) be = (xq:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `xq:A`; `yq:A`] EC_FORD_XMINUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(la:ecL->ecL)
        (ring_sub (ec_ffield(f,b1,b2,b3,b4,b6))
           (ec_fembed(f,b1,b2,b3,b4,b6) (ec_X f))
           (ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f xq))) =
      ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
        (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
           (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f al))
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f be)))
        (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f xq))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `la:ecL->ecL`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_add f (ring_mul f al xp) be:A`; `xq:A`]
      RING_SUB_EQ_0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `la:ecL->ecL`;
                   `xp:A`; `yp:A`; `SOME(xq:A,yq:A)`;
                   `ring_sub (ec_ffield(f,b1,b2,b3,b4,b6))
                      (ec_fembed(f,b1,b2,b3,b4,b6) (ec_X f))
                      (ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f xq))`;
                   `ring_sub f (ring_add f (ring_mul f al xp) be) xq:A`]
      FGE_PQ_ZERO) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [COND_CASES_TAC THEN INT_ARITH_TAC; EC_FAT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f (ring_add f (ring_mul f ga yp) (ring_mul f de xp)) ep = (yq:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `xq:A`; `yq:A`] EC_FORD_YMINUS) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(la:ecL->ecL)
        (ring_sub (ec_ffield(f,b1,b2,b3,b4,b6))
           (ec_fembed(f,b1,b2,b3,b4,b6) (ec_Y f))
           (ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f yq))) =
      ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
        (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
          (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ga))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
             (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f de))
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f ep)))
        (ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f yq))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_ffield(f:A ring,b1,b2,b3,b4,b6)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `la:ecL->ecL`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`;
      `ring_add f (ring_add f (ring_mul f ga yp) (ring_mul f de xp)) ep:A`;
      `yq:A`] RING_SUB_EQ_0) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `la:ecL->ecL`;
                   `xp:A`; `yp:A`; `SOME(xq:A,yq:A)`;
                   `ring_sub (ec_ffield(f,b1,b2,b3,b4,b6))
                      (ec_fembed(f,b1,b2,b3,b4,b6) (ec_Y f))
                      (ec_fpoly(f:A ring,b1,b2,b3,b4,b6) (poly_const f yq))`;
                   `ring_sub f (ring_add f
                      (ring_add f (ring_mul f ga yp) (ring_mul f de xp)) ep)
                      yq:A`]
      FGE_PQ_ZERO) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN EC_FAT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FGE_COV_POINT_EQ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel determines the isogeny: a surjective homomorphism psi with     *)
(* finite kernel K and an order-preserving pullback th is a change of        *)
(* variables composed with phi_K.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_ISOGENY_FACTOR = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A psi th.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                           ec_group(f,b1,b2,b3,b4,b6)) psi /\
        (!q. ec_curve(f,b1,b2,b3,b4,b6) q
             ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = q) /\
        FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = NONE} /\
        ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        (!p z. ec_curve(f,a1,a2,a3,a4,a6) p /\
               z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
               ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
               ==> ec_ford(f,a1,a2,a3,a4,a6) p (th z) =
                   ec_ford(f,b1,b2,b3,b4,b6) (psi p) z)
        ==> ?u r s t.
              (u,r,s,t) IN ec_covs f /\
              ec_cov(f,b1,b2,b3,b4,b6) (u,r,s,t) =
              ec_velu(f,a1,a2,a3,a4,a6)
                {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = NONE} /\
              !p. ec_curve(f,a1,a2,a3,a4,a6) p
                  ==> ec_cov_point f (u,r,s,t) (psi p) =
                      ec_velu_map(f,a1,a2,a3,a4,a6)
                        {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = NONE} p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `g = {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
             (psi:(A#A)option->(A#A)option) p = NONE}` THEN
  SUBGOAL_THEN
   `!p. p IN g <=> ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
                   (psi:(A#A)option->(A#A)option) p = NONE`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. ec_curve(f:A ring,a1,a2,a3,a4,a6) p
        ==> ec_curve(f,b1,b2,b3,b4,b6) ((psi:(A#A)option->(A#A)option) p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    UNDISCH_TAC
     `group_homomorphism(ec_group(f:A ring,a1,a2,a3,a4,a6),
                         ec_group(f,b1,b2,b3,b4,b6))
                        (psi:(A#A)option->(A#A)option)` THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `psi:(A#A)option->(A#A)option`; `th:ecL->ecL`;
                 `g:(A#A)option->bool`] FGE_PULL_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `la:ecL->ecL` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `la:ecL->ecL`]
    FGE_ORD_COV) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `p':(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p':(A#A)option`]
      VELU_MAP_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    EXISTS_TAC `(psi:(A#A)option->(A#A)option) p` THEN
    ASM_SIMP_TAC[VELU_MAP_KERNEL];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:(A#A)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[VELU_MAP_CURVE; VELU_MAP_KERNEL]);;

(* ------------------------------------------------------------------------- *)
(* Reverse edges, E/E[m], and compositions of Velu isogenies.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The kernel of an isogeny with an order-preserving pullback.               *)
(* ------------------------------------------------------------------------- *)

(* EC_ISOGENY_FACTOR as an isomorphism with the Velu quotient by the kernel, *)
(* and the equality of j-invariants.                                         *)

let FGF_FACTOR_ISO = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A psi th.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                           ec_group(f,b1,b2,b3,b4,b6)) psi /\
        (!q. ec_curve(f,b1,b2,b3,b4,b6) q
             ==> ?p. ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = q) /\
        FINITE {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = NONE} /\
        ring_monomorphism(ec_ffield(f,b1,b2,b3,b4,b6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,b1,b2,b3,b4,b6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        (!p z. ec_curve(f,a1,a2,a3,a4,a6) p /\
               z IN ring_carrier(ec_ffield(f,b1,b2,b3,b4,b6)) /\
               ~(z = ring_0(ec_ffield(f,b1,b2,b3,b4,b6)))
               ==> ec_ford(f,a1,a2,a3,a4,a6) p (th z) =
                   ec_ford(f,b1,b2,b3,b4,b6) (psi p) z)
        ==> ec_isomorphic (f,b1,b2,b3,b4,b6)
              (ec_velu(f,a1,a2,a3,a4,a6)
                 {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = NONE}) /\
            ec_jinv(ec_velu(f,a1,a2,a3,a4,a6)
                      {p | ec_curve(f,a1,a2,a3,a4,a6) p /\ psi p = NONE}) =
            ec_jinv(f,b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_ISOGENY_FACTOR) THEN
  REWRITE_TAC[IN_EC_COVS] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
   (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_velu; ec_isomorphic; IN_EC_COVS] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_REWRITE_TAC[GSYM ec_velu];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC EC_COV_JINV THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The dual of a Velu isogeny reverses it.                                   *)
(* ------------------------------------------------------------------------- *)

(* E/G is a nonsingular curve over f, and its group.                         *)

let FGF_VELU_CURVE = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ec_velu_a4(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
            ec_velu_a6(f,a1,a2,a3,a4,a6) g IN ring_carrier f /\
            ~(ec_disc(ec_velu(f,a1,a2,a3,a4,a6) g) = ring_0 f) /\
            group_carrier(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) =
            ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) /\
            group_id(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g)) = NONE /\
            abelian_group(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`] VME_EC_GROUP) THEN
  REWRITE_TAC[GSYM ec_velu] THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

let EC_VELU_DUAL_REVERSE = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ~(ring_char f divides CARD g)
        ==> ec_isomorphic (f,a1,a2,a3,a4,a6)
              (ec_velu(ec_velu(f,a1,a2,a3,a4,a6) g)
                 {q | ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) q /\
                      ec_velu_dual(f,a1,a2,a3,a4,a6) g q = NONE}) /\
            ec_jinv(ec_velu(ec_velu(f,a1,a2,a3,a4,a6) g)
                      {q | ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) q /\
                           ec_velu_dual(f,a1,a2,a3,a4,a6) g q = NONE}) =
            ec_jinv(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_DUAL_PULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:ecL->ecL` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] FGF_VELU_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g),
                       ec_group(f,a1,a2,a3,a4,a6))
                      (ec_velu_dual(f,a1,a2,a3,a4,a6) g) /\
    !q. ec_curve(f:A ring,a1,a2,a3,a4,a6) q
        ==> ?p. ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g) p /\
                ec_velu_dual(f,a1,a2,a3,a4,a6) g p = q`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VELU_DUAL_HOM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      VME_EC_GROUP) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[group_epimorphism] THEN
    SIMP_TAC[EXTENSION; IN_IMAGE; IN] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_DUAL_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_velu_dual(f:A ring,a1,a2,a3,a4,a6) g`; `th:ecL->ecL`]
    FGF_FACTOR_ISO) THEN
  REWRITE_TAC[GSYM ec_velu] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* E/E[m] is isomorphic to E.                                                *)
(* ------------------------------------------------------------------------- *)

(* For m <> 0 the substitution along m xi is a monomorphism fixing the       *)
(* constants.                                                                *)

let FGF_MUL_FSUBST = prove
 (`!f a1 a2 a3 a4 a6:A m x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(m = 0) /\
        group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6)) m = SOME(x,y)
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)) /\
            (!c. c IN ring_carrier f
                 ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_fodd(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) /\
    ~(ec_fdeg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FODD_SUBGROUP) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `&m:int`] EC_FDEG_GENERIC_ZPOW) THEN
    ASM_REWRITE_TAC[GROUP_NPOW] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM INT_OF_NUM_EQ; th]) THEN
    ASM_REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ec_generic(f:A ring,a1,a2,a3,a4,a6)`; `&m:int`]) THEN
    ASM_REWRITE_TAC[GROUP_NPOW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] ECFCOMPOSE_ODD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:ecL`; `y:ecL`] EC_FSUBST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[POLY_CONST] THEN MATCH_MP_TAC RATFUN_EVAL_CONST THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let EC_VELU_TORSION_QUOTIENT = prove
 (`!f a1 a2 a3 a4 a6:A m.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_char f divides m)
        ==> ec_isomorphic (f,a1,a2,a3,a4,a6)
              (ec_velu(f,a1,a2,a3,a4,a6) (ec_tors(f,a1,a2,a3,a4,a6) m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:num`] EC_GENERIC_POW_X) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:ecL` (X_CHOOSE_THEN `y:ecL`
   (X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
     (ASSUME_TAC o CONJUNCT1))))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `m:num`; `x:ecL`; `y:ecL`] FGF_MUL_FSUBST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `\p. group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) p m`;
                 `ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y)`]
    FGF_FACTOR_ISO) THEN
  REWRITE_TAC[ec_tors] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_GROUP_HOMOMORPHISM_POWERING THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_MUL_SURJECTIVE THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `m:num`] EC_TORSION_CARD) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_MUL_PULL_ORD THEN
      ASM_REWRITE_TAC[]];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Composition of Velu isogenies.                                            *)
(* ------------------------------------------------------------------------- *)

(* A point whose difference with a point of h lies in g inside h is in h.    *)

let FGF_COSET_SUBGROUP = prove
 (`!G g h p q:A.
        g subgroup_of G /\ h subgroup_of G /\ g SUBSET h /\
        p IN group_carrier G /\ q IN h /\
        group_mul G p (group_inv G q) IN g
        ==> p IN h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `p = group_mul G (group_mul G p (group_inv G q)) (q:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ASM_MESON_TAC[subgroup_of; SUBSET]]);;

(* The image of h in E/G, and the kernel of the composite                    *)
(* E -> E/G -> (E/G)/phi_G(h).                                               *)

let FGF_COMPOSE_KERNEL = prove
 (`!f a1 a2 a3 a4 a6:A g h.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        h subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE h /\ g SUBSET h
        ==> IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h subgroup_of
            ec_group(ec_velu(f,a1,a2,a3,a4,a6) g) /\
            FINITE(IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h) /\
            {p | ec_curve(f,a1,a2,a3,a4,a6) p /\
                 ec_velu_map(ec_velu(f,a1,a2,a3,a4,a6) g)
                   (IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h)
                   (ec_velu_map(f,a1,a2,a3,a4,a6) g p) = NONE} = h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] FGF_VELU_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ec_group(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[VELU_MAP_HOM];
    ASM_SIMP_TAC[FINITE_IMAGE];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:(A#A)option` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) p` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    DISCH_TAC THEN UNDISCH_TAC `~ec_curve(f:A ring,a1,a2,a3,a4,a6) p` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(p:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
    MP_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `IMAGE (ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g) h`;
                 `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`]
    VELU_MAP_KERNEL) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_SIMP_TAC[VELU_MAP_CURVE] THEN
  DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `q:(A#A)option` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ec_curve(f:A ring,a1,a2,a3,a4,a6) q` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(q:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
      MP_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`; `p:(A#A)option`]
      VELU_MAP_FIBRES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `g:(A#A)option->bool`; `h:(A#A)option->bool`;
                   `p:(A#A)option`; `q:(A#A)option`] FGF_COSET_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN];
    DISCH_TAC THEN EXISTS_TAC `p:(A#A)option` THEN ASM_REWRITE_TAC[]]);;

let EC_VELU_COMPOSE = prove
 (`!f a1 a2 a3 a4 a6:A g h.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        h subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE h /\ g SUBSET h
        ==> ec_isomorphic
              (ec_velu(ec_velu(f,a1,a2,a3,a4,a6) g)
                 (IMAGE (ec_velu_map(f,a1,a2,a3,a4,a6) g) h))
              (ec_velu(f,a1,a2,a3,a4,a6) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `h:(A#A)option->bool`]
    FGF_COMPOSE_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k = IMAGE (ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g) h` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] FGF_VELU_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `k:(A#A)option->bool`] FGF_VELU_CURVE) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_PULL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                 `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                 `k:(A#A)option->bool`] VELU_PULL) THEN
  REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `a1:A`; `a2:A`; `a3:A`;
    `ec_velu_a4(f:A ring,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                ec_velu_a6(f,a1,a2,a3,a4,a6) g) k`;
    `ec_velu_a6(f:A ring,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                ec_velu_a6(f,a1,a2,a3,a4,a6) g) k`;
    `ec_velu_map(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) k o
     ec_velu_map(f,a1,a2,a3,a4,a6) g`;
    `ec_velu_pull(f:A ring,a1,a2,a3,a4,a6) g o
     ec_velu_pull(ec_velu(f,a1,a2,a3,a4,a6) g) k`]
   FGF_FACTOR_ISO) THEN
  REWRITE_TAC[GSYM ec_velu; o_THM] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_group(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_SIMP_TAC[VELU_MAP_HOM] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                   `k:(A#A)option->bool`] VELU_MAP_HOM) THEN
    REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                   `k:(A#A)option->bool`; `q:(A#A)option`]
      VELU_MAP_SURJECTIVE) THEN
    REWRITE_TAC[GSYM ec_velu] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:(A#A)option` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q1:(A#A)option`]
      VELU_MAP_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:(A#A)option` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `z:ecL`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_velu_pull(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) k z IN
      ring_carrier(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)) /\
      ~(ec_velu_pull(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) k z =
        ring_0(ec_ffield(ec_velu(f,a1,a2,a3,a4,a6) g)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC
         `ec_ffield(ec_velu(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) k)` THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        MP_TAC(ISPECL
         [`ec_ffield(ec_velu(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) k)`;
          `ec_ffield(ec_velu(f:A ring,a1,a2,a3,a4,a6) g)`;
          `ec_velu_pull(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) k`; `z:ecL`]
         RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `p:(A#A)option`;
                   `ec_velu_pull(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) k z`]
      VELU_PULL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`;
                   `ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g`;
                   `ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g`;
                   `k:(A#A)option->bool`;
                   `ec_velu_map(f:A ring,a1,a2,a3,a4,a6) g p`; `z:ecL`]
      VELU_PULL_ORD) THEN
    REWRITE_TAC[GSYM ec_velu] THEN ASM_SIMP_TAC[VELU_MAP_CURVE]]);;

(* ------------------------------------------------------------------------- *)
(* The isogeny graph is symmetric.                                           *)
(* ------------------------------------------------------------------------- *)

let EC_ISOGENY_REVERSE_EDGE = prove
 (`!f a1 a2 a3 a4 a6:A l g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime l /\ ~(ring_char f = l) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ g HAS_SIZE l
        ==> ?h. h subgroup_of ec_group(ec_velu(f,a1,a2,a3,a4,a6) g) /\
                h HAS_SIZE l /\
                ec_jinv(ec_velu(ec_velu(f,a1,a2,a3,a4,a6) g) h) =
                ec_jinv(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_char(f:A ring) divides CARD(g:(A#A)option->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:num`; `1`] TMB_CHAR_EXP) THEN
    ASM_REWRITE_TAC[EXP_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] FGF_VELU_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `{q | ec_curve(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) q /\
                   ec_velu_dual(f,a1,a2,a3,a4,a6) g q = NONE}` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_VELU_DUAL_REVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_DUAL_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `{q | ec_curve(ec_velu(f:A ring,a1,a2,a3,a4,a6) g) q /\
         ec_velu_dual(f,a1,a2,a3,a4,a6) g q = NONE} =
    group_kernel(ec_group(ec_velu(f,a1,a2,a3,a4,a6) g),
                 ec_group(f,a1,a2,a3,a4,a6))
                (ec_velu_dual(f,a1,a2,a3,a4,a6) g)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[group_kernel] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN];
    MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VELU_DUAL_HOM) THEN
    ASM_SIMP_TAC[group_epimorphism]]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_isogkernel_iface;;
type_invention_error := ellport_isogkernel_tie;;
