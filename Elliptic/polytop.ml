(* ========================================================================= *)
(* Leading coefficients of univariate polynomials up to a degree bound.      *)
(*                                                                           *)
(* poly_lead f n p a means that p has degree <= n and coefficient a of x^n.  *)
(* This is preserved by sums (same n), products (adding the n's) and powers, *)
(* so the top coefficient of a homogeneous expression in polynomials is the  *)
(* same expression in their top coefficients. POLY_LEAD_TAC automates this.  *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Library/ringtheory.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/finite_fields.ml";;
needs "Elliptic/algebra.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_polytop_iface = !the_interface;;
let ellport_polytop_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let poly_lead = new_definition
 `poly_lead (f:A ring) n (p:(1->num)->A) a <=>
        p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p <= n /\
        coeff n p = a`;;

let COEFF_GT_DEG = prove
 (`!(f:A ring) p d.
        p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p < d
        ==> coeff d p = ring_0 f`,
  REWRITE_TAC[IN_POLY_RING_UNIV; GSYM NOT_LE] THEN
  MESON_TAC[COEFF_NONZERO_LE_DEG]);;

let POLY_LEAD_IN_CARRIER = prove
 (`!(f:A ring) n p a. poly_lead f n p a ==> a IN ring_carrier f`,
  REWRITE_TAC[poly_lead; IN_POLY_RING_UNIV; RING_POLYNOMIAL_COEFF] THEN
  MESON_TAC[]);;

let POLY_LEAD_EXISTS = prove
 (`!(f:A ring) n p.
        p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p <= n
        ==> poly_lead f n p (coeff n p)`,
  SIMP_TAC[poly_lead]);;

let POLY_LEAD_DEG = prove
 (`!(f:A ring) n p a.
        poly_lead f n p a /\ ~(a = ring_0 f) ==> poly_deg f p = n`,
  REWRITE_TAC[poly_lead; IN_POLY_RING_UNIV] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_MESON_TAC[COEFF_NONZERO_LE_DEG]);;

let POLY_LEAD_0 = prove
 (`!(f:A ring) n. poly_lead f n (ring_0(poly_ring f (:1))) (ring_0 f)`,
  REWRITE_TAC[poly_lead; RING_0] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0; COEFF_POLY_0; LE_0]);;

let POLY_LEAD_CONST = prove
 (`!(f:A ring) c. c IN ring_carrier f ==> poly_lead f 0 (poly_const f c) c`,
  SIMP_TAC[poly_lead; POLY_CONST; IN_UNIV; POLY_DEG_CONST; LE_REFL] THEN
  REWRITE_TAC[COEFF_POLY_CONST]);;

let POLY_LEAD_1 = prove
 (`!(f:A ring). poly_lead f 0 (ring_1(poly_ring f (:1))) (ring_1 f)`,
  REWRITE_TAC[poly_lead; RING_1] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_1; COEFF_POLY_1; LE_REFL]);;

let POLY_LEAD_OF_NUM = prove
 (`!(f:A ring) k.
        poly_lead f 0 (ring_of_num(poly_ring f (:1)) k) (ring_of_num f k)`,
  REWRITE_TAC[RING_OF_NUM_POLY_RING] THEN
  SIMP_TAC[POLY_LEAD_CONST; RING_OF_NUM]);;

let POLY_LEAD_VAR = prove
 (`!(f:A ring). poly_lead f 1 (poly_var f one) (ring_1 f)`,
  REWRITE_TAC[poly_lead; POLY_VAR; IN_UNIV; POLY_DEG_VAR; COEFF_POLY_VAR] THEN
  ARITH_TAC);;

let POLY_LEAD_NEG = prove
 (`!(f:A ring) n p a.
        poly_lead f n p a
        ==> poly_lead f n (ring_neg(poly_ring f (:1)) p) (ring_neg f a)`,
  REWRITE_TAC[poly_lead] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_NEG] THEN
  ASM_MESON_TAC[POLY_DEG_NEG; IN_POLY_RING_UNIV]);;

let POLY_LEAD_ADD = prove
 (`!(f:A ring) n p q a b.
        poly_lead f n p a /\ poly_lead f n q b
        ==> poly_lead f n (ring_add(poly_ring f (:1)) p q) (ring_add f a b)`,
  REWRITE_TAC[poly_lead] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_ADD] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`; `q:(1->num)->A`;
                 `n:num`; `n:num`]
    POLY_DEG_ADD_LE_GEN) THEN
  ASM_REWRITE_TAC[GSYM IN_POLY_RING_UNIV] THEN ARITH_TAC);;

let POLY_LEAD_SUB = prove
 (`!(f:A ring) n p q a b.
        poly_lead f n p a /\ poly_lead f n q b
        ==> poly_lead f n (ring_sub(poly_ring f (:1)) p q) (ring_sub f a b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MATCH_MP_TAC POLY_LEAD_ADD THEN ASM_SIMP_TAC[POLY_LEAD_NEG]);;

let POLY_LEAD_MUL = prove
 (`!(f:A ring) m n p q a b.
        poly_lead f m p a /\ poly_lead f n q b
        ==> poly_lead f (m + n) (ring_mul(poly_ring f (:1)) p q)
                       (ring_mul f a b)`,
  REWRITE_TAC[poly_lead] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_POLY_RING_UNIV]) THEN
  REWRITE_TAC[IN_POLY_RING_UNIV; POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `poly_deg f (p:(1->num)->A) + poly_deg f (q:(1->num)->A)` THEN
    ASM_SIMP_TAC[POLY_DEG_MUL_LE; LE_ADD2];
    ALL_TAC] THEN
  REWRITE_TAC[COEFF_POLY_MUL] THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_sum f (0..m+n)
               (\i. if i = m then ring_mul f a b else ring_0 (f:A ring))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[ARITH_RULE `((m:num) + n) - m = n`]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
     (ARITH_RULE `~(i:num = m) ==> i < m \/ m < i`)) THENL
     [SUBGOAL_THEN `coeff ((m + n) - i) (q:(1->num)->A) = ring_0 f`
      SUBST1_TAC THENL
       [MATCH_MP_TAC COEFF_GT_DEG THEN
        ASM_REWRITE_TAC[IN_POLY_RING_UNIV] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC RING_MUL_RZERO THEN ASM_MESON_TAC[RING_POLYNOMIAL_COEFF]];
      SUBGOAL_THEN `coeff i (p:(1->num)->A) = ring_0 f` SUBST1_TAC THENL
       [MATCH_MP_TAC COEFF_GT_DEG THEN
        ASM_REWRITE_TAC[IN_POLY_RING_UNIV] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC RING_MUL_LZERO THEN
        ASM_MESON_TAC[RING_POLYNOMIAL_COEFF]]];
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; LE_ADD] THEN
    ASM_SMT_TAC[RING_MUL; RING_POLYNOMIAL_COEFF]]);;

let POLY_LEAD_POW = prove
 (`!(f:A ring) k m p a.
        poly_lead f m p a
        ==> poly_lead f (k * m) (ring_pow(poly_ring f (:1)) p k)
                       (ring_pow f a k)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ring_pow; MULT_CLAUSES] THENL
   [REWRITE_TAC[POLY_LEAD_1];
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
    MATCH_MP_TAC POLY_LEAD_MUL THEN ASM_SIMP_TAC[]]);;

let POLY_LEAD_LT = prove
 (`!(f:A ring) m n p a.
        poly_lead f m p a /\ m < n ==> poly_lead f n p (ring_0 f)`,
  REWRITE_TAC[poly_lead] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_ARITH_TAC;
    MATCH_MP_TAC COEFF_GT_DEG THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let POLY_LEAD_EQ = prove
 (`!(f:A ring) m n p a b.
        poly_lead f m p a /\ m = n /\ a = b ==> poly_lead f n p b`,
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Automation. POLY_LEAD_RULE ths tm proves poly_lead f n tm a for a ring    *)
(* expression tm in poly_ring f (:1), built from atoms with poly_lead facts  *)
(* in ths, constants poly_const f c and numerals. Each constant c leaves an  *)
(* assumption c IN ring_carrier f. Summands must have provably equal degree. *)
(* POLY_LEAD_TAC proves goals poly_lead f n tm a using the poly_lead         *)
(* assumptions as atoms, with the degree checked by ARITH_TAC and the value  *)
(* by RING_TAC.                                                              *)
(* ------------------------------------------------------------------------- *)

let POLY_LEAD_RULE =
  let dest_poly_lead tm =
    match tm with
      Comb(Comb(Comb(Comb(Const("poly_lead",_),f),n),p),a) -> f,n,p,a
    | _ -> failwith "dest_poly_lead" in
  let degree th = let _,n,_,_ = dest_poly_lead(concl th) in n
  and poly th = let _,_,p,_ = dest_poly_lead(concl th) in p in
  let fix_degree n th =
    let m = degree th in
    if m = n then th else
    let eq = ARITH_RULE(mk_eq(m,n)) in
    CONV_RULE(RATOR_CONV(RATOR_CONV(RAND_CONV(K eq)))) th in
  fun atoms ->
    let rec rule tm =
      try find (fun th -> poly th = tm) atoms with Failure _ ->
      match tm with
        Comb(Comb(Comb(Const("ring_add",_),_),x),y) -> binop POLY_LEAD_ADD x y
      | Comb(Comb(Comb(Const("ring_sub",_),_),x),y) -> binop POLY_LEAD_SUB x y
      | Comb(Comb(Comb(Const("ring_mul",_),_),x),y) ->
          MATCH_MP POLY_LEAD_MUL (CONJ (rule x) (rule y))
      | Comb(Comb(Const("ring_neg",_),_),x) -> MATCH_MP POLY_LEAD_NEG (rule x)
      | Comb(Comb(Comb(Const("ring_pow",_),r),x),k) ->
          MATCH_MP (SPEC k (ISPEC (rand(rator r)) POLY_LEAD_POW)) (rule x)
      | Comb(Comb(Const("poly_const",_),f),c) ->
          MP (ISPECL [f;c] POLY_LEAD_CONST)
             (ASSUME(mk_comb(mk_comb(mk_const("IN",[type_of c,aty]),c),
                             mk_comb(mk_const("ring_carrier",
                                              [type_of c,aty]),f))))
      | Comb(Comb(Const("ring_of_num",_),r),k) ->
          let f = rand(rator r) in ISPECL [f;k] POLY_LEAD_OF_NUM
      | Comb(Const("ring_1",_),r) -> ISPEC (rand(rator r)) POLY_LEAD_1
      | Comb(Comb(Const("poly_var",_),f),_) -> ISPEC f POLY_LEAD_VAR
      | _ -> failwith "POLY_LEAD_RULE: unknown subterm"
    and binop pth x y =
      let thx = rule x and thy = rule y in
      MATCH_MP pth (CONJ thx (fix_degree (degree thx) thy)) in
    rule;;

let POLY_LEAD_TAC : tactic =
  let is_poly_lead tm =
    match tm with
      Comb(Comb(Comb(Comb(Const("poly_lead",_),_),_),_),_) -> true
    | _ -> false in
  fun (asl,w as g) ->
    let atoms = filter (is_poly_lead o concl) (map snd asl) in
    let th = POLY_LEAD_RULE atoms (rand(rator w)) in
    let n = rand(rator(rator(concl th))) and a = rand(concl th) in
    let th' =
      itlist DISCH (filter (fun h -> not(is_poly_lead h)) (hyp th)) th in
    (MATCH_MP_TAC POLY_LEAD_EQ THEN MAP_EVERY EXISTS_TAC [n;a] THEN
     REPEAT CONJ_TAC THENL
      [MP_TAC th' THEN ASM_SIMP_TAC[];
       ARITH_TAC;
       REFL_TAC ORELSE RING_TAC]) g;;

(* ------------------------------------------------------------------------- *)
(* Finite fields: x^q = x and q a power of the characteristic in the form    *)
(* used here (cf. FINITE_FIELD_ELEMENT_POW and FINITE_FIELD_CARD_CHAR_POWER  *)
(* in Library/finite_fields.ml), and x^q - x as the product of all x - c.    *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_POW_CARD = prove
 (`!(f:A ring) x.
        field f /\ FINITE(ring_carrier f) /\ x IN ring_carrier f
        ==> ring_pow f x (CARD(ring_carrier f)) = x`,
  SIMP_TAC[FINITE_INTEGRAL_DOMAIN_POW_CARD; FIELD_IMP_INTEGRAL_DOMAIN]);;

let FINITE_FIELD_CARD_CHAR_POW = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> prime(ring_char f) /\
            ?n. ~(n = 0) /\ CARD(ring_carrier f) = ring_char f EXP n`,
  SIMP_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN;
           FINITE_FIELD_CARD_CHAR_POWER]);;

let POLY_LEAD_X_MINUS = prove
 (`!(f:A ring) c.
        c IN ring_carrier f
        ==> poly_lead f 1
             (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f c))
             (ring_1 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_1 f:A = ring_sub f (ring_1 f) (ring_0 f)` SUBST1_TAC THENL
   [SIMP_TAC[RING_SUB_RZERO; RING_1]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_LEAD_SUB THEN REWRITE_TAC[POLY_LEAD_VAR] THEN
  MATCH_MP_TAC POLY_LEAD_LT THEN MAP_EVERY EXISTS_TAC [`0`; `c:A`] THEN
  ASM_SIMP_TAC[POLY_LEAD_CONST; ARITH]);;

let POLY_LEAD_PRODUCT_X_MINUS = prove
 (`!(f:A ring) s.
        FINITE s /\ s SUBSET ring_carrier f
        ==> poly_lead f (CARD s)
             (ring_product (poly_ring f (:1)) s
               (\c. ring_sub (poly_ring f (:1)) (poly_var f one)
                             (poly_const f c)))
             (ring_1 f)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; POLY_LEAD_1] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f (x:A)) IN
    ring_carrier (poly_ring f (:1))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_1 f:A = ring_mul f (ring_1 f) (ring_1 f)` SUBST1_TAC THENL
   [SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC n = 1 + n`] THEN
  MATCH_MP_TAC POLY_LEAD_MUL THEN ASM_SIMP_TAC[POLY_LEAD_X_MINUS]);;

let FINITE_FIELD_PRODUCT_X_MINUS = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> ring_product (poly_ring f (:1)) (ring_carrier f)
              (\c. ring_sub (poly_ring f (:1)) (poly_var f one)
                            (poly_const f c)) =
            ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) (poly_var f one)
                        (CARD(ring_carrier f)))
              (poly_var f one)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q = CARD(ring_carrier(f:A ring))` THEN
  ABBREV_TAC
   `P = ring_product (poly_ring f (:1)) (ring_carrier f)
          (\c. ring_sub (poly_ring f (:1)) (poly_var f one)
                        (poly_const f (c:A)))` THEN
  ABBREV_TAC
   `Q = ring_sub (poly_ring f (:1))
          (ring_pow (poly_ring f (:1)) (poly_var (f:A ring) one) q)
          (poly_var f one)` THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    TRANS_TAC LE_TRANS `CARD {ring_0 f:A,ring_1 f}` THEN CONJ_TAC THENL
     [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL; ARITH];
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_lead f q P (ring_1 f:A)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "q"] THEN
    MATCH_MP_TAC POLY_LEAD_PRODUCT_X_MINUS THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_lead f q Q (ring_1 f:A)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    SUBGOAL_THEN `ring_1 f:A = ring_sub f (ring_pow f (ring_1 f) q) (ring_0 f)`
    SUBST1_TAC THENL
     [SIMP_TAC[RING_POW_ONE; RING_SUB_RZERO; RING_1]; ALL_TAC] THEN
    MATCH_MP_TAC POLY_LEAD_SUB THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `q:num`; `1`; `poly_var (f:A ring) one`;
                     `ring_1 f:A`] POLY_LEAD_POW) THEN
      REWRITE_TAC[POLY_LEAD_VAR; MULT_CLAUSES];
      MATCH_MP_TAC POLY_LEAD_LT THEN
      MAP_EVERY EXISTS_TAC [`1`; `ring_1 f:A`] THEN
      REWRITE_TAC[POLY_LEAD_VAR] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_lead f q (ring_sub (poly_ring f (:1)) Q P) (ring_0 f:A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_0 f:A = ring_sub f (ring_1 f) (ring_1 f)`
    SUBST1_TAC THENL
     [SIMP_TAC[RING_SUB_REFL; RING_1]; ALL_TAC] THEN
    MATCH_MP_TAC POLY_LEAD_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier f
          ==> poly_eval f (ring_sub (poly_ring f (:1)) Q P) x = ring_0 f`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `(:1)`; `x:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_var f one IN ring_carrier(poly_ring (f:A ring) (:1)) /\
      (!c. c IN ring_carrier f
           ==> ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f c)
               IN ring_carrier(poly_ring f (:1)))`
    STRIP_ASSUME_TAC THENL
     [SIMP_TAC[RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV]; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["P"; "Q"] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                   BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th);
                   BETA_RULE(MATCH_MP RING_HOMOMORPHISM_PRODUCT th);
                   RING_PRODUCT; RING_POW; RING_SUB]) THEN
    ASM_SIMP_TAC[POLY_EVAL_VAR] THEN
    SUBGOAL_THEN
     `ring_product f (ring_carrier f)
       ((\p. poly_eval f p x) o
        (\c. ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f c))) =
      ring_0 (f:A ring)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_PRODUCT_EQ_0] THEN EXISTS_TAC `x:A` THEN
      ASM_REWRITE_TAC[o_THM] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                     POLY_CONST; IN_UNIV]) THEN
      ASM_SIMP_TAC[POLY_EVAL_VAR; POLY_EVAL_CONST; RING_SUB_REFL];
      EXPAND_TAC "q" THEN
      ASM_SIMP_TAC[FINITE_FIELD_POW_CARD; RING_SUB_REFL; RING_SUB_RZERO;
                   RING_0]];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(~(ring_sub (poly_ring f (:1)) Q P = ring_0 (poly_ring f (:1))) ==> F) /\
    (ring_sub (poly_ring f (:1)) Q P = ring_0 (poly_ring f (:1)) ==> P = Q)
    ==> P = (Q:(1->num)->A)`) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_sub (poly_ring (f:A ring) (:1)) Q P`]
      POLY_ROOT_BOUND) THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_sub (poly_ring (f:A ring) (:1)) Q P`]
      POLY_TOP_NONZERO) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[poly_lead]) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier f /\
           poly_eval f (ring_sub (poly_ring f (:1)) Q P) x = ring_0 f} =
      ring_carrier (f:A ring)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_deg f (ring_sub (poly_ring (f:A ring) (:1)) Q P) = q`
    (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_ARITH_TAC;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
     (can (term_match [] `poly_lead f n p (a:A)`) o concl))) THEN
    REWRITE_TAC[poly_lead] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[RING_SUB_EQ_0]]);;

let FINITE_FIELD_PRODUCT_SUB = prove
 (`!(f:A ring) (s:B ring) h x.
        field f /\ FINITE(ring_carrier f) /\ ring_homomorphism(f,s) h /\
        x IN ring_carrier s
        ==> ring_product s (ring_carrier f) (\c. ring_sub s x (h c)) =
            ring_sub s (ring_pow s x (CARD(ring_carrier f))) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_PRODUCT_X_MINUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `poly_extend (f,s) (h:A->B) (\v:1. x)`) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:B ring`; `(:1)`; `h:A->B`; `\v:1. (x:B)`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_var f one IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    (!c. c IN ring_carrier f
         ==> ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f c)
             IN ring_carrier(poly_ring f (:1)))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RING_SUB; POLY_VAR; POLY_CONST; IN_UNIV]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_PRODUCT th;
                 RING_PRODUCT; RING_POW; RING_SUB]) THEN
  ASM_SIMP_TAC[POLY_EXTEND_VAR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th; POLY_CONST; IN_UNIV]) THEN
  ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_EXTEND_CONST]);;
let POLY_LEAD_PAIR_NONZERO = prove
 (`!(f:A ring) x z.
        x IN ring_carrier(poly_ring f (:1)) /\
        z IN ring_carrier(poly_ring f (:1)) /\
        ~(x = ring_0(poly_ring f (:1)) /\ z = ring_0(poly_ring f (:1)))
        ==> ~(coeff (MAX (poly_deg f x) (poly_deg f z)) x = ring_0 f /\
              coeff (MAX (poly_deg f x) (poly_deg f z)) z = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `z:(1->num)->A = ring_0(poly_ring f (:1))` THENL
   [SUBGOAL_THEN `MAX (poly_deg f (x:(1->num)->A))
                      (poly_deg f (z:(1->num)->A)) =
                  poly_deg f x` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ARITH_TAC;
      ASM_MESON_TAC[POLY_TOP_NONZERO]];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:(1->num)->A = ring_0(poly_ring f (:1))` THENL
   [SUBGOAL_THEN `MAX (poly_deg f (x:(1->num)->A))
                      (poly_deg f (z:(1->num)->A)) =
                  poly_deg f z` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ARITH_TAC;
      ASM_MESON_TAC[POLY_TOP_NONZERO]];
    ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE
   `MAX (poly_deg f (x:(1->num)->A)) (poly_deg f (z:(1->num)->A)) =
    poly_deg f x \/
    MAX (poly_deg f (x:(1->num)->A)) (poly_deg f (z:(1->num)->A)) =
    poly_deg f z`) THEN
  ASM_SMT_TAC[POLY_TOP_NONZERO]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_polytop_iface;;
type_invention_error := ellport_polytop_tie;;
