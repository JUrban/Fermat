(* ========================================================================= *)
(* The Tate curve E_q with its points, as one statement on the integer       *)
(* series, over every ring O complete for an ideal J inside a field L.       *)
(*                                                                           *)
(* The series: tate_x1_series, tate_y1_series (FLT/tateseries.ml) are        *)
(* the parts q^n, n >= 1, of Tate's X and Y as integer power series in u     *)
(* and t with q = u t; tate_xh_series = u + (1-u)^2 X1 and                   *)
(* tate_yh_series = u^2 + (1-u)^3 Y1 are X and Y times (1-u)^2 and (1-u)^3;  *)
(* tate_a4_qseries, tate_a6_qseries (FLT/localfield_tate.ml) are the         *)
(* coefficients a4 = -5 s_3 and a6 = -(5 s_3 + 7 s_5)/12 as series in q.     *)
(*                                                                           *)
(*   tate_eval1 (O,J) f q    a series f in q at q in J;                      *)
(*   tate_eval2 (O,J) f w t  a series f in u and t, with finitely many       *)
(*                           powers of u over each power of t, at u = w in   *)
(*                           O and t in J;                                   *)
(*   tate_curve (L,O,J) q    the curve y^2 + x y = x^3 + a4(q) x + a6(q);    *)
(*   tate_point (L,O,J) w t  the point P(w) of E_q for q = w t:              *)
(*                           (XH(w,t)/(1-w)^2, YH(w,t)/(1-w)^3), and the     *)
(*                           point at infinity NONE for w = 1.               *)
(*                                                                           *)
(* Since t = q/w lies in J, the points are those of the parameters w of O    *)
(* with q/w in J: in a valued field the annulus |q| < |w| <= 1.              *)
(*                                                                           *)
(*   TATE_CURVE_DISC   the discriminant of E_q is q times a unit of O;       *)
(*   TATE_POINT_CURVE  P(w) is a point of E_q for q = w t <> 0;              *)
(*   TATE_POINT_ADD    P(u) + P(v) = P(u v) for q = u v s, s in J;           *)
(*   TATE_POINT_NEG    P(q/w) = -P(w) for w and q/w in J;                    *)
(*   TATE_POINT_UNIT_NEG  P(1/w) = -P(w) for a unit w of O.                  *)
(*                                                                           *)
(* Proofs: the evaluation theorems TATE_EVAL_DISC, TATE_EVAL_CURVE,          *)
(* TATE_EVAL_ADD and TATE_EVAL_NEG of Elliptic/ectateeval.ml, which hold     *)
(* for any series with the identities (I1)-(I3) as antecedents, at the       *)
(* series above, for which the identities are TATE_SERIES_IDENTITIES of      *)
(* FLT/tateidentities.ml.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 18 theorems of this file are kept.  *)

needs "FLT/ectateh11.ml";;

let tatelaw_saved_interface = !the_interface;;
let tatelaw_saved_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The series XH and YH, the two evaluations, the curve and its points.      *)
(* ------------------------------------------------------------------------- *)

let tate_xh_series = new_definition
 `tate_xh_series =
    ring_add (powser_ring integer_ring (:num)) (poly_var integer_ring 0)
     (ring_mul (powser_ring integer_ring (:num))
       (ring_pow (powser_ring integer_ring (:num))
         (ring_sub (powser_ring integer_ring (:num))
           (ring_1 (powser_ring integer_ring (:num)))
           (poly_var integer_ring 0)) 2)
       tate_x1_series)`;;

let tate_yh_series = new_definition
 `tate_yh_series =
    ring_add (powser_ring integer_ring (:num))
     (ring_pow (powser_ring integer_ring (:num)) (poly_var integer_ring 0) 2)
     (ring_mul (powser_ring integer_ring (:num))
       (ring_pow (powser_ring integer_ring (:num))
         (ring_sub (powser_ring integer_ring (:num))
           (ring_1 (powser_ring integer_ring (:num)))
           (poly_var integer_ring 0)) 3)
       tate_y1_series)`;;

let tate_eval1 = new_definition
 `tate_eval1 (O:A ring,J:A->bool) (f:(num->num)->int) (q:A) =
    powser_extend (integer_ring,O) J (ring_of_int O) (\i:num. q) f`;;

let tate_eval2 = new_definition
 `tate_eval2 (O:A ring,J:A->bool) (f:(num->num)->int) (w:A) (t:A) =
    powser_extend (poly_ring integer_ring {0},O) J
      (poly_extend (integer_ring,O) (ring_of_int O) (\i:num. w))
      (\i:num. t)
      (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
               then f(monomial_mul m1 m2) else &0)`;;

let tate_curve = new_definition
 `tate_curve (L:A ring,O:A ring,J:A->bool) (q:A) =
    (L,ring_1 L,ring_0 L,ring_0 L,
     tate_eval1 (O,J) tate_a4_qseries q,
     tate_eval1 (O,J) tate_a6_qseries q)`;;

let tate_point = new_definition
 `tate_point (L:A ring,O:A ring,J:A->bool) (w:A) (t:A) =
    if w = ring_1 L then NONE
    else SOME(ring_div L (tate_eval2 (O,J) tate_xh_series w t)
                (ring_pow L (ring_sub L (ring_1 L) w) 2),
              ring_div L (tate_eval2 (O,J) tate_yh_series w t)
                (ring_pow L (ring_sub L (ring_1 L) w) 3))`;;

(* ------------------------------------------------------------------------- *)
(* The same constants as the functions that the evaluation theorems name.    *)
(* ------------------------------------------------------------------------- *)

let TATE_EVAL1_FUN = prove
 (`!(O:A ring) J.
        tate_eval1 (O,J) =
        (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                              (\i. q0) f)`,
  REWRITE_TAC[FUN_EQ_THM; tate_eval1]);;

let TATE_EVAL2_FUN = prove
 (`!(O:A ring) J.
        tate_eval2 (O,J) =
        (\ps w t.
            powser_extend (poly_ring integer_ring {0},O) J
             (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
             (\i. t)
             (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                      then ps(monomial_mul m1 m2) else &0))`,
  REWRITE_TAC[FUN_EQ_THM; tate_eval2]);;

let TATE_POINT_FUN = prove
 (`!(L:A ring) O J.
        tate_point (L,O,J) =
        (\w t. if w = ring_1 L then NONE
               else SOME(ring_div L (tate_eval2 (O,J) tate_xh_series w t)
                          (ring_pow L (ring_sub L (ring_1 L) w) 2),
                         ring_div L (tate_eval2 (O,J) tate_yh_series w t)
                          (ring_pow L (ring_sub L (ring_1 L) w) 3)))`,
  REWRITE_TAC[FUN_EQ_THM; tate_point]);;

(* ------------------------------------------------------------------------- *)
(* A theorem "!xs. a1 /\ ... /\ an ==> c" whose antecedent defines some of   *)
(* its variables by equations "v = t": the variables of the list first are   *)
(* instantiated as given, then every variable v with an equation, except O   *)
(* (the ring, which stays a variable), by the term t of its equation.        *)
(* ------------------------------------------------------------------------- *)

let TATE_LAW_INST (first:(term*term) list) (th:thm) : thm =
  let rec go th =
    let ants = conjuncts(lhand(concl th)) in
    let def c =
      is_eq c && is_var(lhs c) && not(lhs c = rhs c) &&
      not(fst(dest_var(lhs c)) = "O") in
    match filter def ants with
      [] -> th
    | c::_ -> go (INST [rhs c,lhs c] th) in
  go (INST first (SPEC_ALL th));;

(* The antecedent of such an instance, from the theorems of the list ths     *)
(* (their conjuncts, up to the names of bound variables) and reflexivity;    *)
(* what is left stays as the antecedent.                                     *)

let TATE_LAW_DISCH (ths:thm list) (th:thm) : thm =
  let facts = itlist (fun t acc -> CONJUNCTS t @ acc) ths [] in
  let ants = conjuncts(lhand(concl th)) in
  let known c =
    if is_eq c && aconv (lhs c) (rhs c) then [REFL(lhs c)]
    else filter (fun f -> aconv (concl f) c) facts in
  let rest = filter (fun c -> length(known c) = 0) ants in
  let have =
    if rest = [] then [] else CONJUNCTS(ASSUME(list_mk_conj rest)) in
  let pick c =
    match known c with
      t::_ -> EQ_MP (ALPHA (concl t) c) t
    | [] -> find (fun f -> concl f = c) have in
  let th' = MP th (end_itlist CONJ (map pick ants)) in
  if rest = [] then th' else DISCH (list_mk_conj rest) th';;

(* ------------------------------------------------------------------------- *)
(* The identities (I1)-(I3), the supports and the structure of the series,   *)
(* for the constants: TATE_SERIES_IDENTITIES, TATE_SERIES_STRUCTURE and      *)
(* HXF_XHYH_BOUND at their own defining equations, with the explicit         *)
(* coefficient functions folded into tate_x1_series, .. and XH, YH into      *)
(* tate_xh_series, tate_yh_series; the diagonal series a4(u t), a6(u t)      *)
(* are left as the evaluation theorems write them.                           *)
(* ------------------------------------------------------------------------- *)

let TATE_LAW_FOLD =
  let diag = BETA_RULE TATE_DIAGONAL_A4_A6 in
  PURE_REWRITE_RULE[SYM(CONJUNCT1 diag); SYM(CONJUNCT2 diag)] o
  PURE_REWRITE_RULE[GSYM tate_xh_series; GSYM tate_yh_series] o
  PURE_REWRITE_RULE[TATE_SERIES_EXPLICIT_COEFFICIENTS];;

let TATE_LAW_IDENTITIES =
  TATE_LAW_FOLD
   (TATE_LAW_DISCH [] (TATE_LAW_INST [] TATE_SERIES_IDENTITIES));;

let TATE_LAW_STRUCTURE =
  TATE_LAW_FOLD
   (TATE_LAW_DISCH [] (TATE_LAW_INST [] TATE_SERIES_STRUCTURE));;

let TATE_LAW_BOUND =
  TATE_LAW_FOLD
   (TATE_LAW_DISCH [TATE_SERIES_SUPPORT]
     (TATE_LAW_INST
       [`tate_x1_series`,`X1:(num->num)->int`;
        `tate_y1_series`,`Y1:(num->num)->int`] HXF_XHYH_BOUND));;

let TATE_LAW_FACTS =
  [TATE_LAW_IDENTITIES; TATE_LAW_STRUCTURE; TATE_LAW_BOUND;
   TATE_QSERIES_PROPERTIES;
   ISPECL [`O:A ring`; `J:A->bool`] TATE_EVAL1_FUN;
   ISPECL [`O:A ring`; `J:A->bool`] TATE_EVAL2_FUN;
   ISPECL [`L:A ring`; `O:A ring`; `J:A->bool`] TATE_POINT_FUN];;

(* An evaluation theorem of Elliptic/ectateeval.ml at the constants: what    *)
(* is left of its antecedent are the conditions on the ring and the points.  *)

let TATE_LAW_EVAL (th:thm) : thm =
  let tha = INST_TYPE [`:A`,`:B`] th in
  let vs = fst(strip_forall(concl tha)) in
  let pick s tm = try [tm,find (fun v -> fst(dest_var v) = s) vs]
                  with Failure _ -> [] in
  TATE_LAW_DISCH TATE_LAW_FACTS
   (TATE_LAW_INST
     (pick "EV1" `tate_eval1 (O:A ring,J:A->bool)` @
      pick "EV2" `tate_eval2 (O:A ring,J:A->bool)` @
      pick "P" `tate_point (L:A ring,O:A ring,J:A->bool)` @
      pick "XH" `tate_xh_series` @ pick "YH" `tate_yh_series` @
      pick "a4q" `tate_a4_qseries` @ pick "a6q" `tate_a6_qseries`) tha);;

(* ------------------------------------------------------------------------- *)
(* The discriminant, the points, the addition theorem and the inversion.     *)
(* ------------------------------------------------------------------------- *)

let TATE_POINT_CURVE = prove
 (`!(L:A ring) Vs O J w t.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        w IN ring_carrier O /\ t IN J /\ ~(ring_mul O w t = ring_0 O)
        ==> tate_point (L,O,J) w t IN
            ec_points(tate_curve (L,O,J) (ring_mul O w t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_curve] THEN
  MATCH_ACCEPT_TAC(TATE_LAW_EVAL TATE_EVAL_CURVE));;

let TATE_POINT_ADD = prove
 (`!(L:A ring) Vs O J u v s.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        u IN ring_carrier O /\ v IN ring_carrier O /\ s IN J /\
        ~(ring_mul O u (ring_mul O v s) = ring_0 O)
        ==> ec_add (tate_curve (L,O,J) (ring_mul O u (ring_mul O v s)))
              (tate_point (L,O,J) u (ring_mul O v s))
              (tate_point (L,O,J) v (ring_mul O u s)) =
            tate_point (L,O,J) (ring_mul O u v) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_curve] THEN
  MATCH_ACCEPT_TAC(TATE_LAW_EVAL TATE_EVAL_ADD));;

let TATE_POINT_NEG = prove
 (`!(L:A ring) Vs O J w t.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        w IN J /\ t IN J /\ ~(ring_1 O IN J)
        ==> tate_point (L,O,J) t w =
            ec_neg (tate_curve (L,O,J) (ring_mul O w t))
                   (tate_point (L,O,J) w t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_curve] THEN
  MATCH_ACCEPT_TAC(TATE_LAW_EVAL TATE_EVAL_NEG));;

(* ------------------------------------------------------------------------- *)
(* The group of E_q, the point at infinity, and the inverse of the point of  *)
(* a unit.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TATE_POINT_EQ_NONE = prove
 (`!(L:A ring) O J w t. tate_point (L,O,J) w t = NONE <=> w = ring_1 L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tate_point] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[GSYM option_DISTINCT]);;

let TATE_EVAL1_IN_CARRIER = prove
 (`!(L:A ring) Vs O J f q.
        O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        f IN ring_carrier(powser_ring integer_ring {0}) /\ q IN J
        ==> tate_eval1 (O,J) f q IN ring_carrier L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`L:A ring`; `Vs:A->bool`; `O:A ring`; `J:A->bool`;
    `tate_eval1 (O:A ring,J:A->bool)`] TTA_EV1_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC TATE_EVAL1_FUN);;

let TATE_CURVE_GROUP = prove
 (`!(L:A ring) Vs O J q.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\ q IN J
        ==> group_carrier(ec_group(tate_curve (L,O,J) q)) =
            ec_points(tate_curve (L,O,J) q) /\
            group_id(ec_group(tate_curve (L,O,J) q)) = NONE /\
            group_inv(ec_group(tate_curve (L,O,J) q)) =
            ec_neg(tate_curve (L,O,J) q) /\
            group_mul(ec_group(tate_curve (L,O,J) q)) =
            ec_add(tate_curve (L,O,J) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tate_curve] THEN
  MATCH_MP_TAC EC_GROUP THEN REWRITE_TAC[RING_0; RING_1] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC TATE_EVAL1_IN_CARRIER THEN
  EXISTS_TAC `Vs:A->bool` THEN
  ASM_REWRITE_TAC[TATE_QSERIES_PROPERTIES]);;

(* ------------------------------------------------------------------------- *)
(* The evaluations of XH and YH through those of X1 and Y1: the evaluation   *)
(* is a ring homomorphism on the series with m 0 <= 2 m 1 + c that sends u   *)
(* to w.                                                                     *)
(* ------------------------------------------------------------------------- *)

let TATE_EVAL2_XH_YH = prove
 (`!(O:A ring) J w t.
        ring_ideal O J /\ adically_complete O J /\
        w IN ring_carrier O /\ t IN J
        ==> tate_eval2 (O,J) tate_x1_series w t IN ring_carrier O /\
            tate_eval2 (O,J) tate_y1_series w t IN ring_carrier O /\
            tate_eval2 (O,J) tate_xh_series w t =
            ring_add O w
             (ring_mul O (ring_pow O (ring_sub O (ring_1 O) w) 2)
                         (tate_eval2 (O,J) tate_x1_series w t)) /\
            tate_eval2 (O,J) tate_yh_series w t =
            ring_add O (ring_pow O w 2)
             (ring_mul O (ring_pow O (ring_sub O (ring_1 O) w) 3)
                         (tate_eval2 (O,J) tate_y1_series w t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:A ring`; `J:A->bool`; `tate_eval2 (O:A ring,J:A->bool)`;
                 `w:A`; `t:A`] EVC_EV2_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC TATE_EVAL2_FUN; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:A ring`; `J:A->bool`; `tate_eval2 (O:A ring,J:A->bool)`;
                 `w:A`; `t:A`] EVC_EV2_HOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC TATE_EVAL2_FUN; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `S:((num->num)->int)ring`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (LABEL_TAC "mem")))) THEN
  SUBGOAL_THEN
   `poly_var integer_ring (0:num) IN ring_carrier S /\
    tate_x1_series IN ring_carrier S /\ tate_y1_series IN ring_carrier S`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REMOVE_THEN "mem" MATCH_MP_TAC THENL
     [EXISTS_TAC `1` THEN REWRITE_TAC[poly_var; INTEGER_RING] THEN
      GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[monomial_var] THEN
      REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN ARITH_TAC;
      EXISTS_TAC `0` THEN GEN_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP (CONJUNCT1 TATE_SERIES_SUPPORT)) THEN
      MESON_TAC[ARITH_RULE `2 <= k ==> ~(k = 0) /\ ~(k = 1)`; ADD_CLAUSES];
      EXISTS_TAC `0` THEN GEN_TAC THEN
      DISCH_THEN(MP_TAC o MATCH_MP
       (CONJUNCT1(CONJUNCT2 TATE_SERIES_SUPPORT))) THEN
      MESON_TAC[ARITH_RULE `2 <= k ==> ~(k = 0) /\ ~(k = 1)`; ADD_CLAUSES]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun l -> ASSUME_TAC(BETA_RULE(MATCH_MP l th)))
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB;
      RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_1] THEN
    ASSUME_TAC(BETA_RULE(MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th))) THEN
  SUBGOAL_THEN
   `ring_sub S (ring_1 S) (poly_var integer_ring 0) IN
    ring_carrier (S:((num->num)->int)ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow S (poly_var integer_ring 0) 2 IN
    ring_carrier (S:((num->num)->int)ring) /\
    ring_pow S (ring_sub S (ring_1 S) (poly_var integer_ring 0)) 2 IN
    ring_carrier S /\
    ring_pow S (ring_sub S (ring_1 S) (poly_var integer_ring 0)) 3 IN
    ring_carrier S`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul S
      (ring_pow S (ring_sub S (ring_1 S) (poly_var integer_ring 0)) 2)
      tate_x1_series IN ring_carrier (S:((num->num)->int)ring) /\
    ring_mul S
      (ring_pow S (ring_sub S (ring_1 S) (poly_var integer_ring 0)) 3)
      tate_y1_series IN ring_carrier S`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[tate_xh_series; tate_yh_series; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The supports of XH and YH: no variable but u and t, and the exponent      *)
(* of u at most twice that of t plus a constant: the form in which           *)
(* TATE_BOUNDED2_MIXED and the mixed evaluation read a series.               *)
(* ------------------------------------------------------------------------- *)

let TATE_XH_YH_SUPPORT = prove
 (`?c. (!m. ~(tate_xh_series m = &0)
            ==> m 0 <= 2 * m 1 + c /\
                (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0)) /\
       (!m. ~(tate_yh_series m = &0)
            ==> m 0 <= 2 * m 1 + c /\
                (!i. ~(i = 0) /\ ~(i = 1) ==> m i = 0))`,
  X_CHOOSE_TAC `c:num` TATE_LAW_BOUND THEN EXISTS_TAC `c:num` THEN
  SUBGOAL_THEN
   `tate_xh_series IN ring_carrier(powser_ring integer_ring {0,1}) /\
    tate_yh_series IN ring_carrier(powser_ring integer_ring {0,1})`
  MP_TAC THENL
   [SUBGOAL_THEN
     `poly_var integer_ring 0 IN
      ring_carrier(powser_ring integer_ring {0,1}) /\
      tate_x1_series IN ring_carrier(powser_ring integer_ring {0,1}) /\
      tate_y1_series IN ring_carrier(powser_ring integer_ring {0,1})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[POWSER_VAR; IN_INSERT] THEN CONJ_TAC THEN
      MATCH_MP_TAC TATE_SUPPORT2_POWSER_CARRIER THEN
      MESON_TAC[TATE_SERIES_SUPPORT];
      ALL_TAC] THEN
    REWRITE_TAC[tate_xh_series; tate_yh_series] THEN
    SUBGOAL_THEN
     `ring_add (powser_ring integer_ring (:num)) =
      ring_add (powser_ring integer_ring {0,1}) /\
      ring_mul (powser_ring integer_ring (:num)) =
      ring_mul (powser_ring integer_ring {0,1}) /\
      ring_sub (powser_ring integer_ring (:num)) =
      ring_sub (powser_ring integer_ring {0,1}) /\
      ring_pow (powser_ring integer_ring (:num)) =
      ring_pow (powser_ring integer_ring {0,1}) /\
      ring_1 (powser_ring integer_ring (:num)) =
      ring_1 (powser_ring integer_ring {0,1})`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (powser_ring integer_ring {0,1})
        (ring_1 (powser_ring integer_ring {0,1}))
        (poly_var integer_ring 0) IN
      ring_carrier(powser_ring integer_ring {0,1})`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_ADD THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; poly_vars; monomial_vars;
                SUBSET; IN_INSERT; NOT_IN_EMPTY; INTEGER_RING] THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := tatelaw_saved_interface;;
type_invention_error := tatelaw_saved_tie;;
