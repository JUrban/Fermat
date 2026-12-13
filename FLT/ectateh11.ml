(* ========================================================================= *)
(* Semistable flatness and the Frey flatness statement, from the series      *)
(* identities of the Tate curve (H11 below: TATE_SERIES_IDENTITIES of        *)
(* FLT/localfield_tate.ml):                                                  *)
(*                                                                           *)
(*   H11 gives the Kummer step for its one-variable Tate series a4 = -5 s_3  *)
(*   and a6 = -(5 s_3 + 7 s_5)/12 (TATE_H11_KUMMER_FLAT, TATE_KUMMER_FLAT at *)
(*   the explicit series)                                                    *)
(*   for a curve over Z semistable and peu ramifiee at an odd prime p,       *)
(*   E[p](c) is flat over Z_p (EC_FLAT_GALOIS_MODULE_SEMISTABLE), rho_{E,p}  *)
(*   is flat at p (EC_GALOIS_REP_FLAT_AT_SEMISTABLE, the Frey flatness       *)
(*   statement), also along a base change of the coefficients                *)
(*   (EC_GALOIS_REP_FLAT_AT_SEMISTABLE_BASE_CHANGE); the theorems of         *)
(*   ecflatsemi.ml with the Kummer step discharged                           *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 12 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectatekummer.ml";;
needs "Elliptic/ecflatsemi.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectateh11_iface = !the_interface;;
let ellport_ectateh11_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Kummer step for the explicit Tate series.                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The one-variable series A4Q, A6Q and their diagonals.                     *)
(* ------------------------------------------------------------------------- *)

let HXF_A46Q_FACTS = prove
 (`!A4Q A6Q.
     A4Q = (\m:num->num.
              if (!k. 1 <= k ==> m k = 0) /\ 1 <= m 0
              then --(&5 * isum {d | d divides m 0} (\d. &d pow 3))
              else &0) /\
     A6Q = (\m:num->num.
              if (!k. 1 <= k ==> m k = 0) /\ 1 <= m 0
              then --(isum {d | d divides m 0}
                        (\d. (&5 * &d pow 3 + &7 * &d pow 5) div &12))
              else &0)
     ==> A4Q IN ring_carrier(powser_ring integer_ring {0}) /\
         A4Q monomial_1 = &0 /\
         A6Q IN ring_carrier(powser_ring integer_ring {0}) /\
         A6Q monomial_1 = &0 /\ A6Q (monomial_var 0) = --(&1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[RING_CARRIER_POWSER_RING; IN_ELIM_THM; INTEGER_RING; IN_UNIV;
              EVA_MONOMIAL_0; monomial_1; monomial_var] THEN
  SIMP_TAC[ARITH_RULE `1 <= (k:num) ==> ~(k = 0)`] THEN
  REWRITE_TAC[ARITH; DIVIDES_ONE; SING_GSPEC; ISUM_SING] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let HXF_DIAG = prove
 (`!A4 A6 A4Q A6Q.
     A4 = (\m:num->num.
             if (!k. 2 <= k ==> m k = 0) /\ 1 <= m 1 /\ m 0 = m 1
             then --(&5 * isum {d | d divides m 1} (\d. &d pow 3))
             else &0) /\
     A6 = (\m:num->num.
             if (!k. 2 <= k ==> m k = 0) /\ 1 <= m 1 /\ m 0 = m 1
             then --(isum {d | d divides m 1}
                       (\d. (&5 * &d pow 3 + &7 * &d pow 5) div &12))
             else &0) /\
     A4Q = (\m:num->num.
              if (!k. 1 <= k ==> m k = 0) /\ 1 <= m 0
              then --(&5 * isum {d | d divides m 0} (\d. &d pow 3))
              else &0) /\
     A6Q = (\m:num->num.
              if (!k. 1 <= k ==> m k = 0) /\ 1 <= m 0
              then --(isum {d | d divides m 0}
                        (\d. (&5 * &d pow 3 + &7 * &d pow 5) div &12))
              else &0)
     ==> A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                   then A4Q (\i. if i = 0 then m 0 else 0) else &0) /\
         A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                   then A6Q (\i. if i = 0 then m 0 else 0) else &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
  CONJ_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:num->num` THEN BETA_TAC THEN
  SIMP_TAC[ARITH_RULE `1 <= (k:num) ==> ~(k = 0)`] THEN
  ASM_CASES_TAC `(m:num->num) 0 = m 1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `!k. 2 <= k ==> (m:num->num) k = 0` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Support bounds m 0 <= 2 m 1 + c in powser_ring integer_ring (:num):       *)
(* products add the constants, sums keep a common one.                       *)
(* ------------------------------------------------------------------------- *)

let HXF_BOUND_MUL = prove
 (`!(p:(num->num)->int) q a b.
        (!n. ~(p n = &0) ==> n 0 <= 2 * n 1 + a) /\
        (!n. ~(q n = &0) ==> n 0 <= 2 * n 1 + b)
        ==> !m. ~(ring_mul (powser_ring integer_ring (:num)) p q m = &0)
                ==> m 0 <= 2 * m 1 + a + b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p") (LABEL_TAC "q")) THEN
  X_GEN_TAC `m:num->num` THEN
  REWRITE_TAC[GSYM NOT_LT; CONTRAPOS_THM; TSA_POWSER_COEFF] THEN
  DISCH_TAC THEN
  REWRITE_TAC[poly_mul; INTEGER_RING_SUM; INTEGER_RING] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`m1:num->num`; `m2:num->num`] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  POP_ASSUM(MP_TAC o REWRITE_RULE[monomial_mul]) THEN
  REWRITE_TAC[INT_ENTIRE] THEN
  ASM_CASES_TAC `(p:(num->num)->int) m1 = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(q:(num->num)->int) m2 = &0` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "p" (MP_TAC o SPEC `m1:num->num`) THEN
  REMOVE_THEN "q" (MP_TAC o SPEC `m2:num->num`) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let HXF_BOUND_POW = prove
 (`!(p:(num->num)->int) a.
        (!n. ~(p n = &0) ==> n 0 <= 2 * n 1 + a)
        ==> !k m. ~(ring_pow (powser_ring integer_ring (:num)) p k m = &0)
                  ==> m 0 <= 2 * m 1 + k * a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; TSA_POWSER_COEFF; MULT_CLAUSES; ADD_CLAUSES] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[monomial_1] THEN
    ARITH_TAC;
    REWRITE_TAC[ring_pow] THEN
    MP_TAC(ISPECL [`p:(num->num)->int`;
                   `ring_pow (powser_ring integer_ring (:num))
                      (p:(num->num)->int) k`;
                   `a:num`; `k * a:num`] HXF_BOUND_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num->num`) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC]);;

let HXF_BOUND_ADD = prove
 (`!(p:(num->num)->int) q a b c.
        (!n. ~(p n = &0) ==> n 0 <= 2 * n 1 + a) /\
        (!n. ~(q n = &0) ==> n 0 <= 2 * n 1 + b) /\ a <= c /\ b <= c
        ==> (!m. ~(ring_add (powser_ring integer_ring (:num)) p q m = &0)
                 ==> m 0 <= 2 * m 1 + c) /\
            (!m. ~(ring_sub (powser_ring integer_ring (:num)) p q m = &0)
                 ==> m 0 <= 2 * m 1 + c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:num->num. ~((p:(num->num)->int) m = &0) \/
                 ~((q:(num->num)->int) m = &0)
                 ==> m 0 <= 2 * m 1 + c`
  MP_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `x <= y + a /\ (a:num) <= c ==> x <= y + c`];
    REWRITE_TAC[TSA_POWSER_COEFF] THEN DISCH_TAC THEN
    CONJ_TAC THEN X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[INT_ARITH
     `!x y:int. ~(x + y = &0) ==> ~(x = &0) \/ ~(y = &0)`] THEN
    REWRITE_TAC[INT_ARITH
     `!x y:int. ~(x - y = &0) ==> ~(x = &0) \/ ~(y = &0)`]]);;

let HXF_BOUND_BASIC = prove
 (`(!n. ~(ring_1 (powser_ring integer_ring (:num)) n = &0)
        ==> n 0 <= 2 * n 1 + 0) /\
   (!n. ~(poly_var integer_ring (0:num) n = &0) ==> n 0 <= 2 * n 1 + 1)`,
  REWRITE_TAC[TSA_POWSER_COEFF] THEN CONJ_TAC THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[monomial_1; monomial_var; ARITH_EQ] THEN
  ARITH_TAC);;

let HXF_XHYH_BOUND_ABS = prove
 (`!(u:(num->num)->int) Du X1 Y1.
     (!n. ~(u n = &0) ==> n 0 <= 2 * n 1 + 1) /\
     (!n. ~(Du n = &0) ==> n 0 <= 2 * n 1 + 1) /\
     (!n. ~(X1 n = &0) ==> n 0 <= 2 * n 1 + 0) /\
     (!n. ~(Y1 n = &0) ==> n 0 <= 2 * n 1 + 0)
     ==> !m. ~(ring_add (powser_ring integer_ring (:num)) u
                (ring_mul (powser_ring integer_ring (:num))
                   (ring_pow (powser_ring integer_ring (:num)) Du 2) X1) m =
               &0) \/
             ~(ring_add (powser_ring integer_ring (:num))
                (ring_pow (powser_ring integer_ring (:num)) u 2)
                (ring_mul (powser_ring integer_ring (:num))
                   (ring_pow (powser_ring integer_ring (:num)) Du 3) Y1) m =
               &0)
             ==> m 0 <= 2 * m 1 + 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Du:(num->num)->int`; `1`] HXF_BOUND_POW) THEN
  MP_TAC(ISPECL [`u:(num->num)->int`; `1`] HXF_BOUND_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_pow (powser_ring integer_ring (:num)) (Du:(num->num)->int) 2`;
    `X1:(num->num)->int`; `2 * 1`; `0`] HXF_BOUND_MUL) THEN
  MP_TAC(ISPECL
   [`ring_pow (powser_ring integer_ring (:num)) (Du:(num->num)->int) 3`;
    `Y1:(num->num)->int`; `3 * 1`; `0`] HXF_BOUND_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`u:(num->num)->int`;
    `ring_mul (powser_ring integer_ring (:num))
       (ring_pow (powser_ring integer_ring (:num)) (Du:(num->num)->int) 2)
       (X1:(num->num)->int)`;
    `1`; `2 * 1 + 0`; `3`] HXF_BOUND_ADD) THEN
  MP_TAC(ISPECL
   [`ring_pow (powser_ring integer_ring (:num)) (u:(num->num)->int) 2`;
    `ring_mul (powser_ring integer_ring (:num))
       (ring_pow (powser_ring integer_ring (:num)) (Du:(num->num)->int) 3)
       (Y1:(num->num)->int)`;
    `2 * 1`; `3 * 1 + 0`; `3`] HXF_BOUND_ADD) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MESON_TAC[]);;

let HXF_XHYH_BOUND = prove
 (`!R u Du X1 Y1 XH YH.
     R = powser_ring integer_ring (:num) /\
     u = poly_var integer_ring (0:num) /\
     Du = ring_sub R (ring_1 R) u /\
     (!m. ~(X1 m = &0)
          ==> m 0 <= 2 * m 1 /\ (!k. ~(k = 0) /\ ~(k = 1) ==> m k = 0)) /\
     (!m. ~(Y1 m = &0)
          ==> m 0 <= 2 * m 1 /\ (!k. ~(k = 0) /\ ~(k = 1) ==> m k = 0)) /\
     XH = ring_add R u (ring_mul R (ring_pow R Du 2) X1) /\
     YH = ring_add R (ring_pow R u 2) (ring_mul R (ring_pow R Du 3) Y1)
     ==> ?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  EXISTS_TAC `3` THEN MATCH_MP_TAC HXF_XHYH_BOUND_ABS THEN
  REWRITE_TAC[HXF_BOUND_BASIC] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_1 (powser_ring integer_ring (:num))`;
                   `poly_var integer_ring (0:num)`; `0`; `1`; `1`]
                  HXF_BOUND_ADD) THEN
    REWRITE_TAC[HXF_BOUND_BASIC; LE_REFL; LE_0] THEN SIMP_TAC[];
    REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Tactic: introduce the variables defined in the antecedent of a labelled   *)
(* universal hypothesis, with the same names, labelled by them.              *)
(* ------------------------------------------------------------------------- *)

let HXF_DEFS_TAC (s:string) : tactic = fun (asl,w as g) ->
  let th = assoc s asl in
  let defs = conjuncts(fst(dest_imp(snd(strip_forall(concl th))))) in
  EVERY (map (fun d ->
    let x,r = dest_eq d in
    X_CHOOSE_THEN x (LABEL_TAC (fst(dest_var x)))
      (EXISTS (mk_exists(x,d),r) (REFL r))) defs) g;;

let hxf_svar s = mk_var(s,`:(num->num)->int`);;

(* ------------------------------------------------------------------------- *)
(* G1. H11 gives the Kummer step for its Tate series: a4 = -5 s_3 and a6 =   *)
(* -(5 s_3 + 7 s_5)/12 as one-variable series in q.                          *)
(* ------------------------------------------------------------------------- *)

let TATE_H11_KUMMER_FLAT = prove
 (`!A4Q A6Q p (c:C ring) h q.
        A4Q = (\m:num->num.
                   if (!k. 1 <= k ==> m k = 0) /\ 1 <= m 0
                   then --(&5 * isum {d | d divides m 0} (\d. &d pow 3))
                   else &0) /\
        A6Q = (\m:num->num.
                   if (!k. 1 <= k ==> m k = 0) /\ 1 <= m 0
                   then --(isum {d | d divides m 0}
                             (\d. (&5 * &d pow 3 + &7 * &d pow 5) div &12))
                   else &0) /\
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        q IN ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)} /\
        ~(q = ring_0(padic_integer_ring p)) /\
        (?e w. ring_unit (padic_integer_ring p) w /\
               q = ring_mul (padic_integer_ring p)
                     (ring_pow (padic_integer_ring p)
                       (padic_integer_map p (&p)) (p * e)) w)
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group
                 (c,ring_1 c,ring_0 c,ring_0 c,
                  (h o padic_integer_inclusion p)
            (powser_extend (integer_ring,padic_integer_ring p)
              (ideal_generated (padic_integer_ring p)
                 {padic_integer_map p (&p)})
              (ring_of_int (padic_integer_ring p))
              (\i:num. q) A4Q),
                  (h o padic_integer_inclusion p)
            (powser_extend (integer_ring,padic_integer_ring p)
              (ideal_generated (padic_integer_ring p)
                 {padic_integer_map p (&p)})
              (ring_of_int (padic_integer_ring p))
              (\i:num. q) A6Q)))
               (ec_tors
                 (c,ring_1 c,ring_0 c,ring_0 c,
                  (h o padic_integer_inclusion p)
            (powser_extend (integer_ring,padic_integer_ring p)
              (ideal_generated (padic_integer_ring p)
                 {padic_integer_map p (&p)})
              (ring_of_int (padic_integer_ring p))
              (\i:num. q) A4Q),
                  (h o padic_integer_inclusion p)
            (powser_extend (integer_ring,padic_integer_ring p)
              (ideal_generated (padic_integer_ring p)
                 {padic_integer_map p (&p)})
              (ring_of_int (padic_integer_ring p))
              (\i:num. q) A6Q)) p))
             (\g. ec_map g)`,
  MP_TAC TATE_SERIES_IDENTITIES THEN
  DISCH_THEN(LABEL_TAC "H11") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["A4Q"; "A6Q"; "p"; "c"; "h"; "q"; "q0"; "qe"] (CONJUNCTS th))) THEN
  HXF_DEFS_TAC "H11" THEN USE_THEN "H11" (MP_TAC o SPEC_ALL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["bX1"; "bY1"; "bA4"; "bA6"; "I1"; "I2a"; "I2b"; "I3x"; "I3y"]
    (CONJUNCTS th))) THEN
  MP_TAC(SPECL (`R:((num->num)->int)ring` ::
                map hxf_svar ["u"; "Du"; "X1"; "Y1"; "A4"; "A6"; "XH"; "YH"])
          TATE_SERIES_STRUCTURE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL (`R:((num->num)->int)ring` ::
                map hxf_svar ["u"; "Du"; "X1"; "Y1"; "XH"; "YH"])
          HXF_XHYH_BOUND) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL (map hxf_svar ["A4Q"; "A6Q"]) HXF_A46Q_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL (map hxf_svar ["A4"; "A6"; "A4Q"; "A6Q"]) HXF_DIAG) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `t:(num->num)->int = v` SUBST_ALL_TAC THENL
   [USE_THEN "t" SUBST1_TAC THEN USE_THEN "v" (ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REMOVE_THEN "XHs" SUBST_ALL_TAC THEN REMOVE_THEN "YHs" SUBST_ALL_TAC THEN
  MATCH_MP_TAC TATE_KUMMER_FLAT THEN
  MAP_EVERY EXISTS_TAC (`R:((num->num)->int)ring` :: map hxf_svar
    ["u"; "v"; "Du"; "Dv"; "Dw"; "Dt"; "XH"; "YH"; "A4"; "A6";
     "XHu"; "XHv"; "XHw"; "YHu"; "YHv"; "YHw"; "Nx"; "Ny"; "Sx"; "Mx"]) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The statements.                                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The common proof: name the series A4Q and A6Q, apply the theorem th of    *)
(* ecflatsemi.ml (instantiated at the target's variables and at A4Q, A6Q),   *)
(* and discharge its Kummer step by TATE_H11_KUMMER_FLAT.                    *)
(* ------------------------------------------------------------------------- *)

let HXC_H11_TAC th =
  LABEL_TAC "g1" TATE_H11_KUMMER_FLAT THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_TAC `A4Q:(num->num)->int`
   (ISPEC `\m:num->num.
             if (!k. 1 <= k ==> m k = 0) /\ 1 <= m 0
             then --(&5 * isum {d | d divides m 0} (\d. &d pow 3))
             else &0` EXISTS_REFL) THEN
  X_CHOOSE_TAC `A6Q:(num->num)->int`
   (ISPEC `\m:num->num.
             if (!k. 1 <= k ==> m k = 0) /\ 1 <= m 0
             then --(isum {d | d divides m 0}
                       (\d. (&5 * &d pow 3 + &7 * &d pow 5) div &12))
             else &0` EXISTS_REFL) THEN
  MP_TAC(SPECL [`A4Q:(num->num)->int`; `A6Q:(num->num)->int`]
    HXF_A46Q_FACTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC th THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `q:num->int->bool` THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REMOVE_THEN "g1" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* G4. The same along a base change F_p -> kk of the coefficients.           *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_FLAT_AT_SEMISTABLE_BASE_CHANGE = prove
 (`!(k:A ring) (c:C ring) hc e (kk:K ring) iota A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hc /\
        ring_monomorphism(k,c) e /\
        FINITE(ring_carrier kk) /\
        ring_homomorphism(integer_mod_ring p,kk) iota /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
         ==> ?e D. ec_disc(integer_ring,A1,A2,A3,A4,A6) =
                   (&p:int) pow (p * e) * D /\
                   ~((&p:int) divides D)) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q)
        ==> galois_rep_flat_at (subfield_generated k {},k) I
             kk {ring_0 kk}
             (\g. ring_matrix_map iota
                   (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p (P,Q) g)) p`,
  HXC_H11_TAC(ISPECL
   [`k:A ring`; `c:C ring`;
    `hc:((num->int->bool)#(num->int->bool)->bool)->C`; `e:A->C`;
    `kk:K ring`; `iota:int->K`;
    `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`;
    `A4Q:(num->num)->int`; `A6Q:(num->num)->int`]
   EC_GALOIS_REP_FLAT_AT_SEMISTABLE_BASE_CHANGE_OF_TATE));;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectateh11_iface;;
type_invention_error := ellport_ectateh11_tie;;
