(* ========================================================================= *)
(* Tate's series as integer power series: the constants of the identities    *)
(* TATE_SERIES_CURVE, TATE_SERIES_ADDITION and TATE_SERIES_INVERSION. The    *)
(* file needs only HOL Light's core; mf_tateinterface.ml proves the          *)
(* identities and the support bounds TATE_SERIES_SUPPORT and                 *)
(* TATE_SUBSTITUTION_SUPPORT for them.                                       *)
(*                                                                           *)
(*   tate_x1_series, tate_y1_series, tate_a4_series and tate_a6_series: the  *)
(*   parts q^n, n >= 1, of Tate's X and Y and the coefficients a4 and a6, in *)
(*   the variables u (0) and t (1) with q = u t; the coefficient of u^i t^n  *)
(*   is a sum over the divisors d of n:                                      *)
(*     X1: d [i = n + d] + d [i + d = n] - 2 d [i = n],                      *)
(*     Y1: d(d-1)/2 [i = n + d] - d(d+1)/2 [i + d = n] + d [i = n],          *)
(*     a4: -5 d^3 [i = n], a6: -(5 d^3 + 7 d^5)/12 [i = n].                  *)
(*                                                                           *)
(*   tate_swap2, tate_at_u3, tate_at_v3 and tate_at_uv3: a series in (u, t)  *)
(*   with u and t swapped (the inversion u |-> q/u), and taken in three      *)
(*   variables u, v, s (0, 1, 2) with q = u v s at the points u (t = v s),   *)
(*   v (t = u s) and u v (t = s).                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The q >= 1 parts of Tate's X and Y and the coefficients a4, a6 as integer *)
(* power series in u (variable 0) and t (variable 1), with q = u t: the      *)
(* coefficient of u^i t^n is a sum over the divisors d of n >= 1, from the   *)
(* monomials q^n u^(+-d) = u^(n +- d) t^n.                                   *)
(* ------------------------------------------------------------------------- *)

let tate_x1_series = new_definition
 `tate_x1_series =
    \m. if (!i. 2 <= i ==> m i = 0) /\ 1 <= m 1
        then isum {d | d divides m 1}
               (\d. (if m 0 = m 1 + d then &d else &0) +
                    (if m 0 + d = m 1 then &d else &0) -
                    (if m 0 = m 1 then &2 * &d else &0))
        else &0`;;

let tate_y1_series = new_definition
 `tate_y1_series =
    \m. if (!i. 2 <= i ==> m i = 0) /\ 1 <= m 1
        then isum {d | d divides m 1}
               (\d. (if m 0 = m 1 + d then &((d * (d - 1)) DIV 2) else &0) -
                    (if m 0 + d = m 1 then &((d * (d + 1)) DIV 2) else &0) +
                    (if m 0 = m 1 then &d else &0))
        else &0`;;

let tate_a4_series = new_definition
 `tate_a4_series =
    \m. if (!i. 2 <= i ==> m i = 0) /\ 1 <= m 1 /\ m 0 = m 1
        then --(&5 * isum {d | d divides m 1} (\d. &d pow 3))
        else &0`;;

let tate_a6_series = new_definition
 `tate_a6_series =
    \m. if (!i. 2 <= i ==> m i = 0) /\ 1 <= m 1 /\ m 0 = m 1
        then --isum {d | d divides m 1}
                    (\d. &((5 * d EXP 3 + 7 * d EXP 5) DIV 12))
        else &0`;;

(* ------------------------------------------------------------------------- *)
(* Substitutions: the swap u <-> t (the inversion u |-> q/u under q = u t),  *)
(* and in three variables u, v, s (variables 0, 1, 2) with q = u v s, a      *)
(* series in (u, t) taken at the points u (t = v s), v (t = u s) and u v     *)
(* (t = s).                                                                  *)
(* ------------------------------------------------------------------------- *)

let tate_swap2 = new_definition
 `tate_swap2 (p:(num->num)->int) =
    \m. if (!i. 2 <= i ==> m i = 0)
        then p (\i. if i = 0 then m 1 else if i = 1 then m 0 else 0)
        else &0`;;

let tate_at_u3 = new_definition
 `tate_at_u3 (p:(num->num)->int) =
    \m. if (!i. 3 <= i ==> m i = 0) /\ m 1 = m 2
        then p (\i. if i = 0 then m 0 else if i = 1 then m 1 else 0)
        else &0`;;

let tate_at_v3 = new_definition
 `tate_at_v3 (p:(num->num)->int) =
    \m. if (!i. 3 <= i ==> m i = 0) /\ m 0 = m 2
        then p (\i. if i = 0 then m 1 else if i = 1 then m 0 else 0)
        else &0`;;

let tate_at_uv3 = new_definition
 `tate_at_uv3 (p:(num->num)->int) =
    \m. if (!i. 3 <= i ==> m i = 0) /\ m 0 = m 1
        then p (\i. if i = 0 then m 0 else if i = 1 then m 2 else 0)
        else &0`;;
