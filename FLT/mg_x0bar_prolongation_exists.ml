(* ========================================================================= *)
(* The Gauss prolongation of a valuation over a prime q to the function      *)
(* field of X_0(N q) over the algebraic numbers, for q not dividing N.       *)
(*                                                                           *)
(* X0F_REGULAR_PROLONGATION_EXISTS: let k0 be an algebraically closed field  *)
(* that is algebraic over the rationals by hq, N a natural number that is    *)
(* not zero, q a prime that does not divide N, v a valuation ring of k0 with *)
(* a maximal ideal m that contains q, and (kr,res) a residue field of v: kr  *)
(* is a field and res is a ring homomorphism from v onto kr that vanishes    *)
(* exactly at 0 and at the elements of v whose inverse is not in v. Let F be *)
(* the function field of X_0(N q) over k0 (the base change to k0, inside the *)
(* Laurent series over k0, of the field generated over the rationals by the  *)
(* series j(q^d) for the divisors d of N q). Then there are a subring w1 of  *)
(* F and a map r1 such that (w1,r1) is a regular prolongation of v to F      *)
(* whose residue field is the full function field of X_0(N) over kr, with    *)
(* the constants of v reduced by res, and such that                          *)
(*                                                                           *)
(* - a function f of F lies in w1 exactly when f y = x for two Laurent       *)
(*   series x and y with all coefficients in v, where the reduction of the   *)
(*   coefficients of y is not zero;                                          *)
(*                                                                           *)
(* - every function of F with all coefficients in v lies in w1, and r1 takes *)
(*   it to the reduction of its coefficients.                                *)
(*                                                                           *)
(* This is the theorem                                                       *)
(* EXISTS_REGULAR_PROLONGATION_MODULAR_FUNCTION_FIELD_BAR_MUL of             *)
(* FLT/modcurve_prolongmul.ml with the variables under the names under       *)
(* which the files on the model of X_0(N q) read it, and with two            *)
(* antecedents that it does not ask: that k0 is algebraically closed and     *)
(* that k0 is algebraic over the rationals (that theorem asks a field k0     *)
(* with a homomorphism from the rationals). That theorem says "res vanishes  *)
(* on v exactly at the elements of the maximal ideal m" where this one says  *)
(* "exactly at 0 and at the elements of v whose inverse is not in v": the    *)
(* two say the same, since the maximal ideal of a valuation ring is its set  *)
(* of nonunits (VALUATION_SUBRING_MAXIMAL_IDEAL).                            *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0bar_prolongation_exists_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_prolongmul.ml";;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := true;;

let mg_x0bar_prolongation_exists_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The prolongation with its ring of integers and its residue map            *)
(* ------------------------------------------------------------------------- *)

let X0F_REGULAR_PROLONGATION_EXISTS = prove
 (`!(k0:B ring) (hq:real->B) N q v m (kr:C ring) (res:B->C).
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       ~(q divides N) /\
   valuation_lies_over k0 (v,m) q /\ field kr /\
       ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v)))
   ==> ?w1 r1.
         regular_prolongation (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) v
           (x0_function_field_full kr N,laurent_const kr o res) (w1,r1) /\
         (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q))
              ==> (f IN w1 <=>
                   ?x y. x IN laurent_integral_coeffs k0 v /\
                         y IN laurent_integral_coeffs k0 v /\
                         ~(laurent_coeffmap (k0,kr) res y =
                           ring_0(laurent_field kr)) /\
                         ring_mul (laurent_field k0) f y = x)) /\
         (!y. y IN laurent_integral_coeffs k0 v /\ y IN
             ring_carrier(modular_function_field_bar k0 hq (N * q))
              ==> y IN w1 /\ r1 y = laurent_coeffmap (k0,kr) res y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  (* the maximal ideal of a valuation ring is its set of nonunits: res   *)
  (* vanishes on v exactly at the elements of m                          *)
  SUBGOAL_THEN `!a:B. a IN v ==> ((res:B->C) a = ring_0 kr <=> a IN m)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `kr:C ring`; `res:B->C`]
   EXISTS_REGULAR_PROLONGATION_MODULAR_FUNCTION_FIELD_BAR_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_x0bar_prolongation_exists_saved_interface;;
type_invention_error := mg_x0bar_prolongation_exists_saved_tie;;
