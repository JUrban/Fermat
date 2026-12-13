(* ========================================================================= *)
(* The ordinary point of the Hecke datum at lam.                             *)
(* The file needs FLT/datumord.ml and FLT/tamecharacter.ml (the latter       *)
(* only for QBAR_INERTIA_GROUP_SUBRING_EQ).                                  *)
(*                                                                           *)
(* RING_VECTOR_LINE_COLUMN_2_INJECTIVE and                                   *)
(* RING_VECTOR_LINE_2_ORDINARY_DESCENT: a line stable under Ds, with Is      *)
(* acting trivially and Fs by scalars on the quotient, descends along an     *)
(* injective ring map (RING_VECTOR_LINE_COLUMN_2_POINTS at n = 1, and the    *)
(* proof of GALOIS_REP_ORDINARY_AT_JOINTLY_INJECTIVE, both of                *)
(* FLT/ordinarypoints.ml).                                                   *)
(*                                                                           *)
(* GALOIS_REP_POINT_STABLE_LINE_DESCENT: let rT be an adic representation    *)
(* over a local ring Tr with absolutely irreducible residual, piT0 : Tr -> O *)
(* a point, and hh : O -> b an injective, unit-reflecting map to a DVR b     *)
(* carrying an adic representation rb with the Frobenius traces and          *)
(* determinants of hh o piT0 o rT away from S, M and lam and, at every place *)
(* over lam, a stable line with trivial inertia and Frobenius acting by      *)
(* hh(chi' Ulam) on the quotient. Then piT0 o rT has such a line over O,     *)
(* with Frobenius acting by chi' Ulam (base change and equivalence by        *)
(* characteristic polynomials, transport of the line, descent along hh).     *)
(*                                                                           *)
(* HECKE_LOCAL_ALGEBRA_POINT_STABLE_LINE_FROBENIUS_OF_UNIT_U_OF_ADIC_REP:    *)
(* the case Tr = hecke_local_algebra O HA kf pl theta. The statement is the  *)
(* text of the row FROBP                                                     *)
(* (HECKE_LOCAL_ALGEBRA_POINT_STABLE_LINE_FROBENIUS_OF_UNIT_U) with the      *)
(* clause of the row FROBQ (IMF_TSIDE_1B) at a := O, al p := chi'(inc(Ttl    *)
(* p)), q := lam, uq := chi' Ulam,                                           *)
(* S := S DELETE lam as one extra antecedent.                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "FLT/datumord.ml";;
needs "FLT/tamecharacter.ml";;

(* ------------------------------------------------------------------------- *)
(* Descent of a stable line along an injective ring map.                     *)
(* ------------------------------------------------------------------------- *)

let RING_VECTOR_LINE_COLUMN_2_INJECTIVE = prove
 (`!(Tr:E ring) (R:X ring) (chi:E->X) (P:E^2^2) (m:E^2^2) z.
        ring_homomorphism(Tr,R) chi /\
        (!x. x IN ring_carrier Tr /\ chi x = ring_0 R ==> x = ring_0 Tr) /\
        ring_matrix Tr P /\ ring_unit Tr (ring_matrix_det Tr P) /\
        ring_matrix Tr m /\ z IN ring_carrier Tr
        ==> (ring_matrix_vector_mul R (ring_matrix_map chi m)
               (lambda k. ring_matrix_map chi P$k$1) IN
             ring_vector_line R (lambda k. ring_matrix_map chi P$k$1)
             ==> ring_matrix_vector_mul Tr m (lambda k. P$k$1) IN
                 ring_vector_line Tr (lambda k. P$k$1)) /\
            ((!y:X^2. ring_vector R y
                      ==> ((lambda k. ring_sub R
                             (ring_matrix_vector_mul R
                               (ring_matrix_map chi m) y$k)
                             (ring_mul R (chi z) (y$k))):X^2) IN
                          ring_vector_line R
                            (lambda k. ring_matrix_map chi P$k$1))
             ==> !x:E^2. ring_vector Tr x
                         ==> ((lambda k. ring_sub Tr
                                (ring_matrix_vector_mul Tr m x$k)
                                (ring_mul Tr z (x$k))):E^2) IN
                             ring_vector_line Tr (lambda k. P$k$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`Tr:E ring`; `(\i:num. (R:X ring))`; `(\i:num. (chi:E->X))`; `1`;
    `P:E^2^2`; `m:E^2^2`; `z:E`] RING_VECTOR_LINE_COLUMN_2_POINTS)) THEN
  REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`; FORALL_UNWIND_THM2] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;
