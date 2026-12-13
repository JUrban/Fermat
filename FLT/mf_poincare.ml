(* ========================================================================= *)
(* The Poincare series of weight k >= 3, level N and character chi, part 1:  *)
(* the definition, absolute convergence, the transformation law under        *)
(* Gamma0(N) and holomorphy on the upper half plane.                         *)
(*                                                                           *)
(* Every coprime pair x = (c,d) is the bottom row of a matrix pcomp x of     *)
(* SL2(Z) (PCOMP), and two such matrices differ by a translation on the left *)
(* (PCOMP_SHIFT). Since e_m(w) = nome 1 w pow m is invariant under           *)
(* translations (EM_SLASH_TPOW), e_m | A depends only on the bottom row of A *)
(* (SLASH_PCOMP). The Poincare series is (pterm, poincare)                   *)
(*   P_m(z) = 1/2 sum over (c,d) in eisnhset N of                            *)
(*            cnj(chi(d)) (e_m | pcomp(c,d))(z).                             *)
(* Its terms are bounded by |cz+d|^(-k) (PTERM_BOUND), hence by eisK(z)^k    *)
(* max(|c|,|d|)^(-k) (PTERM_SHELL), and the series converges absolutely      *)
(* (PTERM_USUMMABLE).                                                        *)
(*                                                                           *)
(* For B in Gamma0(N) the bottom row of pcomp(x) B is rowmul x B and the     *)
(* character values match (PTERM_CHAR, PTERM_SLASH), so reindexing the sum   *)
(* gives P_m | B = chi(d_B) P_m (POINCARE_SLASH).                            *)
(*                                                                           *)
(* Holomorphy comes from a Weierstrass M-test for unordered sums: a          *)
(* family_sum of holomorphic functions which near each point is dominated by *)
(* a fixed summable family is holomorphic (HOLOMORPHIC_USUM, via             *)
(* USUMMABLE_TAIL and HOLOMORPHIC_UNIFORM_SEQUENCE; HOLOMORPHIC_USUM_INT2    *)
(* for families indexed by int#int). The terms are dominated on cball(z, Im  *)
(* z / 2) (PTERM_LOCAL_BOUND), so P_m is holomorphic (POINCARE_HOLOMORPHIC). *)
(* POINCARE_GAMMA0 collects the two properties.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 27 theorems of this file are kept.   *)

needs "FLT/mf_newform_level.ml";;
let mf_poincare_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Poincare series and its absolute convergence for k >= 3.              *)
(* ------------------------------------------------------------------------- *)

let JFAC_CD = prove
 (`!A z. automorphy_factor A z =
         Cx(real_of_int(A$2$1)) * z + Cx(real_of_int(A$2$2))`,
  REWRITE_TAC[FORALL_MAT2; AUTOMORPHY_FACTOR_MAT2; RING_MAT2_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* Modularity: P_m | B = chi(d(B)) P_m for B in Gamma0(N).                   *)
(* ------------------------------------------------------------------------- *)

let USUM_COMPLEX_LMUL = prove
 (`!s f:A->complex c. family_summable s f ==> family_sum s (\x. c * f x) = c *
  family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_SIMP_TAC[USUMS_USUM]);;

(* ------------------------------------------------------------------------- *)
(* Local bounds for the terms, and holomorphy of the Poincare series.        *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_poincare_saved_interface;;
