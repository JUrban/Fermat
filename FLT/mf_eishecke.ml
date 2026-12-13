(* ========================================================================= *)
(* Hecke theory of the Eisenstein space. For an admissible quintuple         *)
(* q = (u,v,t,psi,xi) the dilate E(t z) of the Eisenstein series with        *)
(* characters (eisdil k q for k >= 3, eis2fam q for k = 2) is an eigenform   *)
(* of the Hecke operator T_p for every prime p not dividing N, with          *)
(* eigenvalue eisval k q p = psi(p) + xi(p) p^(k-1) (EISDIL_HECKE,           *)
(* EISCHAR2_HECKE, EIS2FAM_HECKE). The eigenvalues at the large primes       *)
(* determine (u,v,psi,xi) (EISVAL_SEPARATE), and for k >= 3 no nonzero cusp  *)
(* form has such eigenvalues (CUSP_EISVAL_ZERO). So the simultaneous         *)
(* eigenspace in M_k(N,chi) for the eigenvalues of (u,v,psi,xi) is spanned   *)
(* by the dilates over t (EISENSTEIN_EIGENSPACE), every eigenform for k >= 3 *)
(* is a cusp form or lies in one such span (EIGENFORM_EISENSTEIN_OR_CUSP),   *)
(* and for k = 2 the eigenspace is the span plus a cusp form with the same   *)
(* eigenvalues (EISENSTEIN2_EIGENSPACE). Finally                             *)
(*   dim M_2(Gamma1(N)) + 1 = sum_chi #(eisadm 2 N chi) + dim S_2(Gamma1(N)) *)
(* (FDIM_MODULAR_FORM_GAMMA1_2), as in mf_eisdim.ml for k >= 3.              *)
(*                                                                           *)
(* The eigenvalues. The Hecke operator heckew wt p k depends only on wt at   *)
(* the divisors of p (HECKEW_WT_EQ), where chi agrees with psi xi for p not  *)
(* dividing N. It commutes with the dilation by t (HECKEW_DILATE_QEXP1,      *)
(* t | N), and the q-expansion gives the eigenvalue of eischar2 as for       *)
(* eischar in mf_eischar.ml. For u = v = 1,                                  *)
(* e2level t = -24 (E(z) - t E(t z)) with E = eischar2 1 1 1 1               *)
(* (EISCHAR2_TRIVIAL).                                                       *)
(*                                                                           *)
(* Separation. If psi(p) + xi(p) p^(k-1) = psi1(p) + xi1(p) p^(k-1) for all  *)
(* large primes p, then |xi(p) - xi1(p)|^2 p <= 4 there, so xi = xi1 on the  *)
(* units (PRIMES_PERIODIC_ZERO), then psi = psi1, and PRIMCHAR_UNIQUE        *)
(* identifies the primitive characters. For a cusp form with a(m) /= 0 and   *)
(* the eigenvalues of (u,v,psi,xi), a(p m) = (psi(p) + xi(p) p^(k-1)) a(m)   *)
(* for the large primes p (QCOEFF_HECKEW_EIGEN), against the Hecke bound     *)
(* |a(p m)|^2 <= C (p m)^k (EIS_HECKE_GAP).                                  *)
(*                                                                           *)
(* The eigenspaces. If f - sum_q c_q E_q is a cusp form and f is an          *)
(* eigenform with eigenvalue mu at p, then c_q eisval k q p = mu c_q, by the *)
(* independence of the E_q modulo cusp forms, and the cusp part is an        *)
(* eigenform with eigenvalue mu (EIGEN_COORDS_GEN). Then c_q = 0 unless q    *)
(* has the same (u,v,psi,xi) (EISVAL_SAME), and the sum regroups over t      *)
(* (VSUM_REGROUP_T).                                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 22 theorems of this file is kept.    *)

needs "FLT/mf_eis2basis.ml";;
let mf_eishecke_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The admissible dilates are eigenforms of the T_p for p not dividing N,    *)
(* with eigenvalue psi(p) + xi(p) p^(k-1), in every weight k >= 2.           *)
(* ------------------------------------------------------------------------- *)

let HECKEW_WT_EQ = prove
 (`!wt wt' n k f z.
        (!a. a divides n ==> wt a = wt' a)
        ==> heckew wt n k f z = heckew wt' n k f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heckew] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_HECKE_MATRICES] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `a * d:num = n` THEN CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Weight 2 for Gamma1(N): the dimension through the characters.             *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_eishecke_saved_interface;;
