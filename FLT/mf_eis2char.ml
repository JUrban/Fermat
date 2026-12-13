(* ========================================================================= *)
(* Weight 2 Eisenstein series, part 2. For f in M_2(N,chi) the weight of     *)
(* constant terms wt = cuspweight 2 N f of mf_eisconst.ml has total mass 0   *)
(* (LATMASS_CUSPWEIGHT2), so the lattice sum L = latsum2 N wt of mf_eis2.ml  *)
(* is in M_2(N,chi) and f - L is a cusp form (EISENSTEIN2_PLUS_CUSP). So     *)
(* M_2(N,chi) is the sum of the mass-zero equivariant lattice sums and       *)
(* S_2(N,chi) (LATSUM2_DECOMPOSITION). The weight 2 Eisenstein series with   *)
(* characters (eischar2) and E_2(z) - t E_2(t z) are such lattice sums.      *)
(*                                                                           *)
(* The trace to level one. Matrices are congruent mod N when their entries   *)
(* are (mat2cong), and then f|A = f|B for f in M_k(N,chi) and A, B in SL2(Z) *)
(* (SLASH_MAT2CONG). For a, b < N such that (a,b) is the bottom row of the   *)
(* inverse of some matrix in SL2(Z) mod N, cusprep N (a,b) is the matrix     *)
(* chosen in cuspval, and the matrices trrep N ((a,b),t) = (cusprep N (a,b)) *)
(* T^t with t < N represent SL2(Z) mod N: every A in SL2(Z) is congruent to  *)
(* exactly one of them (TRREP_EXISTS, TRREP_UNIQUE), since two matrices with *)
(* the same first column mod N differ by a power of T mod N. Right           *)
(* multiplication by B in SL2(Z) permutes the representatives, so the trace  *)
(*   mftrace k N f = sum_i f | trrep N i                                     *)
(* is in M_k(SL2(Z)) (MFTRACE_MODULAR_FORM).                                 *)
(*                                                                           *)
(* The mass. For k = 2 the trace vanishes (MODULAR_FORM_WEIGHT_TWO), so its  *)
(* constant term, the sum of the cuspterm 2 N f (trrep N i), is 0            *)
(* (MFTRACE_CUSPTERM_SUM). As cuspterm (A T^t) = cuspterm A, this is N times *)
(* the sum of cuspval 2 N f over the residues mod N (CUSPVAL2_SUM_ZERO). The *)
(* value cuspval (m x) is 0 for m not coprime to N, and x -> m x permutes    *)
(* the residues for m coprime to N (VSUM_RESIDUE_SCALE), so every Moebius    *)
(* term of the mass vanishes.                                                *)
(*                                                                           *)
(* Eisenstein series. For psi and xi primitive mod u and v, the weight       *)
(* eis2wt u v psi xi (c,d) = [v | c] psi(c/v) cnj(xi(d)) is periodic mod     *)
(* u v, equivariant under Gamma0(u v) with character psi xi (EIS2WT_GAMMA0), *)
(* and of mass 0 unless u = v = 1 (LATMASS_EIS2WT). With the normalization   *)
(* of eischar in mf_eischar.ml, eischar2 u v psi xi is in M_2(u v, psi xi)   *)
(* for (u,v) other than (1,1) (EISCHAR2_MODULAR_FORM), and its               *)
(* q-coefficients are eischarcoeff 2 v psi xi (EISCHAR2_QEXPANSION): after   *)
(* the reindexing c = v i (EISLAT2_ROWS_USUMS) the rows of the lattice sum   *)
(* are those of mf_eischar.ml for k = 2 (EISLAT2_ROW). Finally the weight    *)
(* e2wt t (c,d) = 1 - t [t | c] has mass 0 and latsum2 t (e2wt t) = (pi^2/3) *)
(* (E_2(z) - t E_2(t z)) (LATSUM2_E2WT).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 50 theorems of this file is kept.    *)

needs "FLT/mf_eis2.ml";;
let mf_eis2char_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The weight 2 Eisenstein series with characters as mass-zero lattice sums, *)
(* their modularity and their q-expansions.                                  *)
(* ------------------------------------------------------------------------- *)

let USUMS_ZERO = prove
 (`!s:A->bool. ((\x. Cx(&0)) family_sums (Cx(&0))) s`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `{}:A->bool`; `\x:A. Cx(&0)`; `Cx(&0)`]
    FAMILY_SUMS_SUPERSET) THEN
  REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`{}:A->bool`; `\x:A. Cx(&0)`] FAMILY_SUMS_FINITE) THEN
  REWRITE_TAC[FINITE_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* E_2(z) - t E_2(t z) as a mass-zero weight 2 lattice sum.                  *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_eis2char_saved_interface;;
