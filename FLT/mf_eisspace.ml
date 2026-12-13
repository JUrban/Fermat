(* ========================================================================= *)
(* The Eisenstein space, part 1: dilates and independence. Let N >= 1, chi a *)
(* Dirichlet character mod N and k >= 3. An admissible triple is (psi mod u, *)
(* xi mod v, t) with psi and xi primitive, u v t | N,                        *)
(* psi(-1) xi(-1) = (-1)^k and psi(a) xi(a) = chi(a) for a coprime to N. For *)
(* such a triple the dilate z -> E^{psi,xi}(t z) of eischar is in M_k(N,chi) *)
(* (EISCHAR_DILATE_MODULAR_FORM). If a finite combination of the dilates for *)
(* distinct admissible triples is a cusp form, then all its coefficients are *)
(* 0 (EISENSTEIN_INDEP_MOD_CUSP). So these Eisenstein series are linearly    *)
(* independent (EISENSTEIN_INDEP), and their span meets S_k(N,chi) only in   *)
(* 0. The decomposition of M_k(N,chi) into this span and S_k(N,chi) is not   *)
(* proved here.                                                              *)
(*                                                                           *)
(* Dilates. E(t z) is again a lattice sum, with lattice scaling v t          *)
(* (EISLAT_DILATE), and the Gamma0 law holds for any scaling w with v | w    *)
(* under Gamma0(u w) (EISLAT_GAMMA0_GEN). The character on Gamma0(N) is the  *)
(* lift of psi xi to N (DIRICHLET_CHARACTER_LIFT_MUL, ZCHAR_DIVISOR). The    *)
(* q-coefficients of the dilate are [t | n] sigma(n/t)                       *)
(* (EISCHAR_DILATE_QEXP1), and                                               *)
(* sigma(p m) = (psi(p) + xi(p) p^(k-1)) sigma(m) for a prime p not dividing *)
(* m (DSIGMACHAR_MUL_PRIME, EISDIL_COEFF_PRIME).                             *)
(*                                                                           *)
(* Characters. Primitive characters mod divisors u and u2 of N that agree on *)
(* the integers coprime to N are equal, with u = u2 (PRIMCHAR_UNIQUE). With  *)
(* w = gcd(u,u2), a solution of b == a (mod u), b == 1 (mod u2) and a        *)
(* Dirichlet prime in its class show that psi is trivial on a == 1 (mod w),  *)
(* so primitivity forces w = u. Characters mod N are orthogonal              *)
(* (CHARACTER_ORTHOGONAL), hence linearly independent on the residues        *)
(* coprime to N (CHARACTERS_INDEP_COPRIME). A function that is periodic mod  *)
(* N with |f(p)|^2 p <= K for all large primes p vanishes on the residues    *)
(* coprime to N (PRIMES_PERIODIC_ZERO), by Dirichlet primes in each class.   *)
(*                                                                           *)
(* Independence. Let the combination g be a cusp form, so                    *)
(* |a_g(n)|^2 <= C n^k (HECKE_BOUND_CHAR). For m >= 1 and primes p > N + m,  *)
(*   a_g(m p) = A(p) + p^(k-1) B(p),   B(p) = sum_i b_i xi_i(p),             *)
(* with b_i = c_i [t_i | m] sigma_i(m/t_i). So |B(p)|^2 p is bounded         *)
(* (EIS_HECKE_GAP, EIS_INDEP_PRIME_STEP), and B vanishes on the residues     *)
(* coprime to N. Grouping by the lifts of the xi_i to N                      *)
(* (CHARACTER_SUM_GROUP_ZERO), the sum of the b_i over the i with a given xi *)
(* is 0. These i share psi and xi (PRIMCHAR_UNIQUE), so they differ only in  *)
(* t, and the least t with c_i /= 0 gives a contradiction                    *)
(* (DILATE_TRIANGULAR). A function that vanishes on the upper half-plane is  *)
(* a cusp form (CUSP_FORM_CHAR_ZERO_UHP).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 26 theorems of this file are kept.   *)

needs "FLT/mf_eischar.ml";;
let mf_eisspace_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Dilates of the Eisenstein series with characters.                         *)
(* ------------------------------------------------------------------------- *)

let ZCHAR_DIVISOR = prove
 (`!N u chr d.
        ~(N = 0) /\ ~(u = 0) /\ u divides N /\ dirichlet_character u chr
        ==> chr(num_of_int(d rem &N)) = chr (num_of_int (d rem &u))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&(num_of_int(d rem &N)) = d rem &N` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:int`; `&N:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  UNDISCH_TAC `u divides N` THEN REWRITE_TAC[num_divides] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Characters: uniqueness of primitive characters, orthogonality, and        *)
(* vanishing along primes.                                                   *)
(* ------------------------------------------------------------------------- *)

let PRIME_GT_COPRIME = prove
 (`!p N. prime p /\ N < p /\ ~(N = 0) ==> coprime(p,N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`] PRIME_COPRIME_STRONG) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~a ==> a \/ b ==> b`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Linear independence of the Eisenstein series modulo cusp forms.           *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_LIFT = prove
 (`!N v xi.
        ~(N = 0) /\ v divides N /\ dirichlet_character v xi
        ==> dirichlet_character N
              (\a. if coprime(a,N) then xi a else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `coprime(n + N,N) <=> coprime(n,N)` SUBST1_TAC THENL
     [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `v:num` THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `v divides N` THEN
    CONV_TAC NUMBER_RULE;
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(n,v)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`v divides N`; `coprime(n,N)`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]];
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN REWRITE_TAC[COPRIME_LMUL] THEN
    ASM_CASES_TAC `coprime(m,N)` THEN ASM_CASES_TAC `coprime(n,N)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]]);;
the_interface := mf_eisspace_saved_interface;;
