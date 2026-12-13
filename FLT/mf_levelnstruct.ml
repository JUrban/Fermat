(* ========================================================================= *)
(* The level-N structure: the N-torsion points of the curves C / (Z t + Z),  *)
(* which wp separates up to sign, and the q^(1/N)-expansions of the Fricke   *)
(* functions at them.                                                        *)
(*                                                                           *)
(*   TORSION_POINT_COORDS, TORSION_POINT_IN_LATTICE: N z lies in the         *)
(*   lattice iff z = (r t + s)/N with r, s integers, and (r t + s)/N lies in *)
(*   it iff N divides r and s.                                               *)
(*                                                                           *)
(*   WP_TORSION_EQ: for N-torsion points off the lattice, wp t ((r t + s)/N) *)
(*   = wp t ((r' t + s')/N) iff (r, s) = +-(r', s') mod N.                   *)
(*                                                                           *)
(*   FRICKE_FUNCTION_EISNORM: f_a = -(E4 E6 / (2592 Delta)) wp / (2 pi i)^2. *)
(*                                                                           *)
(*   WP_TORSION_QEXPANSION, FRICKE_FUNCTION_TORSION_QEXPANSION: for          *)
(*   0 <= r, s < N not both 0, with u = zeta_N^s q_N^r and q_N = e^(2 pi i   *)
(*   t / N), f_(r/N, s/N)(t) = -(E4 E6 / (2592 Delta))(t) (1/12 + u/(1-u)^2  *)
(*   + sum_n wpqcoeff u n q_N^(N n)).                                        *)
(*                                                                           *)
(*   LEVEL_N_STRUCTURE_PACKAGE: the three statements together.               *)
(*                                                                           *)
(* Proofs. The separation is WP_TWO_TO_ONE one way and WP_PERIODIC, WP_EVEN  *)
(* the other, with LATTICE_REAL_COORDS for the lattice conditions. The       *)
(* expansions are WP_QEXPANSION at z = (r t + s)/N, where |Im z| = (r/N) Im  *)
(* t < Im t, e^(2 pi i z) = zeta_N^s q_N^r (QNOME_1_TORSION) and q = q_N^N   *)
(* (QNOME_1_POW).                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 8 theorems of this file are kept.    *)

needs "FLT/mf_fricke.ml";;
needs "FLT/mf_wpqexp.ml";;
let mf_levelnstruct_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The N-torsion points of C / (Z t + Z) are the points (r t + s)/N, and wp  *)
(* separates those off the lattice up to sign.                               *)
(* ------------------------------------------------------------------------- *)

let TORSION_POINT_IN_LATTICE = prove
 (`!t N r s. t IN upper_halfplane /\ ~(N = 0)
             ==> ((Cx(real_of_int r) * t + Cx(real_of_int s)) / Cx(&N)
                  IN lattice t <=>
                  (&N:int) divides r /\ (&N:int) divides s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:complex`; `real_of_int r / &N`; `real_of_int s / &N`]
         LATTICE_REAL_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(Cx(real_of_int r) * t + Cx(real_of_int s)) / Cx(&N) =
    Cx(real_of_int r / &N) * t + Cx(real_of_int s / &N)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN UNDISCH_TAC `~(N = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!x. integer(real_of_int x / &N) <=> (&N:int) divides x`
  (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `x:int` THEN REWRITE_TAC[int_divides] THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> EXISTS_TAC `int_of_real(real_of_int x / &N)` THEN
      MP_TAC(GEN_REWRITE_RULE I [int_rep] th)) THEN
    REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN
    UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `k:int` SUBST1_TAC) THEN
    REWRITE_TAC[int_mul_th; int_of_num_th] THEN
    SUBGOAL_THEN `(&N * real_of_int k) / &N = real_of_int k` SUBST1_TAC THENL
     [UNDISCH_TAC `~(N = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC REAL_FIELD;
      REWRITE_TAC[INTEGER_REAL_OF_INT]]]);;

let WP_TORSION_EQ = prove
 (`!t N r s r' s'.
        t IN upper_halfplane /\ ~(N = 0) /\
        ~((&N:int) divides r /\ (&N:int) divides s) /\
        ~((&N:int) divides r' /\ (&N:int) divides s')
        ==> (wp t ((Cx(real_of_int r) * t + Cx(real_of_int s)) / Cx(&N)) =
             wp t ((Cx(real_of_int r') * t + Cx(real_of_int s')) / Cx(&N)) <=>
             (r == r') (mod &N) /\ (s == s') (mod &N) \/
             (r == --r') (mod &N) /\ (s == --s') (mod &N))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z = (Cx(real_of_int r) * t + Cx(real_of_int s)) / Cx(&N)` THEN
  ABBREV_TAC `w = (Cx(real_of_int r') * t + Cx(real_of_int s')) / Cx(&N)` THEN
  SUBGOAL_THEN `~(z IN lattice t) /\ ~(w IN lattice t)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["z"; "w"] THEN
    ASM_SIMP_TAC[TORSION_POINT_IN_LATTICE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z - w IN lattice t <=>
     (r:int == r') (mod &N) /\ (s:int == s') (mod &N)) /\
    (z + w IN lattice t <=>
     (r:int == --r') (mod &N) /\ (s:int == --s') (mod &N))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `z - w = (Cx(real_of_int(r - r')) * t + Cx(real_of_int(s - s'))) /
              Cx(&N) /\
      z + w = (Cx(real_of_int(r + r')) * t + Cx(real_of_int(s + s'))) /
              Cx(&N)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [MAP_EVERY EXPAND_TAC ["z"; "w"] THEN
      REWRITE_TAC[int_sub_th; int_add_th; CX_SUB; CX_ADD] THEN
      UNDISCH_TAC `~(N = 0)` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
      CONV_TAC COMPLEX_FIELD;
      ASM_SIMP_TAC[TORSION_POINT_IN_LATTICE] THEN
      REWRITE_TAC[INTEGER_RULE
       `!n x y:int. (n divides (x - y) <=> (x == y) (mod n)) /\
                    (n divides (x + y) <=> (x == --y) (mod n))`]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`t:complex`; `z:complex`; `w:complex`] WP_TWO_TO_ONE) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    STRIP_TAC THENL
     [SUBGOAL_THEN `(z:complex) = w + (z - w)` SUBST1_TAC THENL
       [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      MATCH_MP_TAC WP_PERIODIC THEN ASM_SMT_TAC[];
      SUBGOAL_THEN `(z:complex) = --w + (z + w)` SUBST1_TAC THENL
       [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      SUBGOAL_THEN `~(--w IN lattice t)` ASSUME_TAC THENL
       [DISCH_THEN(MP_TAC o MATCH_MP LATTICE_NEG) THEN
        ASM_REWRITE_TAC[COMPLEX_NEG_NEG];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `wp t (--w)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC WP_PERIODIC THEN ASM_SMT_TAC[];
        REWRITE_TAC[WP_EVEN]]]]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke functions in terms of E4, E6 and Delta, and their              *)
(* q^(1/N)-expansions at the N-torsion points: with u = zeta_N^s q_N^r and q *)
(* = q_N^N, WP_QEXPANSION is a series in q_N = e^(2 pi i t / N).             *)
(* ------------------------------------------------------------------------- *)

let FRICKE_FUNCTION_EISNORM = prove
 (`!a t. t IN upper_halfplane
         ==> fricke_function a t =
             --(eisenstein_e 4 t * eisenstein_e 6 t) /
                 (Cx(&2592) * modular_discriminant t) *
             wp t (Cx(FST a) * t + Cx(SND a)) / (Cx(&2) * Cx pi * ii) pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fricke_function] THEN
  ASM_SIMP_TAC[WEIERSTRASS_DISCRIMINANT] THEN
  ASM_SIMP_TAC[WG2_EISNORM; WG3_EISNORM; CX_MUL; CX_DIV; CX_POW] THEN
  MP_TAC(SPEC `t:complex` MODULAR_DISCRIMINANT_NONZERO) THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let QNOME_1_TORSION = prove
 (`!N r s t. ~(N = 0)
             ==> nome (&1) ((Cx(&r) * t + Cx(&s)) / Cx(&N)) =
                 cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow s *
                 nome (&N) t pow r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN UNDISCH_TAC `~(N = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;
the_interface := mf_levelnstruct_saved_interface;;
