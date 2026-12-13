(* ========================================================================= *)
(* The Atkin-Lehner operator at a prime q not dividing M on the H^1 carriers *)
(* of the levels M and M q, in existential form, and lifts of units to       *)
(* Gamma_0(M) with a divisible lower left entry.                             *)
(*                                                                           *)
(*  COHCARRIER_EXISTS_GAMMA0_LIFT_DVD                                        *)
(*      every unit d of Z/M is the lower right entry mod M of a matrix of    *)
(*      Gamma_0(M) whose lower left entry is divisible by l M                *)
(*  COHCARRIER_ATKIN_LEHNER_FIVE_IDENTITIES                                  *)
(*      for H' the preimage of H in the units of Z/(M q) there are a unit u  *)
(*      of Z/(M q) with u q = 1 mod M and an endomorphism w of the carrier   *)
(*      module at level M q such that, with i and j the degeneracy maps of   *)
(*      degree 1 between the levels, T_l the Hecke operators and <d> the     *)
(*      diamond operators (the carriers written additively),                 *)
(*        w i f = i T_q <u> f - T_q i <u> f,   j i f = (q + 1) f,            *)
(*        j w i f = T_q <u> f,   i j f = f + T_q w f,   w w f = <u> f,       *)
(*      and w commutes with T_l for the primes l other than q and with the   *)
(*      diamond operators of level M q                                       *)
(*                                                                           *)
(* Both theorems have the names and the statements of                        *)
(* FLT/cohatkinlehner.ml, the first with its proof. The second is here       *)
(* the instance of the theorem with explicit data,                           *)
(* COHCARRIER_ATKIN_LEHNER_FIVE_IDENTITIES_EXPLICIT of                       *)
(* FLT/cohatkinlehnerexplicit.ml, at a Bezout pair u0 q + v M = 1:           *)
(* u = (u0 u0 q - v M) rem M q and w f = f o (conjugation by                 *)
(* [1, -v; M, u0 q] o conj_lower q) on Gamma_H'(M q).                        *)
(* ========================================================================= *)

let cohatkinlehner_card_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/sl2z.ml";;
type_invention_error := false;;
needs "FLT/cohlevelmaps.ml";;
type_invention_error := false;;
needs "FLT/cohlower.ml";;
(* Before the needs line of FLT/cohcarrier_atkinlehner.ml stand the older files
   that it needs and that no earlier line loads, each behind the priority
   calls and the flag under which it is to be read; behind them the
   priorities and the flag are set back to those of this place. *)
(* Multivariate/complex_algebra.ml is read first: the priority calls below name it. *)
needs "Multivariate/complex_algebra.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/cohdescent.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/cohcarrier_atkinlehner.ml";;
type_invention_error := cohatkinlehner_card_saved_tie;;

let cohatkinlehner_card_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lifts to Gamma_0(M) with a divisible lower-left entry: every unit d of    *)
(* Z/M is the lower-right entry mod M of some s IN Gamma_0(M) whose          *)
(* lower-left entry is divisible by l * M. Take t with l coprime to          *)
(* d + t M (INT_COPRIME_ADD_MUL_EXISTS); then d + t M is coprime to l M and  *)
(* Bezout gives the top row of [a b; l M, d + t M].                          *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_EXISTS_GAMMA0_LIFT_DVD = prove
 (`!M:num l:num d:int.
        ~(M = 0) /\ ~(l = 0) /\
        d IN group_carrier(unit_group(integer_mod_ring M))
        ==> ?s:int^2^2. s IN congruence_subgroup_0 M /\
                ring_of_int (integer_mod_ring M) (s$2$2) = d /\
                (&(l * M):int) divides s$2$1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
  ASM_CASES_TAC `M = 0` THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?t:int. coprime(&l:int,d + t * &M)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC INT_COPRIME_ADD_MUL_EXISTS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `coprime(d:int,&M)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?a b:int. a * (d + t * &M) - b * (&l * &M) = &1`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`coprime(&l:int,d + t * &M)`; `coprime(d:int,&M)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 a b (&l * &M) (d + t * &M):int^2^2` THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
                  INTEGER_MOD_RING_OF_INT; GSYM INT_OF_NUM_MUL] THEN
  CONJ_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REWRITE_TAC[INT_DIVIDES_REFL; INT_REM_UNIQUE; INT_ABS_NUM] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The operator and the unit exist: a Bezout pair for the coprime numbers q  *)
(* and M gives the explicit data.                                            *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_ATKIN_LEHNER_FIVE_IDENTITIES = prove
 (`!r M q (H:int->bool) (H':int->bool) (V:B group) (e:R->B->B).
        prime q /\ ~(q divides M) /\ ~(M = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring (M * q)) /\
        (!x. x IN group_carrier(unit_group(integer_mod_ring (M * q)))
             ==> (x IN H' <=> x rem &M IN H)) /\
        cohcarrier_level_le M (M * q) H H' 1 /\ module r (V,e)
        ==> ?u w.
              u IN group_carrier(unit_group(integer_mod_ring (M * q))) /\
              module_homomorphism r
               (cohcarrier_h1 (M * q) H' (V,e),
                cohcarrier_h1 (M * q) H' (V,e)) w /\
              ring_mul (integer_mod_ring M) (u rem &M)
               (ring_of_num (integer_mod_ring M) q) =
              ring_1 (integer_mod_ring M) /\
              (!f. f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
                   ==> w (cohcarrier_i_deg (M * q) H' 1 f) =
                       group_mul (FST(cohcarrier_h1 (M * q) H' (V,e)))
                        (cohcarrier_i_deg (M * q) H' 1
                          (cohcarrier_hecke_t M H q (V,e)
                            (cohcarrier_diamond M H (u rem &M) f)))
                        (group_inv (FST(cohcarrier_h1 (M * q) H' (V,e)))
                          (cohcarrier_hecke_t (M * q) H' q (V,e)
                            (cohcarrier_i_deg (M * q) H' 1
                              (cohcarrier_diamond M H (u rem &M) f))))) /\
              (!f. f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
                   ==> cohcarrier_j_deg M H (M * q) H' 1 (V,e)
                         (cohcarrier_i_deg (M * q) H' 1 f) =
                       SND(cohcarrier_h1 M H (V,e)) (ring_of_num r (q + 1)) f)
                           /\
              (!f. f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
                   ==> cohcarrier_j_deg M H (M * q) H' 1 (V,e)
                         (w (cohcarrier_i_deg (M * q) H' 1 f)) =
                       cohcarrier_hecke_t M H q (V,e)
                         (cohcarrier_diamond M H (u rem &M) f)) /\
              (!f. f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
                   ==> cohcarrier_i_deg (M * q) H' 1
                         (cohcarrier_j_deg M H (M * q) H' 1 (V,e) f) =
                       group_mul (FST(cohcarrier_h1 (M * q) H' (V,e))) f
                         (cohcarrier_hecke_t (M * q) H' q (V,e) (w f))) /\
              (!f. f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
                   ==> w (w f) = cohcarrier_diamond (M * q) H' u f) /\
              (!l f. prime l /\ ~(l = q) /\
                     f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
                     ==> w (cohcarrier_hecke_t (M * q) H' l (V,e) f) =
                         cohcarrier_hecke_t (M * q) H' l (V,e) (w f)) /\
              (!d f. d IN group_carrier(unit_group(integer_mod_ring (M * q)))
                  /\
                     f IN group_carrier(FST(cohcarrier_h1 (M * q) H' (V,e)))
                     ==> w (cohcarrier_diamond (M * q) H' d f) =
                         cohcarrier_diamond (M * q) H' d (w f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?u0 v:int. u0 * &q + v * &M = &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`&M:int`; `&q:int`] INT_PRIME_COPRIME) THEN
    ASM_REWRITE_TAC[INT_PRIME; INT_COPRIME_BEZOUT; GSYM num_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:int` (X_CHOOSE_TAC `y1:int`)) THEN
    MAP_EVERY EXISTS_TAC [`x1:int`; `y1:int`] THEN
    UNDISCH_TAC `&q * x1 + &M * y1:int = &1` THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `q:num`; `H:int->bool`;
    `H':int->bool`; `V:B group`; `e:R->B->B`; `u0:int`; `v:int`]
    COHCARRIER_ATKIN_LEHNER_FIVE_IDENTITIES_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `(u0 * u0 * &q - v * &M) rem &(M * q)` THEN
  EXISTS_TAC `\f:int^2^2->B. RESTRICTION (cohcarrier_gamma_h (M * q) H')
     (f o (group_conjugation (special_linear_group integer_ring)
             (ring_mat2 (&1) (--v) (&M) (u0 * &q)) o
           cohcarrier_conj_lower q))` THEN
  FIRST_X_ASSUM ACCEPT_TAC);;

the_interface := cohatkinlehner_card_saved_interface;;
type_invention_error := cohatkinlehner_card_saved_tie;;
