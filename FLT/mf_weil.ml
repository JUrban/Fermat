(* ========================================================================= *)
(* Lemmas for the converse theorem of Weil for Gamma0(N) with a character.   *)
(* We follow Iwaniec, Topics in Classical Automorphic Forms, 7.4.            *)
(*                                                                           *)
(* Functional equations. lfe M k e a b says that there are entire La and Lb, *)
(* La of finite order in vertical strips, with                               *)
(*   La(s) = (2 pi/sqrt M)^(-s) Gamma(s) sum a(n) n^(-s)   (Re s > r),       *)
(* likewise Lb with b, and La(k - s) = e Lb(s). Nontrivial characters mod a  *)
(* prime are primitive (PRIMCHAR_PRIME).                                     *)
(*                                                                           *)
(* Gamma0(N). For gam = (a, b; c, d) in Gamma0(N) with c <> 0 the theorem of *)
(* Dirichlet gives large primes p == a and q == d mod c                      *)
(* (PRIME_IN_RESIDUE_CLASS).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 7 theorems of this file are kept.    *)

needs "FLT/mf_newform_late.ml";;
let mf_weil_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Functional equations of level M.                                          *)
(* ------------------------------------------------------------------------- *)

let lfe = new_definition
 `lfe M k e (a:num->complex) (b:num->complex) <=>
    ?La Lb r.
      La holomorphic_on (:complex) /\ Lb holomorphic_on (:complex) /\
      (!x1 x2. ?B D. !s. x1 <= Re s /\ Re s <= x2
                         ==> norm(La s) <= B * exp(D * abs(Im s))) /\
      (!s. r < Re s
           ==> La s = cgamma s / Cx(&2 * pi / sqrt(&M)) cpow s *
                      infsum (from 1) (\n. a n / Cx(&n) cpow s)) /\
      (!s. r < Re s
           ==> Lb s = cgamma s / Cx(&2 * pi / sqrt(&M)) cpow s *
                      infsum (from 1) (\n. b n / Cx(&n) cpow s)) /\
      (!s. La(Cx(&k) - s) = e * Lb s)`;;

(* ------------------------------------------------------------------------- *)
(* Twists by nontrivial characters to prime moduli.                          *)
(* ------------------------------------------------------------------------- *)

let PRIMCHAR_PRIME = prove
 (`!p chr. prime p /\ dirichlet_character p chr /\ ~(chr = chi_0 p)
           ==> primchar p chr`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[primchar] THEN
  X_GEN_TAC `d:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `d = 1` SUBST1_TAC THENL
   [ASM_MESON_TAC[prime; LT_REFL]; ALL_TAC] THEN
  UNDISCH_TAC `~(chr = chi_0 p)` THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_EQ_PRINCIPAL; NOT_FORALL_THM; NOT_IMP] THEN
  REWRITE_TAC[CONG_MOD_1]);;

(* ------------------------------------------------------------------------- *)
(* Slash operators for the adjugate.                                         *)
(* ------------------------------------------------------------------------- *)

let SLASH_ADJ_SLASH = prove
 (`!k A f z. A IN group_carrier modular_group /\ z IN upper_halfplane
             ==> modular_slash (&k) A (modular_slash (&k) (mat2_adj A) f) z =
                 f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `mat2_adj A`; `f:complex->complex`; `z:complex`]
    SLASH_SLASH_ADJ) THEN
  ASM_REWRITE_TAC[MAT2_ADJ_ADJ; MAT2_ADJ_IN_SL2Z]);;

(* ------------------------------------------------------------------------- *)
(* Large primes in a residue class (Dirichlet).                              *)
(* ------------------------------------------------------------------------- *)

let PRIME_IN_RESIDUE_CLASS = prove
 (`!a c B. ~(c = &0) /\ coprime(a,c)
           ==> ?p. prime p /\ B < p /\ (&p == a) (mod c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. ((x == y) (mod abs c) <=> (x == y) (mod c)) /\
          (coprime(x,abs(c:int)) <=> coprime(x,c))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISJ_CASES_TAC(INT_ARITH `abs(c:int) = c \/ abs c = --c`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `c:int`] INT_CONG_NUM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN `&(num_of_int(abs c)) = abs c` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN REWRITE_TAC[INT_ABS_POS]; ALL_TAC] THEN
  MP_TAC(SPECL [`num_of_int(abs c)`; `n:num`] DIRICHLET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE; num_coprime] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_INT_ARITH_TAC;
      UNDISCH_TAC `(&n == (a:int)) (mod c)` THEN
      UNDISCH_TAC `coprime(a:int,c)` THEN
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[INFINITE; num_FINITE; NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP;
              IN_ELIM_THM; NOT_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o SPEC `B:num`) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(p == n) (mod num_of_int(abs c))` THEN
  ASM_REWRITE_TAC[num_congruent] THEN
  UNDISCH_TAC `(&n == (a:int)) (mod c)` THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Cusp conditions from the growth bound.                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mf_weil_saved_interface;;
