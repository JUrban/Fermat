(* ========================================================================= *)
(* THE PRIMITIVE TRIPLE OF THE DIFFERENCES OF THREE INTEGERS, AND THE CURVE  *)
(* y^2 = (x - r1)(x - r2)(x - r3): c4, THE DISCRIMINANT AND j IN THE TRIPLE. *)
(*                                                                           *)
(* For integers r1, r2, r3 (the roots: the x-coordinates of the points of    *)
(* order 2) the differences r2 - r3, r3 - r1, r1 - r2 have sum 0; divided by *)
(* their gcd d they give a triple (Y1, Y2, Y3) of sum 0 with Y1, Y2 coprime. *)
(* The statements take the triple relationally:                              *)
(*   ~(d = 0), r2 - r3 = d Y1, r3 - r1 = d Y2, r1 - r2 = d Y3,               *)
(*   coprime(Y1,Y2),                                                         *)
(* which fixes it up to one common sign (INT_PRIMITIVE_TRIPLE_UNIQUE), and   *)
(* FREY_ENDGAME_T_TRIPLE says that the triple made with gcd and div has      *)
(* these properties.                                                         *)
(*                                                                           *)
(* General lemmas on a triple of sum 0 with Y1, Y2 coprime, and s given by 2 *)
(* s = Y1^2 + Y2^2 + Y3^2:                                                   *)
(*   INT_ZEROSUM_COPRIME            the three are pairwise coprime;          *)
(*   INT_ZEROSUM_ONE_EVEN           exactly one of the three is even;        *)
(*   INT_ZEROSUM_HALF_SQUARES       the sum of the squares is twice          *)
(*                                  Y1^2 + Y1 Y2 + Y2^2;                     *)
(*   INT_ZEROSUM_HALF_SQUARES_ODD, _COPRIME   s is odd and coprime to        *)
(*                                  Y1 Y2 Y3;                                *)
(*   INT_INDEX_MUL, INT_INDEX_POW, INT_INDEX_EQ_0   the index of a prime in  *)
(*        the absolute value of a product and of a power of integers.        *)
(*                                                                           *)
(* The curve. With a1 = a3 = 0 and a2, a4, a6 the coefficients of the cubic  *)
(* (x - r1)(x - r2)(x - r3), the usual b2, b4, b6, b8, c4 and discriminant   *)
(* are (FREY_ENDGAME_T_INVARIANTS over the integers, _REAL over the reals)   *)
(*   c4 = 16 d^2 s,   disc = 16 d^6 (Y1 Y2 Y3)^2,                            *)
(* so that j = c4^3/disc = 2^8 s^3 / (Y1 Y2 Y3)^2. The orders of numerator   *)
(* and denominator of this fraction at 2 and at an odd prime l are           *)
(* FREY_ENDGAME_T_ORD2 (8 and 2 ord_2(Y1 Y2 Y3)) and FREY_ENDGAME_T_ORD_ODD  *)
(* (the order of the fraction is negative iff l divides Y1 Y2 Y3, and then   *)
(* the numerator has order 0). The triple is the same up to one common sign  *)
(* for roots with proportional differences (FREY_ENDGAME_T_MODEL), so for    *)
(* r -> u^2 r + q (_CHANGE, a change of model) and for r -> v r (_TWIST, a   *)
(* quadratic twist).                                                         *)
(*                                                                           *)
(* No new constant. It needs Library/primitive.ml and files of its closure   *)
(* only (the needs lines before the one of Library/primitive.ml only fix the *)
(* order in which the library files are read), pins the numeral priorities   *)
(* after its needs lines and restores the interface and the type invention   *)
(* flag at its end.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 17 theorems of this file are kept.   *)

let mg_frey_endgame_t_saved_tie = !type_invention_error;;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "Library/binomial.ml";;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Library/primitive.ml";;

let mg_frey_endgame_t_saved_interface = !the_interface;;
prioritize_real();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. TRIPLES OF INTEGERS OF SUM 0 WITH TWO COPRIME MEMBERS.                 *)
(* ========================================================================= *)

let INT_ZEROSUM_HALF_SQUARES_COPRIME = prove
 (`!(Y1:int) Y2 Y3 s.
        Y1 + Y2 + Y3 = &0 /\ coprime(Y1,Y2) /\
        &2 * s = Y1 pow 2 + Y2 pow 2 + Y3 pow 2
        ==> coprime(s,Y1 * Y2 * Y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s:int = Y1 pow 2 + Y1 * Y2 + Y2 pow 2 /\ Y3:int = --(Y1 + Y2)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`&2 * s:int = Y1 pow 2 + Y2 pow 2 + Y3 pow 2`;
      `Y1 + Y2 + Y3:int = &0`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  REWRITE_TAC[INT_COPRIME_RMUL] THEN REPEAT CONJ_TAC THEN
  UNDISCH_TAC `coprime(Y1:int,Y2)` THEN CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* 2. THE INDEX OF A PRIME IN PRODUCTS AND POWERS OF INTEGERS, AND THE       *)
(*    ORDERS OF 2^8 s^3 AND OF (Y1 Y2 Y3)^2.                                 *)
(* ========================================================================= *)

let INT_INDEX_MUL = prove
 (`!l (x:int) y.
        prime l /\ ~(x = &0) /\ ~(y = &0)
        ==> index l (num_of_int(abs(x * y))) =
            index l (num_of_int(abs x)) + index l (num_of_int(abs y))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[INT_ABS_MUL; NUM_OF_INT_MUL; INT_ABS_POS] THEN
  MATCH_MP_TAC INDEX_MUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO]);;

let INT_INDEX_POW = prove
 (`!l (x:int) k.
        prime l
        ==> index l (num_of_int(abs(x pow k))) =
            k * index l (num_of_int(abs x))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[INT_ABS_POW; NUM_OF_INT_POW; INT_ABS_POS] THEN
  ASM_SIMP_TAC[INDEX_EXP]);;

let INT_INDEX_EQ_0 = prove
 (`!l (x:int).
        prime l
        ==> (index l (num_of_int(abs x)) = 0 <=>
             x = &0 \/ ~(&l divides x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INDEX_EQ_0] THEN
  SUBGOAL_THEN `~(l = 1)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  REWRITE_TAC[num_divides; GSYM INT_OF_NUM_EQ] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_ABS_ZERO; INT_DIVIDES_RABS]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the parser and the type invention flag.          *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_frey_endgame_t_saved_interface;;
type_invention_error := mg_frey_endgame_t_saved_tie;;
