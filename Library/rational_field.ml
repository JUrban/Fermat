(* ========================================================================= *)
(* The field of rational numbers as a real-typed subring, for HOL Light      *)
(* trees whose Library/fieldtheory.ml no longer defines it. The definition   *)
(* and the six theorems are the section of the earlier                       *)
(* Library/fieldtheory.ml, with the same names, so that files written        *)
(* against it need no renames. FINITE_FIELD_POW_CARD_EXP_ELEMENT, renamed    *)
(* FINITE_FIELD_POW_ITERATE (the same statement), is kept as an alias. Load  *)
(* it only on such a tree: on an earlier tree the names are already bound.   *)
(* ========================================================================= *)

needs "Library/floor.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/numfield.ml";;
needs "ANT/relative_split.ml";;

(* ------------------------------------------------------------------------- *)
(* The field of rational numbers as a subring of the reals: rational_field   *)
(* has carrier {x | rational x} and the operations of real_ring              *)
(* (RATIONAL_FIELD_CLAUSES, RATIONAL_FIELD_OPS), it is a field               *)
(* (FIELD_RATIONAL_FIELD), and it is the prime subfield of real_ring         *)
(* (RATIONAL_FIELD_PRIME_SUBFIELD_EQ). The rationals are the quotients of    *)
(* integers (RATIONAL_INT_FRAC).                                             *)
(* ------------------------------------------------------------------------- *)

let rational_field = new_definition
 `rational_field = ring({x | rational x},&0,&1,( -- ),( + ),( * ))`;;

let RATIONAL_FIELD_CLAUSES = prove
 (`ring_carrier rational_field = {x | rational x} /\
   ring_0 rational_field = &0 /\
   ring_1 rational_field = &1 /\
   ring_neg rational_field = ( -- ) /\
   ring_add rational_field = ( + ) /\
   ring_mul rational_field = ( * )`,
  PURE_REWRITE_TAC
   [GSYM PAIR_EQ; ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul;
    BETA_THM; PAIR] THEN
  PURE_REWRITE_TAC[rational_field; GSYM(CONJUNCT2 ring_tybij)] THEN
  REWRITE_TAC[IN_ELIM_THM; RATIONAL_CLOSED] THEN
  SIMP_TAC[RATIONAL_CLOSED] THEN CONV_TAC REAL_RING);;

let IN_RATIONAL_FIELD = prove
 (`!x. x IN ring_carrier rational_field <=> rational x`,
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM]);;

let RATIONAL_FIELD_OPS = prove
 (`(!x y. ring_sub rational_field x y = x - y) /\
   (!x n. ring_pow rational_field x n = x pow n) /\
   (!n. ring_of_num rational_field n = &n) /\
   (!x. rational x ==> ring_inv rational_field x = inv x) /\
   (!x y. rational y ==> ring_div rational_field x y = x / y)`,
  REWRITE_TAC[ring_sub; RATIONAL_FIELD_CLAUSES; real_sub] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_pow; real_pow; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num; RATIONAL_FIELD_CLAUSES; GSYM REAL_OF_NUM_SUC;
                    REAL_ADD_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:real = &0` THENL
     [ASM_REWRITE_TAC[REAL_INV_0] THEN
      REWRITE_TAC[GSYM RATIONAL_FIELD_CLAUSES; RING_INV_0];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_LINV_UNIQUE THEN
    REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_MUL_LINV];
    SIMP_TAC[ring_div; real_div; RATIONAL_FIELD_CLAUSES]]);;

let FIELD_RATIONAL_FIELD = prove
 (`field rational_field`,
  REWRITE_TAC[field; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `inv x:real` THEN ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_MUL_RINV]);;

let RATIONAL_INT_FRAC = prove
 (`!x. rational x <=>
       ?p q. ~(q = &0) /\ x = real_of_int p / real_of_int q`,
  GEN_TAC THEN REWRITE_TAC[rational] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:real`; `n:real`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`int_of_real m`; `int_of_real n`] THEN
    ASM_SIMP_TAC[int_eq; int_of_num_th; REAL_OF_INT_OF_REAL];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:int`; `q:int`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`real_of_int p`; `real_of_int q`] THEN
    ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; REAL_OF_INT_CLAUSES]]);;

let RATIONAL_FIELD_PRIME_SUBFIELD_EQ = prove
 (`rational_field = subfield_generated real_ring {}`,
  REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBFIELD_GENERATED] THEN
  MP_TAC(ISPECL [`real_ring`; `{}:real->bool`]
    RING_CARRIER_SUBFIELD_GENERATED_SUBRING_QUOTIENTS) THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_EMPTY] THEN ANTS_TAC THENL
   [SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_REAL_RING; FIELD_UNIT] THEN
    REWRITE_TAC[REAL_RING_CLAUSES; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; REAL_FIELD_CLAUSES;
              REAL_RING_OF_INT] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV; RATIONAL_INT_FRAC] THEN
  REWRITE_TAC[int_eq; int_of_num_th] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The earlier name of FINITE_FIELD_POW_ITERATE (Library/finite_fields.ml):  *)
(* x^(|k|^n) = x in a finite field k.                                        *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_POW_CARD_EXP_ELEMENT = FINITE_FIELD_POW_ITERATE;;

(* ------------------------------------------------------------------------- *)
(* ANT states NUMBER_FIELD_RATIONAL_FIELD and                                *)
(* RING_OF_INTEGERS_RATIONAL_FIELD with subfield_generated real_ring {}; the *)
(* forms with rational_field are kept here as _COMPAT theorems.              *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_RATIONAL_FIELD_COMPAT = prove
 (`number_field rational_field`,
  REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ; REAL_RING_CLAUSES;
              NUMBER_FIELD_RATIONAL_FIELD]);;

let RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT = prove
 (`!x. x IN ring_carrier(ring_of_integers rational_field) <=> integer x`,
  REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ; REAL_RING_CLAUSES;
              RING_OF_INTEGERS_RATIONAL_FIELD]);;

(* ========================================================================= *)
(* Supplements: integers and finite sums in the rational field.              *)
(* ========================================================================= *)

let RATIONAL_FIELD_OF_INT = prove
 (`!k. ring_of_int rational_field k = real_of_int k`,
  GEN_TAC THEN
  DISJ_CASES_THEN (CHOOSE_THEN SUBST1_TAC) (SPEC `k:int` INT_IMAGE) THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; RATIONAL_FIELD_OPS;
              RATIONAL_FIELD_CLAUSES; int_neg_th; int_of_num_th]);;

let RATIONAL_FIELD_SUM = prove
 (`!s (f:K->real).
        FINITE s /\ (!i. i IN s ==> rational(f i))
        ==> ring_sum rational_field s f = sum s f`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; SUM_CLAUSES; FORALL_IN_INSERT] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The ring of integers of rational_field (the integers,                     *)
(* RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT): its operations are those of the  *)
(* reals; a prime ideal that contains the prime number p is the set of       *)
(* integer multiples of p and is generated by p; real_of_int a lies in the   *)
(* ideal generated by p exactly when p divides a; and the quotient by that   *)
(* ideal has characteristic p.                                               *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES = prove
 (`ring_0(ring_of_integers rational_field) = &0 /\
   ring_1(ring_of_integers rational_field) = &1 /\
   (!x y. ring_add (ring_of_integers rational_field) x y = x + y) /\
   (!x y. ring_sub (ring_of_integers rational_field) x y = x - y) /\
   (!x y. ring_mul (ring_of_integers rational_field) x y = x * y) /\
   (!x n. ring_pow (ring_of_integers rational_field) x n = x pow n)`,
  REWRITE_TAC[ring_of_integers; SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
              RING_POW_SUBRING_GENERATED; RATIONAL_FIELD_CLAUSES] THEN
  REWRITE_TAC[ring_sub; real_sub; RATIONAL_FIELD_CLAUSES] THEN
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; real_pow; RATIONAL_FIELD_CLAUSES]);;

let RING_OF_INTEGERS_RATIONAL_FIELD_PRIME_IDEAL = prove
 (`!v p. prime_ideal (ring_of_integers rational_field) v /\ prime p /\
         &p IN v
         ==> !z. z IN v <=> ?k. integer k /\ z = &p * k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [proper_ideal] o
    CONJUNCT1 o GEN_REWRITE_RULE I [prime_ideal]) THEN
  SUBGOAL_THEN `~((&1:real) IN v)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_EQ_CARRIER) THEN
    REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `v PSUBSET ring_carrier(ring_of_integers rational_field)` THEN
    REWRITE_TAC[PSUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN v ==> integer x` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN v /\ integer y ==> x * y IN v` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `v:real->bool`;
                   `x:real`; `y:real`] IN_RING_IDEAL_RMUL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES;
                    RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:real. x IN v /\ y IN v ==> x + y IN v` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `v:real->bool`;
                   `x:real`; `y:real`] IN_RING_IDEAL_ADD) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  X_GEN_TAC `z:real` THEN EQ_TAC THENL
   [DISCH_TAC; STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `integer z` MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num` o GEN_REWRITE_RULE I [integer]) THEN
  SUBGOAL_THEN `(&n:real) IN v` ASSUME_TAC THENL
   [SUBGOAL_THEN `&(n:num) = (z:real) * (if &0 <= z then &1 else -- &1)`
      SUBST1_TAC THENL
     [UNDISCH_TAC `abs(z:real) = &(n:num)`
        THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN SIMP_TAC[INTEGER_CLOSED]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:num) divides (n:num)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `m:num` o GEN_REWRITE_RULE I [divides]) THEN
    EXISTS_TAC `if &0 <= (z:real) then (&(m:num):real) else -- &m`
       THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN SIMP_TAC[INTEGER_CLOSED];
      UNDISCH_TAC `abs(z:real) = &(n:num)` THEN
      ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(p divides 0)` THEN
    REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `p:num`] BEZOUT_ADD_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `a:num`
   (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `prime p` THEN REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `d:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  UNDISCH_TAC `~((&1:real) IN v)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&1:real) = &(n:num) * &(a:num) + &(p:num) * -- &(b:num)`
     SUBST1_TAC THENL
   [UNDISCH_TAC `n * a = p * b + 1` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL;
                GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
    FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[INTEGER_CLOSED]]);;

let RING_OF_INTEGERS_RATIONAL_FIELD_PRIME_IDEAL_GENERATED = prove
 (`!p l. prime_ideal (ring_of_integers rational_field) p /\ prime l /\ &l IN p
         ==> p = ideal_generated (ring_of_integers rational_field) {&l}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&l:real) IN ring_carrier(ring_of_integers rational_field)`
    ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED];
     ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; ring_divides;
    RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
              RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES] THEN
  X_GEN_TAC `z:real` THEN
  MP_TAC(SPECL [`p:real->bool`; `l:num`]
    RING_OF_INTEGERS_RATIONAL_FIELD_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MESON_TAC[INTEGER_CLOSED]);;

let RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED = prove
 (`!p a. real_of_int a IN
          ideal_generated (ring_of_integers rational_field) {&p} <=>
          (&p:int) divides a`,
   REPEAT GEN_TAC THEN
   SUBGOAL_THEN `&p IN ring_carrier(ring_of_integers rational_field)`
   ASSUME_TAC THENL
    [REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED];
     ALL_TAC] THEN
   ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
   REWRITE_TAC[ring_divides; RING_OF_INTEGERS;
     RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
               RATIONAL_FIELD_CLAUSES; INTEGER_REAL_OF_INT; INTEGER_CLOSED;
               int_divides] THEN
   EQ_TAC THENL
    [DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
     EXISTS_TAC `int_of_real z` THEN
     REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN
     ASM_SIMP_TAC[REAL_OF_INT_OF_REAL];
     DISCH_THEN(X_CHOOSE_THEN `b:int` SUBST1_TAC) THEN
     EXISTS_TAC `real_of_int b` THEN
     REWRITE_TAC[INTEGER_REAL_OF_INT; int_mul_th; int_of_num_th]]);;

let RING_OF_INTEGERS_RATIONAL_FIELD_QUOTIENT_CHAR = prove
 (`!p. prime p
       ==> ring_char(quotient_ring (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field)
               {&p:real})) = p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_of_num (ring_of_integers rational_field) n = &n`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_of_num;
                    RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES] THEN
    REWRITE_TAC[REAL_OF_NUM_SUC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_char(quotient_ring (ring_of_integers rational_field)
          (ideal_generated (ring_of_integers rational_field) {&p:real}))
        divides n <=> p divides n`
  MP_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[RING_CHAR_QUOTIENT_RING_DIVIDES; RING_IDEAL_IDEAL_GENERATED] THEN
    SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ;
             RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED] THEN
    ASM_REWRITE_TAC[ring_divides; RING_OF_INTEGERS_RATIONAL_FIELD_CLAUSES;
                    RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED;
                    divides] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:real` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `&0 <= (z:real)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`&p:real`; `z:real`] (CONJUNCT1 REAL_LE_MUL_EQ)) THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LT; REAL_POS] THEN
        ASM_MESON_TAC[PRIME_IMP_NZ; LT_NZ; REAL_POS];
        ALL_TAC] THEN
      MP_TAC(SPEC `z:real` INTEGER_POS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
      EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL];
      DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
      EXISTS_TAC `&m:real` THEN
      REWRITE_TAC[INTEGER_CLOSED; REAL_OF_NUM_MUL]];
    MESON_TAC[DIVIDES_ANTISYM; DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Supplements: the subfield of rational_field generated by the empty set    *)
(* is the whole field.                                                       *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_GENERATED_RATIONAL_FIELD_EMPTY = prove
 (`subfield_generated rational_field {} = rational_field`,
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
  SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN; EMPTY_SUBSET] THEN
  REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
  REWRITE_TAC[FIELD_REAL_RING; EMPTY_SUBSET; SING_SUBSET] THEN
  MP_TAC(ISPEC `subfield_generated real_ring {}` RING_0) THEN
  REWRITE_TAC[SUBFIELD_GENERATED]);;
