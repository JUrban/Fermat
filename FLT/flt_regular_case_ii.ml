(* ========================================================================= *)
(* Case II of Fermat's Last Theorem for a regular prime (Kummer), and FLT    *)
(* for every odd prime p prime to the class number of Q(z), z of order p,    *)
(* with Kummer's lemma on units as a hypothesis                              *)
(* (CYCLOTOMIC_FIELD_FLT_KUMMER). No new constant.                           *)
(*                                                                           *)
(* Kummer's lemma is the hypothesis, for O = ring_of_integers k: !u.         *)
(* ring_unit O u /\ (?n. ring_sub k u (ring_of_int k n) IN ideal_generated O *)
(* {ring_of_int k (&p)}) ==> ?v. ring_unit O v /\ u = ring_pow k v p (a unit *)
(* congruent mod p to an integer is a p-th power).                           *)
(*                                                                           *)
(* Main results, for k = Q(z), O = Z[z], p an odd prime prime to the class   *)
(* number of O and Kummer's lemma: no a^p + b^p = e (1 - z)^(pm) c^p with m  *)
(* >= 1, e a unit, (a) + (b) = O and c prime to (1 - z)                      *)
(* (CYCLOTOMIC_FIELD_CASE_II_DESCENT); no x^p + y^p = w^p in integers with x *)
(* coprime to y and p dividing w <> 0 (CYCLOTOMIC_FIELD_FLT_CASE_II); x^p +  *)
(* y^p = w^p only with x y w = 0 (CYCLOTOMIC_FIELD_FLT_KUMMER, also for p =  *)
(* 3 through FLT_CASE_I_3).                                                  *)
(*                                                                           *)
(* Routes (the classical descent). 1 - z divides a + b                       *)
(* (CYCLOTOMIC_FIELD_LAMBDA_DIVIDES_SUM), and after b := z^i b also (1 -     *)
(* z)^2 (CYCLOTOMIC_FIELD_SPECIAL_FACTOR). The (a + z^i b) / (1 - z), i < p, *)
(* are pairwise coprime (CYCLOTOMIC_FIELD_RESCALED_FACTORS_COPRIME), so with *)
(* the class number condition each is a unit times a p-th power              *)
(* (NUMBER_FIELD_COPRIME_PRODUCT_POW), and m >= 2                            *)
(* (CYCLOTOMIC_FIELD_CASE_II_FACTORS). Then (a + z b) + z (a + z^(p-1) b) =  *)
(* (1 + z) (a + b) gives w1^p + E w2^p = E' (1 - z)^(p(m-1)) w0^p with E an  *)
(* integer mod p (CYCLOTOMIC_FIELD_POWER_SUM_CONGRUENT), hence a p-th power  *)
(* by Kummer's lemma: a solution with m - 1 (CYCLOTOMIC_FIELD_CASE_II_STEP), *)
(* and descent on m. For integers, w = p^s w' and p = (1 - z)^(p-1) times a  *)
(* unit give m = (p - 1) s. The assembly reduces to coprime x, y             *)
(* (FLT_COPRIME_REDUCTION), takes Case II for p dividing w (or x or y,       *)
(* moving the sign since p is odd) and Case I otherwise                      *)
(* (CYCLOTOMIC_FIELD_FLT_CASE_I of FLT/flt_regular_case_i.ml for p >=        *)
(* 5, cubes mod 9 for p = 3).                                                *)
(*                                                                           *)
(* Uses: FLT/flt_regular_case_i.ml (and through it                           *)
(* FLT/cyclotomic_kummer.ml and ANT), Library/integer.ml,                    *)
(* Library/prime.ml (INDEX_DECOMPOSITION).                                   *)
(*                                                                           *)
(* Use: FLT for 5, 7, 11, 13, with Kummer's lemma and class number one from  *)
(* FLT/cyclotomic_class.ml.                                                  *)
(* ========================================================================= *)

needs "FLT/flt_regular_case_i.ml";;
needs "Library/integer.ml";;
needs "Library/prime.ml";;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Membership of a term in the ring of integers of k: rewrite each operation *)
(* of k once into that of ring_of_integers k (the reverse of the clauses of  *)
(* RING_OF_INTEGERS would loop), then RING_CARRIER_TAC.                      *)
let RING_OF_INTEGERS_CARRIER_TAC =
  CONV_TAC(LAND_CONV
    (GEN_REWRITE_CONV ONCE_DEPTH_CONV [GSYM RING_OF_INTEGERS])) THEN
  RING_CARRIER_TAC;;

(* In a pairwise comaximal finite family of integers of k whose product is *)
(* a unit times an n-th power, n coprime to the class number, every member *)
(* is a unit times an n-th power (NUMBER_FIELD_COPRIME_MUL_POW).           *)
let NUMBER_FIELD_COPRIME_PRODUCT_POW = prove
 (`!(k:A ring) n (s:K->bool) f e c.
        number_field k /\ coprime(n,class_number(ring_of_integers k)) /\
        ~(n = 0) /\ FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier(ring_of_integers k)) /\
        (!i j. i IN s /\ j IN s /\ ~(i = j)
               ==> ring_setadd (ring_of_integers k)
                     (ideal_generated (ring_of_integers k) {f i})
                     (ideal_generated (ring_of_integers k) {f j}) =
                   ring_carrier(ring_of_integers k)) /\
        ring_unit (ring_of_integers k) e /\
        c IN ring_carrier(ring_of_integers k) /\
        ring_product k s f = ring_mul k e (ring_pow k c n)
        ==> !i. i IN s
                ==> ?u w. ring_unit (ring_of_integers k) u /\
                          w IN ring_carrier(ring_of_integers k) /\
                          f i = ring_mul k u (ring_pow k w n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier(ring_of_integers k)
                      ==> a IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                 `e:A`] RING_UNIT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN STRIP_TAC THEN
  ABBREV_TAC `R = ring_product k (s DELETE i) (f:K->A)` THEN
  SUBGOAL_THEN `(R:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    MP_TAC(ISPECL [`k:A ring`; `s DELETE (i:K)`; `f:K->A`]
      RING_PRODUCT_RING_OF_INTEGERS) THEN
    ASM_SIMP_TAC[IN_DELETE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k ((f:K->A) i) R = ring_mul k e (ring_pow k c n)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_product k s (f:K->A) = ring_mul k e (ring_pow k c n)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "R" THEN
    SUBGOAL_THEN `s = (i:K) INSERT (s DELETE i)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_setadd (ring_of_integers k)
      (ideal_generated (ring_of_integers k) {(f:K->A) i})
      (ideal_generated (ring_of_integers k) {R}) =
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    MP_TAC(ISPECL [`k:A ring`; `s DELETE (i:K)`; `f:K->A`]
      RING_PRODUCT_RING_OF_INTEGERS) THEN
    ASM_SIMP_TAC[IN_DELETE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `s DELETE (i:K)`;
                   `f:K->A`] IDEAL_PRODUCT_PRINCIPAL) THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_PRODUCT THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; FINITE_DELETE; IN_DELETE] THEN
    X_GEN_TAC `j:K` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NUMBER_FIELD_COPRIME_MUL_POW THEN
  MAP_EVERY EXISTS_TAC [`ring_mul k (ring_inv k e) (R:A)`; `c:A`] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `ring_unit (ring_of_integers k) (ring_inv k (e:A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                   `e:A`] RING_INV_SUBRING_GENERATED_GEN) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `e:A`] RING_UNIT_INV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_inv k e) (R:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (ring_of_integers k) (ring_inv k e) (R:A) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ideal_generated (ring_of_integers k) {ring_mul k (ring_inv k e) (R:A)} =
      ideal_generated (ring_of_integers k) {R}`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[IDEALS_GENERATED_SING_EQ] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_inv k e) (R:A) =
      ring_mul (ring_of_integers k) (ring_inv k e) R`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MATCH_MP_TAC RING_ASSOCIATES_LMUL THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(e:A) IN ring_carrier k /\ (R:A) IN ring_carrier k /\
                  (f:K->A) i IN ring_carrier k /\ (c:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A`] RING_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_mul k ((f:K->A) i) R = ring_mul k e (ring_pow k c n)` THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A`] RING_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `n:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(f:K->A) i IN ring_carrier k` THEN
    SPEC_TAC(`ring_pow k (c:A) n`,`cn:A`) THEN
    SPEC_TAC(`ring_inv k (e:A)`,`ie:A`) THEN
    SPEC_TAC(`(f:K->A) i`,`fi:A`) THEN
    UNDISCH_TAC `(e:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(R:A) IN ring_carrier k` THEN
    CONV_TAC RING_RULE]);;

(* An integer w <> 0 divisible by the prime p is p^s w' with s >= 1 and p   *)
(* not dividing w' (INDEX_DECOMPOSITION on |w|).                            *)
let INT_PRIME_POWER_DECOMPOSITION = prove
 (`!p w. prime p /\ (&p:int) divides w /\ ~(w = &0)
         ==> ?s w'. 1 <= s /\ w = (&p:int) pow s * w' /\
                    ~((&p:int) divides w')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`num_of_int(abs w)`; `p:num`] INDEX_DECOMPOSITION) THEN
  ABBREV_TAC `n = num_of_int(abs w)` THEN
  SUBGOAL_THEN `abs(w:int) = &n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `abs(w:int) = &0` THEN ASM_REWRITE_TAC[INT_ABS_ZERO];
      ASM_MESON_TAC[PRIME_1]];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `index p n` THEN
  EXISTS_TAC `if &0 <= (w:int) then (&m:int) else --(&m)` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`n:num`; `p:num`; `1`] PRIMEPOW_DIVIDES_INDEX) THEN
    ASM_REWRITE_TAC[EXP_1; num_divides; GSYM INT_OF_NUM_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `abs(w:int) = &n`)) THEN
    ASM_REWRITE_TAC[INT_DIVIDES_RABS];
    SUBGOAL_THEN `abs(w:int) = &p pow (index p n) * &m` MP_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_POW; INT_OF_NUM_EQ];
      ALL_TAC] THEN
    COND_CASES_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[INT_MUL_RNEG] THEN
    INT_ARITH_TAC;
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides]]);;

(* FLT for an exponent n <> 0 follows from FLT for coprime x, y (divide by  *)
(* g = gcd(x,y); g^n divides w^n, so g divides w).                           *)
let FLT_COPRIME_REDUCTION = prove
 (`!n. ~(n = 0) /\
       (!x y w:int. coprime(x,y) /\ x pow n + y pow n = w pow n
                    ==> x = &0 \/ y = &0 \/ w = &0)
       ==> !x y w:int. x pow n + y pow n = w pow n
                       ==> x = &0 \/ y = &0 \/ w = &0`,
  GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `w:int`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `gcd(x:int,y) = &0` THENL
   [ASM_MESON_TAC[INT_GCD_EQ_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`x:int`; `y:int`] INT_GCD_COPRIME_EXISTS) THEN
  ABBREV_TAC `g = gcd(x:int,y)` THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:int` (X_CHOOSE_THEN `y1:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(g:int) divides w` MP_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_POW2_REV THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `(w:int) pow n`)) THEN
    ASM_REWRITE_TAC[INT_POW_MUL] THEN
    REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(x1:int) pow n + y1 pow n` THEN INT_ARITH_TAC;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:int` SUBST_ALL_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x1:int`; `y1:int`; `w1:int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_RING
     `!a b c d:int. ~(d = &0) /\ d * (a + b) = d * c ==> a + b = c`) THEN
    EXISTS_TAC `(g:int) pow n` THEN ASM_REWRITE_TAC[INT_POW_EQ_0] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      is_binop `(+):int->int->int` (lhs(concl th)))) THEN
    ASM_REWRITE_TAC[INT_POW_MUL] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_RZERO]]);;

(* Cubes of integers prime to 3 are +-1 mod 9.                               *)
let INT_CUBE_CONG_9 = prove
 (`!a:int. ~(&3 divides a)
           ==> (&9:int) divides (a pow 3 - &1) \/
               (&9:int) divides (a pow 3 + &1)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `&3:int`] INT_DIVISION) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  ABBREV_TAC `q = a div &3` THEN ABBREV_TAC `r = a rem &3` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(r:int) = &1 \/ r = &2` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [SUBGOAL_THEN `~((r:int) = &0)` MP_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((&3:int) divides a)` THEN REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `q:int` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      MAP_EVERY UNDISCH_TAC [`&0 <= (r:int)`; `(r:int) < &3`] THEN
      INT_ARITH_TAC];
    DISJ1_TAC THEN REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `&3 * (q:int) pow 3 + &3 * q pow 2 + q` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `a:int`)) THEN
    CONV_TAC INT_RING;
    DISJ2_TAC THEN REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `&3 * (q:int) pow 3 + &6 * q pow 2 + &4 * q + &1` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `a:int`)) THEN
    CONV_TAC INT_RING]);;

(* Case I for the exponent 3, by cubes mod 9: +-1 +-1 -+1 is never 0 mod 9.  *)
let FLT_CASE_I_3 = prove
 (`!x y w:int.
        x pow 3 + y pow 3 = w pow 3
        ==> &3 divides x \/ &3 divides y \/ &3 divides w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TAUT `a \/ b \/ c <=> ~(~a /\ ~b /\ ~c)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:int. ~(&3 divides a)
            ==> ?e. (e = &1 \/ e = -- &1) /\ (&9:int) divides (a pow 3 - e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP INT_CUBE_CONG_9) THEN
    STRIP_TAC THENL
     [EXISTS_TAC `&1:int` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `-- &1:int` THEN ASM_REWRITE_TAC[INT_SUB_RNEG]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `x:int` th) THEN MP_TAC(SPEC `y:int` th) THEN
    MP_TAC(SPEC `w:int` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e3:int` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:int` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:int` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  SUBGOAL_THEN `(&9:int) divides (e1 + e2 - e3)` MP_TAC THENL
   [UNDISCH_TAC `(x:int) pow 3 + y pow 3 = w pow 3` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!X Y e1 e2 e3 d:int.
        d divides ((X + Y) - e3) /\ d divides (Y - e2) /\ d divides (X - e1)
        ==> d divides (e1 + e2 - e3)`) THEN
    MAP_EVERY EXISTS_TAC [`(x:int) pow 3`; `(y:int) pow 3`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o
                       check (is_disj o concl))) THEN
  CONV_TAC(LAND_CONV(RAND_CONV INT_REDUCE_CONV)) THEN
  REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime 1 - z and some units.                                           *)
(* ------------------------------------------------------------------------- *)

(* x = c mod (1 - z) gives x^p = c^p mod (1 - z)^p: x^p - c^p is the       *)
(* product of the p factors x - z^j c, each in (1 - z).                    *)
let CYCLOTOMIC_FIELD_POW_CONGRUENT_LAMBDA_POW = prove
 (`!(k:A ring) (z:A) p x c.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        prime p /\ ~(p = 2) /\
        x IN ring_carrier(ring_of_integers k) /\
        ring_sub k x (ring_of_int k c) IN
        ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z}
        ==> ring_divides (ring_of_integers k)
              (ring_pow k (ring_sub k (ring_1 k) z) p)
              (ring_sub k (ring_pow k x p) (ring_of_int k (c pow p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ODD p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_ODD]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier(ring_of_integers k)
                      ==> a IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) (z:A)}` THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_1 k) (z:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub (ring_of_integers k) (ring_1 (ring_of_integers k)) (z:A) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_of_int k c:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `c:int`] RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?t. t IN ring_carrier(ring_of_integers k) /\
            ring_add k x (ring_mul k (ring_pow k z j)
                            (ring_neg k (ring_of_int k c))) =
            ring_mul k (ring_sub k (ring_1 k) z) (t:A)`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN
    SUBGOAL_THEN
     `ring_add k x (ring_mul k (ring_pow k z j)
                     (ring_neg k (ring_of_int k c))) IN (J:A->bool)`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_add k x (ring_mul k (ring_pow k z j)
                       (ring_neg k (ring_of_int k c))) =
        ring_sub (ring_of_integers k) (ring_sub k x (ring_of_int k c))
          (ring_mul (ring_of_integers k)
             (ring_sub k (ring_pow k z j) (ring_1 k)) (ring_of_int k c:A))`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS] THEN
        MP_TAC(ISPECL [`k:A ring`; `z:A`; `j:num`] RING_POW) THEN
        ASM_SIMP_TAC[RING_OF_INT] THEN
        MP_TAC(ISPECL [`k:A ring`; `c:int`] RING_OF_INT) THEN
        SUBGOAL_THEN `(x:A) IN ring_carrier k` MP_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SPEC_TAC(`ring_pow k (z:A) j`,`w:A`) THEN
        SPEC_TAC(`ring_of_int k c:A`,`cc:A`) THEN
        CONV_TAC RING_RULE;
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "J" THEN
        MATCH_MP_TAC CYCLOTOMIC_FIELD_POW_SUB_1_IN_LAMBDA THEN
        EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "J" THEN
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num->A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:A`;
                 `ring_neg k (ring_of_int k c):A`]
    RING_PRODUCT_ADD_ROOTS_OF_UNITY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_NEG; RING_OF_INT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_product k {j | j < p} (\j. ring_mul k (ring_sub k (ring_1 k) z)
                                        ((t:num->A) j)) =
    ring_mul k (ring_pow k (ring_sub k (ring_1 k) z) p)
               (ring_product k {j | j < p} t)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `!j. (t:num->A) j IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_MUL; FINITE_NUMSEG_LT; RING_SUB; RING_1;
                 RING_PRODUCT_CONST; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_NEG; RING_OF_INT; GSYM NOT_ODD;
               GSYM RING_OF_INT_POW] THEN
  DISCH_TAC THEN REWRITE_TAC[ring_divides] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `ring_sub k (ring_1 k) (z:A)`; `p:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub (ring_of_integers k) (ring_pow (ring_of_integers k) x p)
        (ring_of_int (ring_of_integers k) (c pow p)) IN
      ring_carrier(ring_of_integers k):A->bool`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_OF_INT];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_product k {j | j < p} (t:num->A)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `{j:num | j < p}`; `t:num->A`]
      RING_PRODUCT_RING_OF_INTEGERS) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_PRODUCT];
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[ring_sub]]);;

(* If 1 - z divides a^p + b^p = prod_j (a + z^j b) then it divides a factor, *)
(* hence a + b.                                                              *)
let CYCLOTOMIC_FIELD_LAMBDA_DIVIDES_SUM = prove
 (`!(k:A ring) (z:A) p a b.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        ring_add k (ring_pow k a p) (ring_pow k b p) IN
        ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z}
        ==> ring_add k a b IN
            ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ODD p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_ODD]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier(ring_of_integers k)
                      ==> c IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`; `n:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) (z:A)}` THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `0`]
      CYCLOTOMIC_FIELD_PRIME_POWER_RAMIFIED) THEN
    ASM_SIMP_TAC[ADD_CLAUSES; EXP_1];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `!i. ring_add k a (ring_mul k (ring_pow k z i) b) IN
        ring_carrier(ring_of_integers k):A->bool`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `ring_add (ring_of_integers k) a
        (ring_mul (ring_of_integers k) (ring_pow k z i) b) IN
      ring_carrier(ring_of_integers k):A->bool`
    MP_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `a:A`; `b:A`]
    RING_PRODUCT_ADD_ROOTS_OF_UNITY) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  UNDISCH_TAC
   `ring_product k {j | j < p}
      (\j. ring_add k a (ring_mul k (ring_pow k (z:A) j) b)) IN J` THEN
  MP_TAC(ISPECL [`k:A ring`; `{j:num | j < p}`;
    `\j. ring_add k a (ring_mul k (ring_pow k (z:A) j) b)`]
    RING_PRODUCT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`; `{j:num | j < p}`;
    `\j. ring_add k a (ring_mul k (ring_pow k (z:A) j) b)`]
    RING_PRODUCT_IN_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_add k a b =
    ring_sub (ring_of_integers k)
      (ring_add k a (ring_mul k (ring_pow k z i) b))
      (ring_mul (ring_of_integers k)
         (ring_sub k (ring_pow k z i) (ring_1 k)) (b:A))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
                  ring_pow k (z:A) i IN ring_carrier k`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`ring_pow k (z:A) i`,`zi:A`) THEN CONV_TAC RING_RULE;
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "J" THEN MATCH_MP_TAC CYCLOTOMIC_FIELD_POW_SUB_1_IN_LAMBDA THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]);;

(* If (1 - z)^p divides x^p + u y^p in Z[z], with y prime to (1 - z), then u *)
(* is congruent mod p to an integer: x and y are integers a, b mod (1 - z),  *)
(* so x^p and y^p are a^p, b^p mod (1 - z)^p, which lies in (p), and b^p is  *)
(* invertible mod p.                                                         *)
let CYCLOTOMIC_FIELD_POWER_SUM_CONGRUENT = prove
 (`!(k:A ring) (z:A) p u x y.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        u IN ring_carrier(ring_of_integers k) /\
        x IN ring_carrier(ring_of_integers k) /\
        y IN ring_carrier(ring_of_integers k) /\
        ~(y IN ideal_generated (ring_of_integers k)
                 {ring_sub k (ring_1 k) z}) /\
        ring_divides (ring_of_integers k)
          (ring_pow k (ring_sub k (ring_1 k) z) p)
          (ring_add k (ring_pow k x p) (ring_mul k u (ring_pow k y p)))
        ==> ?n. ring_sub k u (ring_of_int k n) IN
                ideal_generated (ring_of_integers k) {ring_of_int k (&p)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k)
                      ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_int k n:A IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `n:int`] RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:A`]
    CYCLOTOMIC_FIELD_CONGRUENT_INTEGER_MOD_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:int`) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `y:A`]
    CYCLOTOMIC_FIELD_CONGRUENT_INTEGER_MOD_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
  SUBGOAL_THEN `~((&p:int) divides b)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~((y:A) IN ideal_generated (ring_of_integers k)
                  {ring_sub k (ring_1 k) z})` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(y:A) = ring_add (ring_of_integers k)
                (ring_sub k y (ring_of_int k b)) (ring_of_int k b)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS] THEN
      MP_TAC(ISPECL [`k:A ring`; `b:int`] RING_OF_INT) THEN
      SUBGOAL_THEN `(y:A) IN ring_carrier k` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONV_TAC RING_RULE;
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `b:int`]
        CYCLOTOMIC_FIELD_INTEGER_IN_LAMBDA) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:A`; `a:int`]
    CYCLOTOMIC_FIELD_POW_CONGRUENT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `y:A`; `b:int`]
    CYCLOTOMIC_FIELD_POW_CONGRUENT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(b:int) pow p`; `&p:int`] INT_BEZOUT_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME] THEN
    ASM_MESON_TAC[INT_PRIME_DIVPOW; INT_PRIME];
    DISCH_THEN(X_CHOOSE_THEN `x0:int` (X_CHOOSE_TAC `y0:int`))] THEN
  EXISTS_TAC `--((a:int) pow p * x0)` THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC `l = ring_sub k (ring_1 k) (z:A)` THEN
  SUBGOAL_THEN `(l:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers k) (ring_1 (ring_of_integers k)) (z:A)
      IN ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  ABBREV_TAC `P = ring_of_int k (&p:int):A` THEN
  SUBGOAL_THEN `ring_divides (ring_of_integers k) P (ring_pow k (l:A) p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
      CYCLOTOMIC_FIELD_P_ASSOCIATES_LAMBDA_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))) THEN
    SUBGOAL_THEN
     `ring_pow k (l:A) p =
      ring_mul (ring_of_integers k) P (ring_mul (ring_of_integers k) l t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS] THEN
      SUBGOAL_THEN `ring_pow k (l:A) p = ring_mul k l (ring_pow k l (p - 1))`
      SUBST1_TAC THENL
       [SIMP_TAC[GSYM(CONJUNCT2 ring_pow);
                 MATCH_MP (ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`)
                          (ASSUME `~(p = 0)`)];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `ring_pow k (l:A) (p - 1)`)) THEN
      EXPAND_TAC "P" THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
      MP_TAC(ISPECL [`k:A ring`; `p:num`] RING_OF_NUM) THEN
      SUBGOAL_THEN `(l:A) IN ring_carrier k /\ (t:A) IN ring_carrier k`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONV_TAC RING_RULE;
      MATCH_MP_TAC RING_DIVIDES_RMUL THEN CONJ_TAC THENL
       [REWRITE_TAC[RING_DIVIDES_REFL] THEN EXPAND_TAC "P" THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k (--((a:int) pow p * x0)):A =
    ring_neg k (ring_mul k (ring_of_int k (a pow p)) (ring_of_int k x0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_int k ((b:int) pow p)) (ring_of_int k x0):A =
    ring_add k (ring_mul k P (ring_of_int k y0)) (ring_1 k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_ADD;
                GSYM RING_OF_INT_1] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k u (ring_neg k (ring_mul k (ring_of_int k ((a:int) pow p))
                                         (ring_of_int k x0))):A =
    ring_sub (ring_of_integers k)
     (ring_sub (ring_of_integers k)
       (ring_sub (ring_of_integers k)
         (ring_mul (ring_of_integers k)
           (ring_add k (ring_pow k x p) (ring_mul k u (ring_pow k y p)))
           (ring_of_int k x0))
         (ring_mul (ring_of_integers k)
           (ring_sub k (ring_pow k x p) (ring_of_int k (a pow p)))
           (ring_of_int k x0)))
       (ring_mul (ring_of_integers k)
         (ring_mul (ring_of_integers k) u (ring_of_int k x0))
         (ring_sub k (ring_pow k y p) (ring_of_int k (b pow p)))))
     (ring_mul (ring_of_integers k) u
       (ring_mul (ring_of_integers k) P (ring_of_int k y0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS] THEN
    UNDISCH_TAC
     `ring_mul k (ring_of_int k ((b:int) pow p)) (ring_of_int k x0):A =
      ring_add k (ring_mul k P (ring_of_int k y0)) (ring_1 k)` THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] RING_OF_INT))
     [`(a:int) pow p`; `(b:int) pow p`; `x0:int`; `y0:int`] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`; `p:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `y:A`; `p:num`] RING_POW) THEN
    SUBGOAL_THEN
     `(u:A) IN ring_carrier k /\ (x:A) IN ring_carrier k /\
      (y:A) IN ring_carrier k /\ (P:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    SPEC_TAC(`ring_pow k (x:A) p`,`xp:A`) THEN
    SPEC_TAC(`ring_pow k (y:A) p`,`yp:A`) THEN
    SPEC_TAC(`ring_of_int k ((a:int) pow p):A`,`ap:A`) THEN
    SPEC_TAC(`ring_of_int k ((b:int) pow p):A`,`bp:A`) THEN
    SPEC_TAC(`ring_of_int k (x0:int):A`,`x0':A`) THEN
    SPEC_TAC(`ring_of_int k (y0:int):A`,`y0':A`) THEN
    UNDISCH_TAC `(u:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(P:A) IN ring_carrier k` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
  SUBGOAL_THEN
   `!w:A. ring_divides (ring_of_integers k) (ring_pow k l p) w
          ==> ring_divides (ring_of_integers k) P w`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_DIVIDES_TRANS]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC) THENL
   [MATCH_MP_TAC RING_DIVIDES_RMUL THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_REWRITE_TAC[RING_DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The descent.                                                              *)
(* ------------------------------------------------------------------------- *)

(* For comaximal a, b and r = (a + z^i b) / (1 - z), s = (a + z^j b) /     *)
(* (1 - z), i <> j below p, the ideals (r) and (s) are comaximal: a       *)
(* combination of r and s is (z^i - z^j) / (1 - z), a unit.               *)
let CYCLOTOMIC_FIELD_RESCALED_FACTORS_COPRIME = prove
 (`!(k:A ring) (z:A) p a b r s i j.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        prime p /\ i < p /\ j < p /\ ~(i = j) /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        r IN ring_carrier(ring_of_integers k) /\
        s IN ring_carrier(ring_of_integers k) /\
        ring_setadd (ring_of_integers k)
          (ideal_generated (ring_of_integers k) {a})
          (ideal_generated (ring_of_integers k) {b}) =
        ring_carrier(ring_of_integers k) /\
        ring_mul k (ring_sub k (ring_1 k) z) r =
        ring_add k a (ring_mul k (ring_pow k z i) b) /\
        ring_mul k (ring_sub k (ring_1 k) z) s =
        ring_add k a (ring_mul k (ring_pow k z j) b)
        ==> ring_setadd (ring_of_integers k)
              (ideal_generated (ring_of_integers k) {r})
              (ideal_generated (ring_of_integers k) {s}) =
            ring_carrier(ring_of_integers k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 2 <= p` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier(ring_of_integers k)
                      ==> c IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`; `n:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k (ring_1 k) (z:A) = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      is_comb(lhs(concl th)) && fst(strip_comb(lhs(concl th))) =
      `ring_order:A ring->A->num`)) THEN
    REWRITE_TAC[RING_ORDER_1] THEN UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k) {a:A}`;
                 `ideal_generated (ring_of_integers k) {b:A}`]
    RING_COMAXIMAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC o last o CONJUNCTS)
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o last o CONJUNCTS)
      ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `i:num`; `j:num`]
    CYCLOTOMIC_FIELD_POW_SUB_POW_LAMBDA_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (r:A) IN ring_carrier k /\ (s:A) IN ring_carrier k /\
    (x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k /\
    (v:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_sub k (ring_mul k (ring_pow k z j) r)
                                      (ring_mul k (ring_pow k z i) s))
                            (ring_neg k x))
               (ring_mul k (ring_sub k r s) (y:A)) = v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_sub k (ring_1 k) (z:A)`] THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_SUB; RING_1; RING_ADD; RING_MUL; RING_NEG;
                   RING_POW] THEN
    SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k (ring_mul k a x) (ring_mul k b (y:A)) = ring_1 k`
    MP_TAC THENL
     [UNDISCH_TAC `ring_add k a1 (b1:A) = ring_1 k` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
       [`ring_mul k (ring_sub k (ring_1 k) z) r =
         ring_add k a (ring_mul k (ring_pow k z i) (b:A))`;
        `ring_mul k (ring_sub k (ring_1 k) z) s =
         ring_add k a (ring_mul k (ring_pow k z j) (b:A))`;
        `ring_sub k (ring_pow k z i) (ring_pow k z j) =
         ring_mul k (ring_sub k (ring_1 k) z) (v:A)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `i:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `j:num`] RING_POW) THEN
    REWRITE_TAC[ASSUME `(z:A) IN ring_carrier k`] THEN
    SPEC_TAC(`ring_pow k (z:A) i`,`zi:A`) THEN
    SPEC_TAC(`ring_pow k (z:A) j`,`zj:A`) THEN
    MAP_EVERY UNDISCH_TAC
       [`(a:A) IN ring_carrier k`; `(b:A) IN ring_carrier k`;
        `(r:A) IN ring_carrier k`; `(s:A) IN ring_carrier k`;
        `(x:A) IN ring_carrier k`; `(y:A) IN ring_carrier k`;
        `(v:A) IN ring_carrier k`; `(z:A) IN ring_carrier k`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM IDEAL_GENERATED_UNION; SET_RULE
   `{a:A} UNION {b} = {a,b}`] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k) {r:A,s}`]
    RING_IDEAL_EQ_CARRIER_UNIT) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `v:A`)) THEN
  SUBGOAL_THEN `(r:A) IN ideal_generated (ring_of_integers k) {r,s} /\
                (s:A) IN ideal_generated (ring_of_integers k) {r,s}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (ring_of_integers k)
     (ring_mul (ring_of_integers k)
        (ring_sub (ring_of_integers k)
           (ring_mul (ring_of_integers k) (ring_pow k z j) r)
           (ring_mul (ring_of_integers k) (ring_pow k z i) s))
        (ring_neg (ring_of_integers k) x))
     (ring_mul (ring_of_integers k) (ring_sub (ring_of_integers k) r s)
        (y:A)) IN
    ideal_generated (ring_of_integers k) {r,s}`
  MP_TAC THENL
   [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_SIMP_TAC[RING_NEG] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    REWRITE_TAC[RING_OF_INTEGERS]]);;

(* For comaximal a, b with 1 - z dividing a + b, some a + z^i b, i < p, is   *)
(* divisible by (1 - z)^2: with a + b = (1 - z) d and S = 1 + z + ... +      *)
(* z^(i-1), (a + z^i b) / (1 - z) = d - S b = d - i b mod (1 - z), and i b = *)
(* d mod p has a solution since p does not divide b mod (1 - z).             *)
let CYCLOTOMIC_FIELD_SPECIAL_FACTOR = prove
 (`!(k:A ring) (z:A) p a b.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        ring_setadd (ring_of_integers k)
          (ideal_generated (ring_of_integers k) {a})
          (ideal_generated (ring_of_integers k) {b}) =
        ring_carrier(ring_of_integers k) /\
        ring_add k a b IN
        ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z}
        ==> ?i. i < p /\
                ring_divides (ring_of_integers k)
                  (ring_pow k (ring_sub k (ring_1 k) z) 2)
                  (ring_add k a (ring_mul k (ring_pow k z i) b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier(ring_of_integers k)
                      ==> c IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`; `n:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) (z:A)}` THEN
  SUBGOAL_THEN
   `ring_sub k (ring_1 k) (z:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub (ring_of_integers k) (ring_1 (ring_of_integers k)) (z:A) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool) /\
                ~(ring_1 k IN J)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `0`]
      CYCLOTOMIC_FIELD_PRIME_POWER_RAMIFIED) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; EXP_1] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL o CONJUNCT1) THEN
    REWRITE_TAC[PROPER_IDEAL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_add k a b IN (J:A->bool)` THEN EXPAND_TAC "J" THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `del:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `b:A`]
    CYCLOTOMIC_FIELD_CONGRUENT_INTEGER_MOD_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:int`) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `del:A`]
    CYCLOTOMIC_FIELD_CONGRUENT_INTEGER_MOD_LAMBDA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k) {a:A}`;
                 `ideal_generated (ring_of_integers k) {b:A}`]
    RING_COMAXIMAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC o last o CONJUNCTS)
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o last o CONJUNCTS)
      ASSUME_TAC)) THEN
  SUBGOAL_THEN `~((&p:int) divides c)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(ring_of_int k c:A) IN J` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `c:int`]
        CYCLOTOMIC_FIELD_INTEGER_IN_LAMBDA) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:A) IN J` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `b = ring_add (ring_of_integers k) (ring_sub k b (ring_of_int k c))
              (ring_of_int k c:A)`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS] THEN
        ASM_SIMP_TAC[RING_RULE
         `!r x y:A. ring_add r (ring_sub r x y) y = x`; RING_OF_INT];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A) IN J` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `a = ring_sub (ring_of_integers k)
              (ring_mul (ring_of_integers k) (ring_sub k (ring_1 k) z) del)
              (b:A)`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `ring_add k a (b:A)`)) THEN
        ASM_SIMP_TAC[RING_RULE
         `!r x y:A. ring_sub r (ring_add r x y) y = x`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "J" THEN ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(ring_1 k IN (J:A->bool))` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_1 k:A`)) THEN
    SUBGOAL_THEN
     `ring_add k a1 (b1:A) =
      ring_add (ring_of_integers k)
        (ring_mul (ring_of_integers k) a x)
        (ring_mul (ring_of_integers k) b y)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i. i < p /\ (&p:int) divides (d - &i * c)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:int`; `&p:int`] INT_PRIME_COPRIME) THEN
    ASM_REWRITE_TAC[INT_PRIME; INT_COPRIME_BEZOUT] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_TAC `v:int`)) THEN
    MP_TAC(SPECL [`d * v:int`; `&p:int`] INT_CONG_SOLVE_BOUNDS) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `num_of_int w` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT] THEN
    UNDISCH_TAC `(w == d * v) (mod (&p:int))` THEN
    UNDISCH_TAC `(&p:int) * u + c * v = &1` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ABBREV_TAC `S = ring_sum k {j | j < i} (\j. ring_pow k (z:A) j)` THEN
  SUBGOAL_THEN `(S:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    MP_TAC(ISPECL [`k:A ring`; `{j:num | j < i}`; `\j. ring_pow k (z:A) j`]
      RING_SUM_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_sub k z (ring_1 k)) S =
    ring_sub k (ring_pow k (z:A) i) (ring_1 k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[RING_GEOMETRIC_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k S (ring_of_int k (&i)) IN (J:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k S (ring_of_int k (&i)) =
      ring_sum (ring_of_integers k) {j | j < i}
        (\j. ring_sub k (ring_pow k (z:A) j) (ring_1 k))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `{j:num | j < i}`;
        `\j. ring_sub k (ring_pow k (z:A) j) (ring_1 k)`]
        RING_SUM_RING_OF_INTEGERS) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `ring_sub (ring_of_integers k) (ring_pow k (z:A) j)
            (ring_1 (ring_of_integers k)) IN ring_carrier(ring_of_integers k)`
        MP_TAC THENL
         [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
          REWRITE_TAC[RING_OF_INTEGERS]];
        DISCH_THEN SUBST1_TAC] THEN
      EXPAND_TAC "S" THEN
      ASM_SIMP_TAC[RING_SUM_SUB; FINITE_NUMSEG_LT; RING_1] THEN
      ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG_LT; RING_1; CARD_NUMSEG_LT;
                   RING_MUL_RID; RING_OF_NUM; RING_OF_INT_OF_NUM];
      MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      EXPAND_TAC "J" THEN MATCH_MP_TAC CYCLOTOMIC_FIELD_POW_SUB_1_IN_LAMBDA THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_of_int k d:A) IN ring_carrier k /\
    (ring_of_int k c:A) IN ring_carrier k /\
    (ring_of_int k (&i):A) IN ring_carrier k /\
    (a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (del:A) IN ring_carrier k /\ (S:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k del (ring_mul k S b) IN (J:A->bool)` MP_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k del (ring_mul k S b) =
      ring_add (ring_of_integers k)
       (ring_sub (ring_of_integers k)
         (ring_sub (ring_of_integers k)
            (ring_sub k del (ring_of_int k d))
            (ring_mul (ring_of_integers k) S
               (ring_sub k b (ring_of_int k c))))
         (ring_mul (ring_of_integers k)
            (ring_sub k S (ring_of_int k (&i))) (ring_of_int k c)))
       (ring_of_int k (d - &i * c):A)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_SUB; RING_OF_INT_MUL] THEN
      MAP_EVERY UNDISCH_TAC
       [`(ring_of_int k d:A) IN ring_carrier k`;
        `(ring_of_int k c:A) IN ring_carrier k`;
        `(ring_of_int k (&i):A) IN ring_carrier k`;
        `(b:A) IN ring_carrier k`; `(del:A) IN ring_carrier k`;
        `(S:A) IN ring_carrier k`] THEN
      SPEC_TAC(`ring_of_int k d:A`,`dd:A`) THEN
      SPEC_TAC(`ring_of_int k c:A`,`cc:A`) THEN
      SPEC_TAC(`ring_of_int k (&i):A`,`nn:A`) THEN
      CONV_TAC RING_RULE;
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`ring_of_integers k:A ring`; `c:int`] RING_OF_INT) THEN
          REWRITE_TAC[RING_OF_INTEGERS]];
        EXPAND_TAC "J" THEN
        MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `d - &i * c:int`]
          CYCLOTOMIC_FIELD_INTEGER_IN_LAMBDA) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  EXPAND_TAC "J" THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `ring_sub k (ring_1 k) (z:A)`; `2`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    SUBGOAL_THEN
     `ring_add (ring_of_integers k) a
        (ring_mul (ring_of_integers k) (ring_pow k (z:A) i) b) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_OF_INTEGERS]];
    EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier k` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_sub k del (ring_mul k S b) =
      ring_mul k (ring_sub k (ring_1 k) z) (t:A)` THEN
    UNDISCH_TAC
     `ring_mul k (ring_sub k z (ring_1 k)) S =
      ring_sub k (ring_pow k (z:A) i) (ring_1 k)` THEN
    UNDISCH_TAC
     `ring_add k a (b:A) = ring_mul k (ring_sub k (ring_1 k) z) del` THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:A) IN ring_carrier k`; `(b:A) IN ring_carrier k`;
      `(del:A) IN ring_carrier k`; `(S:A) IN ring_carrier k`] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `i:num`] RING_POW) THEN
    REWRITE_TAC[ASSUME `(z:A) IN ring_carrier k`] THEN
    SPEC_TAC(`ring_pow k (z:A) i`,`zi:A`) THEN
    UNDISCH_TAC `(z:A) IN ring_carrier k` THEN CONV_TAC RING_RULE]);;

(* Case II, first descent step. If a^p + b^p = e (1 - z)^(pm) c^p with      *)
(* (a) + (b) = O, c prime to (1 - z) and (1 - z)^2 dividing a + b, then     *)
(* m >= 2, and a + b, a + z b and a + z^(p-1) b are (1 - z)^(p(m-1)+1),     *)
(* (1 - z) and (1 - z) times a unit times a p-th power, the last two p-th   *)
(* roots coprime, the first and last prime to (1 - z). The factors          *)
(* (a + z^i b) / (1 - z) are pairwise coprime                               *)
(* (CYCLOTOMIC_FIELD_RESCALED_FACTORS_COPRIME); split off (1 - z)^(p(m-1))  *)
(* from the i = 0 one and apply NUMBER_FIELD_COPRIME_PRODUCT_POW.           *)
let CYCLOTOMIC_FIELD_CASE_II_FACTORS = prove
 (`!(k:A ring) (z:A) p m a b c e.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        coprime(p,class_number(ring_of_integers k)) /\ 1 <= m /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ring_unit (ring_of_integers k) e /\
        ring_setadd (ring_of_integers k)
          (ideal_generated (ring_of_integers k) {a})
          (ideal_generated (ring_of_integers k) {b}) =
        ring_carrier(ring_of_integers k) /\
        ~(c IN ideal_generated (ring_of_integers k)
                 {ring_sub k (ring_1 k) z}) /\
        ring_divides (ring_of_integers k)
          (ring_pow k (ring_sub k (ring_1 k) z) 2) (ring_add k a b) /\
        ring_add k (ring_pow k a p) (ring_pow k b p) =
        ring_mul k e (ring_mul k (ring_pow k (ring_sub k (ring_1 k) z) (p * m))
                                 (ring_pow k c p))
        ==> 2 <= m /\
            ?u0 u1 u2 w0 w1 w2.
              ring_unit (ring_of_integers k) u0 /\
              ring_unit (ring_of_integers k) u1 /\
              ring_unit (ring_of_integers k) u2 /\
              w0 IN ring_carrier(ring_of_integers k) /\
              w1 IN ring_carrier(ring_of_integers k) /\
              w2 IN ring_carrier(ring_of_integers k) /\
              ~(w0 IN ideal_generated (ring_of_integers k)
                        {ring_sub k (ring_1 k) z}) /\
              ~(w2 IN ideal_generated (ring_of_integers k)
                        {ring_sub k (ring_1 k) z}) /\
              ring_setadd (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {w1})
                (ideal_generated (ring_of_integers k) {w2}) =
              ring_carrier(ring_of_integers k) /\
              ring_add k a b =
              ring_mul k (ring_pow k (ring_sub k (ring_1 k) z)
                                     (p * (m - 1) + 1))
                         (ring_mul k u0 (ring_pow k w0 p)) /\
              ring_add k a (ring_mul k z b) =
              ring_mul k (ring_sub k (ring_1 k) z)
                         (ring_mul k u1 (ring_pow k w1 p)) /\
              ring_add k a (ring_mul k (ring_pow k z (p - 1)) b) =
              ring_mul k (ring_sub k (ring_1 k) z)
                         (ring_mul k u2 (ring_pow k w2 p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ODD p /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k)
                      ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`; `n:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ABBREV_TAC `l = ring_sub k (ring_1 k) (z:A)` THEN
  SUBGOAL_THEN `(l:A) IN ring_carrier(ring_of_integers k) /\
                (l:A) IN ring_carrier k /\ ~(l = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers k) (ring_1 (ring_of_integers k)) (z:A) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
      REWRITE_TAC[RING_OF_INTEGERS]] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_SUB] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      is_comb(lhs(concl th)) && fst(strip_comb(lhs(concl th))) =
      `ring_order:A ring->A->num`)) THEN
    REWRITE_TAC[RING_ORDER_1] THEN UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `J = ideal_generated (ring_of_integers k) {l:A}` THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `0`]
      CYCLOTOMIC_FIELD_PRIME_POWER_RAMIFIED) THEN
    ASM_SIMP_TAC[ADD_CLAUSES; EXP_1];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(l:A) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
                (c:A) IN ring_carrier k /\ (e:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    fst(strip_comb(concl th)) = `ring_divides:A ring->A->A->bool`)) THEN
  REWRITE_TAC[ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `(t0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ?r. r IN ring_carrier(ring_of_integers k) /\
            ring_mul k l r = ring_add k a (ring_mul k (ring_pow k z i) (b:A))`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN `ring_add k a (ring_mul k (ring_pow k z i) (b:A)) IN J`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_add k a (ring_mul k (ring_pow k z i) (b:A)) =
        ring_add (ring_of_integers k)
          (ring_mul (ring_of_integers k) l (ring_mul (ring_of_integers k) l t0))
          (ring_mul (ring_of_integers k)
             (ring_sub k (ring_pow k z i) (ring_1 k)) b)`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_INTEGERS] THEN
        UNDISCH_TAC
         `ring_add k a (b:A) = ring_mul k (ring_pow k l 2) t0` THEN
        MAP_EVERY UNDISCH_TAC
         [`(a:A) IN ring_carrier k`; `(b:A) IN ring_carrier k`;
          `(t0:A) IN ring_carrier k`; `(l:A) IN ring_carrier k`] THEN
        MP_TAC(SPEC `i:num` (ASSUME
          `!n. ring_pow k (z:A) n IN ring_carrier k`)) THEN
        SPEC_TAC(`ring_pow k (z:A) i`,`zi:A`) THEN CONV_TAC RING_RULE;
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_MUL];
          MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
          EXPAND_TAC "J" THEN EXPAND_TAC "l" THEN
          MATCH_MP_TAC CYCLOTOMIC_FIELD_POW_SUB_1_IN_LAMBDA THEN
          EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[]]];
      EXPAND_TAC "J" THEN
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides;
                   RING_OF_INTEGERS] THEN
      MESON_TAC[]];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `rho:num->A` (LABEL_TAC "rho"))] THEN
  SUBGOAL_THEN `!i. (rho:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "rho" (MP_TAC o SPEC `i:num`) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rho:num->A) 0 IN J` ASSUME_TAC THENL
   [SUBGOAL_THEN `(rho:num->A) 0 = ring_mul (ring_of_integers k) l t0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:A`] THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SIMP_TAC[RING_MUL] THEN
      USE_THEN "rho" (MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_LID] THEN
      DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
      UNDISCH_TAC `ring_add k a (b:A) = ring_mul k (ring_pow k l 2) t0` THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `(t0:A) IN ring_carrier k` THEN
      UNDISCH_TAC `(l:A) IN ring_carrier k` THEN CONV_TAC RING_RULE;
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < p /\ j < p /\ ~(i = j)
          ==> ring_setadd (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {(rho:num->A) i})
                (ideal_generated (ring_of_integers k) {rho j}) =
              ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_FIELD_RESCALED_FACTORS_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `p:num`; `a:A`; `b:A`; `i:num`; `j:num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_setadd (ring_of_integers k) J J = (J:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SETADD_LSUBSET THEN
    ASM_SMT_TAC[SUBSET_REFL; RING_IDEAL_IMP_NONEMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k IN (J:A->bool))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL; RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. 0 < i /\ i < p ==> ~((rho:num->A) i IN J)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(ring_1 k IN (J:A->bool))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
       `ideal_generated (ring_of_integers k) {(rho:num->A) 0}`;
       `ideal_generated (ring_of_integers k) {(rho:num->A) i}`;
       `J:A->bool`; `J:A->bool`] RING_COMAXIMAL_SUPERSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        ASM_REWRITE_TAC[SING_SUBSET];
        MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        ASM_REWRITE_TAC[SING_SUBSET];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MAP_EVERY UNDISCH_TAC [`0 < i`; `(i:num) < p`; `3 <= p`] THEN
        ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPEC `ring_of_integers k:A ring` RING_1) THEN
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 0 < i /\ i < p
        ==> ring_setadd (ring_of_integers k)
              (ideal_generated (ring_of_integers k) {l:A})
              (ideal_generated (ring_of_integers k) {(rho:num->A) i}) =
            ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_COMAXIMAL_SUPERSET THEN
    MAP_EVERY EXISTS_TAC
     [`ideal_generated (ring_of_integers k) {(rho:num->A) 0}`;
      `ideal_generated (ring_of_integers k) {(rho:num->A) i}`] THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SUBSET_REFL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; RING_IDEAL_IDEAL_GENERATED];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`0 < i`; `(i:num) < p`; `3 <= p`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `p * m = p + p * (m - 1)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `1`; `m - 1`] LEFT_ADD_DISTRIB) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN UNDISCH_TAC `1 <= m` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product k {i | i < p} (rho:num->A) =
    ring_mul k e (ring_mul k (ring_pow k l (p * (m - 1))) (ring_pow k c p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (l:A) p`] THEN
    ASM_SIMP_TAC[RING_POW; RING_PRODUCT; RING_MUL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_product k {i | i < p}
        (\i. ring_add k a (ring_mul k (ring_pow k z i) (b:A)))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_product k {i | i < p} (\i. ring_mul k l ((rho:num->A) i))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_PRODUCT_MUL; FINITE_NUMSEG_LT; RING_PRODUCT_CONST;
                     CARD_NUMSEG_LT];
        MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        USE_THEN "rho" (fun th -> SIMP_TAC[th])];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `a:A`; `b:A`]
      RING_PRODUCT_ADD_ROOTS_OF_UNITY) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A`; `p:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A`; `p * (m - 1)`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `p:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow k (l:A) p`,`lp:A`) THEN
    SPEC_TAC(`ring_pow k (l:A) (p * (m - 1))`,`lpm:A`) THEN
    SPEC_TAC(`ring_pow k (c:A) p`,`cp:A`) THEN
    UNDISCH_TAC `(e:A) IN ring_carrier k` THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  ABBREV_TAC `R = ring_product k ({i | i < p} DELETE 0) (rho:num->A)` THEN
  SUBGOAL_THEN `(R:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    MP_TAC(ISPECL [`k:A ring`; `{i:num | i < p} DELETE 0`; `rho:num->A`]
      RING_PRODUCT_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [USE_THEN "rho" (fun th -> SIMP_TAC[th]);
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(R:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k ((rho:num->A) 0) R =
    ring_mul k e (ring_mul k (ring_pow k l (p * (m - 1))) (ring_pow k c p))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      aconv (lhs(concl th)) `ring_product k {i | i < p} (rho:num->A)`)) THEN
    EXPAND_TAC "R" THEN
    SUBGOAL_THEN `{i:num | i < p} = 0 INSERT ({i | i < p} DELETE 0)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [MATCH_MP_TAC(SET_RULE `(a:num) IN s ==> s = a INSERT (s DELETE a)`) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
      ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; FINITE_NUMSEG_LT;
                   IN_DELETE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_setadd (ring_of_integers k)
      (ideal_generated (ring_of_integers k) {l:A})
      (ideal_generated (ring_of_integers k) {R}) =
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    MP_TAC(ISPECL [`k:A ring`; `{i:num | i < p} DELETE 0`; `rho:num->A`]
      RING_PRODUCT_RING_OF_INTEGERS) THEN
    ANTS_TAC THENL
     [USE_THEN "rho" (fun th -> SIMP_TAC[th]);
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `{i:num | i < p} DELETE 0`;
                   `rho:num->A`] IDEAL_PRODUCT_PRINCIPAL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_DELETE; FINITE_NUMSEG_LT] THEN
      USE_THEN "rho" (fun th -> SIMP_TAC[th]);
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_PRODUCT THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; FINITE_DELETE; FINITE_NUMSEG_LT;
                IN_DELETE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`~(i = 0)`; `(i:num) < p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (l:A) (p * (m - 1)) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `l:A`; `p * (m - 1)`]
      RING_POW) THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_setadd (ring_of_integers k)
      (ideal_generated (ring_of_integers k) {ring_pow k l (p * (m - 1))})
      (ideal_generated (ring_of_integers k) {R:A}) =
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `ideal_generated (ring_of_integers k) {l:A}`;
                   `ideal_generated (ring_of_integers k) {R:A}`;
                   `p * (m - 1)`; `1`] COMAXIMAL_IDEAL_POW) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SIMP_TAC[IDEAL_POW_PRINCIPAL;
             ASSUME `(l:A) IN ring_carrier(ring_of_integers k)`;
             ASSUME `(R:A) IN ring_carrier(ring_of_integers k)`] THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN
    SIMP_TAC[RING_POW_1; ASSUME `(R:A) IN ring_carrier k`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
     `ideal_generated (ring_of_integers k) {ring_pow k (l:A) (p * (m - 1))}`;
     `ideal_generated (ring_of_integers k) {R:A}`] RING_COMAXIMAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s1:A` STRIP_ASSUME_TAC o last o CONJUNCTS)
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC o last o CONJUNCTS)
      ASSUME_TAC)) THEN
  SUBGOAL_THEN `(s1:A) IN ring_carrier k /\ (t1:A) IN ring_carrier k /\
                ring_pow k (l:A) (p * (m - 1)) IN ring_carrier k /\
                ring_pow k (c:A) p IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ABBREV_TAC
   `rp = ring_add k (ring_mul k ((rho:num->A) 0) s1)
                    (ring_mul k (ring_mul k e (ring_pow k c p)) t1)` THEN
  SUBGOAL_THEN `(rp:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "rp" THEN
    SUBGOAL_THEN
     `ring_add (ring_of_integers k)
        (ring_mul (ring_of_integers k) ((rho:num->A) 0) s1)
        (ring_mul (ring_of_integers k)
           (ring_mul (ring_of_integers k) e
              (ring_pow (ring_of_integers k) c p)) t1) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [SUBGOAL_THEN `(e:A) IN ring_carrier(ring_of_integers k) /\
                    (rho:num->A) 0 IN ring_carrier(ring_of_integers k)`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      RING_CARRIER_TAC;
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rp:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_pow k l (p * (m - 1))) s1)
               (ring_mul k R t1) = ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_add k x1 (y1:A) = ring_1 k` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:num->A) 0 = ring_mul k (ring_pow k l (p * (m - 1))) rp`
  ASSUME_TAC THENL
   [EXPAND_TAC "rp" THEN
    UNDISCH_TAC
     `ring_add k (ring_mul k (ring_pow k l (p * (m - 1))) s1)
                 (ring_mul k R t1) = ring_1 (k:A ring)` THEN
    UNDISCH_TAC
     `ring_mul k ((rho:num->A) 0) R =
      ring_mul k e (ring_mul k (ring_pow k l (p * (m - 1)))
                               (ring_pow k c p))` THEN
    MAP_EVERY UNDISCH_TAC
     [`(s1:A) IN ring_carrier k`; `(t1:A) IN ring_carrier k`;
      `ring_pow k (l:A) (p * (m - 1)) IN ring_carrier k`;
      `ring_pow k (c:A) p IN ring_carrier k`; `(e:A) IN ring_carrier k`;
      `(R:A) IN ring_carrier k`] THEN
    MP_TAC(SPEC `0` (ASSUME `!i. (rho:num->A) i IN ring_carrier k`)) THEN
    SPEC_TAC(`(rho:num->A) 0`,`r0:A`) THEN
    SPEC_TAC(`ring_pow k (l:A) (p * (m - 1))`,`lpm:A`) THEN
    SPEC_TAC(`ring_pow k (c:A) p`,`cp:A`) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k rp (R:A) = ring_mul k e (ring_pow k c p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `ring_pow k (l:A) (p * (m - 1))`] THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    UNDISCH_TAC
     `ring_mul k ((rho:num->A) 0) R =
      ring_mul k e (ring_mul k (ring_pow k l (p * (m - 1)))
                               (ring_pow k c p))` THEN
    UNDISCH_TAC
     `(rho:num->A) 0 = ring_mul k (ring_pow k l (p * (m - 1))) rp` THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_pow k (l:A) (p * (m - 1)) IN ring_carrier k`;
      `ring_pow k (c:A) p IN ring_carrier k`; `(e:A) IN ring_carrier k`;
      `(R:A) IN ring_carrier k`; `(rp:A) IN ring_carrier k`] THEN
    SPEC_TAC(`ring_pow k (l:A) (p * (m - 1))`,`lpm:A`) THEN
    SPEC_TAC(`ring_pow k (c:A) p`,`cp:A`) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((c:A) IN J)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k) /\
                      ring_mul k e (ring_pow k c p) = ring_mul k x R
                      ==> ~(x IN J)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((c:A) IN J)` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `J:A->bool`; `c:A`; `p:num`]
      RING_POW_IN_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                   `e:A`] RING_UNIT_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow k c p =
      ring_mul (ring_of_integers k) (ring_inv k e)
        (ring_mul (ring_of_integers k) x (R:A))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `ring_mul k (x:A) R`)) THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A`] RING_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `e:A`] RING_INV) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_pow k (c:A) p IN ring_carrier k` THEN
      UNDISCH_TAC `(e:A) IN ring_carrier k` THEN
      SPEC_TAC(`ring_pow k (c:A) p`,`cp:A`) THEN
      SPEC_TAC(`ring_inv k (e:A)`,`ie:A`) THEN CONV_TAC RING_RULE;
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((rp:A) IN J)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= m` ASSUME_TAC THENL
   [ASM_CASES_TAC `m = 1` THENL
     [UNDISCH_TAC `~((rp:A) IN J)` THEN
      UNDISCH_TAC `(rho:num->A) 0 IN J` THEN
      UNDISCH_TAC
       `(rho:num->A) 0 = ring_mul k (ring_pow k l (p * (m - 1))) rp` THEN
      ASM_REWRITE_TAC[SUB_REFL; MULT_CLAUSES; ring_pow] THEN
      ASM_SIMP_TAC[RING_MUL_LID] THEN MESON_TAC[];
      UNDISCH_TAC `~(m = 1)` THEN UNDISCH_TAC `1 <= m` THEN ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `ring_add k a (b:A)`)) THEN
  ABBREV_TAC `f = \i:num. if i = 0 then rp else (rho:num->A) i` THEN
  SUBGOAL_THEN
   `!x y:A. ring_divides (ring_of_integers k) x y
            ==> ideal_generated (ring_of_integers k) {y} SUBSET
                ideal_generated (ring_of_integers k) {x}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; SING_SUBSET;
                 IN_IDEAL_GENERATED_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides (ring_of_integers k) rp ((rho:num->A) 0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_divides (ring_of_integers k) (rp:A)
        (ring_mul (ring_of_integers k) (ring_pow k l (p * (m - 1))) rp)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[RING_DIVIDES_REFL];
      ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `0 < p /\ 1 < p /\ (p - 1) < p /\ 0 < p - 1 /\ ~(1 = p - 1) /\
    ~(p - 1 = 0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `3 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `{i:num | i < p}`; `f:num->A`;
                 `e:A`; `c:A`] NUMBER_FIELD_COPRIME_PRODUCT_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "f" THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      EXPAND_TAC "f" THEN
      ASM_CASES_TAC `i = 0` THEN ASM_CASES_TAC `j = 0` THEN
      ASM_REWRITE_TAC[] THENL
       [UNDISCH_TAC `~(i:num = j)` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_COMAXIMAL_SUPERSET THEN
        MAP_EVERY EXISTS_TAC
         [`ideal_generated (ring_of_integers k) {(rho:num->A) 0}`;
          `ideal_generated (ring_of_integers k) {(rho:num->A) j}`] THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SUBSET_REFL] THEN
        CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM MATCH_MP_TAC THEN
          MAP_EVERY UNDISCH_TAC [`3 <= p`; `(j:num) < p`; `~(j:num = 0)`] THEN
          ARITH_TAC];
        MATCH_MP_TAC RING_COMAXIMAL_SUPERSET THEN
        MAP_EVERY EXISTS_TAC
         [`ideal_generated (ring_of_integers k) {(rho:num->A) i}`;
          `ideal_generated (ring_of_integers k) {(rho:num->A) 0}`] THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SUBSET_REFL] THEN
        CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM MATCH_MP_TAC THEN
          MAP_EVERY UNDISCH_TAC [`3 <= p`; `(i:num) < p`; `~(i:num = 0)`] THEN
          ARITH_TAC];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `{i:num | i < p} = 0 INSERT ({i | i < p} DELETE 0)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(SET_RULE `(a:num) IN s ==> s = a INSERT (s DELETE a)`) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
        ALL_TAC] THEN
      SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; FINITE_NUMSEG_LT;
               IN_DELETE] THEN
      SUBGOAL_THEN `ring_product k ({i:num | i < p} DELETE 0) (f:num->A) = R`
      SUBST1_TAC THENL
       [EXPAND_TAC "R" THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
        EXPAND_TAC "f" THEN SIMP_TAC[IN_DELETE];
        EXPAND_TAC "f" THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:num->A) 0 = rp /\ f 1 = rho 1 /\ f (p - 1) = rho (p - 1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `p - 1:num` th) THEN MP_TAC(SPEC `1:num` th) THEN
    MP_TAC(SPEC `0:num` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:A` (X_CHOOSE_THEN `w0:A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:A` (X_CHOOSE_THEN `w1:A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u2:A` (X_CHOOSE_THEN `w2:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
    [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER); ALL_TAC])
   [`(u0:A) IN ring_carrier(ring_of_integers k)`;
    `(u1:A) IN ring_carrier(ring_of_integers k)`;
    `(u2:A) IN ring_carrier(ring_of_integers k)`] THEN
  SUBGOAL_THEN `~((w0:A) IN J)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((rp:A) IN J)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `rp:A`)) THEN
    SUBGOAL_THEN
     `ring_mul (ring_of_integers k) u0
        (ring_pow (ring_of_integers k) (w0:A) p) IN J`
    MP_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_SIMP_TAC[RING_POW_IN_PRIME_IDEAL];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((w2:A) IN J)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `~((rho:num->A) (p - 1) IN J)` MP_TAC THENL
     [MATCH_MP_TAC(ASSUME `!i. 0 < i /\ i < p ==> ~((rho:num->A) i IN J)`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(rho:num->A) (p - 1)`)) THEN
    SUBGOAL_THEN
     `ring_mul (ring_of_integers k) u2
        (ring_pow (ring_of_integers k) (w2:A) p) IN J`
    MP_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_SIMP_TAC[RING_POW_IN_PRIME_IDEAL];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u w:A. ring_unit (ring_of_integers k) u /\
            w IN ring_carrier(ring_of_integers k)
            ==> ring_divides (ring_of_integers k) w
                  (ring_mul k u (ring_pow k w p))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_divides (ring_of_integers k) w
        (ring_mul (ring_of_integers k) u
           (ring_pow (ring_of_integers k) (w:A) (SUC(p - 1))))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_LMUL THEN CONJ_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER);
        REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
        ASM_SIMP_TAC[RING_POW; RING_DIVIDES_REFL]];
      REWRITE_TAC[RING_OF_INTEGERS] THEN
      ASM_SIMP_TAC[ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_setadd (ring_of_integers k)
      (ideal_generated (ring_of_integers k) {w1:A})
      (ideal_generated (ring_of_integers k) {w2}) =
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_COMAXIMAL_SUPERSET THEN
    MAP_EVERY EXISTS_TAC
     [`ideal_generated (ring_of_integers k) {(rho:num->A) 1}`;
      `ideal_generated (ring_of_integers k) {(rho:num->A) (p - 1)}`] THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_imp(snd(strip_forall(concl th))) &&
        is_binary "SUBSET" (rand(snd(strip_forall(concl th)))))) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(rho:num->A) 1`)) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_imp(snd(strip_forall(concl th))) &&
        is_binary "SUBSET" (rand(snd(strip_forall(concl th)))))) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `(rho:num->A) (p - 1)`)) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ASSUME
       `!i j. i < p /\ j < p /\ ~(i = j)
              ==> ring_setadd (ring_of_integers k)
                    (ideal_generated (ring_of_integers k) {(rho:num->A) i})
                    (ideal_generated (ring_of_integers k) {rho j}) =
                  ring_carrier (ring_of_integers k)`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u0:A) IN ring_carrier k /\ (w0:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      concl th = `!x:A. x IN ring_carrier(ring_of_integers k)
                        ==> x IN ring_carrier k`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (w0:A) p IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k a b =
    ring_mul k (ring_pow k l (p * (m - 1) + 1))
               (ring_mul k u0 (ring_pow k (w0:A) p))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_add k a b = ring_mul k l ((rho:num->A) 0)`
    SUBST1_TAC THENL
     [USE_THEN "rho" (MP_TAC o CONJUNCT2 o SPEC `0:num`) THEN
      REWRITE_TAC[ring_pow] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[RING_MUL_LID; ASSUME `(b:A) IN ring_carrier k`];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(rho:num->A) 0 = ring_mul k (ring_pow k l (p * (m - 1))) rp` THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `rp:A`)) THEN
    SIMP_TAC[RING_POW_ADD; RING_POW_1; ASSUME `(l:A) IN ring_carrier k`] THEN
    MAP_EVERY UNDISCH_TAC
     [`(l:A) IN ring_carrier k`;
      `ring_pow k (l:A) (p * (m - 1)) IN ring_carrier k`;
      `(u0:A) IN ring_carrier k`; `ring_pow k (w0:A) p IN ring_carrier k`] THEN
    SPEC_TAC(`ring_pow k (l:A) (p * (m - 1))`,`lpm:A`) THEN
    SPEC_TAC(`ring_pow k (w0:A) p`,`w0p:A`) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k a (ring_mul k z b) =
    ring_mul k l (ring_mul k u1 (ring_pow k (w1:A) p))`
  ASSUME_TAC THENL
   [USE_THEN "rho" (MP_TAC o CONJUNCT2 o SPEC `1:num`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(rho:num->A) 1`)) THEN
    SIMP_TAC[RING_POW_1; ASSUME `(z:A) IN ring_carrier k`] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k a (ring_mul k (ring_pow k z (p - 1)) b) =
    ring_mul k l (ring_mul k u2 (ring_pow k (w2:A) p))`
  ASSUME_TAC THENL
   [USE_THEN "rho" (MP_TAC o CONJUNCT2 o SPEC `p - 1:num`) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `(rho:num->A) (p - 1)`)) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u0:A`; `u1:A`; `u2:A`; `w0:A`; `w1:A`; `w2:A`] THEN
  ASM_REWRITE_TAC[]);;

(* Case II, the descent step, for p odd and prime to the class number, with  *)
(* Kummer's lemma (a unit congruent mod p to an integer is a p-th power) as  *)
(* a hypothesis: a solution of a^p + b^p = e (1 - z)^(pm) c^p, with (a) +    *)
(* (b) = O and c prime to (1 - z), has m >= 2 and gives one with m - 1. Make *)
(* (1 - z)^2 divide a + b by changing b to z^i b                             *)
(* (CYCLOTOMIC_FIELD_SPECIAL_FACTOR), factor                                 *)
(* (CYCLOTOMIC_FIELD_CASE_II_FACTORS), and eliminate with (a + z b) + z (a + *)
(* z^(p-1) b) = (1 + z) (a + b): w1^p + E1 w2^p = E2 (1 - z)^(p(m-1)) w0^p,  *)
(* where E1 is an integer mod p (CYCLOTOMIC_FIELD_POWER_SUM_CONGRUENT),      *)
(* hence a p-th power.                                                       *)
let CYCLOTOMIC_FIELD_CASE_II_STEP = prove
 (`!(k:A ring) (z:A) p m a b c e.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        coprime(p,class_number(ring_of_integers k)) /\
        (!u. ring_unit (ring_of_integers k) u /\
             (?n. ring_sub k u (ring_of_int k n) IN
                  ideal_generated (ring_of_integers k) {ring_of_int k (&p)})
             ==> ?v. ring_unit (ring_of_integers k) v /\ u = ring_pow k v p) /\
        1 <= m /\
        a IN ring_carrier(ring_of_integers k) /\
        b IN ring_carrier(ring_of_integers k) /\
        c IN ring_carrier(ring_of_integers k) /\
        ring_unit (ring_of_integers k) e /\
        ring_setadd (ring_of_integers k)
          (ideal_generated (ring_of_integers k) {a})
          (ideal_generated (ring_of_integers k) {b}) =
        ring_carrier(ring_of_integers k) /\
        ~(c IN ideal_generated (ring_of_integers k)
                 {ring_sub k (ring_1 k) z}) /\
        ring_add k (ring_pow k a p) (ring_pow k b p) =
        ring_mul k e (ring_mul k (ring_pow k (ring_sub k (ring_1 k) z) (p * m))
                                 (ring_pow k c p))
        ==> 2 <= m /\
            ?a' b' c' e'.
              a' IN ring_carrier(ring_of_integers k) /\
              b' IN ring_carrier(ring_of_integers k) /\
              c' IN ring_carrier(ring_of_integers k) /\
              ring_unit (ring_of_integers k) e' /\
              ring_setadd (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {a'})
                (ideal_generated (ring_of_integers k) {b'}) =
              ring_carrier(ring_of_integers k) /\
              ~(c' IN ideal_generated (ring_of_integers k)
                        {ring_sub k (ring_1 k) z}) /\
              ring_add k (ring_pow k a' p) (ring_pow k b' p) =
              ring_mul k e'
                (ring_mul k (ring_pow k (ring_sub k (ring_1 k) z)
                                        (p * (m - 1)))
                            (ring_pow k c' p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier(ring_of_integers k)
                      ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`; `n:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (z:A) p = ring_1 k` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_order k (z:A) = p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC])
   [`(a:A) IN ring_carrier k`; `(b:A) IN ring_carrier k`;
    `(c:A) IN ring_carrier k`; `(z:A) IN ring_carrier k`] THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier(ring_of_integers k) /\
                (e:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `l = ring_sub k (ring_1 k) (z:A)` THEN
  SUBGOAL_THEN `(l:A) IN ring_carrier(ring_of_integers k) /\
                (l:A) IN ring_carrier k /\ ~(l = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    SUBGOAL_THEN
     `ring_sub (ring_of_integers k) (ring_1 (ring_of_integers k)) (z:A) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1];
      REWRITE_TAC[RING_OF_INTEGERS]] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_SUB] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      is_comb(lhs(concl th)) && fst(strip_comb(lhs(concl th))) =
      `ring_order:A ring->A->num`)) THEN
    REWRITE_TAC[RING_ORDER_1] THEN UNDISCH_TAC `3 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k e (ring_mul k (ring_pow k l (p * m)) (ring_pow k c p)) IN
    ideal_generated (ring_of_integers k) {l:A}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    SUBGOAL_THEN `~(p * m = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0] THEN UNDISCH_TAC `1 <= m` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow k (l:A) (p * m) = ring_mul k l (ring_pow k l (p * m - 1))`
    SUBST1_TAC THENL
     [SIMP_TAC[GSYM(CONJUNCT2 ring_pow)] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `~(p * m = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
    EXISTS_TAC
     `ring_mul k e (ring_mul k (ring_pow k (l:A) (p * m - 1))
                               (ring_pow k c p))` THEN
    CONJ_TAC THENL
     [RING_OF_INTEGERS_CARRIER_TAC; REWRITE_TAC[RING_OF_INTEGERS]] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A`; `p * m - 1`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `p:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow k (l:A) (p * m - 1)`,`lp:A`) THEN
    SPEC_TAC(`ring_pow k (c:A) p`,`cp:A`) THEN
    UNDISCH_TAC `(e:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(l:A) IN ring_carrier k` THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `a:A`; `b:A`]
    CYCLOTOMIC_FIELD_LAMBDA_DIVIDES_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `a:A`; `b:A`]
    CYCLOTOMIC_FIELD_SPECIAL_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `b1 = ring_mul k (ring_pow k z i0) (b:A)` THEN
  SUBGOAL_THEN `(b1:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [EXPAND_TAC "b1" THEN RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(b1:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_setadd (ring_of_integers k)
      (ideal_generated (ring_of_integers k) {a})
      (ideal_generated (ring_of_integers k) {b1:A}) =
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_COMAXIMAL_SUPERSET THEN
    MAP_EVERY EXISTS_TAC
     [`ideal_generated (ring_of_integers k) {a:A}`;
      `ideal_generated (ring_of_integers k) {b:A}`] THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SUBSET_REFL] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SING_SUBSET] THEN
    MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_pow k (z:A) (p - i0)` THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN EXPAND_TAC "b1" THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k (z:A) i0) (ring_pow k z (p - i0)) = ring_1 k`
    MP_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < p ==> i + p - i = p:num`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `i0:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p - i0:num`] RING_POW) THEN
    REWRITE_TAC[ASSUME `(z:A) IN ring_carrier k`] THEN
    SPEC_TAC(`ring_pow k (z:A) i0`,`zi:A`) THEN
    SPEC_TAC(`ring_pow k (z:A) (p - i0)`,`zj:A`) THEN
    UNDISCH_TAC `(b:A) IN ring_carrier k` THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_pow k a p) (ring_pow k (b1:A) p) =
    ring_mul k e (ring_mul k (ring_pow k l (p * m)) (ring_pow k c p))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_add k (ring_pow k a p) (ring_pow k (b:A) p)`)) THEN
    AP_TERM_TAC THEN EXPAND_TAC "b1" THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW] THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE; RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `m:num`; `a:A`; `b1:A`; `c:A`;
                 `e:A`] CYCLOTOMIC_FIELD_CASE_II_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:A`; `u1:A`; `u2:A`; `w0:A`; `w1:A`; `w2:A`] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
    [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER); ALL_TAC])
   [`(u0:A) IN ring_carrier(ring_of_integers k)`;
    `(u1:A) IN ring_carrier(ring_of_integers k)`;
    `(u2:A) IN ring_carrier(ring_of_integers k)`] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC])
   [`(u0:A) IN ring_carrier k`; `(u1:A) IN ring_carrier k`;
    `(u2:A) IN ring_carrier k`; `(w0:A) IN ring_carrier k`;
    `(w1:A) IN ring_carrier k`; `(w2:A) IN ring_carrier k`] THEN
  SUBGOAL_THEN `ring_mul k z (ring_pow k (z:A) (p - 1)) = ring_1 k`
  ASSUME_TAC THENL
   [SIMP_TAC[GSYM(CONJUNCT2 ring_pow);
             MATCH_MP (ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`)
                      (ASSUME `~(p = 0)`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (l:A) (p * (m - 1) + 1) =
    ring_mul k l (ring_pow k l (p * (m - 1)))`
  ASSUME_TAC THENL
   [SIMP_TAC[GSYM(CONJUNCT2 ring_pow); ADD1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k u1 (ring_pow k w1 p))
               (ring_mul k z (ring_mul k u2 (ring_pow k w2 p))) =
    ring_mul k (ring_add k (ring_1 k) z)
      (ring_mul k (ring_pow k (l:A) (p * (m - 1)))
                  (ring_mul k u0 (ring_pow k w0 p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:A`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      RING_CARRIER_TAC; RING_CARRIER_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_add k a b1 =
       ring_mul k (ring_pow k l (p * (m - 1) + 1))
         (ring_mul k u0 (ring_pow k (w0:A) p))`;
      `ring_add k a (ring_mul k z b1) =
       ring_mul k l (ring_mul k u1 (ring_pow k (w1:A) p))`;
      `ring_add k a (ring_mul k (ring_pow k z (p - 1)) b1) =
       ring_mul k l (ring_mul k u2 (ring_pow k (w2:A) p))`;
      `ring_mul k z (ring_pow k (z:A) (p - 1)) = ring_1 k`;
      `ring_pow k (l:A) (p * (m - 1) + 1) =
       ring_mul k l (ring_pow k l (p * (m - 1)))`] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t; `p:num`] RING_POW))
     [`w0:A`; `w1:A`; `w2:A`] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A`; `p * (m - 1)`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A`; `p * (m - 1) + 1`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p - 1`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow k (w0:A) p`,`W0:A`) THEN
    SPEC_TAC(`ring_pow k (w1:A) p`,`W1:A`) THEN
    SPEC_TAC(`ring_pow k (w2:A) p`,`W2:A`) THEN
    SPEC_TAC(`ring_pow k (l:A) (p * (m - 1) + 1)`,`LN1:A`) THEN
    SPEC_TAC(`ring_pow k (l:A) (p * (m - 1))`,`LN:A`) THEN
    SPEC_TAC(`ring_pow k (z:A) (p - 1)`,`ZP:A`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(a:A) IN ring_carrier k`; `(b1:A) IN ring_carrier k`;
      `(z:A) IN ring_carrier k`; `(l:A) IN ring_carrier k`;
      `(u0:A) IN ring_carrier k`; `(u1:A) IN ring_carrier k`;
      `(u2:A) IN ring_carrier k`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers k):A->bool`;
                 `u1:A`] RING_UNIT_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul k (ring_inv k u1) (u1:A) = ring_1 k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL_LINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (u1:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `iu = ring_inv k (u1:A)` THEN
  SUBGOAL_THEN
   `ring_add k (ring_pow k w1 p)
      (ring_mul k (ring_mul k iu (ring_mul k z u2)) (ring_pow k w2 p)) =
    ring_mul k (ring_mul k iu (ring_mul k (ring_add k (ring_1 k) z) u0))
      (ring_mul k (ring_pow k (l:A) (p * (m - 1))) (ring_pow k w0 p))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_add k (ring_mul k u1 (ring_pow k w1 p))
                 (ring_mul k z (ring_mul k u2 (ring_pow k w2 p))) =
      ring_mul k (ring_add k (ring_1 k) z)
        (ring_mul k (ring_pow k (l:A) (p * (m - 1)))
                    (ring_mul k u0 (ring_pow k w0 p)))` THEN
    UNDISCH_TAC `ring_mul k iu (u1:A) = ring_1 k` THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t; `p:num`] RING_POW))
     [`w0:A`; `w1:A`; `w2:A`] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A`; `p * (m - 1)`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow k (w0:A) p`,`W0:A`) THEN
    SPEC_TAC(`ring_pow k (w1:A) p`,`W1:A`) THEN
    SPEC_TAC(`ring_pow k (w2:A) p`,`W2:A`) THEN
    SPEC_TAC(`ring_pow k (l:A) (p * (m - 1))`,`LN:A`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(iu:A) IN ring_carrier k`; `(z:A) IN ring_carrier k`;
      `(u0:A) IN ring_carrier k`; `(u1:A) IN ring_carrier k`;
      `(u2:A) IN ring_carrier k`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (ring_of_integers k) (iu:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit; RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `u1:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_mul k iu (u1:A) = ring_1 k` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (ring_of_integers k) (z:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit; RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_pow k (z:A) (p - 1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] CYCLOTOMIC_FIELD_ONE_ADD_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `E1 = ring_mul k iu (ring_mul k z (u2:A))` THEN
  ABBREV_TAC
   `E2 = ring_mul k iu (ring_mul k (ring_add k (ring_1 k) z) (u0:A))` THEN
  SUBGOAL_THEN
   `ring_unit (ring_of_integers k) (E1:A) /\
    ring_unit (ring_of_integers k) (E2:A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["E1"; "E2"] THEN
    SUBGOAL_THEN
     `ring_unit (ring_of_integers k)
        (ring_mul (ring_of_integers k) iu
          (ring_mul (ring_of_integers k) z (u2:A))) /\
      ring_unit (ring_of_integers k)
        (ring_mul (ring_of_integers k) iu
          (ring_mul (ring_of_integers k)
            (ring_add (ring_of_integers k) (ring_1 (ring_of_integers k)) z)
            (u0:A)))`
    MP_TAC THENL
     [REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RING_UNIT_MUL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
    [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER); ALL_TAC])
   [`(E1:A) IN ring_carrier(ring_of_integers k)`;
    `(E2:A) IN ring_carrier(ring_of_integers k)`] THEN
  SUBGOAL_THEN
   `ring_divides (ring_of_integers k) (ring_pow k (l:A) p)
      (ring_mul k E2 (ring_mul k (ring_pow k l (p * (m - 1)))
                                 (ring_pow k w0 p)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `p * (m - 1) = p + p * (m - 2)` SUBST1_TAC THENL
     [SUBGOAL_THEN `m - 1 = 1 + (m - 2)` SUBST1_TAC THENL
       [UNDISCH_TAC `2 <= m` THEN ARITH_TAC;
        REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES]];
      ALL_TAC] THEN
    SIMP_TAC[RING_POW_ADD; ASSUME `(l:A) IN ring_carrier k`] THEN
    REWRITE_TAC[ring_divides] THEN
    CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ALL_TAC] THEN
    EXISTS_TAC
     `ring_mul k E2 (ring_mul k (ring_pow k l (p * (m - 2)))
                                (ring_pow k (w0:A) p))` THEN
    CONJ_TAC THENL
     [RING_OF_INTEGERS_CARRIER_TAC; REWRITE_TAC[RING_OF_INTEGERS]] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A`; `p:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A`; `p * (m - 2)`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `w0:A`; `p:num`] RING_POW) THEN
    SUBGOAL_THEN `(E2:A) IN ring_carrier k` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow k (l:A) p`,`L1:A`) THEN
    SPEC_TAC(`ring_pow k (l:A) (p * (m - 2))`,`L2:A`) THEN
    SPEC_TAC(`ring_pow k (w0:A) p`,`W0:A`) THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `E1:A`; `w1:A`; `w2:A`]
    CYCLOTOMIC_FIELD_POWER_SUM_CONGRUENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `E1:A` o check (fun th ->
    try fst(dest_var(fst(dest_forall(concl th)))) = "u" with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit] o check (fun th ->
    concl th = `ring_unit (ring_of_integers k) (eta:A)`)) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `ieta:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `(eta:A) IN ring_carrier k /\ (ieta:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`w1:A`; `ring_mul k eta (w2:A)`; `w0:A`; `E2:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RING_OF_INTEGERS_CARRIER_TAC;
    MATCH_MP_TAC RING_COMAXIMAL_SUPERSET THEN
    MAP_EVERY EXISTS_TAC
     [`ideal_generated (ring_of_integers k) {w1:A}`;
      `ideal_generated (ring_of_integers k) {w2:A}`] THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SUBSET_REFL] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; SING_SUBSET] THEN
    MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    REWRITE_TAC[ring_divides] THEN
    CONJ_TAC THENL [RING_OF_INTEGERS_CARRIER_TAC; ASM_REWRITE_TAC[]] THEN
    EXISTS_TAC `ieta:A` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    UNDISCH_TAC `ring_mul k eta (ieta:A) = ring_1 k` THEN
    MAP_EVERY UNDISCH_TAC
     [`(eta:A) IN ring_carrier k`; `(ieta:A) IN ring_carrier k`;
      `(w2:A) IN ring_carrier k`] THEN
    CONV_TAC RING_RULE;
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `E1 = ring_pow k (eta:A) p`)) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* Case II by descent on m (well-founded induction with                     *)
(* CYCLOTOMIC_FIELD_CASE_II_STEP): with Kummer's lemma as a hypothesis, no   *)
(* a^p + b^p = e (1 - z)^(pm) c^p with m >= 1, (a) + (b) = O and c prime to *)
(* (1 - z).                                                                 *)
let CYCLOTOMIC_FIELD_CASE_II_DESCENT = prove
 (`!(k:A ring) (z:A) p.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        coprime(p,class_number(ring_of_integers k)) /\
        (!u. ring_unit (ring_of_integers k) u /\
             (?n. ring_sub k u (ring_of_int k n) IN
                  ideal_generated (ring_of_integers k) {ring_of_int k (&p)})
             ==> ?v. ring_unit (ring_of_integers k) v /\ u = ring_pow k v p)
        ==> !m a b c e.
              1 <= m /\
              a IN ring_carrier(ring_of_integers k) /\
              b IN ring_carrier(ring_of_integers k) /\
              c IN ring_carrier(ring_of_integers k) /\
              ring_unit (ring_of_integers k) e /\
              ring_setadd (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {a})
                (ideal_generated (ring_of_integers k) {b}) =
              ring_carrier(ring_of_integers k) /\
              ~(c IN ideal_generated (ring_of_integers k)
                       {ring_sub k (ring_1 k) z}) /\
              ring_add k (ring_pow k a p) (ring_pow k b p) =
              ring_mul k e
                (ring_mul k (ring_pow k (ring_sub k (ring_1 k) z) (p * m))
                            (ring_pow k c p))
              ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `e:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `m:num`; `a:A`; `b:A`; `c:A`;
                 `e:A`] CYCLOTOMIC_FIELD_CASE_II_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':A`; `b':A`; `c':A`; `e':A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `2 <= m` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`a':A`; `b':A`; `c':A`; `e':A`]) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_TAC `2 <= m` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Fermat's Last Theorem for p, given Kummer's lemma.                        *)
(* ------------------------------------------------------------------------- *)

(* Case II of Fermat's Last Theorem for p odd and prime to the class number, *)
(* with Kummer's lemma as a hypothesis: no x^p + y^p = w^p in integers with  *)
(* x coprime to y and p dividing w <> 0. With w = p^s w' and p = (1 -        *)
(* z)^(p-1) times a unit, this is a^p + b^p = e (1 - z)^(pm) c^p with m = (p *)
(* - 1) s, which CYCLOTOMIC_FIELD_CASE_II_DESCENT excludes.                  *)
let CYCLOTOMIC_FIELD_FLT_CASE_II = prove
 (`!(k:A ring) (z:A) p (x:int) (y:int) (w:int).
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        coprime(p,class_number(ring_of_integers k)) /\
        (!u. ring_unit (ring_of_integers k) u /\
             (?n. ring_sub k u (ring_of_int k n) IN
                  ideal_generated (ring_of_integers k) {ring_of_int k (&p)})
             ==> ?v. ring_unit (ring_of_integers k) v /\ u = ring_pow k v p) /\
        coprime(x,y) /\ (&p:int) divides w /\ ~(w = &0) /\
        x pow p + y pow p = w pow p
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_int k n:A IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `n:int`] RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `w:int`] INT_PRIME_POWER_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `w':int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
    CYCLOTOMIC_FIELD_P_UNIT_LAMBDA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(s0:A) IN ring_carrier k /\ (z:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k (w:int):A =
    ring_mul k (ring_pow k (ring_mul k (ring_pow k (ring_sub k (ring_1 k) z)
                                                (p - 1)) s0) s)
               (ring_of_int k w')`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_POW; RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
    CYCLOTOMIC_FIELD_CASE_II_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(p - 1) * s`; `ring_of_int k x:A`; `ring_of_int k y:A`;
    `ring_of_int k w':A`; `ring_pow k (s0:A) (s * p)`]) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
    MAP_EVERY UNDISCH_TAC [`3 <= p`; `1 <= s`] THEN ARITH_TAC;
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `s0:A`; `s * p:num`]
      RING_UNIT_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    MP_TAC(ISPECL [`x:int`; `y:int`] INT_COPRIME_BEZOUT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_TAC `v:int`)) THEN
    SIMP_TAC[RING_COMAXIMAL; RING_IDEAL_IDEAL_GENERATED] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k (ring_of_int k x) (ring_of_int k u):A`;
      `ring_mul k (ring_of_int k y) (ring_of_int k v):A`] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (ring_of_integers k) (ring_of_int k x) (ring_of_int k u):A
        IN ideal_generated (ring_of_integers k) {ring_of_int k x}`
      MP_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IDEAL_GENERATED_SELF];
        REWRITE_TAC[RING_OF_INTEGERS]];
      SUBGOAL_THEN
       `ring_mul (ring_of_integers k) (ring_of_int k y) (ring_of_int k v):A
        IN ideal_generated (ring_of_integers k) {ring_of_int k y}`
      MP_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IDEAL_GENERATED_SELF];
        REWRITE_TAC[RING_OF_INTEGERS]];
      REWRITE_TAC[RING_OF_INTEGERS; GSYM RING_OF_INT_MUL;
                  GSYM RING_OF_INT_ADD] THEN
      ASM_REWRITE_TAC[RING_OF_INT_1]];
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `w':int`]
      CYCLOTOMIC_FIELD_INTEGER_IN_LAMBDA) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `ring_add k (ring_pow k (ring_of_int k x) p)
                 (ring_pow k (ring_of_int k y) p):A =
      ring_pow k (ring_of_int k w) p`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_INT_POW; GSYM RING_OF_INT_ADD] THEN
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `ring_of_int k (w:int):A`)) THEN
    SUBGOAL_THEN
     `ring_pow k (ring_sub k (ring_1 k) z) (p * (p - 1) * s) =
      ring_pow k (ring_pow k (ring_sub k (ring_1 k) z) (p - 1)) (s * p):A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW; RING_SUB; RING_1] THEN
      AP_TERM_TAC THEN REWRITE_TAC[MULT_AC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow k (ring_sub k (ring_1 k) z) (p - 1):A IN ring_carrier k`
    MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1]; ALL_TAC] THEN
    SPEC_TAC(`ring_pow k (ring_sub k (ring_1 k) z) (p - 1):A`,`L0:A`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w':int`] RING_OF_INT) THEN
    SPEC_TAC(`ring_of_int k w':A`,`c:A`) THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW_POW; RING_POW; RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `L0:A`; `s * p:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `s0:A`; `s * p:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `p:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow k (L0:A) (s * p)`,`X:A`) THEN
    SPEC_TAC(`ring_pow k (s0:A) (s * p)`,`Y:A`) THEN
    SPEC_TAC(`ring_pow k (c:A) p`,`C:A`) THEN
    CONV_TAC RING_RULE]);;

(* FLT for an odd prime p prime to the class number of Q(z), with Kummer's   *)
(* lemma as a hypothesis: reduce to coprime x, y; Case II when p divides    *)
(* w (or x, y: move the sign, p is odd); Case I otherwise (mod 9 for p = 3). *)
let CYCLOTOMIC_FIELD_FLT_KUMMER = prove
 (`!(k:A ring) (z:A) p.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        coprime(p,class_number(ring_of_integers k)) /\
        (!u. ring_unit (ring_of_integers k) u /\
             (?n. ring_sub k u (ring_of_int k n) IN
                  ideal_generated (ring_of_integers k) {ring_of_int k (&p)})
             ==> ?v. ring_unit (ring_of_integers k) v /\ u = ring_pow k v p)
        ==> !x y w:int. x pow p + y pow p = w pow p
                        ==> x = &0 \/ y = &0 \/ w = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p /\ ODD p` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ];
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      UNDISCH_TAC `~(p = 2)` THEN ARITH_TAC;
      ASM_MESON_TAC[PRIME_ODD]];
    ALL_TAC] THEN
  MATCH_MP_TAC FLT_COPRIME_REDUCTION THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `w:int`] THEN STRIP_TAC THEN
  REWRITE_TAC[TAUT `a \/ b \/ c <=> ~(~a /\ ~b /\ ~c)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `int_prime(&p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `(-- (y:int)) pow p = -- (y pow p) /\
                (-- (x:int)) pow p = -- (x pow p)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_POW_NEG; GSYM NOT_ODD]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(x:int,w) /\ coprime(y:int,w)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(x:int) divides (x pow p) /\ (y:int) divides (y pow p) /\
      (w:int) divides (w pow p)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_RPOW THEN
      ASM_REWRITE_TAC[INT_DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(x:int,y pow p) /\ coprime(y:int,x pow p)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[INT_COPRIME_RPOW] THEN
      ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(w:int) divides (w pow p)`; `(y:int) divides (y pow p)`;
      `(x:int) divides (x pow p)`; `(x:int) pow p + y pow p = w pow p`;
      `coprime(y:int,x pow p)`; `coprime(x:int,y pow p)`] THEN
    SPEC_TAC(`(x:int) pow p`,`X:int`) THEN
    SPEC_TAC(`(y:int) pow p`,`Y:int`) THEN
    SPEC_TAC(`(w:int) pow p`,`W:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(&p:int) divides w` THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:int`; `y:int`; `w:int`]
      CYCLOTOMIC_FIELD_FLT_CASE_II) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(&p:int) divides x` THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `w:int`; `--y:int`; `x:int`]
      CYCLOTOMIC_FIELD_FLT_CASE_II) THEN
    ASM_REWRITE_TAC[INT_COPRIME_RNEG] THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(x:int) pow p + y pow p = w pow p` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `(&p:int) divides y` THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `w:int`; `--x:int`; `y:int`]
      CYCLOTOMIC_FIELD_FLT_CASE_II) THEN
    ASM_REWRITE_TAC[INT_COPRIME_RNEG] THEN
    CONJ_TAC THENL
     [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(x:int) pow p + y pow p = w pow p` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `p = 3` THENL
   [UNDISCH_TAC `(x:int) pow p + y pow p = w pow p` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP FLT_CASE_I_3) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `p = 3`]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:int`; `y:int`; `w:int`]
    CYCLOTOMIC_FIELD_FLT_CASE_I) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`3 <= p`; `~(p = 3)`; `ODD p`] THEN
    REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `SUC(2 * m) = 3 <=> m = 1`] THEN ARITH_TAC;
    ASM_MESON_TAC[INT_PRIME_DIVPROD]]);;
