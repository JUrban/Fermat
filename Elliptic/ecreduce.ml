(* ========================================================================= *)
(* Reduction modulo p. For a prime p, rat_reduce p maps the p-integral       *)
(* rationals onto integer_mod_ring p; ec_reduce p maps E(Q) to the reduced   *)
(* curve over F_p, sending the points with non-p-integral coordinates to     *)
(* O. For y^2 = x^3 + a x^2 + b x + c with p-integral coefficients and       *)
(* discriminant prime to p it is a group homomorphism with kernel C(p),      *)
(* injective on torsion, so #E(Q)_tors divides #E~(F_p) and is at most       *)
(* p + 1 + 2 sqrt(p).                                                        *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nagell.ml";;
needs "Elliptic/hasse.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecreduce_iface = !the_interface;;
let ellport_ecreduce_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reduction of p-integral rationals to integer_mod_ring p.                  *)
(* ------------------------------------------------------------------------- *)

let RAT_PMULT_INT = prove
 (`!p n. prime p ==> (rat_pmult p 1 (real_of_int n) <=> (&p:int) divides n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RAT_PMULT_1; rat_pint] THEN
  SUBGOAL_THEN `~(&p:real = &0) /\ ~(&p:int = &0) /\ ~(p = 1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `k:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(k:int = &0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[INT_DIVIDES_0]; ALL_TAC] THEN
    SUBGOAL_THEN `n * k:int = &p * m` ASSUME_TAC THENL
     [UNDISCH_TAC `real_of_int n / &p = real_of_int m / real_of_int k` THEN
      REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN
      SUBGOAL_THEN `~(real_of_int k = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
      UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&p:int) divides n * k` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ];
    DISCH_THEN(X_CHOOSE_THEN `m:int` SUBST1_TAC o
      REWRITE_RULE[int_divides]) THEN
    MAP_EVERY EXISTS_TAC [`m:int`; `&1:int`] THEN
    ASM_REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ; int_mul_th;
                    int_of_num_th; INT_ARITH `~(&p:int = -- &1)`] THEN
    UNDISCH_TAC `~(&p:real = &0)` THEN CONV_TAC REAL_FIELD]);;

let rat_reduce = new_definition
 `rat_reduce p x =
        @k:int. &0 <= k /\ k < &p /\ rat_pmult p 1 (x - real_of_int k)`;;

let RAT_REDUCE_EXISTS = prove
 (`!p x. prime p /\ rat_pint p x
         ==> ?k:int. &0 <= k /\ k < &p /\ rat_pmult p 1 (x - real_of_int k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[rat_pint; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n:int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:int`; `m:int`; `&p:int`] INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
    DISCH_THEN(X_CHOOSE_TAC `u:int`)] THEN
  EXISTS_TAC `u rem &p` THEN
  ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_LT; PRIME_IMP_NZ;
               LE_1] THEN
  SUBGOAL_THEN `(&p:int) divides (m - u rem &p * n)` MP_TAC THENL
   [UNDISCH_TAC `((n:int) * u == m) (mod &p)` THEN
    REWRITE_TAC[INT_REM_DIV] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `w:int` o REWRITE_RULE[int_divides]) THEN
  REWRITE_TAC[RAT_PMULT_1; rat_pint] THEN
  MAP_EVERY EXISTS_TAC [`w:int`; `n:int`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `real_of_int`) THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN
  SUBGOAL_THEN `~(real_of_int n = &0) /\ ~(&p:real = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; CONV_TAC REAL_FIELD]);;

let RAT_REDUCE = prove
 (`!p x. prime p /\ rat_pint p x
         ==> &0 <= rat_reduce p x /\ rat_reduce p x < &p /\
             rat_pmult p 1 (x - real_of_int(rat_reduce p x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP RAT_REDUCE_EXISTS) THEN
  REWRITE_TAC[rat_reduce] THEN CONV_TAC(ONCE_DEPTH_CONV SELECT_CONV) THEN
  REWRITE_TAC[]);;

let RAT_REDUCE_UNIQUE = prove
 (`!p x k. prime p /\ &0 <= k /\ k < &p /\ rat_pmult p 1 (x - real_of_int k)
           ==> rat_reduce p x = k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p x` ASSUME_TAC THENL
   [SUBGOAL_THEN `x = (x - real_of_int k) + real_of_int k` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RAT_PINT_ADD THEN ASM_SIMP_TAC[RAT_PINT_INT] THEN
    REWRITE_TAC[GSYM RAT_PMULT_0] THEN MATCH_MP_TAC RAT_PMULT_MONO THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[ARITH_RULE `0 <= 1`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_REDUCE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `j = rat_reduce p x` THEN STRIP_TAC THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p:int` THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_CONG] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP RAT_PMULT_INT th)]) THEN
  REWRITE_TAC[int_sub_th] THEN
  SUBGOAL_THEN `real_of_int j - real_of_int k =
                (x - real_of_int k) - (x - real_of_int j)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ASM_SIMP_TAC[RAT_PMULT_SUB]]);;

let RAT_REDUCE_CONG = prove
 (`!p x m. prime p /\ rat_pint p x /\ rat_pmult p 1 (x - real_of_int m)
           ==> rat_reduce p x = m rem &p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_REDUCE_UNIQUE THEN
  SUBGOAL_THEN `~(&p:int = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_LT; PRIME_IMP_NZ; LE_1] THEN
  SUBGOAL_THEN `x - real_of_int(m rem &p) =
                (x - real_of_int m) + real_of_int(m div &p * &p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_DIV; int_sub_th; int_mul_th] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC RAT_PMULT_ADD THEN ASM_SIMP_TAC[RAT_PMULT_INT] THEN
    CONV_TAC INTEGER_RULE]);;

let RAT_REDUCE_IN_CARRIER = prove
 (`!p x. prime p /\ rat_pint p x
         ==> rat_reduce p x IN ring_carrier(integer_mod_ring p)`,
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; PRIME_IMP_NZ; LE_1; IN_ELIM_THM;
           RAT_REDUCE]);;

let RAT_REDUCE_INT = prove
 (`!p n. prime p ==> rat_reduce p (real_of_int n) = n rem &p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_REDUCE_CONG THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_INT; REAL_SUB_REFL; RAT_PMULT_ZERO]);;

let RAT_REDUCE_NUM = prove
 (`!p n. prime p
         ==> rat_reduce p (&n) = ring_of_num (integer_mod_ring p) n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_OF_NUM] THEN
  ASM_MESON_TAC[RAT_REDUCE_INT; int_of_num_th]);;

let RAT_REDUCE_0 = prove
 (`!p. prime p ==> rat_reduce p (&0) = &0`,
  SIMP_TAC[RAT_REDUCE_NUM; INTEGER_MOD_RING_OF_NUM; INT_REM_ZERO]);;

let RAT_REDUCE_ADD = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y
           ==> rat_reduce p (x + y) =
               ring_add (integer_mod_ring p) (rat_reduce p x)
                                             (rat_reduce p y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  MATCH_MP_TAC RAT_REDUCE_CONG THEN ASM_SIMP_TAC[RAT_PINT_ADD] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_REDUCE) THEN
  MP_TAC(SPECL [`p:num`; `y:real`] RAT_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[int_add_th; REAL_ARITH
   `(x + y) - (a + b) = (x - a) + (y - b)`] THEN
  ASM_SIMP_TAC[RAT_PMULT_ADD]);;

let RAT_REDUCE_NEG = prove
 (`!p x. prime p /\ rat_pint p x
         ==> rat_reduce p (--x) =
             ring_neg (integer_mod_ring p) (rat_reduce p x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  MATCH_MP_TAC RAT_REDUCE_CONG THEN ASM_SIMP_TAC[RAT_PINT_NEG] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[int_neg_th; REAL_ARITH `--x - --a = --(x - a)`] THEN
  ASM_SIMP_TAC[RAT_PMULT_NEG]);;

let RAT_REDUCE_SUB = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y
           ==> rat_reduce p (x - y) =
               ring_sub (integer_mod_ring p) (rat_reduce p x)
                                             (rat_reduce p y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  MATCH_MP_TAC RAT_REDUCE_CONG THEN ASM_SIMP_TAC[RAT_PINT_SUB] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_REDUCE) THEN
  MP_TAC(SPECL [`p:num`; `y:real`] RAT_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[int_sub_th] THEN
  SUBGOAL_THEN
   `(x - y) - (real_of_int(rat_reduce p x) - real_of_int(rat_reduce p y)) =
    (x - real_of_int(rat_reduce p x)) - (y - real_of_int(rat_reduce p y))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ASM_SIMP_TAC[RAT_PMULT_SUB]]);;

let RAT_REDUCE_MUL = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y
           ==> rat_reduce p (x * y) =
               ring_mul (integer_mod_ring p) (rat_reduce p x)
                                             (rat_reduce p y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  MATCH_MP_TAC RAT_REDUCE_CONG THEN ASM_SIMP_TAC[RAT_PINT_MUL] THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_REDUCE) THEN
  MP_TAC(SPECL [`p:num`; `y:real`] RAT_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[int_mul_th] THEN
  ABBREV_TAC `a = real_of_int(rat_reduce p x)` THEN
  ABBREV_TAC `b = real_of_int(rat_reduce p y)` THEN
  SUBGOAL_THEN `rat_pmult p 0 a /\ rat_pmult p 0 b` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[RAT_PMULT_0] THEN ASM_MESON_TAC[RAT_PINT_INT; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `x * y - a * b = a * (y - b) + (x - a) * b + (x - a) * (y - b)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC RAT_PMULT_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC RAT_PMULT_MONO THEN
  TRY(EXISTS_TAC `0 + 1` THEN ASM_SIMP_TAC[RAT_PMULT_MUL] THEN
      CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
  TRY(EXISTS_TAC `1 + 0` THEN ASM_SIMP_TAC[RAT_PMULT_MUL] THEN
      CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
  EXISTS_TAC `1 + 1` THEN ASM_SIMP_TAC[RAT_PMULT_MUL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let RAT_REDUCE_POW = prove
 (`!p x n. prime p /\ rat_pint p x
           ==> rat_reduce p (x pow n) =
               ring_pow (integer_mod_ring p) (rat_reduce p x) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[real_pow; ring_pow; RAT_REDUCE_NUM; RING_OF_NUM_1] THEN
  ASM_SIMP_TAC[RAT_REDUCE_MUL; RAT_PINT_POW]);;

let RAT_REDUCE_EQ = prove
 (`!p x y. prime p /\ rat_pint p x /\ rat_pint p y
           ==> (rat_reduce p x = rat_reduce p y <=> rat_pmult p 1 (x - y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_REDUCE) THEN
  MP_TAC(SPECL [`p:num`; `y:real`] RAT_REDUCE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `x - y = (x - real_of_int(rat_reduce p x)) -
                          (y - real_of_int(rat_reduce p y))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ASM_SIMP_TAC[RAT_PMULT_SUB]];
    DISCH_TAC THEN MATCH_MP_TAC RAT_REDUCE_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x - real_of_int(rat_reduce p y) =
                  (x - y) + (y - real_of_int(rat_reduce p y))`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ASM_SIMP_TAC[RAT_PMULT_ADD]]]);;

let RAT_REDUCE_EQ_0 = prove
 (`!p x. prime p /\ rat_pint p x
         ==> (rat_reduce p x = &0 <=> rat_pmult p 1 x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`; `&0`] RAT_REDUCE_EQ) THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_REDUCE_0; RAT_PINT_NUM; REAL_SUB_RZERO]);;

let RAT_REDUCE_INV = prove
 (`!p x. prime p /\ rat_pint p x /\ ~rat_pmult p 1 x
         ==> ~(x = &0) /\ rat_pint p (inv x) /\
             rat_reduce p (inv x) =
             ring_inv (integer_mod_ring p) (rat_reduce p x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `x:real`] RAT_PINT_INV) THEN
  ASM_REWRITE_TAC[GSYM RAT_PMULT_1] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_SIMP_TAC[RAT_REDUCE_IN_CARRIER; GSYM RAT_REDUCE_MUL] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; RAT_REDUCE_NUM; RING_OF_NUM_1]);;

(* ------------------------------------------------------------------------- *)
(* RAT_REDUCE_RULE pushes rat_reduce through polynomial expressions, with    *)
(* tactics built on it: RAT_PINT_TAC proves rat_pint p t, RAT_REDUCE_TAC     *)
(* rewrites rat_reduce p t, RAT_REDUCE_FOLD_TAC folds expressions over       *)
(* integer_mod_ring p back into rat_reduce form, and RAT_REDUCE_EQ_TAC       *)
(* turns equations between reductions into congruences mod p.                *)
(* ------------------------------------------------------------------------- *)

(* RAT_REDUCE_RULE pth ths tm, for pth = |- prime p, facts ths of the form  *)
(* |- rat_pint p v and a real polynomial tm in the atoms v, returns         *)
(* |- rat_pint p tm /\ rat_reduce p tm = tm' with tm' the corresponding     *)
(* expression over integer_mod_ring p (numeral 0 maps to &0). Facts are     *)
(* only used for subterms that cannot be decomposed further.                *)

let RAT_REDUCE_RULE =
  let pth0 = prove
   (`!p. prime p
         ==> (!x. rat_pint p x
                  ==> rat_pint p x /\ rat_reduce p x = rat_reduce p x) /\
             (rat_pint p (&0) /\ rat_reduce p (&0) = &0) /\
             (!n. rat_pint p (&n) /\
                  rat_reduce p (&n) = ring_of_num (integer_mod_ring p) n) /\
             (!x x'. rat_pint p x /\ rat_reduce p x = x'
                     ==> rat_pint p (--x) /\
                         rat_reduce p (--x) =
                         ring_neg (integer_mod_ring p) x') /\
             (!n x x'. rat_pint p x /\ rat_reduce p x = x'
                       ==> rat_pint p (x pow n) /\
                           rat_reduce p (x pow n) =
                           ring_pow (integer_mod_ring p) x' n) /\
             (!x x' y y'. (rat_pint p x /\ rat_reduce p x = x') /\
                          (rat_pint p y /\ rat_reduce p y = y')
                          ==> rat_pint p (x + y) /\
                              rat_reduce p (x + y) =
                              ring_add (integer_mod_ring p) x' y') /\
             (!x x' y y'. (rat_pint p x /\ rat_reduce p x = x') /\
                          (rat_pint p y /\ rat_reduce p y = y')
                          ==> rat_pint p (x - y) /\
                              rat_reduce p (x - y) =
                              ring_sub (integer_mod_ring p) x' y') /\
             (!x x' y y'. (rat_pint p x /\ rat_reduce p x = x') /\
                          (rat_pint p y /\ rat_reduce p y = y')
                          ==> rat_pint p (x * y) /\
                              rat_reduce p (x * y) =
                              ring_mul (integer_mod_ring p) x' y')`,
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RAT_PINT_NUM; RAT_REDUCE_NUM; RAT_REDUCE_0] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th))))) THEN
    ASM_SIMP_TAC[RAT_PINT_NEG; RAT_PINT_POW; RAT_PINT_ADD; RAT_PINT_SUB;
                 RAT_PINT_MUL; RAT_REDUCE_NEG; RAT_REDUCE_POW; RAT_REDUCE_ADD;
                 RAT_REDUCE_SUB; RAT_REDUCE_MUL]) in
  fun pth ths ->
    let p = rand(concl pth) in
    let [pth_asm; pth_0; pth_num; pth_neg; pth_pow; pth_add; pth_sub],
        pth_mul = splitlist CONJ_PAIR (MP (SPEC p pth0) pth) in
    let rec mterm tm =
      try match tm with
            Comb(Const("real_of_num",_),n) when is_numeral n ->
              if dest_numeral n = num_0 then pth_0 else SPEC n pth_num
          | Comb(Const("real_neg",_),s) -> MATCH_MP pth_neg (mterm s)
          | Comb(Comb(Const("real_pow",_),s),n) ->
              MATCH_MP (SPEC n pth_pow) (mterm s)
          | Comb(Comb(Const("real_add",_),s),t) ->
              MATCH_MP pth_add (CONJ (mterm s) (mterm t))
          | Comb(Comb(Const("real_sub",_),s),t) ->
              MATCH_MP pth_sub (CONJ (mterm s) (mterm t))
          | Comb(Comb(Const("real_mul",_),s),t) ->
              MATCH_MP pth_mul (CONJ (mterm s) (mterm t))
          | _ -> fail()
      with Failure _ ->
        try MP (SPEC tm pth_asm) (find (fun th -> rand(concl th) = tm) ths)
        with Failure _ ->
          failwith ("RAT_REDUCE_RULE: no fact for "^string_of_term tm) in
    mterm;;

let RAT_REDUCE_TAC ths : tactic =
  fun (asl,w as gl) ->
    let pth = snd(find (fun (_,th) -> is_comb(concl th) &&
                         rator(concl th) = `prime` ) asl) in
    let facts = filter (fun th -> can (term_match [] `rat_pint p (x:real)`)
                                      (concl th)) (map snd asl) @ ths in
    let tms = find_terms (fun t -> is_comb t && is_comb(rator t) &&
                                   rator(rator t) = `rat_reduce` &&
                                   not(is_var(rand t))) w in
    let rths = mapfilter (RAT_REDUCE_RULE pth facts o rand) tms in
    (MP_TAC(end_itlist CONJ rths) THEN
     REWRITE_TAC[IMP_CONJ] THEN REPEAT(DISCH_THEN(fun th ->
       if is_eq(concl th) then SUBST1_TAC th else ASSUME_TAC th))) gl;;

let RAT_PINT_TAC : tactic =
  fun (asl,w as gl) ->
    let pth = snd(find (fun (_,th) -> is_comb(concl th) &&
                         rator(concl th) = `prime` ) asl) in
    let facts = filter (fun th -> can (term_match [] `rat_pint p (x:real)`)
                                      (concl th)) (map snd asl) in
    ACCEPT_TAC(CONJUNCT1(RAT_REDUCE_RULE pth facts (rand w))) gl;;

let INTEGER_MOD_RING_ZERO = prove
 (`!n. ring_0(integer_mod_ring n) = &0`,
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES]);;

let RAT_REDUCE_FOLD_TAC tms : tactic =
  fun (asl,w as gl) ->
    let pth = snd(find (fun (_,th) -> is_comb(concl th) &&
                         rator(concl th) = `prime` ) asl) in
    let facts = filter (fun th -> can (term_match [] `rat_pint p (x:real)`)
                                      (concl th)) (map snd asl) in
    let ths = map (fun t -> GSYM(CONJUNCT2(RAT_REDUCE_RULE pth facts t)))
                  tms in
    EVERY (map (fun th -> GEN_REWRITE_TAC DEPTH_CONV [th]) ths) gl;;

let RAT_REDUCE_EQ_TAC : tactic =
  let is_red t = is_comb t && is_comb(rator t) &&
                 rator(rator t) = `rat_reduce` in
  fun (asl,w as gl) ->
    let pth = snd(find (fun (_,th) -> is_comb(concl th) &&
                         rator(concl th) = `prime` ) asl) in
    let p = rand(concl pth) in
    let facts = filter (fun th -> can (term_match [] `rat_pint p (x:real)`)
                                      (concl th)) (map snd asl) in
    let pint t = CONJUNCT1(RAT_REDUCE_RULE pth facts t) in
    let eqs = find_terms (fun t -> is_eq t && is_red(lhs t) &&
                                   (rhs t = `&0:int` || is_red(rhs t))) w in
    let mk t =
      if rhs t = `&0:int` then
        MP (SPECL [p; rand(lhs t)] RAT_REDUCE_EQ_0)
           (CONJ pth (pint(rand(lhs t))))
      else
        MP (SPECL [p; rand(lhs t); rand(rhs t)] RAT_REDUCE_EQ)
           (CONJ pth (CONJ (pint(rand(lhs t))) (pint(rand(rhs t))))) in
    REWRITE_TAC (mapfilter mk eqs) gl;;

(* ------------------------------------------------------------------------- *)
(* Reduction of points, of the curve equation, of negation and of the        *)
(* discriminant (any Weierstrass model with p-integral coefficients).        *)
(* ------------------------------------------------------------------------- *)

let ec_reduce = define
 `(ec_reduce p NONE = NONE) /\
  (ec_reduce p (SOME(x:real,y:real)) =
        if rat_pint p x /\ rat_pint p y
        then SOME(rat_reduce p x,rat_reduce p y) else NONE)`;;

let EC_REDUCE_DISC = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6
        ==> rat_pint p (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
            ec_disc(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                    rat_reduce p a3,rat_reduce p a4,rat_reduce p a6) =
            rat_reduce p (ec_disc(rational_field,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  W(fun (asl,w) ->
    MP_TAC(RAT_REDUCE_RULE (ASSUME `prime p`)
     (map ASSUME [`rat_pint p a1`; `rat_pint p a2`; `rat_pint p a3`;
                  `rat_pint p a4`; `rat_pint p a6`]) (rand(lhand w)))) THEN
  SIMP_TAC[]);;

let EC_REDUCE_SOME = prove
 (`!p x y. rat_pint p x /\ rat_pint p y
           ==> ec_reduce p (SOME(x,y)) = SOME(rat_reduce p x,rat_reduce p y)`,
  SIMP_TAC[ec_reduce]);;

let EC_REDUCE_CURVE_POINT = prove
 (`!p a1 a2 a3 a4 a6 x y.
        prime p /\ rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\ rat_pint p x /\ rat_pint p y /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                     rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                    (SOME(rat_reduce p x,rat_reduce p y))`,
  REWRITE_TAC[ec_curve; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
              IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RAT_REDUCE_IN_CARRIER] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `rat_reduce p` o check (is_eq o concl)) THEN
  RAT_REDUCE_TAC[] THEN REWRITE_TAC[]);;

let EC_REDUCE_CURVE = prove
 (`!p a1 a2 a3 a4 a6 P.
        prime p /\ rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) P
        ==> ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                     rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                    (ec_reduce p P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `P:(real#real)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[ec_reduce; ec_curve] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC EC_REDUCE_CURVE_POINT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ec_curve]]);;

let EC_REDUCE_NEG = prove
 (`!p a1 a2 a3 a4 a6 P.
        prime p /\ rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6
        ==> ec_reduce p (ec_neg(rational_field,a1,a2,a3,a4,a6) P) =
            ec_neg(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                   rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                  (ec_reduce p P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`P:(real#real)option`,`P:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_reduce; ec_neg] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN
  ASM_CASES_TAC `rat_pint p x` THEN ASM_REWRITE_TAC[ec_neg] THEN
  ASM_CASES_TAC `rat_pint p y` THEN ASM_REWRITE_TAC[ec_neg] THENL
   [SUBGOAL_THEN `rat_pint p (--(y + a1 * x + a3))` ASSUME_TAC THENL
     [RAT_PINT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN RAT_REDUCE_TAC[] THEN
    REWRITE_TAC[];
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
    UNDISCH_TAC `~rat_pint p y` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `y = --(--(y + a1 * x + a3)) - a1 * x - a3` SUBST1_TAC THENL
     [REAL_ARITH_TAC; RAT_PINT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction commutes with addition of points with p-integral coordinates    *)
(* on any Weierstrass model with discriminant prime to p.                    *)
(* ------------------------------------------------------------------------- *)

let EC_REDUCE_NONSINGULAR = prove
 (`!p a1 a2 a3 a4 a6 x y.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        rat_pint p x /\ rat_pint p y /\
        rat_pmult p 1 (&2 * y + a1 * x + a3)
        ==> ~rat_pmult p 1
              (a1 * y - (&3 * x pow 2 + &2 * (a2 * x) + a4))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `x:real`; `y:real`] EC_REDUCE_CURVE_POINT) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p`; `rat_reduce p a1`; `rat_reduce p a2`;
    `rat_reduce p a3`; `rat_reduce p a4`; `rat_reduce p a6`;
    `SOME(rat_reduce p x,rat_reduce p y)`] EC_POINTS_NONSINGULAR) THEN
  ASM_SIMP_TAC[RAT_REDUCE_IN_CARRIER; ec_nonsingular; RAT_REDUCE_EQ_0;
               INTEGER_MOD_RING_ZERO] THEN
  REWRITE_TAC[ec_points] THEN ASM_REWRITE_TAC[INTEGER_MOD_RING_ZERO] THEN
  RAT_REDUCE_FOLD_TAC [`&2 * y + a1 * x + a3`; `a1 * y`;
                       `&3 * x pow 2 + &2 * (a2 * x) + a4`] THEN
  CONJ_TAC THEN RAT_REDUCE_EQ_TAC THEN ASM_REWRITE_TAC[]);;

let RAT_PINT_QUADRATIC_NONINT = prove
 (`!p l a m.
        prime p /\ rational l /\ ~rat_pint p l /\ rat_pint p a /\
        rat_pint p m
        ==> ~rat_pint p ((l pow 2 + a * l) - m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `l:real`] RAT_PINT_NONINT) THEN
  ASM_REWRITE_TAC[GSYM RAT_PMULT_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(l = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[RAT_PINT_NUM]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `&1:int`] RAT_PMULT_INT) THEN
  ASM_REWRITE_TAC[int_of_num_th; INT_DIVIDES_ONE; INT_OF_NUM_EQ;
                  INT_ARITH `~(&p:int = -- &1)`] THEN
  SUBGOAL_THEN
   `&1 = ((l pow 2 + a * l) - m) * inv l pow 2 - a * inv l + m * inv l pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(l = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  RAT_PMULT_TAC `1` (ASSUME `prime p`)
   [ASSUME `rat_pmult p 1 (inv l)`; ASSUME `rat_pint p a`;
    ASSUME `rat_pint p m`; ASSUME `rat_pint p ((l pow 2 + a * l) - m)`]);;

let RAT_REDUCE_SLOPE = prove
 (`!p l d n l'.
        prime p /\ rat_pint p d /\ ~rat_pmult p 1 d /\ rat_pint p n /\
        l * d = n /\ l' IN ring_carrier(integer_mod_ring p) /\
        ring_mul (integer_mod_ring p) l' (rat_reduce p d) = rat_reduce p n
        ==> rat_pint p l /\ rat_reduce p l = l'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `d:real`] RAT_REDUCE_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `l = n * inv d` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `l * d = n` THEN UNDISCH_TAC `~(d = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PINT_MUL] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  EXISTS_TAC `integer_mod_ring p` THEN
  EXISTS_TAC `rat_reduce p d` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INTEGER_MOD_RING;
               RAT_REDUCE_IN_CARRIER; RAT_PINT_MUL] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_ZERO; RAT_REDUCE_EQ_0] THEN
  ASM_SIMP_TAC[GSYM RAT_REDUCE_MUL; RAT_PINT_MUL] THEN
  AP_TERM_TAC THEN UNDISCH_TAC `~(d = &0)` THEN CONV_TAC REAL_FIELD);;

let EC_CURVE_RATIONAL_SOME = prove
 (`!a1 a2 a3 a4 a6 x y.
        ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x,y)) <=>
        rational x /\ rational y /\
        y pow 2 + a1 * x * y + a3 * y =
        x pow 3 + a2 * x pow 2 + a4 * x + a6`,
  REWRITE_TAC[ec_curve; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS;
              IN_ELIM_THM]);;

let EC_CHORD_SLOPE_IDENTITY = prove
 (`!a1 a2 a3 a4 a6 x1 y1 x2 y2 l.
        y1 pow 2 + a1 * x1 * y1 + a3 * y1 =
        x1 pow 3 + a2 * x1 pow 2 + a4 * x1 + a6 /\
        y2 pow 2 + a1 * x2 * y2 + a3 * y2 =
        x2 pow 3 + a2 * x2 pow 2 + a4 * x2 + a6 /\
        ~(x1 = x2) /\ l * (x2 - x1) = y2 - y1
        ==> l * (y1 + y2 + a1 * x2 + a3) =
            x1 pow 2 + x1 * x2 + x2 pow 2 + a2 * (x1 + x2) + a4 - a1 * y1`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

let EC_REDUCE_ADD_INTEGRAL = prove
 (`!p a1 a2 a3 a4 a6 x1 y1 x2 y2.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        rat_pint p x1 /\ rat_pint p y1 /\ rat_pint p x2 /\ rat_pint p y2
        ==> ec_reduce p (ec_add(rational_field,a1,a2,a3,a4,a6)
                               (SOME(x1,y1)) (SOME(x2,y2))) =
            ec_add(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                   rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
                  (SOME(rat_reduce p x1,rat_reduce p y1))
                  (SOME(rat_reduce p x2,rat_reduce p y2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
    rational a6 /\ rational x1 /\ rational y1 /\ rational x2 /\ rational y2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(integer_mod_ring p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `x1:real`; `y1:real`] EC_REDUCE_CURVE_POINT) THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `x2:real`; `y2:real`] EC_REDUCE_CURVE_POINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1))`) THEN
  MP_TAC(ASSUME `ec_curve(rational_field,a1,a2,a3,a4,a6) (SOME(x2,y2))`) THEN
  REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `rat_pmult p 1 (x1 - x2) /\ rat_pmult p 1 (y1 + y2 + a1 * x2 + a3)`
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ec_add(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
             rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)
            (SOME(rat_reduce p x1,rat_reduce p y1))
            (SOME(rat_reduce p x2,rat_reduce p y2)) = NONE`
    SUBST1_TAC THENL
     [REWRITE_TAC[EC_ADD_EQ_NONE; INTEGER_MOD_RING_ZERO] THEN
      RAT_REDUCE_FOLD_TAC [`y1 + y2 + a1 * x2 + a3`] THEN
      RAT_REDUCE_EQ_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `x1 = x2 /\ y1 + y2 + a1 * x2 + a3 = &0` THENL
     [SUBGOAL_THEN
       `ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
        NONE`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EC_ADD_EQ_NONE; RATIONAL_FIELD_CLAUSES];
        REWRITE_TAC[ec_reduce]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`; `x1:real`; `y1:real`; `x2:real`;
                   `y2:real`] EC_ADD_EXPLICIT) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:real` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    SUBGOAL_THEN `~rat_pint p l` ASSUME_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
          check (fun th -> concl th = `x1:real = x2`)) THEN
        DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
        MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                      `a6:real`; `x1:real`; `y1:real`]
          EC_REDUCE_NONSINGULAR) THEN
        ASM_REWRITE_TAC[NOT_IMP] THEN
        SUBGOAL_THEN `&2 * y1 + a1 * x1 + a3 = y1 + y1 + a1 * x1 + a3`
        SUBST1_TAC THENL [REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
        SUBGOAL_THEN
         `a1 * y1 - (&3 * x1 pow 2 + &2 * (a2 * x1) + a4) =
          --(l * (y1 + y1 + a1 * x1 + a3))`
        SUBST1_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
            lhand(concl th) = `l * (&2 * y1 + a1 * x1 + a3)`)) THEN
          REAL_ARITH_TAC;
          ALL_TAC] THEN
        RAT_PMULT_TAC `1` (ASSUME `prime p`)
         [ASSUME `rat_pint p l`;
          ASSUME `rat_pmult p 1 (y1 + y1 + a1 * x1 + a3)`];
        ALL_TAC] THEN
      DISCH_TAC THEN
      MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                    `x1:real`; `y1:real`; `x2:real`; `y2:real`; `l:real`]
        EC_CHORD_SLOPE_IDENTITY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `rat_pmult p 1 (y2 - y1)` ASSUME_TAC THENL
       [SUBGOAL_THEN `y2 - y1 = --(l * (x1 - x2))` SUBST1_TAC THENL
         [UNDISCH_TAC `l * (x2 - x1) = y2 - y1` THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        RAT_PMULT_TAC `1` (ASSUME `prime p`)
         [ASSUME `rat_pint p l`; ASSUME `rat_pmult p 1 (x1 - x2)`];
        ALL_TAC] THEN
      MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                    `a6:real`; `x1:real`; `y1:real`]
        EC_REDUCE_NONSINGULAR) THEN
      ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `&2 * y1 + a1 * x1 + a3 =
          (y1 + y2 + a1 * x2 + a3) - (y2 - y1) + a1 * (x1 - x2)`
        SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        RAT_PMULT_TAC `1` (ASSUME `prime p`)
         [ASSUME `rat_pmult p 1 (y1 + y2 + a1 * x2 + a3)`;
          ASSUME `rat_pmult p 1 (y2 - y1)`;
          ASSUME `rat_pmult p 1 (x1 - x2)`; ASSUME `rat_pint p a1`];
        SUBGOAL_THEN
         `a1 * y1 - (&3 * x1 pow 2 + &2 * (a2 * x1) + a4) =
          --(l * (y1 + y2 + a1 * x2 + a3)) +
          --(x1 - x2) * (x2 + &2 * x1 + a2)`
        SUBST1_TAC THENL
         [UNDISCH_TAC
           `l * (y1 + y2 + a1 * x2 + a3) =
            x1 pow 2 + x1 * x2 + x2 pow 2 + a2 * (x1 + x2) + a4 - a1 * y1`
          THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        RAT_PMULT_TAC `1` (ASSUME `prime p`)
         [ASSUME `rat_pint p l`;
          ASSUME `rat_pmult p 1 (y1 + y2 + a1 * x2 + a3)`;
          ASSUME `rat_pmult p 1 (x1 - x2)`; ASSUME `rat_pint p x1`;
          ASSUME `rat_pint p x2`; ASSUME `rat_pint p a2`]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `l:real`; `a1:real`; `a2 + x1 + x2`]
      RAT_PINT_QUADRATIC_NONINT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RAT_PINT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[ec_reduce];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x1 = x2 /\ y1 + y2 + a1 * x2 + a3 = &0)` ASSUME_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC `~(rat_pmult p 1 (x1 - x2) /\
                   rat_pmult p 1 (y1 + y2 + a1 * x2 + a3))` THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL] THEN ASM_SIMP_TAC[RAT_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `x1:real`; `y1:real`; `x2:real`;
                 `y2:real`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `rat_reduce p a1`; `rat_reduce p a2`;
                 `rat_reduce p a3`; `rat_reduce p a4`; `rat_reduce p a6`;
                 `rat_reduce p x1`; `rat_reduce p y1`; `rat_reduce p x2`;
                 `rat_reduce p y2`] EC_ADD_EXPLICIT) THEN
  ASM_SIMP_TAC[RAT_REDUCE_IN_CARRIER] THEN ANTS_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_ZERO] THEN
    RAT_REDUCE_FOLD_TAC [`y1 + y2 + a1 * x2 + a3`] THEN
    RAT_REDUCE_EQ_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':int` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  SUBGOAL_THEN `rat_pint p l /\ rat_reduce p l = l'` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `rat_pmult p 1 (x1 - x2)` THENL
     [SUBGOAL_THEN `~rat_pmult p 1 (y1 + y2 + a1 * x2 + a3)` ASSUME_TAC
      THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `rat_reduce p x1 = rat_reduce p x2` ASSUME_TAC THENL
       [RAT_REDUCE_EQ_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
        type_of(lhand(rand(rator(rator(concl th))))) = `:int`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      RAT_REDUCE_FOLD_TAC
       [`&2 * y1 + a1 * x2 + a3`;
        `(&3 * x2 pow 2 + &2 * (a2 * x2) + a4) - a1 * y1`] THEN
      DISCH_TAC THEN ASM_CASES_TAC `x1:real = x2` THENL
       [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
          check (fun th -> concl th = `x1:real = x2`)) THEN
        FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
        REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
        MATCH_MP_TAC RAT_REDUCE_SLOPE THEN
        MAP_EVERY EXISTS_TAC
         [`&2 * y1 + a1 * x1 + a3`;
          `(&3 * x1 pow 2 + &2 * (a2 * x1) + a4) - a1 * y1`] THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RAT_PINT_TAC THEN
        SUBGOAL_THEN `&2 * y1 + a1 * x1 + a3 = y1 + y1 + a1 * x1 + a3`
        SUBST1_TAC THENL [REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                    `x1:real`; `y1:real`; `x2:real`; `y2:real`; `l:real`]
        EC_CHORD_SLOPE_IDENTITY) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `rat_reduce p (y1 + y2 + a1 * x2 + a3) =
        rat_reduce p (&2 * y1 + a1 * x2 + a3) /\
        rat_reduce p (x1 pow 2 + x1 * x2 + x2 pow 2 + a2 * (x1 + x2) + a4 -
                      a1 * y1) =
        rat_reduce p ((&3 * x2 pow 2 + &2 * (a2 * x2) + a4) - a1 * y1)`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN `rat_pmult p 1 (y2 - y1)` ASSUME_TAC THENL
         [MP_TAC(SPECL [`p:num`; `y2:real`; `y1:real`] RAT_REDUCE_EQ) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        RAT_REDUCE_EQ_TAC THEN CONJ_TAC THENL
         [SUBGOAL_THEN
           `(y1 + y2 + a1 * x2 + a3) - (&2 * y1 + a1 * x2 + a3) = y2 - y1`
          SUBST1_TAC THENL [REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
          SUBGOAL_THEN
           `(x1 pow 2 + x1 * x2 + x2 pow 2 + a2 * (x1 + x2) + a4 -
             a1 * y1) -
            ((&3 * x2 pow 2 + &2 * (a2 * x2) + a4) - a1 * y1) =
            (x1 - x2) * (x1 + &2 * x2 + a2)`
          SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
          RAT_PMULT_TAC `1` (ASSUME `prime p`)
           [ASSUME `rat_pmult p 1 (x1 - x2)`; ASSUME `rat_pint p x1`;
            ASSUME `rat_pint p x2`; ASSUME `rat_pint p a2`]];
        ALL_TAC] THEN
      MATCH_MP_TAC RAT_REDUCE_SLOPE THEN
      MAP_EVERY EXISTS_TAC
       [`y1 + y2 + a1 * x2 + a3`;
        `x1 pow 2 + x1 * x2 + x2 pow 2 + a2 * (x1 + x2) + a4 - a1 * y1`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RAT_PINT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(x1:real = x2) /\ ~(rat_reduce p x1 = rat_reduce p x2) /\
      ~rat_pmult p 1 (x2 - x1)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~rat_pmult p 1 (x2 - x2)` THEN
        ASM_SIMP_TAC[REAL_SUB_REFL; RAT_PMULT_ZERO];
        RAT_REDUCE_EQ_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN(MP_TAC o MATCH_MP RAT_PMULT_NEG) THEN
        ASM_REWRITE_TAC[REAL_NEG_SUB]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th) &&
      type_of(lhand(rand(rator(rator(concl th))))) = `:int`)) THEN
    ASM_REWRITE_TAC[] THEN RAT_REDUCE_FOLD_TAC [`x2 - x1`; `y2 - y1`] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC RAT_REDUCE_SLOPE THEN
    MAP_EVERY EXISTS_TAC [`x2 - x1`; `y2 - y1`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY RAT_PINT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> concl th = `rat_reduce p l = l'`)) THEN
  W(fun (asl,w) ->
    let xy = rand(lhand w) in
    let x3 = lhand(rand xy) and y3 = rand(rand xy) in
    SUBGOAL_THEN (mk_conj(mk_comb(`rat_pint p`,x3),mk_comb(`rat_pint p`,y3)))
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RAT_PINT_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[EC_REDUCE_SOME; option_INJ; PAIR_EQ] THEN
  RAT_REDUCE_TAC[] THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The homomorphism E(Q) -> E~(F_p) for y^2 = x^3 + a x^2 + b x + c, with    *)
(* kernel the filtration C(p) of nagell.ml.                                  *)
(* ------------------------------------------------------------------------- *)

let EC_REDUCE_EQ_NONE = prove
 (`!p a b c P.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) P
        ==> (ec_reduce p P = NONE <=> ec_pfilt p 1 P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `P:(real#real)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `y:real` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[ec_reduce; CONJUNCT1 ec_pfilt; EC_PFILT_PMULT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `&1:int`] RAT_PMULT_INT) THEN
    ASM_REWRITE_TAC[int_of_num_th; INT_DIVIDES_ONE; INT_OF_NUM_EQ;
                    INT_ARITH `~(&p:int = -- &1)`] THEN
    SUBGOAL_THEN `&1 = y * inv y` SUBST1_TAC THENL
     [UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    RAT_PMULT_TAC `1` (ASSUME `prime p`)
     [ASSUME `rat_pint p y`; ASSUME `rat_pmult p 3 (inv y)`];
    REWRITE_TAC[GSYM EC_PFILT_PMULT] THEN
    MATCH_MP_TAC EC_PFILT_DENOMINATOR THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `c:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let EC_REDUCE_GROUPS = prove
 (`!p a b c.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))
        ==> abelian_group(ec_group(rational_field,&0,a,&0,b,c)) /\
            group_carrier(ec_group(rational_field,&0,a,&0,b,c)) =
            ec_curve(rational_field,&0,a,&0,b,c) /\
            group_id(ec_group(rational_field,&0,a,&0,b,c)) = NONE /\
            group_inv(ec_group(rational_field,&0,a,&0,b,c)) =
            ec_neg(rational_field,&0,a,&0,b,c) /\
            group_mul(ec_group(rational_field,&0,a,&0,b,c)) =
            ec_add(rational_field,&0,a,&0,b,c) /\
            abelian_group(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                                   rat_reduce p b,rat_reduce p c)) /\
            group_carrier(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                                   rat_reduce p b,rat_reduce p c)) =
            ec_curve(integer_mod_ring p,&0,rat_reduce p a,&0,
                     rat_reduce p b,rat_reduce p c) /\
            group_id(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                              rat_reduce p b,rat_reduce p c)) = NONE /\
            group_inv(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                               rat_reduce p b,rat_reduce p c)) =
            ec_neg(integer_mod_ring p,&0,rat_reduce p a,&0,
                   rat_reduce p b,rat_reduce p c) /\
            group_mul(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                               rat_reduce p b,rat_reduce p c)) =
            ec_add(integer_mod_ring p,&0,rat_reduce p a,&0,
                   rat_reduce p b,rat_reduce p c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,&0,a,&0,b,c) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))` THEN
    ASM_SIMP_TAC[RAT_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_REDUCE_DISC) THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; RAT_REDUCE_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(integer_mod_ring p) /\
    (&0:int) IN ring_carrier(integer_mod_ring p) /\
    rat_reduce p a IN ring_carrier(integer_mod_ring p) /\
    rat_reduce p b IN ring_carrier(integer_mod_ring p) /\
    rat_reduce p c IN ring_carrier(integer_mod_ring p) /\
    ec_nonsingular(integer_mod_ring p,&0,rat_reduce p a,&0,
                   rat_reduce p b,rat_reduce p c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; RAT_REDUCE_IN_CARRIER] THEN
    REWRITE_TAC[ec_nonsingular; INTEGER_MOD_RING_ZERO] THEN
    ASM_SIMP_TAC[RAT_REDUCE_EQ_0] THEN
    REWRITE_TAC[GSYM(SPEC `p:num` INTEGER_MOD_RING_ZERO); RING_0];
    ASM_SIMP_TAC[EC_GROUP_NONSINGULAR] THEN
    ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_GROUP]]);;

let EC_REDUCE_ADD_NONFILT = prove
 (`!p a b c P Q.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c)) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        ec_curve(rational_field,&0,a,&0,b,c) Q /\
        ~ec_pfilt p 1 P /\ ~ec_pfilt p 1 Q
        ==> ec_reduce p (ec_add(rational_field,&0,a,&0,b,c) P Q) =
            ec_add(integer_mod_ring p,&0,rat_reduce p a,&0,rat_reduce p b,
                   rat_reduce p c) (ec_reduce p P) (ec_reduce p Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?x1 y1 x2 y2. P = SOME(x1:real,y1:real) /\ Q = SOME(x2:real,y2:real)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `P:(real#real)option` (cases "option")) THEN
    MP_TAC(ISPEC `Q:(real#real)option` (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN ASM_MESON_TAC[ec_pfilt];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:(real#real)option`))) THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `x1:real`; `y1:real`]
    EC_PFILT_DENOMINATOR) THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `x2:real`; `y2:real`]
    EC_PFILT_DENOMINATOR) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EC_REDUCE_SOME] THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                `x1:real`; `y1:real`; `x2:real`; `y2:real`]
    EC_REDUCE_ADD_INTEGRAL) THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; RAT_REDUCE_0]);;

let EC_RATIONAL_ADD_SUB = prove
 (`!a1 a2 a3 a4 a6 P Q.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) Q
        ==> ec_add(rational_field,a1,a2,a3,a4,a6)
             (ec_add(rational_field,a1,a2,a3,a4,a6) P Q)
             (ec_neg(rational_field,a1,a2,a3,a4,a6) Q) = P /\
            ec_add(rational_field,a1,a2,a3,a4,a6)
             (ec_add(rational_field,a1,a2,a3,a4,a6) P Q)
             (ec_neg(rational_field,a1,a2,a3,a4,a6) P) = Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,a1,a2,a3,a4,a6)` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `ec_curve(rational_field,a1,a2,a3,a4,a6) = group_carrier G`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(P:(real#real)option) IN group_carrier G /\
                (Q:(real#real)option) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G P Q = group_mul G Q (P:(real#real)option)`
  ASSUME_TAC THENL [ASM_SMT_TAC[abelian_group]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
               GROUP_MUL_RID]);;

let EC_REDUCE_ADD_FILT = prove
 (`!p a b c P Q.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c)) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        ec_curve(rational_field,&0,a,&0,b,c) Q /\
        ec_pfilt p 1 P /\ ~ec_pfilt p 1 Q
        ==> ec_reduce p (ec_add(rational_field,&0,a,&0,b,c) P Q) =
            ec_reduce p Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,&0,a,&0,b,c) = &0)` ASSUME_TAC
  THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))` THEN
    ASM_SIMP_TAC[RAT_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`;
                `P:(real#real)option`; `Q:(real#real)option`]
    EC_RATIONAL_ADD_SUB) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
  ABBREV_TAC `R = ec_add(rational_field,&0,a,&0,b,c) P Q` THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,a,&0,b,c) R /\
    ec_curve(rational_field,&0,a,&0,b,c)
     (ec_neg(rational_field,&0,a,&0,b,c) P) /\
    ec_curve(rational_field,&0,a,&0,b,c)
     (ec_neg(rational_field,&0,a,&0,b,c) Q)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN
    ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG; FIELD_RATIONAL_FIELD;
                 IN_RATIONAL_FIELD; RATIONAL_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~ec_pfilt p 1 R` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~ec_pfilt p 1 Q` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `Q:(real#real)option`)) THEN
    MP_TAC(SPECL [`p:num`; `1`; `a:real`; `b:real`; `c:real`;
                  `R:(real#real)option`;
                  `ec_neg(rational_field,&0,a,&0,b,c) P`] EC_PFILT_ADD) THEN
    ASM_SIMP_TAC[EC_PFILT_NEG; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~ec_pfilt p 1 (ec_neg(rational_field,&0,a,&0,b,c) Q)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~ec_pfilt p 1 Q` THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `1`; `a:real`; `b:real`; `c:real`;
                  `ec_neg(rational_field,&0,a,&0,b,c) Q`] EC_PFILT_NEG) THEN
    ASM_SIMP_TAC[EC_NEG_NEG; IN_RATIONAL_FIELD; RATIONAL_NUM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `R:(real#real)option`;
                `ec_neg(rational_field,&0,a,&0,b,c) Q`]
    EC_REDUCE_ADD_NONFILT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `P:(real#real)option`]
    EC_REDUCE_EQ_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`p:num`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                `Q:(real#real)option`] EC_REDUCE_NEG) THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; RAT_REDUCE_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`p:num`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                `R:(real#real)option`] EC_REDUCE_CURVE) THEN
  MP_TAC(SPECL [`p:num`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                `Q:(real#real)option`] EC_REDUCE_CURVE) THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; RAT_REDUCE_0] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `H = ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                           rat_reduce p b,rat_reduce p c)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`H:((int#int)option)group`; `ec_reduce p R`;
                 `ec_reduce p Q`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[group_div; IN] THEN DISCH_THEN SUBST1_TAC THEN
  MESON_TAC[]);;

let EC_REDUCE_ADD = prove
 (`!p a b c P Q.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c)) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        ec_curve(rational_field,&0,a,&0,b,c) Q
        ==> ec_reduce p (ec_add(rational_field,&0,a,&0,b,c) P Q) =
            ec_add(integer_mod_ring p,&0,rat_reduce p a,&0,rat_reduce p b,
                   rat_reduce p c) (ec_reduce p P) (ec_reduce p Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,a,&0,b,c)
     (ec_add(rational_field,&0,a,&0,b,c) P Q)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_CURVE_ADD; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                 RATIONAL_NUM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`;
                `ec_add(rational_field,&0,a,&0,b,c) P Q`]
    EC_REDUCE_EQ_NONE) THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `Q:(real#real)option`]
    EC_REDUCE_EQ_NONE) THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `P:(real#real)option`]
    EC_REDUCE_EQ_NONE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `ec_pfilt p 1 P` THEN ASM_CASES_TAC `ec_pfilt p 1 Q` THENL
   [SUBGOAL_THEN `ec_pfilt p 1 (ec_add(rational_field,&0,a,&0,b,c) P Q)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`p:num`; `1`; `a:real`; `b:real`; `c:real`;
                    `P:(real#real)option`; `Q:(real#real)option`]
        EC_PFILT_ADD) THEN
      ASM_SIMP_TAC[LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_reduce p P = NONE /\ ec_reduce p Q = NONE /\
      ec_reduce p (ec_add(rational_field,&0,a,&0,b,c) P Q) = NONE`
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[ec_add]];
    SUBGOAL_THEN `ec_reduce p P = NONE` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN MATCH_MP_TAC EC_REDUCE_ADD_FILT THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ec_reduce p Q = NONE` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN
    MP_TAC(ISPECL [`rational_field`; `&0`; `a:real`; `&0`; `b:real`;
                   `c:real`; `P:(real#real)option`; `Q:(real#real)option`]
      EC_ADD_SYM) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC EC_REDUCE_ADD_FILT THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_REDUCE_ADD_NONFILT THEN ASM_REWRITE_TAC[]]);;

let EC_REDUCE_GROUP_HOMOMORPHISM = prove
 (`!p a b c.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))
        ==> group_homomorphism
             (ec_group(rational_field,&0,a,&0,b,c),
              ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                       rat_reduce p b,rat_reduce p c))
             (ec_reduce p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_REDUCE_GROUPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN; ec_reduce] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                  `P:(real#real)option`] EC_REDUCE_CURVE) THEN
    ASM_SIMP_TAC[RAT_PINT_NUM; RAT_REDUCE_0];
    X_GEN_TAC `P:(real#real)option` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p:num`; `&0`; `a:real`; `&0`; `b:real`; `c:real`;
                  `P:(real#real)option`] EC_REDUCE_NEG) THEN
    ASM_SIMP_TAC[RAT_PINT_NUM; RAT_REDUCE_0];
    MAP_EVERY X_GEN_TAC [`P:(real#real)option`; `Q:(real#real)option`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EC_REDUCE_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Torsion injects into E~(F_p); consequences for the order of E(Q)_tors.    *)
(* ------------------------------------------------------------------------- *)

let GROUP_ELEMENT_ORDER_NONZERO = prove
 (`!G x:A. x IN group_carrier G
           ==> (~(group_element_order G x = 0) <=>
                ?n. ~(n = 0) /\ group_pow G x n = group_id G)`,
  SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0] THEN MESON_TAC[]);;

let EC_REDUCE_KERNEL = prove
 (`!p a b c.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))
        ==> group_kernel
             (ec_group(rational_field,&0,a,&0,b,c),
              ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                       rat_reduce p b,rat_reduce p c))
             (ec_reduce p) =
            {P | ec_curve(rational_field,&0,a,&0,b,c) P /\ ec_pfilt p 1 P}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_REDUCE_GROUPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
  REWRITE_TAC[IN] THEN X_GEN_TAC `P:(real#real)option` THEN
  ASM_CASES_TAC `ec_curve(rational_field,&0,a,&0,b,c) P` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EC_REDUCE_EQ_NONE THEN
  MAP_EVERY EXISTS_TAC [`a:real`; `b:real`; `c:real`] THEN
  ASM_REWRITE_TAC[]);;

let EC_REDUCE_TORSION_INJECTIVE = prove
 (`!p a b c P Q.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c)) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        ec_curve(rational_field,&0,a,&0,b,c) Q /\
        (?m. ~(m = 0) /\
             group_pow (ec_group(rational_field,&0,a,&0,b,c)) P m = NONE) /\
        (?n. ~(n = 0) /\
             group_pow (ec_group(rational_field,&0,a,&0,b,c)) Q n = NONE) /\
        ec_reduce p P = ec_reduce p Q
        ==> P = Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,&0,a,&0,b,c) = &0)` ASSUME_TAC
  THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))` THEN
    ASM_SIMP_TAC[RAT_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`]
    EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,a,&0,b,c)` THEN
  ABBREV_TAC `H = ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                           rat_reduce p b,rat_reduce p c)` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(P:(real#real)option) IN group_carrier G /\
                (Q:(real#real)option) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:((real#real)option)group`; `P:(real#real)option`;
                 `Q:(real#real)option`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `R = group_div G P (Q:(real#real)option)` THEN
  SUBGOAL_THEN `(R:(real#real)option) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `~(group_element_order G (R:(real#real)option) = 0)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_TORSION
     (ASSUME `abelian_group (G:((real#real)option)group)`)) THEN
    REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~(group_element_order G (P:(real#real)option) = 0) /\
      ~(group_element_order G (Q:(real#real)option) = 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_NONZERO] THEN
      CONJ_TAC THENL [EXISTS_TAC `m:num`; EXISTS_TAC `n:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "R" THEN REWRITE_TAC[group_div] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`P:(real#real)option`; `group_inv G (Q:(real#real)option)`] o
     check (fun th -> length(fst(strip_forall(concl th))) = 2)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(real#real)option` o
     check (fun th -> length(fst(strip_forall(concl th))) = 1 &&
                      is_imp(snd(strip_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_reduce p (R:(real#real)option) = NONE` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:((real#real)option)group`; `H:((int#int)option)group`;
                   `ec_reduce p`] GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`P:(real#real)option`; `Q:(real#real)option`]) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`H:((int#int)option)group`; `ec_reduce p Q`]
      GROUP_DIV_REFL) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,H) (ec_reduce p)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [MATCH_MP GROUP_ELEMENT_ORDER_NONZERO
     (ASSUME `(R:(real#real)option) IN group_carrier G`)] o
   check (fun th ->
     concl th = `~(group_element_order G (R:(real#real)option) = 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC EC_PFILT_TORSION THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `a:real`; `b:real`; `c:real`; `k:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ec_curve(rational_field,&0,a,&0,b,c) R` ASSUME_TAC THENL
   [UNDISCH_TAC `(R:(real#real)option) IN group_carrier G` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `R:(real#real)option`]
    EC_REDUCE_EQ_NONE) THEN
  ASM_REWRITE_TAC[]);;

let EC_TORSION_REDUCTION_DIVIDES = prove
 (`!p a b c.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))
        ==> FINITE {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
                        ?n. ~(n = 0) /\
                            group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                      P n = NONE} /\
            CARD {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
                      ?n. ~(n = 0) /\
                          group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                    P n = NONE}
            divides
            CARD(group_carrier(ec_group(integer_mod_ring p,&0,rat_reduce p a,
                                        &0,rat_reduce p b,rat_reduce p c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`]
    EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,a,&0,b,c)` THEN
  ABBREV_TAC `H = ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                           rat_reduce p b,rat_reduce p c)` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `tors = {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
             ?n. ~(n = 0) /\ group_pow G P n = NONE}` THEN
  SUBGOAL_THEN
   `tors = {x | x IN group_carrier (G:((real#real)option)group) /\
                ~(group_element_order G x = 0)}`
  ASSUME_TAC THENL
   [EXPAND_TAC "tors" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `P:(real#real)option` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN] THEN
    ASM_CASES_TAC `ec_curve(rational_field,&0,a,&0,b,c) P` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`; `P:(real#real)option`]
      GROUP_ELEMENT_ORDER_NONZERO) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tors:(real#real)option->bool) subgroup_of G` ASSUME_TAC THENL
   [UNDISCH_TAC
     `tors = {x | x IN group_carrier (G:((real#real)option)group) /\
                  ~(group_element_order G x = 0)}` THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUBGROUP_OF_TORSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(H:((int#int)option)group))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `&0:int`; `rat_reduce p a`;
                   `&0:int`; `rat_reduce p b`; `rat_reduce p c`]
      EC_CARD_FIBRES) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                 PRIME_IMP_NZ; RAT_REDUCE_IN_CARRIER] THEN
    REWRITE_TAC[GSYM(SPEC `p:num` INTEGER_MOD_RING_ZERO); RING_0] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_monomorphism(subgroup_generated G tors,H) (ec_reduce p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_monomorphism;
                  GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                  CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[IN_ELIM_THM; IN] THEN
    MAP_EVERY X_GEN_TAC [`P:(real#real)option`; `Q:(real#real)option`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EC_REDUCE_TORSION_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `a:real`; `b:real`; `c:real`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`; `P:(real#real)option`]
      GROUP_ELEMENT_ORDER_NONZERO) THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`; `Q:(real#real)option`]
      GROUP_ELEMENT_ORDER_NONZERO) THEN
    ASM_REWRITE_TAC[IN] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G tors) =
    (tors:(real#real)option->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (tors:(real#real)option->bool)`;
                 `H:((int#int)option)group`; `ec_reduce p`]
    CARD_DIVIDES_GROUP_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `group_monomorphism(subgroup_generated G tors,H) (ec_reduce p)` THEN
  ASM_REWRITE_TAC[group_monomorphism; group_homomorphism] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_reduce p`; `tors:(real#real)option->bool`]
    FINITE_IMAGE_INJ_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `group_carrier(H:((int#int)option)group)` THEN
  ASM_REWRITE_TAC[]);;

let EC_REDUCE_CURVE_GOOD = prove
 (`!p a b c.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))
        ==> field(integer_mod_ring p) /\
            FINITE(ring_carrier(integer_mod_ring p)) /\
            CARD(ring_carrier(integer_mod_ring p)) = p /\
            (&0:int) IN ring_carrier(integer_mod_ring p) /\
            rat_reduce p a IN ring_carrier(integer_mod_ring p) /\
            rat_reduce p b IN ring_carrier(integer_mod_ring p) /\
            rat_reduce p c IN ring_carrier(integer_mod_ring p) /\
            ~(ec_disc(integer_mod_ring p,&0,rat_reduce p a,&0,
                      rat_reduce p b,rat_reduce p c) =
              ring_0(integer_mod_ring p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_REDUCE_DISC) THEN
  ASM_SIMP_TAC[RAT_PINT_NUM; RAT_REDUCE_0] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; PRIME_IMP_NZ; RAT_REDUCE_IN_CARRIER;
               INTEGER_MOD_RING_ZERO; RAT_REDUCE_EQ_0] THEN
  REWRITE_TAC[GSYM(SPEC `p:num` INTEGER_MOD_RING_ZERO); RING_0]);;

let EC_TORSION_HASSE_BOUND = prove
 (`!p a b c.
        prime p /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))
        ==> &(CARD {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
                        ?n. ~(n = 0) /\
                            group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                      P n = NONE})
            <= &p + &1 + &2 * sqrt(&p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP EC_TORSION_REDUCTION_DIVIDES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_REDUCE_CURVE_GOOD) THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `&0:int`; `rat_reduce p a`; `&0:int`;
                 `rat_reduce p b`; `rat_reduce p c`] EC_HASSE_BOUND_SQRT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(CARD(group_carrier(ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                                  rat_reduce p b,rat_reduce p c))) = 0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `&0:int`; `rat_reduce p a`;
                   `&0:int`; `rat_reduce p b`; `rat_reduce p c`]
      EC_CARD_FIBRES) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `NONE:(int#int)option` THEN REWRITE_TAC[IN; ec_curve];
    ALL_TAC] THEN
  ABBREV_TAC `N = CARD(group_carrier(ec_group(integer_mod_ring p,&0,
                    rat_reduce p a,&0,rat_reduce p b,rat_reduce p c)))` THEN
  ABBREV_TAC `t = CARD {P | ec_curve(rational_field,&0,a,&0,b,c) P /\
                        ?n. ~(n = 0) /\
                            group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                      P n = NONE}` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&t <= &N:real` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_MESON_TAC[DIVIDES_LE];
    UNDISCH_TAC `abs(&N - &p - &1) <= &2 * sqrt(&p)` THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Example: y^2 = x^3 - x has good reduction at 3 with 4 points over F_3,    *)
(* so its rational torsion is exactly the 2-torsion.                         *)
(* ------------------------------------------------------------------------- *)

let EC_CURVE_X3_MINUS_X_MOD3 = prove
 (`ec_curve(integer_mod_ring 3,&0,&0,&0,&2,&0) =
   {NONE, SOME(&0,&0), SOME(&1,&0), SOME(&2,&0)}`,
  REWRITE_TAC[EXTENSION; FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; IN; ec_curve; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  SIMP_TAC[INTEGER_MOD_RING_CLAUSES; INTEGER_MOD_RING_POW; ARITH;
           IN_ELIM_THM] THEN
  REWRITE_TAC[INT_ARITH
   `&0:int <= x /\ x < &3 <=> x = &0 \/ x = &1 \/ x = &2`] THEN
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `p1:int = &0` THEN ASM_CASES_TAC `p1:int = &1` THEN
  ASM_CASES_TAC `p1:int = &2` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p2:int = &0` THEN ASM_CASES_TAC `p2:int = &1` THEN
  ASM_CASES_TAC `p2:int = &2` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let EC_X3_MINUS_X_TORSION = prove
 (`{P | ec_curve(rational_field,&0,&0,&0,--(&1),&0) P /\
        ?n. ~(n = 0) /\
            group_pow (ec_group(rational_field,&0,&0,&0,--(&1),&0)) P n =
            NONE} =
   {NONE, SOME(&0,&0), SOME(&1,&0), SOME(--(&1),&0)}`,
  SUBGOAL_THEN
   `prime 3 /\ rat_pint 3 (&0) /\ rat_pint 3 (--(&1)) /\ rat_pint 3 (&0) /\
    ~rat_pmult 3 1 (ec_disc(rational_field,&0,&0,&0,--(&1),&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CONV_RULE(RAND_CONV PRIME_CONV) (REFL `prime 3`)] THEN
    SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ] THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPECL [`3`; `&64:int`] RAT_PMULT_INT) THEN
    REWRITE_TAC[int_of_num_th; GSYM num_divides] THEN
    CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_TORSION_REDUCTION_DIVIDES) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_REDUCE_CURVE_GOOD) THEN
  SUBGOAL_THEN `rat_reduce 3 (&0) = &0 /\ rat_reduce 3 (--(&1)) = &2`
  (fun th -> REWRITE_TAC[th]) THENL
   [SIMP_TAC[RAT_REDUCE_0;
             CONV_RULE(RAND_CONV PRIME_CONV) (REFL `prime 3`)] THEN
    SUBGOAL_THEN `--(&1) = real_of_int(--(&1))` SUBST1_TAC THENL
     [REWRITE_TAC[int_neg_th; int_of_num_th]; ALL_TAC] THEN
    SIMP_TAC[RAT_REDUCE_INT; CONV_RULE(RAND_CONV PRIME_CONV)
             (REFL `prime 3`)] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_NONSINGULAR; ec_nonsingular;
               EC_CURVE_X3_MINUS_X_MOD3] THEN
  ABBREV_TAC
   `tors = {P | ec_curve(rational_field,&0,&0,&0,--(&1),&0) P /\
                ?n. ~(n = 0) /\
                    group_pow (ec_group(rational_field,&0,&0,&0,--(&1),&0))
                              P n = NONE}` THEN
  SUBGOAL_THEN
   `CARD {NONE, SOME(&0:int,&0:int), SOME(&1,&0), SOME(&2,&0)} = 4 /\
    FINITE {NONE, SOME(&0:real,&0:real), SOME(&1,&0), SOME(--(&1),&0)} /\
    CARD {NONE, SOME(&0:real,&0:real), SOME(&1,&0), SOME(--(&1),&0)} = 4`
  (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT; option_INJ;
                PAIR_EQ] THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [EXPAND_TAC "tors" THEN
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    MP_TAC(SPECL [`&0`; `&0`; `&0`; `--(&1)`; `&0`] EC_RATIONAL_GROUP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RATIONAL_NUM; RATIONAL_NEG_EQ] THEN
      REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
                  RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      STRIP_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    (MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
      [REWRITE_TAC[EC_CURVE_RATIONAL_SOME; ec_curve; RATIONAL_NUM;
                   RATIONAL_NEG_EQ] THEN
       CONV_TAC REAL_RAT_REDUCE_CONV;
       DISCH_TAC THEN EXISTS_TAC `2` THEN
       ASM_SIMP_TAC[ARITH_EQ; GROUP_POW_2; IN] THEN
       REWRITE_TAC[EC_ADD_EQ_NONE; ec_add; RATIONAL_FIELD_CLAUSES] THEN
       CONV_TAC REAL_RAT_REDUCE_CONV]);
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`{NONE, SOME(&0:real,&0:real), SOME(&1,&0), SOME(--(&1),&0)}`;
      `tors:(real#real)option->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`CARD(tors:(real#real)option->bool)`; `4`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecreduce_iface;;
type_invention_error := ellport_ecreduce_tie;;
