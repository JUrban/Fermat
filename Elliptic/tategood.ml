(* ========================================================================= *)
(* Tate's theorem: no elliptic curve over Q has good reduction at every      *)
(* prime (EC_BAD_REDUCTION_EXISTS), so every conductor exceeds 1             *)
(* (EC_CONDUCTOR_GT_1).                                                      *)
(*                                                                           *)
(* A global minimal model of a curve with good reduction everywhere would    *)
(* have integer coefficients and discriminant +-1, which                     *)
(* TATE_DISC_NOT_UNIT excludes. If 1728 Delta = c4^3 - c6^2 = +-1728, then   *)
(* a1 is odd (otherwise Delta = 5 mod 8), so b2 and c4 are odd. If 3 does    *)
(* not divide c4, the coprime factors of c4^3 - 12^3 D make                  *)
(* (c4 + 6 D)^2 + 108 a square, which forces c4 to be even. If 3 divides     *)
(* c4, then c4 = 3k and c6 = 27m with k^3 - 27 m^2 = 64 D, and the           *)
(* factorization of k^3 - 64 D leads to a 3-adic contradiction or to a       *)
(* square that is 7 (mod 8) (TATE_C4_C6).                                    *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/tate.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_tategood_iface = !the_interface;;
let ellport_tategood_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* c4^3 - c6^2 = +-1728 has no solution with b2 odd.                         *)
(* ------------------------------------------------------------------------- *)

let SCS_COPRIME_SQUARE = prove
 (`!a b c:int. coprime(a,b) /\ a * b = c pow 2 /\ &0 <= b
               ==> ?v. b = v pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`2`; `a:int`; `b:int`; `c:int`] INT_COPRIME_POW_ABS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` (X_CHOOSE_THEN `s:int`
    (MP_TAC o CONJUNCT2))) THEN
  ASM_SIMP_TAC[INT_ARITH `&0:int <= x ==> abs x = x`] THEN MESON_TAC[]);;

(* Proves !r. &0 <= r /\ r < &n ==> P r for a numeral n by evaluating all    *)
(* cases; P r may be !d. d = &1 \/ d = -- &1 ==> Q r d.                      *)

let SCS_ENUM_TAC =
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LT] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  CONV_TAC INT_REDUCE_CONV;;

let SCS_SQUARE_MOD8 = prove
 (`!v:int. (v pow 2) rem &8 = &0 \/ (v pow 2) rem &8 = &1 \/
           (v pow 2) rem &8 = &4`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!r:int. &0 <= r /\ r < &8
            ==> (r pow 2) rem &8 = &0 \/ (r pow 2) rem &8 = &1 \/
                (r pow 2) rem &8 = &4`
   (MP_TAC o SPEC `v rem &8`)
  THENL [SCS_ENUM_TAC; ALL_TAC] THEN
  SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_ARITH `~(&8:int = &0)`;
           INT_ARITH `&0:int < &8`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let SCS_C1_MOD8 = prove
 (`!z d:int.
        d = &1 \/ d = -- &1
        ==> ((&6 * z + &1) pow 2 + &12 * d * (&6 * z + &1) + &144) rem &8 =
            &5`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!r:int. &0 <= r /\ r < &8
            ==> !d:int. d = &1 \/ d = -- &1
                ==> ((&6 * r + &1) pow 2 + &12 * d * (&6 * r + &1) + &144)
                    rem &8 = &5`
   (MP_TAC o SPEC `z rem &8`)
  THENL [SCS_ENUM_TAC; ALL_TAC] THEN
  SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_ARITH `~(&8:int = &0)`;
           INT_ARITH `&0:int < &8`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let SCS_C2_MOD8 = prove
 (`!w d:int.
        d = &1 \/ d = -- &1
        ==> (&27 * (&2 * w + &1) pow 2 + &36 * d * (&2 * w + &1) + &16)
            rem &8 = &7`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!r:int. &0 <= r /\ r < &8
            ==> !d:int. d = &1 \/ d = -- &1
                ==> (&27 * (&2 * r + &1) pow 2 + &36 * d * (&2 * r + &1) +
                     &16) rem &8 = &7`
   (MP_TAC o SPEC `w rem &8`)
  THENL [SCS_ENUM_TAC; ALL_TAC] THEN
  SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_ARITH `~(&8:int = &0)`;
           INT_ARITH `&0:int < &8`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let SCS_C2_MOD9 = prove
 (`!k d:int.
        d = &1 \/ d = -- &1
        ==> ~(&9 divides k pow 2 + &4 * d * k + &16)`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  SUBGOAL_THEN
   `!r:int. &0 <= r /\ r < &9
            ==> !d:int. d = &1 \/ d = -- &1
                ==> ~((r pow 2 + &4 * d * r + &16) rem &9 = &0)`
   (MP_TAC o SPEC `k rem &9`)
  THENL [SCS_ENUM_TAC; ALL_TAC] THEN
  SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_ARITH `~(&9:int = &0)`;
           INT_ARITH `&0:int < &9`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let SCS_CASE1 = prove
 (`!z c d:int.
        (d = &1 \/ d = -- &1) /\
        (&6 * z + &1) pow 3 - c pow 2 = &1728 * d
        ==> F`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `(d:int) pow 2 = &1` ASSUME_TAC THENL
   [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`&6 * z + &1 - &12 * d:int`;
                `(&6 * z + &1) pow 2 + &12 * d * (&6 * z + &1) + &144:int`;
                `c:int`] SCS_COPRIME_SQUARE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(&6 * z + &1) pow 2 + &12 * d * (&6 * z + &1) + &144:int =
        (&6 * z + &1 - &12 * d) * (&6 * z + &1 + &24 * d) + &432`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(d:int) pow 2 = &1` THEN CONV_TAC INT_RING;
        MATCH_MP_TAC(INTEGER_RULE
         `!a b n:int. coprime(a,n) ==> coprime(a,a * b + n)`)] THEN
      SUBGOAL_THEN `&6 * z + &1 - &12 * d:int = &6 * (z - &2 * d) + &1`
      SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`&6:int`; `z - &2 * d:int`]
       (INTEGER_RULE `!p w:int. coprime(p * w + &1,p)`)) THEN
      DISCH_THEN(MP_TAC o SPEC `4` o MATCH_MP INT_COPRIME_POW) THEN
      REWRITE_TAC[INT_ARITH `(&6:int) pow 4 = &432 * &3`] THEN
      SIMP_TAC[INT_COPRIME_RMUL];
      UNDISCH_TAC `(&6 * z + &1) pow 3 - c pow 2 = &1728 * (d:int)` THEN
      UNDISCH_TAC `(d:int) pow 2 = &1` THEN CONV_TAC INT_RING;
      SUBGOAL_THEN
       `(&6 * z + &1) pow 2 + &12 * d * (&6 * z + &1) + &144:int =
        (&6 * z + &1 + &6 * d) pow 2 + &108`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(d:int) pow 2 = &1` THEN CONV_TAC INT_RING;
        MP_TAC(SPEC `&6 * z + &1 + &6 * d:int` INT_LE_POW_2) THEN
        INT_ARITH_TAC]];
    DISCH_THEN(X_CHOOSE_THEN `v:int` (fun th ->
      MP_TAC(SPEC `v:int` SCS_SQUARE_MOD8) THEN
      MP_TAC(SPECL [`z:int`; `d:int`] SCS_C1_MOD8) THEN
      ASM_REWRITE_TAC[th])) THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV]);;

let SCS_CASE2 = prove
 (`!y m d:int.
        (d = &1 \/ d = -- &1) /\
        (&2 * y + &1) pow 3 - &27 * m pow 2 = &64 * d
        ==> F`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `(d:int) pow 2 = &1` (LABEL_TAC "d2") THENL
   [FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC `k = &2 * (y:int) + &1` THEN DISCH_THEN(LABEL_TAC "eq") THEN
  SUBGOAL_THEN
   `(k - &4 * d) * (k pow 2 + &4 * d * k + &16) = &27 * (m:int) pow 2`
  (LABEL_TAC "fac") THENL
   [REMOVE_THEN "eq" MP_TAC THEN USE_THEN "d2" MP_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 divides (k - &4 * d:int)` MP_TAC THENL
   [MP_TAC(SPECL [`k:int`; `d:int`] SCS_C2_MOD9) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN DISCH_TAC THEN
    MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `&27:int` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
      MATCH_MP_TAC INT_COPRIME_DIVPROD THEN
      EXISTS_TAC `k - &4 * d:int` THEN CONJ_TAC THENL
       [USE_THEN "fac" SUBST1_TAC THEN REWRITE_TAC[int_divides] THEN
        EXISTS_TAC `(m:int) pow 2` THEN REFL_TAC;
        SUBST1_TAC(SYM(INT_REDUCE_CONV `(&3:int) pow 3`)) THEN
        REWRITE_TAC[INT_COPRIME_LPOW] THEN DISJ1_TAC THEN
        MP_TAC(SPECL [`&3:int`; `k - &4 * d:int`] INT_PRIME_COPRIME_EQ) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[INT_PRIME] THEN CONV_TAC PRIME_CONV;
          ASM_REWRITE_TAC[]]]];
    DISCH_THEN(X_CHOOSE_THEN `j:int` (LABEL_TAC "j") o
               REWRITE_RULE[int_divides])] THEN
  SUBGOAL_THEN
   `(&3 * j pow 2 + &12 * d * j + &16) * j = &3 * (m:int) pow 2`
  (LABEL_TAC "jeq") THENL
   [USE_THEN "fac" MP_TAC THEN USE_THEN "j" MP_TAC THEN
    USE_THEN "d2" MP_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 divides (j:int)` MP_TAC THENL
   [MATCH_MP_TAC INT_COPRIME_DIVPROD THEN
    EXISTS_TAC `&3 * j pow 2 + &12 * d * j + &16:int` THEN CONJ_TAC THENL
     [USE_THEN "jeq" SUBST1_TAC THEN REWRITE_TAC[int_divides] THEN
      EXISTS_TAC `(m:int) pow 2` THEN REFL_TAC;
      SUBGOAL_THEN
       `&3 * j pow 2 + &12 * d * j + &16 =
        &3 * (j pow 2 + &4 * d * j + &5) + &1:int`
      SUBST1_TAC THENL
       [CONV_TAC INT_RING;
        MATCH_ACCEPT_TAC(INTEGER_RULE `!p w:int. coprime(p,p * w + &1)`)]];
    DISCH_THEN(X_CHOOSE_THEN `i:int` (LABEL_TAC "i") o
               REWRITE_RULE[int_divides])] THEN
  SUBGOAL_THEN `i * (&27 * i pow 2 + &36 * d * i + &16) = (m:int) pow 2`
  (LABEL_TAC "ieq") THENL
   [USE_THEN "jeq" MP_TAC THEN USE_THEN "i" SUBST1_TAC THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * (y - &2 * d - &4 * i) + &1 = i:int` (LABEL_TAC "odd")
  THENL
   [USE_THEN "j" MP_TAC THEN USE_THEN "i" MP_TAC THEN
    EXPAND_TAC "k" THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`i:int`; `&27 * i pow 2 + &36 * d * i + &16:int`; `m:int`]
    SCS_COPRIME_SQUARE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `&27 * i pow 2 + &36 * d * i + &16 = i * (&27 * i + &36 * d) + &16:int`
      SUBST1_TAC THENL [CONV_TAC INT_RING; ALL_TAC] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!a b n:int. coprime(a,n) ==> coprime(a,a * b + n)`) THEN
      MP_TAC(SPECL [`&2:int`; `y - &2 * d - &4 * i:int`]
       (INTEGER_RULE `!p w:int. coprime(p * w + &1,p)`)) THEN
      USE_THEN "odd" SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o SPEC `4` o MATCH_MP INT_COPRIME_POW) THEN
      CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
      USE_THEN "ieq" ACCEPT_TAC;
      SUBGOAL_THEN
       `&27 * i pow 2 + &36 * d * i + &16 =
        &3 * (&3 * i + &2 * d) pow 2 + &4:int`
      SUBST1_TAC THENL
       [USE_THEN "d2" MP_TAC THEN CONV_TAC INT_RING; ALL_TAC] THEN
      MP_TAC(SPEC `&3 * i + &2 * d:int` INT_LE_POW_2) THEN INT_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `v:int` (fun th ->
      MP_TAC(SPEC `v:int` SCS_SQUARE_MOD8) THEN
      MP_TAC(SPECL [`y - &2 * d - &4 * i:int`; `d:int`] SCS_C2_MOD8) THEN
      ASM_REWRITE_TAC[th])) THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV]);;

(* Case split on b2 mod 6: b2 = 6 q + 1 or 6 q + 5 gives c4 = 6 z + 1, and   *)
(* b2 = 6 q + 3 = 3 t gives c4 = 3 (2 y + 1) and c6 = 27 m.                 *)

let SCS_MAIN = prove
 (`!b2 b4 b6 d:int.
        ~(&2 divides b2) /\ (d = &1 \/ d = -- &1)
        ==> ~((b2 pow 2 - &24 * b4) pow 3 -
              (--(b2 pow 3) + &36 * b2 * b4 - &216 * b6) pow 2 = &1728 * d)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`b2:int`; `&6:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_ARITH `~(&6:int = &0)`; INT_ABS_NUM] THEN
  SPEC_TAC(`b2 rem &6`,`r:int`) THEN SPEC_TAC(`b2 div &6`,`q:int`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  SPEC_TAC(`r:int`,`r:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS; INT_OF_NUM_LT] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_MUL] THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN
  CONV_TAC INT_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  REPEAT DISCH_TAC THENL
   [MATCH_MP_TAC SCS_CASE1 THEN
    MAP_EVERY EXISTS_TAC
     [`&6 * q pow 2 + &2 * q - &4 * b4:int`;
      `--((&6 * q + &1) pow 3) + &36 * (&6 * q + &1) * b4 - &216 * b6:int`;
      `d:int`];
    MATCH_MP_TAC SCS_CASE2 THEN
    MAP_EVERY EXISTS_TAC
     [`&6 * q pow 2 + &6 * q + &1 - &4 * b4:int`;
      `--((&2 * q + &1) pow 3) + &4 * (&2 * q + &1) * b4 - &8 * b6:int`;
      `d:int`];
    MATCH_MP_TAC SCS_CASE1 THEN
    MAP_EVERY EXISTS_TAC
     [`&6 * q pow 2 + &10 * q + &4 - &4 * b4:int`;
      `--((&6 * q + &5) pow 3) + &36 * (&6 * q + &5) * b4 - &216 * b6:int`;
      `d:int`]] THEN
  ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING);;

let TATE_C4_C6 = prove
 (`!b2 b4 b6:int.
        ~(&2 divides b2)
        ==> ~((b2 pow 2 - &24 * b4) pow 3 -
              (--(b2 pow 3) + &36 * b2 * b4 - &216 * b6) pow 2 = &1728) /\
            ~((b2 pow 2 - &24 * b4) pow 3 -
              (--(b2 pow 3) + &36 * b2 * b4 - &216 * b6) pow 2 = --(&1728))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`b2:int`; `b4:int`; `b6:int`; `&1:int`] SCS_MAIN);
    MP_TAC(SPECL [`b2:int`; `b4:int`; `b6:int`; `-- &1:int`] SCS_MAIN)] THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_RNEG]);;

(* ------------------------------------------------------------------------- *)
(* No integral Weierstrass equation has discriminant +-1.                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* No Weierstrass equation over Q with integer coefficients has              *)
(* discriminant +-1.                                                         *)
(* ------------------------------------------------------------------------- *)

let SDU_PARITY = prove
 (`!x:int. ?k. x = &2 * k \/ x = &2 * k + &1`,
  GEN_TAC THEN EXISTS_TAC `x div &2` THEN
  MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION_SIMP) THEN
  MP_TAC(SPEC `x:int` INT_REM_2_CASES) THEN INT_ARITH_TAC);;

let SDU_UNIT_CASES = prove
 (`!D:int. (?N. D = &2 * N \/ D = &8 * N + &5)
           ==> ~(D = &1) /\ ~(D = -- &1)`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `N:int` MP_TAC) THEN
  MP_TAC(INT_ARITH `N:int <= -- &1 \/ N = &0 \/ &1 <= N`) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The discriminant over the integers. If a1 is even then Delta is even or   *)
(* 5 mod 8; if a1 is odd then b2 is odd and 1728 Delta = c4^3 - c6^2 is      *)
(* excluded by TATE_C4_C6.                                                   *)
(* ------------------------------------------------------------------------- *)

let SDU_DISC_INT = prove
 (`!x1 x2 x3 x4 x6:int.
        ~(&9 * (x1 pow 2 + &4 * x2) * (&2 * x4 + x1 * x3) *
          (x3 pow 2 + &4 * x6) -
          ((x1 pow 2 + &4 * x2) pow 2 *
           ((x1 pow 2 * x6 + &4 * x2 * x6 + x2 * x3 pow 2 - x1 * x3 * x4) -
            x4 pow 2) +
           &8 * (&2 * x4 + x1 * x3) pow 3 +
           &27 * (x3 pow 2 + &4 * x6) pow 2) = &1) /\
        ~(&9 * (x1 pow 2 + &4 * x2) * (&2 * x4 + x1 * x3) *
          (x3 pow 2 + &4 * x6) -
          ((x1 pow 2 + &4 * x2) pow 2 *
           ((x1 pow 2 * x6 + &4 * x2 * x6 + x2 * x3 pow 2 - x1 * x3 * x4) -
            x4 pow 2) +
           &8 * (&2 * x4 + x1 * x3) pow 3 +
           &27 * (x3 pow 2 + &4 * x6) pow 2) = -- &1)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `(&2:int) divides x1` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:int` SUBST1_TAC o
      REWRITE_RULE[int_divides]) THEN
    X_CHOOSE_THEN `s:int` (DISJ_CASES_THEN SUBST1_TAC)
      (SPEC `x3:int` SDU_PARITY) THEN
    MATCH_MP_TAC SDU_UNIT_CASES THENL
     [EXISTS_TAC
       `(&36:int) * (k pow 2 + x2) * (x4 + &2 * k * s) *
        (&4 * (s pow 2 + x6)) -
        &8 * (k pow 2 + x2) pow 2 *
        (&4 * k pow 2 * x6 + &4 * x2 * x6 + &4 * x2 * s pow 2 -
         &4 * k * s * x4 - x4 pow 2) -
        &32 * (x4 + &2 * k * s) pow 3 - &216 * (s pow 2 + x6) pow 2` THEN
      DISJ1_TAC THEN CONV_TAC INT_RING;
      EXISTS_TAC
       `(&9:int) * (k pow 2 + x2) * (x4 + k * (&2 * s + &1)) *
        (&4 * (s pow 2 + s + x6) + &1) -
        &2 * (k pow 2 + x2) pow 2 *
        (&4 * k pow 2 * x6 + &4 * x2 * x6 + x2 * (&2 * s + &1) pow 2 -
         &2 * k * (&2 * s + &1) * x4 - x4 pow 2) -
        &8 * (x4 + k * (&2 * s + &1)) pow 3 -
        &54 * (s pow 2 + s + x6) pow 2 - &27 * (s pow 2 + s + x6) - &4` THEN
      DISJ2_TAC THEN CONV_TAC INT_RING];
    MP_TAC(SPECL [`x1 pow 2 + &4 * x2:int`; `&2 * x4 + x1 * x3:int`;
                  `x3 pow 2 + &4 * x6:int`] TATE_C4_C6) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INT_2_DIVIDES_ADD; INT_2_DIVIDES_POW;
                      INT_2_DIVIDES_MUL; ARITH_EQ] THEN
      REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV;
      MATCH_MP_TAC(INT_ARITH
       `!D X:int. &1728 * D = X
                  ==> ~(X = &1728) /\ ~(X = -- &1728)
                      ==> ~(D = &1) /\ ~(D = -- &1)`) THEN
      CONV_TAC INT_RING]]);;

let TATE_DISC_NOT_UNIT = prove
 (`!a1 a2 a3 a4 a6.
        integer a1 /\ integer a2 /\ integer a3 /\ integer a4 /\ integer a6
        ==> ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &1) /\
            ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = --(&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_AS_REAL_OF_INT] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (CHOOSE_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN REWRITE_TAC[SDU_DISC_INT]);;

(* ------------------------------------------------------------------------- *)
(* Bad reduction somewhere; the conductor exceeds 1.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Tate's theorem: every elliptic curve over Q has bad reduction at some     *)
(* prime. A global minimal model is p-minimal at every prime, so good        *)
(* reduction everywhere would make its discriminant an integer with no       *)
(* prime factor, i.e. +-1, which TATE_DISC_NOT_UNIT excludes. Hence the      *)
(* conductor is > 1.                                                         *)
(* ------------------------------------------------------------------------- *)

let SBR_INTEGER_PRIME_FREE = prove
 (`!x. integer x /\ (!p. prime p ==> ~rat_pmult p 1 x)
       ==> x = &1 \/ x = -- &1`,
  GEN_TAC THEN REWRITE_TAC[integer] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) ASSUME_TAC) THEN
  ASM_CASES_TAC `m = 1` THENL
   [UNDISCH_TAC `abs x = &m` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `m:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q:num` SUBST_ALL_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  SUBGOAL_THEN `x = &p * &q \/ x = --(&p * &q)` MP_TAC THENL
   [UNDISCH_TAC `abs x = &(p * q)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
   [ALL_TAC; MATCH_MP_TAC RAT_PMULT_NEG] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `1 = 0 + 1`] THEN
  ASM_SIMP_TAC[RAT_PMULT_P_MUL_EQ; RAT_PMULT_NUM]);;

let EC_BAD_REDUCTION_EXISTS = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> ?p. prime p /\ ~ec_good_at p (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_GLOBAL_MINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_GLOBAL_MINIMAL_INTEGER) THEN
  MP_TAC(SPECL [`b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    TATE_DISC_NOT_UNIT) THEN
  ASM_REWRITE_TAC[GSYM DE_MORGAN_THM] THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  DISCH_TAC THEN MATCH_MP_TAC SBR_INTEGER_PRIME_FREE THEN
  ASM_SIMP_TAC[GMIN_INTEGER_DISC] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_PMINIMAL_REDUCTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_global_minimal (b1,b2,b3,b4,b6)` THEN
    REWRITE_TAC[ec_global_minimal] THEN ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[ec_good_reduction]]);;

let EC_CONDUCTOR_GT_1 = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> 1 < ec_conductor (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_BAD_REDUCTION_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_BAD_PRIMES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ec_conductor] THEN
  MP_TAC(ISPECL [`\p. p EXP ec_conductor_exponent p (a1,a2,a3,a4,a6)`;
                 `{p | prime p /\ ~ec_good_at p (a1,a2,a3,a4,a6)}`; `q:num`]
     NPRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  BETA_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `2 * 1 <= (x:num) ==> 1 < x`) THEN
  MATCH_MP_TAC LE_MULT2 THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                  `a6:real`] EC_CONDUCTOR_EXPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ec_conductor_exponent q (a1,a2,a3,a4,a6)`,`n:num`) THEN
    INDUCT_TAC THEN REWRITE_TAC[EXP; NOT_SUC] THEN
    MATCH_MP_TAC(ARITH_RULE `2 * 1 <= (x:num) ==> 2 <= x`) THEN
    MATCH_MP_TAC LE_MULT2 THEN
    ASM_SIMP_TAC[PRIME_GE_2; ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`;
                 EXP_EQ_0; PRIME_IMP_NZ];
    REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> 0 < n`] THEN
    MATCH_MP_TAC NPRODUCT_POS_LT THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; IN_ELIM_THM] THEN
    SIMP_TAC[LT_NZ; EXP_EQ_0; PRIME_IMP_NZ]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_tategood_iface;;
type_invention_error := ellport_tategood_tie;;
