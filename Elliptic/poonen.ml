(* ========================================================================= *)
(* Poonen's theorem for F = Q (B. Poonen, Using elliptic curves of rank one  *)
(* towards the undecidability of Hilbert's Tenth Problem over rings of       *)
(* algebraic integers, ANTS-V, LNCS 2369 (2002), Theorem 1): if E is the     *)
(* curve y^2 = x^3 + a x^2 + b x + c with integers a, b, c and Delta <> 0, k *)
(* is a number field, E(k) is finitely generated and E(Q) and E(k) both have *)
(* rank 1, then Z is a diophantine subset of the ring of integers O_k        *)
(* (POONEN_INTEGERS_DIOPHANTINE). By Mordell-Weil over number fields         *)
(* (MORDELL_WEIL_NUMBER_FIELD of nfmw.ml) the hypothesis that E(k) is        *)
(* finitely generated can be dropped (POONEN_RANK_ONE_DIOPHANTINE).          *)
(*                                                                           *)
(* The argument is modified so as to avoid Poonen's Lemma 8 (growth of       *)
(* denominators, via Siegel-Roth) and the finiteness of E(K_p)/E_0(K_p).     *)
(* With r E(k) contained in the multiples of a point P of infinite order of  *)
(* E(Q) (EC_RANK_ONE_MULTIPLE), let S be the set of mu in O_k for which      *)
(* there are points Q0, Q, Q' of E(k) whose r-fold multiples, given by       *)
(* chains of chord and tangent steps, have x-coordinates t0, t, t' with      *)
(* den(1/g) | den(t0), (mu + 1)...(mu + n) <> 0 and                          *)
(* den(n!/((mu + 1)...(mu + n))) | den(t0), den(t0^(2n+1)) | den(t),         *)
(* den(t) | den(t'), and (t/t' - mu)^2 = 0 or den(t) | den(1/(t/t' - mu)^2), *)
(* where n = [k:Q] and g is a suitable integer prime to the discriminant.    *)
(*                                                                           *)
(* Soundness (POONEN_SOUND_RATIONAL): all three points are rational          *)
(* multiples of P. Their denominators e0, e, e' satisfy g | e0^2,            *)
(* e0^(2n+1) | e and e | e', the formal group gives x/x' = w mod e^2 for an  *)
(* integer w (EC_XRATIO_GENERAL), hence e | mu - w in O_k, and the mu + j    *)
(* divide n! e0^2; so mu is an integer by NF_NORM_SMALL_INTEGER.             *)
(*                                                                           *)
(* Completeness (POONEN_FM_COMPLETE): for mu = m^2 with D n! | m, multiples  *)
(* of r P with denominators divisible by g and by the bad part U of          *)
(* (mu + 1)...(mu + n) (PRODUCT_SHIFT_SQUARE_BAD_PART, reduction at good     *)
(* primes), raised to the power 2n+1 (EC_DENOM_POWER_MULTIPLE), and          *)
(* x(Q)/x(mQ) = m^2 mod den(Q)^2 (EC_XRATIO_SQUARE) give the witnesses.      *)
(*                                                                           *)
(* S is defined by a formula (poonen_fm) and is diophantine                  *)
(* (PSEM_DIOPHANTINE); it lies in Z and contains the squares of all          *)
(* multiples of B = D n!. Then x is an integer iff B^2 x^2 and B^2 (x + 1)^2 *)
(* are in S.                                                                 *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/ecrank.ml";;
needs "Elliptic/edsval.ml";;
needs "Elliptic/ecreduce.ml";;
needs "Elliptic/ecweil.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_poonen_iface = !the_interface;;
let ellport_poonen_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Denominators and the formal group over Q.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Rationals q with p^(2 v_p(e)) | q at every prime p | e have the form      *)
(* e^2 r / s with s prime to e.                                              *)
(* ------------------------------------------------------------------------- *)

let RAT_PMULT_INT_DIVIDES = prove
 (`!p k z. prime p /\ (&p pow k) divides z
           ==> rat_pmult p k (real_of_int z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:int` SUBST1_TAC)) THEN
  REWRITE_TAC[rat_pmult; int_mul_th; int_pow_th; int_of_num_th] THEN
  SUBGOAL_THEN `~((&p:real) pow k = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[REAL_FIELD `~(q = &0) ==> (q * u) / q = u`] THEN
  MATCH_MP_TAC RAT_PINT_INT THEN ASM_MESON_TAC[PRIME_1]);;

let RAT_PMULT_LOWEST_DIVIDES = prove
 (`!p k m n.
        prime p /\ coprime(m,n) /\ ~(n = &0) /\
        rat_pmult p k (real_of_int m / real_of_int n)
        ==> (&p pow k) divides m /\ ~(&p divides n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(SPECL [`p:num`; `m:int`; `n:int`] RAT_PINT_LOWEST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RAT_PMULT_0] THEN MATCH_MP_TAC RAT_PMULT_MONO THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[LE_0]] THEN
  UNDISCH_TAC `rat_pmult p k (real_of_int m / real_of_int n)` THEN
  REWRITE_TAC[rat_pmult; rat_pint; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(v:int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `v * m = u * n * (&p:int) pow k` ASSUME_TAC THENL
   [REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_of_num_th] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    SUBGOAL_THEN
     `~(real_of_int n = &0) /\ ~(real_of_int v = &0) /\
      ~((&p:real) pow k = &0)`
    MP_TAC THENL
     [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_0; int_of_num_th; REAL_OF_NUM_EQ] THEN
      ASM_MESON_TAC[PRIME_0];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC INT_COPRIME_DIVPROD THEN EXISTS_TAC `v:int` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_COPRIME_LPOW; INT_PRIME_COPRIME_EQ; INT_PRIME]]);;

let RAT_PMULT_DENOM_SQUARE = prove
 (`!e q. rational q /\ ~(e = 0) /\
         (!p. prime p /\ p divides e ==> rat_pmult p (2 * index p e) q)
         ==> ?r s. coprime(s,&e) /\
                   q = real_of_int(&e pow 2 * r) / real_of_int s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RAT_HEIGHT_LOWEST_TERMS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `v:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!p. prime p /\ p divides e
        ==> (&p:int) pow (2 * index p e) divides u /\ ~(&p divides v)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC RAT_PMULT_LOWEST_DIVIDES THEN
    ASM_SIMP_TAC[INT_LT_IMP_NE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&e:int) pow 2 divides u` MP_TAC THENL
   [SUBGOAL_THEN `?U. abs(u:int) = &U` (X_CHOOSE_TAC `U:num`) THENL
     [EXISTS_TAC `num_of_int(abs u)` THEN
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_POW; GSYM num_divides] THEN
    REWRITE_TAC[DIVIDES_INDEX] THEN
    ASM_CASES_TAC `U = 0` THEN ASM_REWRITE_TAC[EXP_EQ_0] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[INDEX_EXP] THEN
    ASM_CASES_TAC `p divides e` THENL
     [ALL_TAC; ASM_SIMP_TAC[INDEX_ZERO; MULT_CLAUSES; LE_0]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_POW; GSYM num_divides] THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ASM_REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX]];
    ALL_TAC] THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int` SUBST_ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC [`r:int`; `v:int`] THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `?V. (v:int) = &V` (X_CHOOSE_THEN `V:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `num_of_int v` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM num_coprime; COPRIME_PRIME_EQ] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
  ASM_REWRITE_TAC[GSYM num_divides]);;

(* ------------------------------------------------------------------------- *)
(* Denominators of multiples. Reduction mod a prime p of good reduction      *)
(* sends P to an element of finite order o of E~(F_p), so p | B_o; then      *)
(* EC_DENOM_INDEX_MUL raises the power of p.                                 *)
(* ------------------------------------------------------------------------- *)

let EC_DENOM_PRIME_MULTIPLE = prove
 (`!p a b c P.
        prime p /\ integer a /\ integer b /\ integer c /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c)) /\
        ec_curve(rational_field,&0,a,&0,b,c) P
        ==> ?n. ~(n = 0) /\
                p divides
                ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                   P n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p a /\ rat_pint p b /\ rat_pint p c`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RAT_PINT_INTEGER_IMP]; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`]
    EC_REDUCE_CURVE_GOOD) THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`]
    EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,a,&0,b,c)` THEN
  ABBREV_TAC `H = ec_group(integer_mod_ring p,&0,rat_reduce p a,&0,
                           rat_reduce p b,rat_reduce p c)` THEN
  STRIP_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier(H:((int#int)option)group))`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC EC_GROUP_FINITE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:(real#real)option) IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_reduce p P IN group_carrier(H:((int#int)option)group)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,H) (ec_reduce p)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `group_element_order H (ec_reduce p P:(int#int)option)` THEN
  ASM_SIMP_TAC[FINITE_GROUP_ELEMENT_ORDER_NONZERO] THEN
  ABBREV_TAC `n0 = group_element_order H (ec_reduce p P:(int#int)option)` THEN
  SUBGOAL_THEN
   `ec_curve(rational_field,&0,a,&0,b,c)
     (group_pow (G:((real#real)option)group) P n0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:((real#real)option)group`; `P:(real#real)option`;
                   `n0:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `1`; `a:real`; `b:real`; `c:real`;
                `group_pow (G:((real#real)option)group) P n0`]
    EC_DENOM_PFILT) THEN
  ASM_REWRITE_TAC[LE_REFL; EXP_1] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`;
                `group_pow (G:((real#real)option)group) P n0`]
    EC_REDUCE_EQ_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:((real#real)option)group`; `H:((int#int)option)group`;
                 `ec_reduce p`] GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
   [`P:(real#real)option`; `n0:num`]) THEN
  REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "n0" THEN ASM_SIMP_TAC[GROUP_POW_ELEMENT_ORDER]);;

let EC_DENOM_PRIMEPOW_MULTIPLE = prove
 (`!p k a b c P.
        prime p /\ integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c)) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n =
                   NONE))
        ==> ?n. ~(n = 0) /\
                p EXP k divides
                ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                   P n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `P:(real#real)option`]
    EC_DENOM_PRIME_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,a,&0,b,c)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ~(j = 0)
        ==> ~(ec_denom(group_pow (G:((real#real)option)group) P j) = 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`;
                  `group_pow (G:((real#real)option)group) P j`]
      EC_DENOM_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:((real#real)option)group`; `P:(real#real)option`;
                     `j:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[IN];
      DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1) /\ index p p = 1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INDEX_REFL] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `n0 * p EXP k` THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `P:(real#real)option`;
                `n0:num`; `p EXP k`] EC_DENOM_INDEX_MUL) THEN
  ASM_SIMP_TAC[EXP_EQ_0] THEN DISCH_TAC THEN
  REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX] THEN
  ASM_SIMP_TAC[INDEX_EXP] THEN ARITH_TAC);;

let EC_DENOM_MULTIPLE_EXISTS = prove
 (`!a b c P N.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n =
                   NONE)) /\
        ~(N = 0) /\
        (!p. prime p /\ p divides N
             ==> ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c)))
        ==> ?n. ~(n = 0) /\
                N divides
                ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                   P n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `!p. prime p /\ p divides N
        ==> ~rat_pmult p 1 (ec_disc(rational_field,&0,a,&0,b,c))` THEN
  UNDISCH_TAC `~(N = 0)` THEN SPEC_TAC(`N:num`,`N:num`) THEN
  MATCH_MP_TAC INDUCT_COPRIME_ALT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `~(u = 0) /\ ~(v = 0)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `~(v = 0)`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `~(u = 0)`)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (free_in `u * v:num` o concl)) THEN
      ASM_SIMP_TAC[DIVIDES_RMUL];
      DISCH_THEN(X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC)] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (free_in `u * v:num` o concl)) THEN
      ASM_SIMP_TAC[DIVIDES_LMUL];
      DISCH_THEN(X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `n1 * n2:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!u v n1 n2 n:num.
        coprime(u,v) /\ u divides n1 /\ v divides n2 /\
        n1 divides n /\ n2 divides n
        ==> u * v divides n`) THEN
    MAP_EVERY EXISTS_TAC
     [`ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n1)`;
      `ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n2)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC EC_DENOM_DIVIDES THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUMBER_RULE;
    MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN REPEAT DISCH_TAC THEN
    ASM_CASES_TAC `k = 0` THENL
     [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[EXP; DIVIDES_1; ARITH_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC EC_DENOM_PRIMEPOW_MULTIPLE THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DIVIDES_REXP; DIVIDES_REFL]]);;

let EC_DENOM_POWER_MULTIPLE = prove
 (`!a b c P n K.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n =
                   NONE)) /\
        ~(n = 0) /\ 1 <= K
        ==> ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n)
            EXP K divides
            ec_denom(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P
                     (n * ec_denom(group_pow
                                    (ec_group(rational_field,&0,a,&0,b,c))
                                    P n) EXP (K - 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,a,&0,b,c)` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. ~(j = 0)
        ==> ~(ec_denom(group_pow (G:((real#real)option)group) P j) = 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `c:real`;
                  `group_pow (G:((real#real)option)group) P j`]
      EC_DENOM_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:((real#real)option)group`; `P:(real#real)option`;
                     `j:num`] GROUP_POW) THEN
      ASM_REWRITE_TAC[IN];
      DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `e0 = ec_denom(group_pow (G:((real#real)option)group) P n)` THEN
  SUBGOAL_THEN `~(e0 = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "e0" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_denom(group_pow (G:((real#real)option)group) P
                         (n * e0 EXP (K - 1))) = 0)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[DIVIDES_INDEX; EXP_EQ_0] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[INDEX_EXP] THEN
  ASM_CASES_TAC `p divides e0` THENL
   [ALL_TAC; ASM_SIMP_TAC[INDEX_ZERO; MULT_CLAUSES; LE_0]] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `P:(real#real)option`;
                `n:num`; `e0 EXP (K - 1)`] EC_DENOM_INDEX_MUL) THEN
  ASM_REWRITE_TAC[EXP_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INDEX_EXP] THEN
  SUBGOAL_THEN `K = (K - 1) + 1`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES]] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The x-ratio congruences. If Q = (x,y) is at exact level nu at p and       *)
(* mQ = (x',y'), then x / x' = m^2 mod p^(2 nu); with e = ec_denom Q this    *)
(* holds at every p | e for nu = v_p(e).                                     *)
(* ------------------------------------------------------------------------- *)

let EC_XRATIO_PRIME = prove
 (`!p nu a b c x y m x' y'.
        prime p /\ 1 <= nu /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\
        ec_pfilt p nu (SOME(x,y)) /\ ~rat_pmult p (nu + 1) (x / y) /\
        group_pow (ec_group(rational_field,&0,a,&0,b,c)) (SOME(x,y)) m =
        SOME(x',y')
        ==> ~(x = &0) /\ ~(x' = &0) /\
            rat_pmult p (2 * nu) (x / x' - &(m EXP 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`] EC_PFILT_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `SOME(x:real,y:real)`; `m:num`] EC_PFILT_MUL) THEN
  ASM_REWRITE_TAC[ec_tcoord; EC_PFILT_PMULT] THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_pfilt p nu (SOME(x:real,y:real))` THEN
  REWRITE_TAC[EC_PFILT_PMULT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x':real`; `y':real`]
    EC_TS_CURVE) THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_TS_CURVE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `x = (x / y) / inv y /\ x' = (x' / y') / inv y'`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `~(y = &0)`; UNDISCH_TAC `~(y' = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(inv y = &0) /\ ~(inv y' = &0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_INV_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `t1 = x / y` THEN ABBREV_TAC `s1 = inv y` THEN
  ABBREV_TAC `t2 = x' / y'` THEN ABBREV_TAC `s2 = inv y'` THEN
  MP_TAC(RAT_PMULT_RULE `nu:num` (ASSUME `prime p`)
     [ASSUME `rat_pmult p nu t1`; ASSUME `rat_pmult p (3 * nu) s1`;
      ASSUME `rat_pint p a`; ASSUME `rat_pint p b`; ASSUME `rat_pint p c`]
     `--(a * t1 pow 2 + b * t1 * s1 + c * s1 pow 2)`) THEN
  MP_TAC(RAT_PMULT_RULE `nu:num` (ASSUME `prime p`)
     [ASSUME `rat_pmult p nu t2`; ASSUME `rat_pmult p (3 * nu) s2`;
      ASSUME `rat_pint p a`; ASSUME `rat_pint p b`; ASSUME `rat_pint p c`]
     `--(a * t2 pow 2 + b * t2 * s2 + c * s2 pow 2)`) THEN
  SUBGOAL_THEN
   `s1 * (&1 + --(a * t1 pow 2 + b * t1 * s1 + c * s1 pow 2)) = t1 pow 3 /\
    s2 * (&1 + --(a * t2 pow 2 + b * t2 * s2 + c * s2 pow 2)) = t2 pow 3`
  MP_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `s1 = t1 pow 3 + a * t1 pow 2 * s1 + b * t1 * s1 pow 2 +
                        c * s1 pow 3`;
      UNDISCH_TAC `s2 = t2 pow 3 + a * t2 pow 2 * s2 + b * t2 * s2 pow 2 +
                        c * s2 pow 3`] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ABBREV_TAC `e1 = --(a * t1 pow 2 + b * t1 * s1 + c * s1 pow 2)` THEN
  ABBREV_TAC `e2 = --(a * t2 pow 2 + b * t2 * s2 + c * s2 pow 2)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `rat_pmult p 1 e1 /\ rat_pmult p 1 e2` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `2 * nu` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN(MP_TAC o MATCH_MP RAT_PMULT_UNIT o
      CONJ (ASSUME `prime p`))) THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(t1 = &0) /\ ~(t2 = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [UNDISCH_TAC `s1 * (&1 + e1) = &0 pow 3`;
      UNDISCH_TAC `s2 * (&1 + e2) = &0 pow 3`] THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; REAL_POW_ZERO; ARITH_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_DIV_EQ_0] THEN
  SUBGOAL_THEN `rat_pmult p (2 * nu) (t2 / t1 - &m)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `t1 / &p pow nu`] RAT_PINT_INV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM rat_pmult] THEN
      UNDISCH_TAC `~rat_pmult p (nu + 1) t1` THEN
      REWRITE_TAC[rat_pmult; REAL_POW_ADD; REAL_POW_1; real_div;
                  REAL_INV_MUL; REAL_MUL_ASSOC] THEN SIMP_TAC[];
      STRIP_TAC] THEN
    UNDISCH_TAC `rat_pmult p (3 * nu) (t2 - &m * t1)` THEN
    REWRITE_TAC[rat_pmult] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(t2 / t1 - &m) / &p pow (2 * nu) =
      ((t2 - &m * t1) / &p pow (3 * nu)) * inv(t1 / &p pow nu)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `2 * nu = nu * 2 /\ 3 * nu = nu * 3`] THEN
      REWRITE_TAC[GSYM REAL_POW_POW] THEN
      SUBGOAL_THEN `~(&p pow nu = &0)` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
      UNDISCH_TAC `~(t1 = &0)` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC RAT_PINT_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `d = t2 / t1 - &m` THEN
  SUBGOAL_THEN
   `t1 / s1 / (t2 / s2) - &(m EXP 2) =
    (&2 * &m * d + d pow 2 + (&m + d) pow 2 * e1 - &m pow 2 * e2) *
    inv(&1 + e2)`
  SUBST1_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`s1 * (&1 + e1) = t1 pow 3`; `s2 * (&1 + e2) = t2 pow 3`;
      `~(t1 = &0)`; `~(t2 = &0)`; `~(s1 = &0)`; `~(s2 = &0)`;
      `~(&1 + e1 = &0)`; `~(&1 + e2 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p (&m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAT_PINT_NUM]; ALL_TAC] THEN
  ACCEPT_TAC(RAT_PMULT_RULE `nu:num` (ASSUME `prime p`)
   [ASSUME `rat_pmult p (2 * nu) d`; ASSUME `rat_pmult p (2 * nu) e1`;
    ASSUME `rat_pmult p (2 * nu) e2`; ASSUME `rat_pint p (inv(&1 + e2))`;
    ASSUME `rat_pint p (&m)`]
   `(&2 * &m * d + d pow 2 + (&m + d) pow 2 * e1 - &m pow 2 * e2) *
    inv(&1 + e2)`));;

let EC_XRATIO_PRIME_GEN = prove
 (`!p nu a b c x0 y0 m n x y x' y' w.
        prime p /\ 1 <= nu /\ rat_pint p a /\ rat_pint p b /\ rat_pint p c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x0,y0)) /\
        ec_pfilt p nu (SOME(x0,y0)) /\ ~rat_pmult p (nu + 1) (x0 / y0) /\
        group_pow (ec_group(rational_field,&0,a,&0,b,c)) (SOME(x0,y0)) m =
        SOME(x,y) /\
        group_pow (ec_group(rational_field,&0,a,&0,b,c)) (SOME(x0,y0)) n =
        SOME(x',y') /\
        ~(p divides m) /\ (&p pow (2 * nu)) divides (&n pow 2 - w * &m pow 2)
        ==> rat_pmult p (2 * nu) (x / x' - real_of_int w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `x0:real`; `y0:real`; `n:num`; `x':real`; `y':real`]
    EC_XRATIO_PRIME) THEN
  MP_TAC(SPECL [`p:num`; `nu:num`; `a:real`; `b:real`; `c:real`;
                `x0:real`; `y0:real`; `m:num`; `x:real`; `y:real`]
    EC_XRATIO_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 1) /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `2 * nu`; `&n pow 2 - (w:int) * &m pow 2`]
    RAT_PMULT_INT_DIVIDES) THEN
  ASM_REWRITE_TAC[int_sub_th; int_mul_th; int_pow_th; int_of_num_th] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `rat_pint p (inv(&(m EXP 2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_PINT_INV_NUM THEN ASM_SIMP_TAC[PRIME_DIVEXP_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `rat_pint p (real_of_int w)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAT_PINT_INT]; ALL_TAC] THEN
  ABBREV_TAC `d1 = x0 / x - &(m EXP 2)` THEN
  ABBREV_TAC `d2 = x0 / x' - &(n EXP 2)` THEN
  MP_TAC(RAT_PMULT_RULE `nu:num` (ASSUME `prime p`)
   [ASSUME `rat_pmult p (2 * nu) d1`;
    ASSUME `rat_pint p (inv(&(m EXP 2)))`] `d1 * inv(&(m EXP 2))`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `rat_pmult p 1 (d1 * inv(&(m EXP 2)))` MP_TAC THENL
   [MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `2 * nu` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(MP_TAC o MATCH_MP RAT_PMULT_UNIT o CONJ (ASSUME `prime p`)) THEN
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `x / x' - real_of_int w =
    ((&n pow 2 - real_of_int w * &m pow 2) + d2 - real_of_int w * d1) *
    inv(&(m EXP 2)) * inv(&1 + d1 * inv(&(m EXP 2)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(&(m EXP 2):real = &0)` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_EQ; EXP_EQ_0]; ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["d1"; "d2"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW] THEN
    MAP_EVERY UNDISCH_TAC [`~(x0 = &0)`; `~(x = &0)`; `~(x' = &0)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ACCEPT_TAC(RAT_PMULT_RULE `nu:num` (ASSUME `prime p`)
   [ASSUME `rat_pmult p (2 * nu) (&n pow 2 - real_of_int w * &m pow 2)`;
    ASSUME `rat_pmult p (2 * nu) d1`; ASSUME `rat_pmult p (2 * nu) d2`;
    ASSUME `rat_pint p (real_of_int w)`;
    ASSUME `rat_pint p (inv(&(m EXP 2)))`;
    ASSUME `rat_pint p (inv(&1 + d1 * inv(&(m EXP 2))))`]
   `((&n pow 2 - real_of_int w * &m pow 2) + d2 - real_of_int w * d1) *
    inv(&(m EXP 2)) * inv(&1 + d1 * inv(&(m EXP 2)))`));;

let EC_XRATIO_SQUARE = prove
 (`!a b c Q m x y x' y'.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) Q /\ Q = SOME(x,y) /\
        1 < ec_denom Q /\ ~(m = 0) /\
        group_pow (ec_group(rational_field,&0,a,&0,b,c)) Q m = SOME(x',y')
        ==> ?r s. coprime(s,&(ec_denom Q)) /\
                  x / x' - &(m EXP 2) =
                  real_of_int(&(ec_denom Q) pow 2 * r) / real_of_int s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `Q = SOME(x:real,y:real)` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_denom(SOME(x:real,y:real)) = 0)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RAT_PMULT_DENOM_SQUARE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
      EC_RATIONAL_GROUP) THEN
    ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(rational_field,&0,a,&0,b,c)`;
                   `SOME(x:real,y:real)`; `m:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN] THEN
    UNDISCH_TAC `ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y))` THEN
    REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`; `SOME(x:real,y:real)`]
    EC_DENOM_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[ec_tcoord] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `index p (ec_denom(SOME(x:real,y:real)))`;
                `a:real`; `b:real`; `c:real`; `x:real`; `y:real`; `m:num`;
                `x':real`; `y':real`] EC_XRATIO_PRIME) THEN
  ASM_SIMP_TAC[RAT_PINT_INTEGER_IMP]);;

let EC_XRATIO_GENERAL = prove
 (`!a b c P k k' x y x' y'.
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        group_pow (ec_group(rational_field,&0,a,&0,b,c)) P k = SOME(x,y) /\
        group_pow (ec_group(rational_field,&0,a,&0,b,c)) P k' = SOME(x',y') /\
        1 < ec_denom(SOME(x,y)) /\
        ec_denom(SOME(x,y)) divides ec_denom(SOME(x',y'))
        ==> ?w r s. coprime(s,&(ec_denom(SOME(x,y)))) /\
                    x / x' - real_of_int w =
                    real_of_int(&(ec_denom(SOME(x,y))) pow 2 * r) /
                    real_of_int s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a /\ rational b /\ rational c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `P:(real#real)option`;
                `k:num`; `k':num`] EC_DENOM_GCD) THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  ABBREV_TAC `G = ec_group(rational_field,&0,a,&0,b,c)` THEN
  STRIP_TAC THEN
  ABBREV_TAC `e = ec_denom(SOME(x:real,y:real))` THEN
  ABBREV_TAC `d = gcd(k,k')` THEN
  UNDISCH_TAC `e divides ec_denom(SOME(x':real,y':real))` THEN
  REWRITE_TAC[DIVIDES_GCD_LEFT] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. ec_curve(rational_field,&0,a,&0,b,c) (group_pow G P j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:((real#real)option)group`; `P:(real#real)option`;
                   `j:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `rational x /\ rational x'` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\
                  ec_curve(rational_field,&0,a,&0,b,c) (SOME(x',y'))`
    MP_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `group_pow G P k = SOME(x:real,y:real)`;
        UNDISCH_TAC `group_pow G P k' = SOME(x':real,y':real)`] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      SIMP_TAC[EC_CURVE_RATIONAL_SOME]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(k = 0) /\ ~(k' = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [UNDISCH_TAC `group_pow G P 0 = SOME(x:real,y:real)`;
      UNDISCH_TAC `group_pow G P 0 = SOME(x':real,y':real)`] THEN
    ASM_REWRITE_TAC[group_pow; option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REWRITE_TAC[GCD_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `?m1 n1. k = (d:num) * m1 /\ k' = (d:num) * n1`
   (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC)) THENL
   [EXPAND_TAC "d" THEN MESON_TAC[GCD; divides]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~(m1 = 0) /\ ~(n1 = 0)` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Q0 = group_pow (G:((real#real)option)group) P d` THEN
  SUBGOAL_THEN
   `group_pow G Q0 m1 = SOME(x:real,y:real) /\
    group_pow G Q0 n1 = SOME(x':real,y':real)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q0" THEN
    SUBGOAL_THEN `(P:(real#real)option) IN group_carrier G` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(rational_field,&0,a,&0,b,c) Q0` ASSUME_TAC THENL
   [EXPAND_TAC "Q0" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?x0 y0. Q0 = SOME(x0:real,y0:real)`
   (X_CHOOSE_THEN `x0:real` (X_CHOOSE_THEN `y0:real` SUBST_ALL_TAC)) THENL
   [MP_TAC(ISPEC `Q0:(real#real)option` (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC) THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_denom NONE = e` THEN REWRITE_TAC[ec_denom] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime p /\ p divides e ==> ~(p divides m1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`;
                  `P:(real#real)option`; `d:num`; `m1:num`]
      EC_DENOM_INDEX_MUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `(i:num) = i + j <=> j = 0`; INDEX_EQ_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?w. (&e:int) pow 2 divides (&n1 pow 2 - w * &m1 pow 2)`
   (X_CHOOSE_TAC `w:int`) THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!a e c:int. coprime(a,e) ==> ?w. e pow 2 divides (c - w * a pow 2)`) THEN
    REWRITE_TAC[GSYM num_coprime; COPRIME_PRIME_EQ] THEN
    X_GEN_TAC `q:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:num` o check (fun th ->
      is_forall(concl th) && free_in `m1:num` (concl th))) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  EXISTS_TAC `w:int` THEN MATCH_MP_TAC RAT_PMULT_DENOM_SQUARE THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT];
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 1)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a:real`; `b:real`; `c:real`;
                `SOME(x0:real,y0:real)`] EC_DENOM_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[ec_tcoord] THEN ANTS_TAC THENL
   [ASM_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC EC_XRATIO_PRIME_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`a:real`; `b:real`; `c:real`; `x0:real`; `y0:real`; `m1:num`; `n1:num`;
    `y:real`; `y':real`] THEN
  ASM_SIMP_TAC[RAT_PINT_INTEGER_IMP] THEN
  MATCH_MP_TAC INT_DIVIDES_TRANS THEN EXISTS_TAC `(&e:int) pow 2` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `2 * i = i * 2`] THEN
  REWRITE_TAC[GSYM INT_POW_POW] THEN
  MATCH_MP_TAC INT_DIVIDES_POW THEN
  REWRITE_TAC[INT_OF_NUM_POW; GSYM num_divides; EXP_INDEX_DIVIDES]);;

(* ------------------------------------------------------------------------- *)
(* Base change from Q to a number field and the rank-one hypothesis.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The embedding of Q into a number field.                                   *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_FIELD_PRIME_SUBFIELD = prove
 (`subfield_generated rational_field {} = rational_field`,
  REWRITE_TAC[SUBFIELD_GENERATED_EQ] THEN
  SIMP_TAC[PRIME_SUBFIELD_CHAR_0; FIELD_RATIONAL_FIELD;
           RING_CHAR_RATIONAL_FIELD] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_RATIONAL_FIELD;
              RATIONAL_FIELD_OF_INT] THEN
  X_GEN_TAC `q:real` THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `rational(real_of_int n)` ASSUME_TAC THENL
     [REWRITE_TAC[RATIONAL_REAL_OF_INT]; ALL_TAC] THEN
    ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED; RATIONAL_REAL_OF_INT];
    REWRITE_TAC[RATIONAL_INT_FRAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:int`
      (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`m:int`; `n:int`] THEN
    ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_REAL_OF_INT]]);;

let RATIONAL_FIELD_EMBEDDING = prove
 (`!k:A ring.
        number_field k
        ==> ?h. ring_monomorphism(rational_field,k) h /\
                !m. h(real_of_int m) = ring_of_int k m`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [NUMBER_FIELD_ALT] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`]
    PRIME_SUBFIELD_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; RING_CHAR_RATIONAL_FIELD;
                  RATIONAL_FIELD_PRIME_SUBFIELD] THEN
  DISCH_THEN(X_CHOOSE_TAC `h:real->A`) THEN EXISTS_TAC `h:real->A` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 rational_field`) THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    GEN_TAC THEN REWRITE_TAC[GSYM RATIONAL_FIELD_OF_INT] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT)]);;

(* ------------------------------------------------------------------------- *)
(* In a finitely generated abelian group of rank at most 1, a fixed multiple *)
(* of every element is a multiple of a given element of infinite order.     *)
(* ------------------------------------------------------------------------- *)

let GROUP_RANK_ONE_MULTIPLE = prove
 (`!G (P:A).
        abelian_group G /\ finitely_generated_group G /\
        ~(?Q. group_independent G Q 2) /\
        P IN group_carrier G /\
        (!n. ~(n = 0) ==> ~(group_pow G P n = group_id G))
        ==> ?r. ~(r = 0) /\
                !Q. Q IN group_carrier G
                    ==> ?c. group_pow G Q r = group_zpow G P c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!c. group_zpow G (P:A) c = group_id G ==> c = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_EQ_ID] THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`] GROUP_ELEMENT_ORDER_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN group_carrier G
        ==> ?m c. ~(m = 0) /\ group_pow G Q m = group_zpow G (P:A) c`
  MP_TAC THENL
   [X_GEN_TAC `Q:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. if i = 0 then (P:A) else Q` o
      REWRITE_RULE[NOT_EXISTS_THM]) THEN
    REWRITE_TAC[group_independent] THEN
    SUBGOAL_THEN
     `!i. i < 2 ==> (if i = 0 then (P:A) else Q) IN group_carrier G`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `c:num->int` THEN
    REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_lincomb; NOT_SUC] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ZPOW] THEN
    REWRITE_TAC[GSYM ONE; ARITH_RULE `i < SUC 1 <=> i = 0 \/ i = 1`] THEN
    REWRITE_TAC[TAUT `(p \/ q) /\ r <=> p /\ r \/ q /\ r`; EXISTS_OR_THM;
                UNWIND_THM2] THEN
    ASM_CASES_TAC `(c:num->int) 1 = &0` THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GROUP_ZPOW_0] THEN
      SIMP_TAC[GROUP_MUL_RID; GROUP_ZPOW;
               ASSUME `(P:A) IN group_carrier G`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(c:num->int) 0` o
        check (is_forall o concl) o
        check (can (find_term ((=) `group_zpow:A group->A->int->A`)) o
               concl)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SIMP_TAC[GSYM GROUP_LINV_EQ; GROUP_ZPOW;
             ASSUME `(P:A) IN group_carrier G`;
             ASSUME `(Q:A) IN group_carrier G`] THEN
    DISCH_TAC THEN
    MP_TAC(SPEC `(c:num->int) 1` INT_IMAGE) THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `m:num`)) THEN
    EXISTS_TAC `m:num` THENL
     [EXISTS_TAC `--((c:num->int) 0)` THEN CONJ_TAC THENL
       [UNDISCH_TAC `~((c:num->int) 1 = &0)` THEN
        ASM_REWRITE_TAC[INT_OF_NUM_EQ];
        SIMP_TAC[GROUP_ZPOW_NEG; ASSUME `(P:A) IN group_carrier G`] THEN
        REWRITE_TAC[ASSUME
         `group_inv G (group_zpow G (P:A) ((c:num->int) 0)) =
          group_zpow G (Q:A) (c 1)`;
                    ASSUME `(c:num->int) 1 = &m`; GROUP_ZPOW_POW]];
      EXISTS_TAC `(c:num->int) 0` THEN CONJ_TAC THENL
       [UNDISCH_TAC `~((c:num->int) 1 = &0)` THEN
        ASM_REWRITE_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ];
        UNDISCH_TAC
         `group_inv G (group_zpow G (P:A) ((c:num->int) 0)) =
          group_zpow G (Q:A) (c 1)` THEN
        ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN
        DISCH_THEN(MP_TAC o AP_TERM `group_inv (G:A group)`) THEN
        SIMP_TAC[GROUP_INV_INV; GROUP_ZPOW; GROUP_POW;
                 ASSUME `(P:A) IN group_carrier G`;
                 ASSUME `(Q:A) IN group_carrier G`] THEN
        MESON_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:A->num`; `c:A->int`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[finitely_generated_group]) THEN
  EXISTS_TAC `nproduct (group_carrier G INTER s) (m:A->num)` THEN
  ASM_SIMP_TAC[NPRODUCT_EQ_0; FINITE_INTER; IN_INTER] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
      can (find_term ((=) `m:A->num`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN group_carrier(subgroup_generated G s)
        ==> Q IN group_carrier G /\
            ?c. group_pow G Q (nproduct (group_carrier G INTER s) m) =
                group_zpow G (P:A) c`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[SUBGROUP_GENERATED_RESTRICT] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC]] THENL
     [X_GEN_TAC `g:A` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A->num`; `group_carrier G INTER s:A->bool`; `g:A`]
        NPRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[IN_INTER] THEN ANTS_TAC THENL
       [MATCH_MP_TAC FINITE_INTER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SIMP_TAC[GROUP_POW_MUL; ASSUME `(g:A) IN group_carrier G`] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:A` o check (fun th ->
        can (find_term ((=) `m:A->num`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `(c:A->int) g *
                  &(nproduct ((group_carrier G INTER s) DELETE g) m)` THEN
      SIMP_TAC[GROUP_ZPOW_MUL; ASSUME `(P:A) IN group_carrier G`] THEN
      REWRITE_TAC[GROUP_ZPOW_POW];
      REWRITE_TAC[GROUP_ID; GROUP_POW_ID] THEN EXISTS_TAC `&0:int` THEN
      REWRITE_TAC[GROUP_ZPOW_0];
      X_GEN_TAC `x:A` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_TAC `d:int`)) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      EXISTS_TAC `--(d:int)` THEN
      SIMP_TAC[GSYM GROUP_INV_POW; GROUP_ZPOW_NEG;
               ASSUME `(P:A) IN group_carrier G`;
               ASSUME `(x:A) IN group_carrier G`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d1:int`))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `d2:int`))) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN EXISTS_TAC `d1 + d2:int` THEN
      SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_ZPOW_ADD;
               ASSUME `abelian_group(G:A group)`;
               ASSUME `(P:A) IN group_carrier G`;
               ASSUME `(x:A) IN group_carrier G`;
               ASSUME `(y:A) IN group_carrier G`] THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For an elliptic curve over Q with rank E(Q) = rank E(k) = 1 (E(k)        *)
(* finitely generated), r E(k) lies in the image of Z P for some P in E(Q)  *)
(* of infinite order.                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_RANK_ONE_MULTIPLE = prove
 (`!k:A ring h a b c.
        number_field k /\ ring_monomorphism(rational_field,k) h /\
        rational a /\ rational b /\ rational c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        group_rank(ec_group(rational_field,&0,a,&0,b,c)) = 1 /\
        finitely_generated_group(ec_group(k,ring_0 k,h a,ring_0 k,h b,h c)) /\
        group_rank(ec_group(k,ring_0 k,h a,ring_0 k,h b,h c)) = 1
        ==> ?P r. ec_curve(rational_field,&0,a,&0,b,c) P /\
                  (!n. ~(n = 0)
                       ==> ~(group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                       P n = NONE)) /\
                  ~(r = 0) /\
                  !Q. ec_curve(k,ring_0 k,h a,ring_0 k,h b,h c) Q
                      ==> ?d. group_pow (ec_group(k,ring_0 k,h a,ring_0 k,
                                                  h b,h c)) Q r =
                              ec_map h (group_zpow
                                (ec_group(rational_field,&0,a,&0,b,c)) P d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ring_monomorphism]) THEN
  SUBGOAL_THEN `(h:real->A) (&0) = ring_0 k` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 RATIONAL_FIELD_CLAUSES))] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
  SUBGOAL_THEN `(h:real->A) a IN ring_carrier k /\ h b IN ring_carrier k /\
                  h c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                                  IN_RATIONAL_FIELD]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                   `&0`; `a:real`; `&0`; `b:real`; `c:real`] EC_DISC_MAP) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ec_disc(k,ring_0 k,(h:real->A) a,ring_0 k,h b,h c) =
                    ring_0 k)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(ec_disc(rational_field,&0,a,&0,b,c) = &0)` THEN
      REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism] o
        check (fun th -> can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_monomorphism")) (concl th))) THEN
      ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
      SUBGOAL_THEN `&0 IN ring_carrier rational_field /\
                    a IN ring_carrier rational_field /\
                    b IN ring_carrier rational_field /\
                    c IN ring_carrier rational_field` MP_TAC THENL
       [ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM]; ALL_TAC] THEN
      REWRITE_TAC[GSYM IN_RATIONAL_FIELD] THEN STRIP_TAC THEN
      REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
  ABBREV_TAC `EQ = ec_group(rational_field,&0,a,&0,b,c)` THEN
  ABBREV_TAC `EK = ec_group(k,ring_0 k,(h:real->A) a,ring_0 k,h b,h c)` THEN
  SUBGOAL_THEN `group_homomorphism(EQ,EK) (ec_map(h:real->A))` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["EQ"; "EK"] THEN
      SUBST1_TAC(SYM(ASSUME `(h:real->A)(&0) = ring_0 k`)) THEN
      MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM;
                      RATIONAL_FIELD_CLAUSES];
      ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (EQ:((real#real)option)group) /\
                  finitely_generated_group EQ`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "EQ" THEN CONJ_TAC THENL
       [MATCH_MP_TAC ABELIAN_EC_GROUP THEN
        ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM];
        MATCH_MP_TAC MORDELL_WEIL THEN ASM_REWRITE_TAC[RATIONAL_NUM]];
      ALL_TAC] THEN
  MP_TAC(ISPEC `EQ:((real#real)option)group`
    FINITELY_GENERATED_GROUP_RANK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `PP:num->(real#real)option` o CONJUNCT1) THEN
  EXISTS_TAC `(PP:num->(real#real)option) 0` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[group_independent]) THEN
  SUBGOAL_THEN `PP 0 IN group_carrier(EQ:((real#real)option)group)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
     `!n. ~(n = 0) ==> ~(group_pow EQ ((PP:num->(real#real)option) 0) n =
                         group_id EQ)`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `\i:num. &n:int`) THEN
      REWRITE_TAC[num_CONV `1`; group_lincomb] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ZPOW; GROUP_ZPOW_POW] THEN
      DISCH_THEN(MP_TAC o SPEC `0`) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier EQ = ec_curve(rational_field,&0,a,&0,b,c) /\
                  group_id EQ = NONE /\
                  group_carrier EK = ec_curve(k,ring_0 k,(h:real->A) a,
                                             ring_0 k,h b,h c) /\
                  group_id EK = NONE`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["EQ"; "EK"] THEN
      ASM_SIMP_TAC[EC_GROUP; FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                   RATIONAL_NUM; RING_0] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THEN GEN_TAC THEN
      MATCH_MP_TAC EC_POINTS_NONSINGULAR THEN
      ASM_REWRITE_TAC[ec_nonsingular; IN_RATIONAL_FIELD; RATIONAL_NUM; RING_0;
                      RATIONAL_FIELD_CLAUSES];
      ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `group_id(EQ:((real#real)option)group) =
                                        NONE`]) THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
  CONJ_TAC THENL
     [UNDISCH_TAC `PP 0 IN group_carrier(EQ:((real#real)option)group)` THEN
      ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`EK:((A#A)option)group`;
                   `ec_map (h:real->A) ((PP:num->(real#real)option) 0)`]
      GROUP_RANK_ONE_MULTIPLE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
       [EXPAND_TAC "EK" THEN MATCH_MP_TAC ABELIAN_EC_GROUP THEN
        ASM_REWRITE_TAC[RING_0];
        ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
       [MP_TAC(ISPEC `EK:((A#A)option)group`
          FINITELY_GENERATED_GROUP_RANK) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN EXPAND_TAC "EK" THEN
          MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[RING_0];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
        ALL_TAC] THEN
    SUBGOAL_THEN `ec_map (h:real->A) ((PP:num->(real#real)option) 0) IN
                    group_carrier EK` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism] o
          check (fun th -> can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_pow EK (ec_map (h:real->A) ((PP:num->(real#real)option) 0)) n =
        ec_map h (group_pow EQ (PP 0) n)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o
          check (fun th -> can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
        can (find_term ((=) `NONE:(real#real)option`)) (concl th) &&
        is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`group_pow EQ ((PP:num->(real#real)option) 0) n`,
               `p:(real#real)option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN
      REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    REMOVE_THEN "r" (MP_TAC o SPEC `Q:(A#A)option`) THEN
    ASM_REWRITE_TAC[IN] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `d:int` THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Soundness: the conditions on rational multiples force mu to be an integer *)
(* (POONEN_SOUND_RATIONAL).                                                  *)
(* ------------------------------------------------------------------------- *)

let POONEN_HFRAC = prove
 (`!k:A ring h m e.
        number_field k /\ ring_homomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\ ~(e = &0)
        ==> h(real_of_int m / real_of_int e) =
            ring_div k (ring_of_int k m) (ring_of_int k e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `real_of_int m / real_of_int e =
                ring_div rational_field (real_of_int m) (real_of_int e)`
  SUBST1_TAC THENL
   [SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_REAL_OF_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_REAL_OF_INT] THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; RATIONAL_REAL_OF_INT]) THEN
  ASM_REWRITE_TAC[]);;

let POONEN_XVAL = prove
 (`!k:A ring h a b c x y P.
        number_field k /\ ring_homomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\ ~(x = &0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> min (&0) (dedekind_valuation (ring_of_integers k,k) I P (h x)) =
            --(&2 * dedekind_valuation (ring_of_integers k,k) I P
                     (ring_of_int k (&(ec_denom(SOME(x,y))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_DENOM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = ec_denom(SOME(x:real,y:real))` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `n:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(m:int = &0) /\ ~(&e:int = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(x = &0)` THEN
      ASM_REWRITE_TAC[int_of_num_th; real_div; REAL_MUL_LZERO];
      UNDISCH_TAC `&0:int < &e` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:real->A) x =
                ring_div k (ring_of_int k m) (ring_of_int k (&e pow 2))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&e pow 2 = real_of_int(&e pow 2)` SUBST1_TAC THENL
     [REWRITE_TAC[int_of_num_th; int_pow_th]; ALL_TAC] THEN
    MATCH_MP_TAC POONEN_HFRAC THEN ASM_REWRITE_TAC[INT_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:int`; `(&e pow 2):int`; `P:A->bool`]
    NF_VALUATION_FRACTION_DEN) THEN
  ASM_SIMP_TAC[INT_COPRIME_RPOW; INT_POW_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_OF_INT_POW] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; RING_OF_INT;
               NF_RING_OF_INT_EQ_0] THEN
  INT_ARITH_TAC);;

let INT_MIN_0_LMUL = prove
 (`!n v:int. min (&0) (&n * v) = &n * min (&0) v`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `&0:int <= v` THENL
   [SUBGOAL_THEN `&0:int <= &n * v` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS]; ALL_TAC] THEN
    ASM_SIMP_TAC[INT_ARITH `&0:int <= x ==> min (&0) x = &0`; INT_MUL_RZERO];
    SUBGOAL_THEN `&n * v:int <= &0` ASSUME_TAC THENL
     [REWRITE_TAC[INT_ARITH `x:int <= &0 <=> &0 <= --x`;
                  GSYM INT_MUL_RNEG] THEN
      MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[INT_ARITH `x:int <= &0 ==> min (&0) x = x`] THEN
    AP_TERM_TAC THEN ASM_INT_ARITH_TAC]);;

let POONEN_DENDIV_XPOW = prove
 (`!k:A ring h a b c x y x' y' K.
        number_field k /\ ring_homomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\ ~(x = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x',y')) /\ ~(x' = &0)
        ==> (nf_dendiv k (ring_pow k (h x) K) (h x') <=>
             ec_denom(SOME(x,y)) EXP K divides ec_denom(SOME(x',y')))`,
  REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `!z. rational z ==> (h:real->A) z IN ring_carrier k`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                                  IN_RATIONAL_FIELD]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. rational z /\ ~(z = &0) ==> ~((h:real->A) z = ring_0 k)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN
        REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
        FIRST_ASSUM(MP_TAC o SPEC `&1:int`) THEN
        REWRITE_TAC[int_of_num_th; RING_OF_INT_1] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
        FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
          REWRITE_RULE[ring_monomorphism]) THEN
        DISCH_THEN(MP_TAC o SPECL [`z:real`; `&0`]) THEN
        ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM] THEN
        REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 RATIONAL_FIELD_CLAUSES))] THEN
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
        ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES]];
      ALL_TAC] THEN
  SUBGOAL_THEN `rational x /\ rational x'` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[EC_CURVE_RATIONAL_SOME]; ALL_TAC] THEN
    REWRITE_TAC[nf_dendiv] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; INT_MIN_0_LMUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                   `x:real`; `y:real`] POONEN_XVAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                   `x':real`; `y':real`] POONEN_XVAL) THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `~(ec_denom(SOME(x:real,y:real)) = 0) /\
                  ~(ec_denom(SOME(x':real,y':real)) = 0)`
  STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[EC_DENOM_EQ_0; option_DISTINCT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(&(ec_denom(SOME(x:real,y:real))) pow K):int`;
                   `&(ec_denom(SOME(x':real,y':real))):int`]
      NF_VALUATION_INT_DIVIDES) THEN
    ASM_REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_POW; GSYM num_divides] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_POW; RING_OF_INT_POW] THEN
    EQ_TAC THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_POW; RING_OF_INT; NF_RING_OF_INT_EQ_0;
                 INT_OF_NUM_EQ] THEN
    INT_ARITH_TAC);;

let POONEN_DENDIV_DIV = prove
 (`!k:A ring h a b c x y u N.
        number_field k /\ ring_homomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\ ~(x = &0) /\
        u IN ring_carrier(ring_of_integers k) /\ ~(u = ring_0 k) /\ ~(N = 0)
        ==> (nf_dendiv k (ring_div k (ring_of_num k N) u) (h x) <=>
             ring_divides (ring_of_integers k) u
               (ring_of_num k (N * ec_denom(SOME(x,y)) EXP 2)))`,
  REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `rational x` ASSUME_TAC THENL
     [ASM_MESON_TAC[EC_CURVE_RATIONAL_SOME]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ec_denom(SOME(x:real,y:real)) = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[EC_DENOM_EQ_0; option_DISTINCT]; ALL_TAC] THEN
    ABBREV_TAC `e = ec_denom(SOME(x:real,y:real))` THEN
    SUBGOAL_THEN `~(ring_of_num k N:A = ring_0 k) /\
                  ~(ring_of_num k (N * e EXP 2):A = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
      ASM_SIMP_TAC[NF_RING_OF_INT_EQ_0; INT_OF_NUM_EQ; MULT_EQ_0; EXP_EQ_0];
      ALL_TAC] THEN
    REWRITE_TAC[nf_dendiv] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                   `x:real`; `y:real`] POONEN_XVAL) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`; `ring_of_num k (N * e EXP 2):A`]
      NF_DIVIDES_VALUATION) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM;
                    RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  EQ_TAC THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  (REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM INT_OF_NUM_MUL;
                GSYM INT_OF_NUM_POW; RING_OF_INT_MUL; RING_OF_INT_POW] THEN
    SUBGOAL_THEN `~(ring_of_int k (&e):A = ring_0 k) /\
                  ~(ring_of_int k (&N):A = ring_0 k)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NF_RING_OF_INT_EQ_0; INT_OF_NUM_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_MUL; NUMBER_FIELD_VALUATION_POW;
                 RING_OF_INT; RING_POW; FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k (&e):A`]
      NF_VALUATION_INTEGRAL_POS) THEN
    ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN INT_ARITH_TAC));;

let POONEN_FRAC_VAL = prove
 (`!k:A ring e r s P.
        number_field k /\ coprime(s,&e) /\ ~(e = 0) /\ ~(r = &0) /\
        ~(s = &0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ring_of_int k (&e) IN P
        ==> &2 * dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_int k (&e)) <=
            dedekind_valuation (ring_of_integers k,k) I P
             (ring_div k (ring_of_int k (&e pow 2 * r)) (ring_of_int k s))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_of_int k (&e):A = ring_0 k) /\
                ~(ring_of_int k r:A = ring_0 k) /\
                ~(ring_of_int k s:A = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_RING_OF_INT_EQ_0; INT_OF_NUM_EQ]; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_POW] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV; NUMBER_FIELD_VALUATION_MUL;
               NUMBER_FIELD_VALUATION_POW; RING_MUL; RING_POW; RING_OF_INT;
               FIELD_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `s:int`; `&e:int`]
    NF_VALUATION_INT_COPRIME) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k (&e):A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k r:A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS] THEN
  INT_ARITH_TAC);;

let POONEN_CONG_SOUND = prove
 (`!k:A ring h a b c x y x' mu w r s.
        number_field k /\ ring_homomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\ ~(x = &0) /\
        rational x' /\ ~(x' = &0) /\
        1 < ec_denom(SOME(x,y)) /\
        coprime(s,&(ec_denom(SOME(x,y)))) /\
        x / x' - real_of_int w =
        real_of_int(&(ec_denom(SOME(x,y))) pow 2 * r) / real_of_int s /\
        mu IN ring_carrier(ring_of_integers k) /\
        (ring_pow k (ring_sub k (ring_div k (h x) (h x')) mu) 2 = ring_0 k \/
         nf_dendiv k (h x)
          (ring_inv k
            (ring_pow k (ring_sub k (ring_div k (h x) (h x')) mu) 2)))
        ==> ring_divides (ring_of_integers k)
             (ring_of_int k (&(ec_denom(SOME(x,y)))))
             (ring_sub k mu (ring_of_int k w))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN `rational x` ASSUME_TAC THENL
     [ASM_SMT_TAC[EC_CURVE_RATIONAL_SOME]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                   `x:real`; `y:real`] POONEN_XVAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `e = ec_denom(SOME(x:real,y:real))` THEN
    SUBGOAL_THEN `~(e = 0) /\ ~(s:int = &0)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `coprime(&0:int,&e)` THEN
      REWRITE_TAC[INT_COPRIME_0; GSYM num_divides; DIVIDES_ONE] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!z. rational z ==> (h:real->A) z IN ring_carrier k`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                                  IN_RATIONAL_FIELD]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!p q. rational p /\ rational q
                       ==> (h:real->A)(p / q) = ring_div k (h p) (h q) /\
                           h(p - q) = ring_sub k (h p) (h q)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
          FIELD_HOMOMORPHISM_DIV) THEN
        ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                     RATIONAL_FIELD_OPS];
        MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
          RING_HOMOMORPHISM_SUB) THEN
        ASM_SIMP_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_div k ((h:real->A) x) (h x')) (ring_of_int k w) =
      ring_div k (ring_of_int k (&e pow 2 * r)) (ring_of_int k s)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&e pow 2 * r:int`; `s:int`]
        POONEN_HFRAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        can (find_term ((=) `real_of_int s`)) (concl th))) THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT];
      ALL_TAC] THEN
  MATCH_MP_TAC NF_VALUATION_IN_IDEAL THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `mu:A`;
                     `ring_of_int (ring_of_integers k) w:A`] RING_SUB) THEN
      REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `&0 < dedekind_valuation (ring_of_integers k,k) I P (ring_of_int k (&e):A)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k (&e):A`]
        NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
      ASM_SIMP_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0;
                   INT_OF_NUM_EQ];
      ALL_TAC] THEN
  ABBREV_TAC `q = ring_div k ((h:real->A) x) (h x')` THEN
    SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(mu:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_ELEMENT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k mu (ring_of_int k w) =
      ring_sub k (ring_sub k q (ring_of_int k w)) (ring_sub k (q:A) mu)`
    SUBST1_TAC THENL
     [RING_TAC THEN ASM_SIMP_TAC[RING_DIV; RING_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN
     `ring_sub k q mu = ring_0 k \/
      dedekind_valuation (ring_of_integers k,k) I P (ring_of_int k (&e)) <=
      dedekind_valuation (ring_of_integers k,k) I P (ring_sub k (q:A) mu)`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `ring_sub k (q:A) mu = ring_0 k` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_sub k (q:A) mu IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
       [UNDISCH_TAC `ring_pow k (ring_sub k (q:A) mu) 2 = ring_0 k` THEN
        ASM_SIMP_TAC[FIELD_POW_EQ_0; ARITH_EQ];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o REWRITE_RULE[nf_dendiv]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o check (fun th ->
        can (find_term ((=) `min:int->int->int`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_INV; NUMBER_FIELD_VALUATION_POW;
                   RING_POW; FIELD_POW_EQ_0] THEN
      UNDISCH_TAC `&0 < dedekind_valuation (ring_of_integers k,k) I P
                   (ring_of_int k (&e):A)` THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
  SUBGOAL_THEN
     `ring_sub k q (ring_of_int k w) = ring_0 k \/
      &2 * dedekind_valuation (ring_of_integers k,k) I P
        (ring_of_int k (&e)) <=
      dedekind_valuation (ring_of_integers k,k) I P
        (ring_sub k (q:A) (ring_of_int k w))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `r:int = &0` THENL
       [DISJ1_TAC THEN ASM_REWRITE_TAC[INT_MUL_RZERO; RING_OF_INT_0] THEN
        ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV; RING_OF_INT];
        DISJ2_TAC THEN MATCH_MP_TAC POONEN_FRAC_VAL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k (ring_sub k q (ring_of_int k w))
                               (ring_sub k (q:A) mu) = ring_0 k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `~(ring_sub k mu (ring_of_int k w):A = ring_0 k)` THEN
      MATCH_MP_TAC(TAUT `(a <=> b) ==> ~a ==> ~b`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC THEN
      ASM_SIMP_TAC[RING_DIV; RING_OF_INT];
      ALL_TAC] THEN
  SUBGOAL_THEN
     `ring_sub k q (ring_of_int k w) = ring_0 k \/
      dedekind_valuation (ring_of_integers k,k) I P (ring_of_int k (&e)) <=
      dedekind_valuation (ring_of_integers k,k) I P
        (ring_sub k (q:A) (ring_of_int k w))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
        can (find_term ((=) `&2:int`)) (concl th))) THENL
       [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN
        UNDISCH_TAC
         `&0 < dedekind_valuation (ring_of_integers k,k) I P
          (ring_of_int k (&e):A)` THEN
        POP_ASSUM MP_TAC THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC NF_VALUATION_SUB_LB THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[RING_SUB; RING_OF_INT]);;
let POONEN_CONG_COMPLETE = prove
 (`!k:A ring h a b c x y x' m r s.
        number_field k /\ ring_homomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\ ~(x = &0) /\
        rational x' /\ ~(x' = &0) /\
        1 < ec_denom(SOME(x,y)) /\
        coprime(s,&(ec_denom(SOME(x,y)))) /\
        x / x' - &(m EXP 2) =
        real_of_int(&(ec_denom(SOME(x,y))) pow 2 * r) / real_of_int s
        ==> ring_pow k (ring_sub k (ring_div k (h x) (h x'))
                                   (ring_of_num k (m EXP 2))) 2 =
            ring_0 k \/
            nf_dendiv k (h x)
             (ring_inv k (ring_pow k (ring_sub k (ring_div k (h x) (h x'))
                                         (ring_of_num k (m EXP 2))) 2))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `rational x` ASSUME_TAC THENL
   [ASM_MESON_TAC[EC_CURVE_RATIONAL_SOME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                 `x:real`; `y:real`] POONEN_XVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `e = ec_denom(SOME(x:real,y:real))` THEN
  SUBGOAL_THEN `~(e = 0) /\ ~(s:int = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `coprime(&0:int,&e)` THEN
    REWRITE_TAC[INT_COPRIME_0; GSYM num_divides; DIVIDES_ONE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. rational z ==> (h:real->A) z IN ring_carrier k`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                                IN_RATIONAL_FIELD]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_div k ((h:real->A) x) (h x')) (ring_of_num k (m EXP 2)) =
    ring_div k (ring_of_int k (&e pow 2 * r)) (ring_of_int k s)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&e pow 2 * r:int`; `s:int`]
      POONEN_HFRAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (find_term ((=) `real_of_int s`)) (concl th))) THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM INT_OF_NUM_POW] THEN
    SUBGOAL_THEN `&(m EXP 2) = real_of_int(&(m EXP 2))` SUBST1_TAC THENL
     [REWRITE_TAC[int_of_num_th]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th] THEN ASSUME_TAC th) THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      FIELD_HOMOMORPHISM_DIV) THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS;
                 RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
    REWRITE_TAC[INT_OF_NUM_POW; int_of_num_th];
    ALL_TAC] THEN
  ASM_CASES_TAC `r:int = &0` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[INT_MUL_RZERO; RING_OF_INT_0] THEN
    ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV; RING_OF_INT;
                 RING_POW_ZERO; ARITH_EQ];
    DISJ2_TAC] THEN
  ABBREV_TAC
   `g = ring_div k (ring_of_int k (&e pow 2 * r)) (ring_of_int k s):A` THEN
  SUBGOAL_THEN `(g:A) IN ring_carrier k /\ ~(g = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    ASM_SIMP_TAC[RING_DIV; RING_OF_INT; FIELD_DIV_EQ_0; NF_RING_OF_INT_EQ_0;
                 INT_ENTIRE; INT_POW_EQ_0; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[nf_dendiv] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_INV; NUMBER_FIELD_VALUATION_POW;
               RING_POW; FIELD_POW_EQ_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k (&e):A`]
    NF_VALUATION_INTEGRAL_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_of_int k (&e):A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0;
               INT_OF_NUM_EQ] THEN
  ASM_CASES_TAC `ring_of_int k (&e) IN (P:A->bool)` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`k:A ring`; `e:num`; `r:int`; `s:int`; `P:A->bool`]
      POONEN_FRAC_VAL) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    INT_ARITH_TAC]);;
let POONEN_REAL_BOUND = prove
 (`!C F N0 e0 E N.
        C * &F pow N <= &N0 /\ N0 < e0 /\ e0 EXP (2 * N + 1) <= E
        ==> C * &(F * e0 EXP 2) pow N < &E`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&e0 pow (2 * N + 1)` THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_MUL; REAL_POW_MUL;
              REAL_POW_POW; GSYM ADD1; real_pow] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&N0 * &e0 pow (2 * N)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    MATCH_MP_TAC REAL_LT_RMUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN MATCH_MP_TAC REAL_POW_LT THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC]);;

let POONEN_SOUND_RATIONAL = prove
 (`!k:A ring h a b c.
        number_field k /\ ring_homomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        integer a /\ integer b /\ integer c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0)
        ==> ?G0. !g P n0 n n' x0 y0 x y x' y' mu.
              G0 <= g /\
              ec_curve(rational_field,&0,a,&0,b,c) P /\
              group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n0 =
              SOME(x0,y0) /\
              group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n =
              SOME(x,y) /\
              group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n' =
              SOME(x',y') /\
              ~(x0 = &0) /\ ~(x = &0) /\ ~(x' = &0) /\
              mu IN ring_carrier(ring_of_integers k) /\
              ~(ring_product k
                 (1..extension_degree (subfield_generated k {},k) I)
                 (\j. ring_add k mu (ring_of_num k j)) = ring_0 k) /\
              nf_dendiv k (ring_div k (ring_of_num k 1) (ring_of_num k g))
                          (h x0) /\
              nf_dendiv k
               (ring_div k
                 (ring_of_num k
                   (FACT(extension_degree
                          (subfield_generated k {},k) I)))
                 (ring_product k
                   (1..extension_degree (subfield_generated k {},k) I)
                   (\j. ring_add k mu (ring_of_num k j))))
               (h x0) /\
              nf_dendiv k
               (ring_pow k (h x0)
                 (2 * extension_degree (subfield_generated k {},k) I +
                  1))
               (h x) /\
              nf_dendiv k (h x) (h x') /\
              (ring_pow k (ring_sub k (ring_div k (h x) (h x')) mu) 2 =
               ring_0 k \/
               nf_dendiv k (h x)
                (ring_inv k
                  (ring_pow k (ring_sub k (ring_div k (h x) (h x')) mu) 2)))
              ==> ?m. mu = ring_of_int k m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NF_NORM_SMALL_INTEGER) THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MP_TAC(SPEC `C * &(FACT N) pow N` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  EXISTS_TAC `N0 EXP 2 + 2` THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_SIMP_TAC[RATIONAL_NUM; RATIONAL_INTEGER] THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL
    [`ec_group(rational_field,&0,a,&0,b,c)`; `P:(real#real)option`; t]
    GROUP_POW)) [`n0:num`; `n:num`; `n':num`] THEN
  ASM_REWRITE_TAC[IN] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `rational x0 /\ rational x /\ rational x'`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(rational_field,&0,a,&0,b,c) (SOME(x0,y0))`;
      `ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y))`;
      `ec_curve(rational_field,&0,a,&0,b,c) (SOME(x',y'))`] THEN
    SIMP_TAC[EC_CURVE_RATIONAL_SOME];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. rational z ==> (h:real->A) z IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(rational_field,k) (h:real->A)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                IN_RATIONAL_FIELD] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_denom(SOME(x0:real,y0:real)) = 0) /\
                ~(ec_denom(SOME(x:real,y:real)) = 0) /\
                ~(ec_denom(SOME(x':real,y':real)) = 0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; t]
                                    EC_DENOM_EQ_0))
     [`SOME(x0:real,y0:real)`; `SOME(x:real,y:real)`;
      `SOME(x':real,y':real)`] THEN
    ASM_REWRITE_TAC[option_DISTINCT] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(g = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `N0 EXP 2 + 2 <= g` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                 `x0:real`; `y0:real`; `ring_of_num k g:A`; `1`]
    POONEN_DENDIV_DIV) THEN
  ASM_REWRITE_TAC[ARITH_EQ; MULT_CLAUSES] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; NF_RING_OF_INT_EQ_0;
                 INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NF_RING_DIVIDES_NUM; EXP_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                 `x0:real`; `y0:real`; `x:real`; `y:real`; `2 * N + 1`]
    POONEN_DENDIV_XPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                 `x:real`; `y:real`; `x':real`; `y':real`; `1`]
    POONEN_DENDIV_XPOW) THEN
  ASM_SIMP_TAC[RING_POW_1; EXP_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. ring_add k mu (ring_of_num k j) IN
                    ring_carrier(ring_of_integers (k:A ring))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_ADD THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GSYM RING_OF_INT_OF_NUM;
                    RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_product k (1..N) (\j. ring_add k mu (ring_of_num k j)) IN
                ring_carrier(ring_of_integers (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_PRODUCT THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                 `x0:real`; `y0:real`;
                 `ring_product k (1..N)
                    (\j. ring_add k mu (ring_of_num k j)):A`;
                 `FACT N`] POONEN_DENDIV_DIV) THEN
  ASM_REWRITE_TAC[FACT_NZ] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= N
        ==> ring_divides (ring_of_integers k)
             (ring_add k mu (ring_of_num k j))
             (ring_of_int (k:A ring)
               (&(FACT N * ec_denom(SOME(x0:real,y0:real)) EXP 2)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
    MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC
     `ring_product k (1..N) (\j. ring_add k mu (ring_of_num k j)):A` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `1..N`;
                   `\j. ring_add k mu (ring_of_num k j):A`; `j:num`]
      NF_PRODUCT_FACTOR_DIVIDES) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `N0 < ec_denom(SOME(x0:real,y0:real)) /\
                1 < ec_denom(SOME(x0:real,y0:real))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`g:num`; `ec_denom(SOME(x0:real,y0:real)) EXP 2`]
      DIVIDES_LE) THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN
    UNDISCH_TAC `N0 EXP 2 + 2 <= g` THEN
    SPEC_TAC(`ec_denom(SOME(x0:real,y0:real))`,`d:num`) THEN
    MP_TAC(prove
     (`!N0 g d. N0 EXP 2 + 2 <= g ==> g <= d EXP 2 ==> N0 < d /\ 1 < d`,
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      REWRITE_TAC[GSYM NOT_LE] THEN CONJ_TAC THEN DISCH_TAC THENL
       [MP_TAC(SPECL [`d:num`; `N0:num`; `2`] EXP_MONO_LE);
        MP_TAC(SPECL [`d:num`; `1`; `2`] EXP_MONO_LE)] THEN
      ASM_REWRITE_TAC[EXP_ONE] THEN ASM_ARITH_TAC)) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_denom(SOME(x0:real,y0:real)) EXP (2 * N + 1) <=
                ec_denom(SOME(x:real,y:real))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1 < ec_denom(SOME(x:real,y:real))` ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN
    EXISTS_TAC `ec_denom(SOME(x0:real,y0:real)) EXP (2 * N + 1)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LTE_TRANS THEN
    EXISTS_TAC `ec_denom(SOME(x0:real,y0:real))` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
    REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `P:(real#real)option`;
                `n:num`; `n':num`; `x:real`; `y:real`; `x':real`; `y':real`]
    EC_XRATIO_GENERAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int` (X_CHOOSE_THEN `r:int`
   (X_CHOOSE_THEN `s:int` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`; `c:real`;
                 `x:real`; `y:real`; `x':real`; `mu:A`; `w:int`; `r:int`;
                 `s:int`] POONEN_CONG_SOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`&(FACT N * ec_denom(SOME(x0:real,y0:real)) EXP 2):int`;
    `&(ec_denom(SOME(x:real,y:real))):int`; `w:int`] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0; FACT_NZ; EXP_EQ_0] THEN
  REWRITE_TAC[int_of_num_th; REAL_ABS_NUM] THEN
  MATCH_MP_TAC POONEN_REAL_BOUND THEN EXISTS_TAC `N0:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Points of y^2 = x^3 + A x^2 + B x + C with coefficient terms A, B, C      *)
(* (Pconst a etc. for integers a, b, c in poonen_fm, variables in shl_fm of  *)
(* shlapentokh.ml) and the step from (x,y) to (x',y') = (X,Y) + (x,y) with   *)
(* slope l (chord if x <> X, tangent if (x,y) = (X,Y)), as in ec_add with    *)
(* (X,Y) first. Arguments x, y, X, Y, l, x', y' are variable indices.        *)
(* ------------------------------------------------------------------------- *)

let qcurve = new_definition
 `qcurve A B C x y =
    Peq (Pmul (Pvar y) (Pvar y))
        (Padd (Padd (Padd (Pmul (Pmul (Pvar x) (Pvar x)) (Pvar x))
                          (Pmul A (Pmul (Pvar x) (Pvar x))))
                    (Pmul B (Pvar x)))
              C)`;;

let qstep = new_definition
 `qstep A B X Y x y l x' y' =
    Pand (Por (Pand (Pnz (Psub (Pvar x) (Pvar X)))
                    (Peq (Pmul (Pvar l) (Psub (Pvar x) (Pvar X)))
                         (Psub (Pvar y) (Pvar Y))))
              (Pand (Peq (Pvar x) (Pvar X))
               (Pand (Peq (Pvar y) (Pvar Y))
                (Pand (Pnz (Pvar Y))
                      (Peq (Pmul (Pvar l) (Padd (Pvar Y) (Pvar Y)))
                           (Padd (Padd (Pmul (Pconst (&3))
                                             (Pmul (Pvar X) (Pvar X)))
                                       (Pmul (Pmul (Pconst (&2)) A)
                                             (Pvar X)))
                                 B))))))
         (Pand (Peq (Pvar x')
                    (Psub (Psub (Psub (Pmul (Pvar l) (Pvar l)) A)
                                (Pvar X)) (Pvar x)))
               (Peq (Pvar y')
                    (Psub (Pmul (Pvar l) (Psub (Pvar X) (Pvar x')))
                          (Pvar Y))))`;;

(* The slope used by ec_add for (X,Y) + (x,y) on y^2 = x^3 + a x^2 + b x + c *)
(* (a, b elements of the field).                                             *)

let qslope = new_definition
 `qslope (k:A ring) a b X Y x y =
    if x = X
    then ring_div k
          (ring_add k
            (ring_add k (ring_mul k (ring_of_int k (&3)) (ring_mul k X X))
                        (ring_mul k (ring_mul k (ring_of_int k (&2)) a) X))
            b)
          (ring_add k Y Y)
    else ring_div k (ring_sub k y Y) (ring_sub k x X)`;;

(* Chains: the point (v 1 0,v 1 1) is on the curve and for i = 1..j the     *)
(* point i + 1 (v (i+1) 0,v (i+1) 1) is point 1 plus point i (slope v i 2). *)

let qchain = define
 `(qchain A B C (v:num->num->num) 0 = qcurve A B C (v 1 0) (v 1 1)) /\
  (qchain A B C v (SUC j) =
     Pand (qchain A B C v j)
          (qstep A B (v 1 0) (v 1 1) (v (SUC j) 0) (v (SUC j) 1)
                 (v (SUC j) 2) (v (SUC(SUC j)) 0) (v (SUC(SUC j)) 1)))`;;

(* (z 0 + 1)...(z 0 + n) and t^n as terms.                                 *)

let pprod = define
 `(pprod 0 = Pconst(&1)) /\
  (pprod (SUC n) = Pmul (Padd (Pvar 0) (Pconst(&(SUC n)))) (pprod n))`;;

let ppow = define
 `(ppow t 0 = Pconst(&1)) /\
  (ppow t (SUC n) = Pmul t (ppow t n))`;;

(* ------------------------------------------------------------------------- *)
(* Poonen's set (modified). Variable 0 is mu; chain q (q = 0, 1, 2) has     *)
(* variables pidx q i s for point i, offsets s = 0, 1 for the coordinates   *)
(* and 2 for the slope; t_q = x of point SUC R of chain q.                  *)
(* The auxiliary variables pidx 3 0 s are 1/g, n!/(mu+1)...(mu+n), t_1/t_2  *)
(* and 1/zz with zz = (t_1/t_2 - mu)^2.                                     *)
(* ------------------------------------------------------------------------- *)

let pidx = new_definition
 `pidx q j s = NUMPAIR q (NUMPAIR j s)`;;

let poonen_fm = new_definition
 `poonen_fm a b c g n R =
    Pand (qchain (Pconst a) (Pconst b) (Pconst c) (pidx 0) R)
    (Pand (qchain (Pconst a) (Pconst b) (Pconst c) (pidx 1) R)
    (Pand (qchain (Pconst a) (Pconst b) (Pconst c) (pidx 2) R)
    (Pand (Peq (Pmul (Pconst(&g)) (Pvar(pidx 3 0 0))) (Pconst(&1)))
    (Pand (Pdd (Pvar(pidx 3 0 0)) (Pvar(pidx 0 (SUC R) 0)))
    (Pand (Pnz (pprod n))
    (Pand (Peq (Pmul (Pvar(pidx 3 0 1)) (pprod n)) (Pconst(&(FACT n))))
    (Pand (Pdd (Pvar(pidx 3 0 1)) (Pvar(pidx 0 (SUC R) 0)))
    (Pand (Pdd (ppow (Pvar(pidx 0 (SUC R) 0)) (2 * n + 1))
               (Pvar(pidx 1 (SUC R) 0)))
    (Pand (Pdd (Pvar(pidx 1 (SUC R) 0)) (Pvar(pidx 2 (SUC R) 0)))
    (Pand (Peq (Pmul (Pvar(pidx 3 0 2)) (Pvar(pidx 2 (SUC R) 0)))
               (Pvar(pidx 1 (SUC R) 0)))
          (Por (Peq (Pmul (Psub (Pvar(pidx 3 0 2)) (Pvar 0))
                          (Psub (Pvar(pidx 3 0 2)) (Pvar 0)))
                    (Pconst(&0)))
               (Pand (Peq (Pmul (Pvar(pidx 3 0 3))
                                (Pmul (Psub (Pvar(pidx 3 0 2)) (Pvar 0))
                                      (Psub (Pvar(pidx 3 0 2)) (Pvar 0))))
                          (Pconst(&1)))
                     (Pdd (Pvar(pidx 1 (SUC R) 0))
                          (Pvar(pidx 3 0 3)))))))))))))))`;;

(* ------------------------------------------------------------------------- *)
(* Chord and tangent steps and chains of multiples.                          *)
(* ------------------------------------------------------------------------- *)

let SFC_PEV_CARRIER = prove
 (`!k:A ring t z.
        (!i. z i IN ring_carrier k) ==> pev k t z IN ring_carrier k`,
  GEN_TAC THEN MATCH_MP_TAC ptm_INDUCT THEN
  SIMP_TAC[pev; RING_OF_INT; RING_ADD; RING_SUB; RING_MUL]);;

let QCURVE = prove
 (`!k:A ring A B C x y z.
        number_field k /\ (!i. z i IN ring_carrier k)
        ==> (psem k (qcurve A B C x y) z <=>
             ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                     (SOME(z x,z y)))`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t; `z:num->A`]
                        SFC_PEV_CARRIER)) [`A:ptm`; `B:ptm`; `C:ptm`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[qcurve; psem; pev; ec_curve] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[] `(a:A) = a' /\ (b:A) = b' ==> (a = b <=> a' = b')`) THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts: doubling in characteristic 0, the quotient as the       *)
(* unique solution, and ec_add for a1 = a3 = 0 given the slope.             *)
(* ------------------------------------------------------------------------- *)

let PCHAIN_DOUBLE_EQ_0 = prove
 (`!k:A ring y.
        number_field k /\ y IN ring_carrier k
        ==> (ring_add k y y = ring_0 k <=> y = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_add k y y = ring_mul k (ring_of_int k (&2)) (y:A)`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               NUMBER_FIELD_IMP_FIELD; RING_OF_INT; NF_RING_OF_INT_EQ_0] THEN
  CONV_TAC INT_REDUCE_CONV);;

let SFC_EC_ADD = prove
 (`!k:A ring a b c X Y x y l.
        number_field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        X IN ring_carrier k /\ Y IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ l IN ring_carrier k /\
        (~(ring_sub k x X = ring_0 k) /\
         ring_mul k l (ring_sub k x X) = ring_sub k y Y \/
         x = X /\ y = Y /\ ~(Y = ring_0 k) /\
         ring_mul k l (ring_add k Y Y) =
         ring_add k (ring_add k (ring_mul k (ring_of_int k (&3))
                                            (ring_mul k X X))
                                (ring_mul k (ring_mul k (ring_of_int k (&2))
                                                        a) X))
                    b)
        ==> ec_add(k,ring_0 k,a,ring_0 k,b,c) (SOME(X,Y)) (SOME(x,y)) =
            SOME(ring_sub k (ring_sub k (ring_sub k (ring_mul k l l) a) X) x,
                 ring_sub k
                  (ring_mul k l
                    (ring_sub k X
                      (ring_sub k (ring_sub k (ring_sub k (ring_mul k l l) a)
                                              X) x)))
                  Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THENL
   [SUBGOAL_THEN `~(x:A = X)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(ring_sub k x X = ring_0 (k:A ring))` THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0];
      ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_div k (ring_sub k y Y) (ring_sub k x X) = (l:A)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[FIELD_DIV_EQ_RMUL; RING_SUB]; ALL_TAC];
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `~(ring_add k Y Y = ring_0 (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PCHAIN_DOUBLE_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN
    SUBGOAL_THEN
     `ring_add k Y (ring_add k Y (ring_add k (ring_mul k (ring_0 k) X)
                                             (ring_0 k))) =
      ring_add k Y (Y:A) /\
      ring_add k (ring_mul k (ring_of_num k 2) Y)
                 (ring_add k (ring_mul k (ring_0 k) X) (ring_0 k)) =
      ring_add k Y Y`
    (fun th -> REWRITE_TAC[th]) THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_div k
       (ring_sub k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k X 2))
           (ring_add k
             (ring_mul k (ring_of_num k 2) (ring_mul k a X)) b))
         (ring_mul k (ring_0 k) Y))
       (ring_add k Y Y) = (l:A)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC];
      ALL_TAC]] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The step formula.                                                         *)
(* ------------------------------------------------------------------------- *)

let QSTEP_SOUND = prove
 (`!k:A ring A B C X Y x y l x' y' z.
        number_field k /\ (!i. z i IN ring_carrier k) /\
        psem k (qstep A B X Y x y l x' y') z
        ==> ec_add(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                  (SOME(z X,z Y)) (SOME(z x,z y)) = SOME(z x',z y')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qstep; psem; pev] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SFC_EC_ADD THEN
  ASM_SIMP_TAC[SFC_PEV_CARRIER]);;

(* For two points on the curve whose sum is finite, qslope is the slope:    *)
(* if x = X then y = Y (y = -Y would give NONE), so Y + Y <> 0.             *)

let SFC_SLOPE = prove
 (`!k:A ring a b c X Y x y.
        number_field k /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(X,Y)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) (SOME(x,y)) /\
        ~(ec_add(k,ring_0 k,a,ring_0 k,b,c) (SOME(X,Y)) (SOME(x,y)) = NONE)
        ==> ~(ring_sub k x X = ring_0 k) /\
            ring_mul k (qslope k a b X Y x y) (ring_sub k x X) =
            ring_sub k y Y \/
            x = X /\ y = Y /\ ~(Y = ring_0 k) /\
            ring_mul k (qslope k a b X Y x y) (ring_add k Y Y) =
            ring_add k (ring_add k (ring_mul k (ring_of_int k (&3))
                                               (ring_mul k X X))
                                   (ring_mul k (ring_mul k
                                                 (ring_of_int k (&2)) a) X))
                       b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_ADD_EQ_NONE; ec_curve] THEN
  STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[qslope] THEN ASM_CASES_TAC `x:A = X` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN DISJ2_TAC THEN REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    SUBGOAL_THEN
     `ring_add k Y (ring_add k y (ring_add k (ring_mul k (ring_0 k) X)
                                             (ring_0 k))) =
      ring_add k Y (y:A)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_sub k y Y) (ring_add k Y y) = ring_0 (k:A ring)`
    MP_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_ADD; RING_SUB_EQ_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `~(ring_add k Y Y = ring_0 (k:A ring))` THEN
      ASM_SIMP_TAC[PCHAIN_DOUBLE_EQ_0];
      MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN RING_CARRIER_TAC];
    DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; FIELD_DIV_RMUL; RING_SUB]]);;

let QSTEP_COMPLETE = prove
 (`!k:A ring A B C X Y x y l x' y' z.
        number_field k /\ (!i. z i IN ring_carrier k) /\
        ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                (SOME(z X,z Y)) /\
        ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                (SOME(z x,z y)) /\
        ec_add(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
              (SOME(z X,z Y)) (SOME(z x,z y)) = SOME(z x',z y') /\
        z l = qslope k (pev k A z) (pev k B z) (z X) (z Y) (z x) (z y)
        ==> psem k (qstep A B X Y x y l x' y') z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t; `z:num->A`]
                        SFC_PEV_CARRIER)) [`A:ptm`; `B:ptm`; `C:ptm`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `pev k A z:A`; `pev k B z:A`; `pev k C z:A`;
                 `(z:num->A) X`; `(z:num->A) Y`; `(z:num->A) x`;
                 `(z:num->A) y`] SFC_SLOPE) THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  UNDISCH_THEN
   `(z:num->A) l = qslope k (pev k A z) (pev k B z) (z X) (z Y) (z x) (z y)`
   (SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `pev k A z:A`; `pev k B z:A`; `pev k C z:A`;
                 `(z:num->A) X`; `(z:num->A) Y`; `(z:num->A) x`;
                 `(z:num->A) y`; `(z:num->A) l`] SFC_EC_ADD) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[qstep; psem; pev] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Chains of multiples.                                                      *)
(* ------------------------------------------------------------------------- *)

let PCHAIN_GROUP_POW_1 = prove
 (`!G x:A. group_pow G x 1 = group_mul G x (group_id G)`,
  REWRITE_TAC[num_CONV `1`; group_pow]);;

let PCHAIN_LE_SUC = prove
 (`!P n. (!i. 1 <= i /\ i <= SUC n ==> P i) <=>
         (!i. 1 <= i /\ i <= n ==> P i) /\ P(SUC n)`,
  MESON_TAC[LE; LE_REFL; ARITH_RULE `!n. 1 <= SUC n`]);;

let QCHAIN_SOUND = prove
 (`!k:A ring A B C v j z.
        number_field k /\ (!i. z i IN ring_carrier k) /\
        psem k (qchain A B C v j) z
        ==> ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                    (SOME(z(v 1 0),z(v 1 1))) /\
            !i. 1 <= i /\ i <= SUC j
                ==> group_pow (ec_group(k,ring_0 k,pev k A z,ring_0 k,
                                        pev k B z,pev k C z))
                              (SOME(z(v 1 0),z(v 1 1))) i =
                    SOME(z(v i 0),z(v i 1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p /\ q ==> r ==> s`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `pev k A z:A`;
                 `ring_0 k:A`; `pev k B z:A`; `pev k C z:A`]
    EC_GROUP) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_0; SFC_PEV_CARRIER] THEN
  STRIP_TAC THEN SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[qchain] THEN ASM_SIMP_TAC[QCURVE] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= SUC 0 <=> i = 1`] THEN
    REWRITE_TAC[FORALL_UNWIND_THM2; PCHAIN_GROUP_POW_1] THEN
    ASM_REWRITE_TAC[ec_add];
    REWRITE_TAC[qchain; psem] THEN ONCE_REWRITE_TAC[PCHAIN_LE_SUC] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[CONJUNCT2 group_pow] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC j`) THEN
    REWRITE_TAC[LE_REFL; ARITH_RULE `1 <= SUC j`] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC QSTEP_SOUND THEN
    EXISTS_TAC `(v:num->num->num) (SUC j) 2` THEN ASM_REWRITE_TAC[]]);;

let QCHAIN_COMPLETE = prove
 (`!k:A ring A B C v j z.
        number_field k /\ (!i. z i IN ring_carrier k) /\
        ~(ec_disc(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z) =
          ring_0 k) /\
        ec_curve(k,ring_0 k,pev k A z,ring_0 k,pev k B z,pev k C z)
                (SOME(z(v 1 0),z(v 1 1))) /\
        (!i. 1 <= i /\ i <= SUC j
             ==> group_pow (ec_group(k,ring_0 k,pev k A z,ring_0 k,
                                     pev k B z,pev k C z))
                           (SOME(z(v 1 0),z(v 1 1))) i =
                 SOME(z(v i 0),z(v i 1)) /\
                 z(v i 2) = qslope k (pev k A z) (pev k B z)
                                   (z(v 1 0)) (z(v 1 1))
                                   (z(v i 0)) (z(v i 1)))
        ==> psem k (qchain A B C v j) z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ q /\ r /\ s /\ t ==> u <=>
                    p /\ q /\ r /\ s ==> t ==> u`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `pev k A z:A`;
                 `ring_0 k:A`; `pev k B z:A`; `pev k C z:A`]
    EC_GROUP_CURVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_0; SFC_PEV_CARRIER] THEN
  STRIP_TAC THEN SPEC_TAC(`j:num`,`j:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[qchain] THEN ASM_SIMP_TAC[QCURVE];
    ONCE_REWRITE_TAC[PCHAIN_LE_SUC] THEN REWRITE_TAC[qchain; psem] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "H")
      (MP_TAC o ONCE_REWRITE_RULE[CONJUNCT2 group_pow] o CONJUNCT1)) THEN
    USE_THEN "H" (MP_TAC o SPEC `SUC j`) THEN
    REWRITE_TAC[LE_REFL; ARITH_RULE `1 <= SUC j`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> SUBST1_TAC th THEN ASSUME_TAC th)
                               ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
      USE_THEN "H" ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC QSTEP_COMPLETE THEN EXISTS_TAC `C:ptm` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_0 k,pev k A z,ring_0 k,pev k B z,
                pev k C z)`;
      `SOME((z:num->A)(v 1 0),z(v 1 1))`; `SUC j`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN]]);;

(* ------------------------------------------------------------------------- *)
(* Soundness of the formula (POONEN_FM_SOUND).                               *)
(* ------------------------------------------------------------------------- *)

let PEV_PPROD = prove
 (`!k:A ring n z.
        z 0 IN ring_carrier k
        ==> pev k (pprod n) z =
            ring_product k (1..n) (\j. ring_add k (z 0) (ring_of_num k j))`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[pprod; pev; RING_PRODUCT_CLAUSES_NUMSEG_ALT; RING_OF_INT_1;
               ARITH_EQ; RING_ADD; RING_OF_NUM; RING_OF_INT_OF_NUM;
               ARITH_RULE `1 <= SUC n`]);;

let PEV_PPOW = prove
 (`!k:A ring t n z. pev k (ppow t n) z = ring_pow k (pev k t z) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ppow; pev; ring_pow; RING_OF_INT_1]);;

let POONEN_FIELD_SOLVE_L = prove
 (`!k u v w:A.
        field k /\ u IN ring_carrier k /\ v IN ring_carrier k /\
        w IN ring_carrier k /\ ~(u = ring_0 k) /\ ring_mul k u v = w
        ==> v = ring_div k w u`,
  FIELD_TAC);;

let POONEN_FIELD_SOLVE_R = prove
 (`!k u v w:A.
        field k /\ u IN ring_carrier k /\ v IN ring_carrier k /\
        w IN ring_carrier k /\ ~(u = ring_0 k) /\ ring_mul k v u = w
        ==> v = ring_div k w u`,
  FIELD_TAC);;

let POONEN_EC_MAP_SOME = prove
 (`!(h:A->B) P t u.
        ec_map h P = SOME(t,u) ==> ?x y. P = SOME(x,y) /\ h x = t /\ h y = u`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  MESON_TAC[]);;

let POONEN_ZPOW_X = prove
 (`!a b c P d x y.
        rational a /\ rational b /\ rational c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        group_zpow (ec_group(rational_field,&0,a,&0,b,c)) P d = SOME(x,y)
        ==> ?n y'. group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n =
                   SOME(x,y')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `group_zpow (ec_group(rational_field,&0,a,&0,b,c)) P d = SOME(x,y)` THEN
  DISJ_CASES_TAC(SPEC `d:int` INT_IMAGE) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
  ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_TAC THEN
  EXISTS_TAC `n:num` THENL
   [EXISTS_TAC `y:real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  SPEC_TAC(`group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n`,
           `Q:(real#real)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; option_DISTINCT;
              option_INJ; PAIR_EQ] THEN
  MESON_TAC[]);;

let POONEN_CHAIN_RATIONAL = prove
 (`!k:A ring h a b c P r R v z.
        number_field k /\ (!i. z i IN ring_carrier k) /\
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        (!Q. ec_curve(k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
                      ring_of_int k c) Q
             ==> ?d. group_pow (ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,
                                         ring_of_int k b,ring_of_int k c))
                               Q r =
                     ec_map h (group_zpow (ec_group(rational_field,&0,
                                real_of_int a,&0,real_of_int b,real_of_int c))
                               P d)) /\
        r = SUC R /\ psem k (qchain (Pconst a) (Pconst b) (Pconst c) v R) z
        ==> ?n x y. group_pow (ec_group(rational_field,&0,real_of_int a,&0,
                                        real_of_int b,real_of_int c)) P n =
                    SOME(x,y) /\
                    h x = z(v (SUC R) 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Pconst a`; `Pconst b`; `Pconst c`;
                 `v:num->num->num`; `R:num`; `z:num->A`] QCHAIN_SOUND) THEN
  ASM_REWRITE_TAC[pev] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `SUC R`)) THEN
  REWRITE_TAC[LE_REFL; ARITH_RULE `1 <= SUC R`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `SOME((z:num->A)((v:num->num->num) 1 0),z(v 1 1))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:int` MP_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP POONEN_EC_MAP_SOME o SYM) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                `P:(real#real)option`; `d:int`; `x:real`; `y:real`]
    POONEN_ZPOW_X) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `y':real`] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `x:real`; `y':real`] THEN
  ASM_REWRITE_TAC[]);;

let POONEN_FM_SOUND = prove
 (`!k:A ring h a b c P r.
        number_field k /\ ring_monomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,
                 real_of_int c) P /\
        (!Q. ec_curve(k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
                      ring_of_int k c) Q
             ==> ?d. group_pow (ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,
                                         ring_of_int k b,ring_of_int k c))
                               Q r =
                     ec_map h (group_zpow (ec_group(rational_field,&0,
                                real_of_int a,&0,real_of_int b,real_of_int c))
                               P d))
        ==> ?G0. !g R z.
              G0 <= g /\ r = SUC R /\ (!i. z i IN ring_carrier k) /\
              z 0 IN ring_carrier(ring_of_integers k) /\
              psem k (poonen_fm a b c g
                       (extension_degree (subfield_generated k {},k) I)
                       R) z
              ==> ?m. z 0 = ring_of_int k m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ring_monomorphism]) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `real_of_int c`] POONEN_SOUND_RATIONAL) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `G0:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`g:num`; `R:num`; `z:num->A`] THEN
  REWRITE_TAC[poonen_fm; psem; pev] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC `r = SUC R` THEN DISCH_THEN SUBST_ALL_TAC THEN
  MAP_EVERY (fun q -> MP_TAC(ISPECL
    [`k:A ring`; `h:real->A`; `a:int`; `b:int`; `c:int`;
     `P:(real#real)option`; `SUC R`; `R:num`; mk_comb(`pidx`,q);
     `z:num->A`] POONEN_CHAIN_RATIONAL)) [`2`; `1`; `0`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n0:num`; `x0:real`; `y0:real`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n1:num`; `x1:real`; `y1:real`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`n2:num`; `x2:real`; `y2:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:num->A) 0 IN ring_carrier k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `pev k (pprod N) z =
    ring_product k (1..N) (\j. ring_add k ((z:num->A) 0) (ring_of_num k j))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC PEV_PPROD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PEV_PPOW; pev]) THEN
  SUBGOAL_THEN `~(g = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul k (ring_of_int k (&0)) ((z:num->A) (pidx 3 0 0)) =
                 ring_of_int k (&1)` THEN
    ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_OF_INT_1] THEN
    ASM_SIMP_TAC[GSYM FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:num->A) (pidx 3 0 0) =
    ring_div k (ring_of_num k 1) (ring_of_num k g)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POONEN_FIELD_SOLVE_L THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT] THEN
    ASM_SIMP_TAC[NF_RING_OF_INT_EQ_0; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:num->A) (pidx 3 0 1) =
    ring_div k (ring_of_num k (FACT N))
     (ring_product k (1..N) (\j. ring_add k (z 0) (ring_of_num k j)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POONEN_FIELD_SOLVE_R THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:num->A) (pidx 3 0 2) =
    ring_div k (z (pidx 1 (SUC R) 0)) (z (pidx 2 (SUC R) 0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POONEN_FIELD_SOLVE_R THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:real->A) (&0) = ring_0 k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0:int`) THEN
    REWRITE_TAC[int_of_num_th; RING_OF_INT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x0 = &0) /\ ~(x1 = &0) /\ ~(x2 = &0)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~((h:real->A) x0 = ring_0 k) /\ ~(h x1 = ring_0 k) /\
                  ~(h x2 = ring_0 k)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x = &0 ==> (h:real->A) x = ring_0 k` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t THEN DISCH_THEN SUBST_ALL_TAC)
   [`(z:num->A) (pidx 3 0 0) =
     ring_div k (ring_of_num k 1) (ring_of_num k g)`;
    `(z:num->A) (pidx 3 0 1) =
     ring_div k (ring_of_num k (FACT N))
      (ring_product k (1..N) (\j. ring_add k (z 0) (ring_of_num k j)))`;
    `(z:num->A) (pidx 3 0 2) =
     ring_div k (z (pidx 1 (SUC R) 0)) (z (pidx 2 (SUC R) 0))`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`g:num`; `P:(real#real)option`; `n0:num`; `n1:num`; `n2:num`;
     `x0:real`; `y0:real`; `x1:real`; `y1:real`; `x2:real`; `y2:real`;
     `(z:num->A) 0`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ABBREV_TAC
   `w = ring_sub k (ring_div k (z (pidx 1 (SUC R) 0)) (z (pidx 2 (SUC R) 0)))
                   ((z:num->A) 0)` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_SUB; RING_DIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2; RING_OF_INT_0; RING_OF_INT_1] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(z:num->A)(pidx 3 0 3)`; `ring_mul k w w:A`]
    RING_LINV_UNIQUE) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Completeness of the formula (POONEN_FM_COMPLETE).                         *)
(* ------------------------------------------------------------------------- *)

let POONEN_EC_MAP_HOM = prove
 (`!k:A ring h a b c.
        number_field k /\ ring_monomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0)
        ==> group_homomorphism
             (ec_group(rational_field,&0,real_of_int a,&0,real_of_int b,
                       real_of_int c),
              ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
                       ring_of_int k c)) (ec_map h) /\
            ~(ec_disc(k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
                      ring_of_int k c) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(h:real->A) (&0) = ring_0 k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0:int`) THEN
    REWRITE_TAC[int_of_num_th; RING_OF_INT_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
               ring_of_int k c) =
      ec_group(k,(h:real->A)(&0),h(real_of_int a),h(&0),h(real_of_int b),
               h(real_of_int c))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD; RATIONAL_NUM;
                    RATIONAL_REAL_OF_INT; RATIONAL_FIELD_CLAUSES];
    SUBGOAL_THEN
     `ec_disc(k,ring_0 k,ring_of_int k a,ring_0 k,ring_of_int k b,
              ring_of_int k c) =
      ec_disc(k,(h:real->A)(&0),h(real_of_int a),h(&0),h(real_of_int b),
              h(real_of_int c))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `&0`;
                   `real_of_int a`; `&0`; `real_of_int b`; `real_of_int c`]
      EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM; RATIONAL_REAL_OF_INT;
                    RATIONAL_FIELD_CLAUSES]]);;

let POONEN_CHAIN_COMPLETE = prove
 (`!k:A ring h a b c P n R v z xs ys.
        number_field k /\ ring_monomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,
                 real_of_int c) P /\
        (!i. z i IN ring_carrier k) /\
        (!j. 1 <= j /\ j <= SUC R
             ==> group_pow (ec_group(rational_field,&0,real_of_int a,&0,
                                     real_of_int b,real_of_int c)) P (n * j) =
                 SOME(xs j,ys j) /\
                 z(v j 0) = h(xs j) /\ z(v j 1) = h(ys j) /\
                 z(v j 2) = qslope k (ring_of_int k a) (ring_of_int k b)
                                   (z(v 1 0)) (z(v 1 1)) (z(v j 0)) (z(v j 1)))
        ==> psem k (qchain (Pconst a) (Pconst b) (Pconst c) v R) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                       LABEL_TAC "j" (last(CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:int`; `b:int`; `c:int`]
    POONEN_EC_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `real_of_int a`; `&0`; `real_of_int b`;
                `real_of_int c`] EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_REAL_OF_INT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_of_int k a:A`; `ring_0 k:A`;
                 `ring_of_int k b:A`; `ring_of_int k c:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_0; RING_OF_INT] THEN STRIP_TAC THEN
  ABBREV_TAC `EQ = ec_group(rational_field,&0,real_of_int a,&0,real_of_int b,
                            real_of_int c)` THEN
  ABBREV_TAC `EK = ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,
                            ring_of_int k b,ring_of_int (k:A ring) c)` THEN
  SUBGOAL_THEN `(P:(real#real)option) IN group_carrier EQ` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SOME((z:num->A)((v:num->num->num) 1 0),z(v 1 1)) =
    ec_map h (group_pow (EQ:((real#real)option)group) P n)`
  ASSUME_TAC THENL
   [USE_THEN "j" (MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[LE_REFL; ARITH_RULE `1 <= SUC R`; MULT_CLAUSES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ec_map];
    ALL_TAC] THEN
  MATCH_MP_TAC QCHAIN_COMPLETE THEN ASM_REWRITE_TAC[pev] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ec_map (h:real->A)
                  (group_pow (EQ:((real#real)option)group) P n) IN
                  group_carrier EK`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism] o
        check (can (find_term ((=) `group_homomorphism:
          ((real#real)option)group#((A#A)option)group
          ->(((real#real)option)->((A#A)option))->bool`)) o concl)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_POW];
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  USE_THEN "j" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`group_pow (EQ:((real#real)option)group) P n`; `i:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  SIMP_TAC[GROUP_POW; ASSUME `(P:(real#real)option) IN group_carrier EQ`;
           GSYM GROUP_POW_MUL] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ec_map]);;

let POONEN_PRODUCT_NUM = prove
 (`!k:A ring M n.
        ring_product k (1..n)
          (\j. ring_add k (ring_of_num k M) (ring_of_num k j)) =
        ring_of_num k (nproduct(1..n) (\j. M + j))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES_NUMSEG_ALT; NPRODUCT_CLAUSES_NUMSEG;
               ARITH_EQ; ARITH_RULE `1 <= SUC n`; RING_ADD; RING_OF_NUM;
               RING_OF_NUM_1] THEN
  REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_ADD] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN SIMP_TAC[RING_ADD; RING_OF_NUM]);;

let POONEN_DENOM_X_NZ = prove
 (`!a b c x y.
        integer a /\ integer b /\ integer c /\
        ec_curve(rational_field,&0,a,&0,b,c) (SOME(x,y)) /\
        1 < ec_denom(SOME(x,y))
        ==> ~(x = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `b:real`; `c:real`; `x:real`; `y:real`]
    EC_DENOM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  UNDISCH_TAC `1 < ec_denom(SOME(x:real,y:real))` THEN
  SPEC_TAC(`ec_denom(SOME(x:real,y:real))`,`e:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `n:int`] THEN STRIP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(&e = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m:int = &0` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `&0 = real_of_int m / &e pow 2` THEN
    ASM_SIMP_TAC[REAL_FIELD `~(e = &0) ==> (&0 = m / e pow 2 <=> m = &0)`] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  UNDISCH_TAC `coprime(&0:int,&e)` THEN
  REWRITE_TAC[INT_COPRIME_0; GSYM num_divides; DIVIDES_ONE] THEN
  ASM_ARITH_TAC);;

let PIDX_DECODE = prove
 (`!q j s. NUMFST(pidx q j s) = q /\ NUMFST(NUMSND(pidx q j s)) = j /\
           NUMSND(NUMSND(pidx q j s)) = s /\ ~(pidx q j s = 0)`,
  REWRITE_TAC[pidx; NUMPAIR_DEST] THEN
  REWRITE_TAC[NUMPAIR; MULT_EQ_0; EXP_EQ_0] THEN ARITH_TAC);;

let POONEN_OPTION_SOME = prove
 (`!Q:(A#B)option. ~(Q = NONE) ==> ?x y. Q = SOME(x,y)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MESON_TAC[]);;

let POONEN_MULTIPLE_COORDS = prove
 (`!a b c P n.
        rational a /\ rational b /\ rational c /\
        ~(ec_disc(rational_field,&0,a,&0,b,c) = &0) /\
        ec_curve(rational_field,&0,a,&0,b,c) P /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(rational_field,&0,a,&0,b,c)) P n =
                   NONE)) /\
        ~(n = 0)
        ==> ?xs ys. !j. rational(xs j) /\ rational(ys j) /\
                        (1 <= j
                         ==> group_pow (ec_group(rational_field,&0,a,&0,b,c))
                                       P (n * j) =
                             SOME(xs j,ys j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `a:real`; `&0`; `b:real`; `c:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `1 <= j` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`&0`; `&0`] THEN REWRITE_TAC[RATIONAL_NUM]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n * j:num`) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_TAC `y:real`) o
    MATCH_MP POONEN_OPTION_SOME) THEN
  MAP_EVERY EXISTS_TAC [`x:real`; `y:real`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,&0,a,&0,b,c)`;
                 `P:(real#real)option`; `n * j:num`] GROUP_POW) THEN
  ASM_REWRITE_TAC[IN; EC_CURVE_RATIONAL_SOME] THEN SIMP_TAC[]);;

let POONEN_FM_COMPLETE =
  let dendiv_tac u nn =
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`;
                   `real_of_int b`; `real_of_int c`; `X0:real`; `Y0:real`;
                   u; nn] POONEN_DENDIV_DIV) THEN
    ASM_SIMP_TAC[INTEGER_REAL_OF_INT; GSYM RING_OF_INT_OF_NUM;
                 RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; NF_RING_DIVIDES_NUM; MULT_EQ_0;
                 EXP_EQ_0] THEN
    DISCH_THEN SUBST1_TAC
  and xpow_tac x y x' y' kk =
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`;
                   `real_of_int b`; `real_of_int c`; x; y; x'; y'; kk]
      POONEN_DENDIV_XPOW) THEN
    ASM_SIMP_TAC[INTEGER_REAL_OF_INT; RING_POW_1; EXP_1] in
  prove
 (`!k:A ring h a b c P g D m R.
        number_field k /\ ring_monomorphism(rational_field,k) h /\
        (!m. h(real_of_int m) = ring_of_int k m) /\
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,
                 real_of_int c) P /\
        (!n. ~(n = 0)
             ==> ~(group_pow (ec_group(rational_field,&0,real_of_int a,&0,
                                       real_of_int b,real_of_int c)) P n =
                   NONE)) /\
        2 <= g /\ 2 <= D /\ coprime(g,D) /\
        (!p. prime p /\ ~(p divides D)
             ==> ~rat_pmult p 1 (ec_disc(rational_field,&0,real_of_int a,&0,
                                         real_of_int b,real_of_int c))) /\
        ~(m = 0) /\
        (D * FACT(extension_degree (subfield_generated k {},k) I))
        divides m
        ==> ?z. (!i. z i IN ring_carrier k) /\
                z 0 = ring_of_num k (m EXP 2) /\
                psem k (poonen_fm a b c g
                         (extension_degree (subfield_generated k {},k)
                                           I) R) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ring_monomorphism]) THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  MP_TAC(SPECL [`&0`; `real_of_int a`; `&0`; `real_of_int b`;
                `real_of_int c`] EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_REAL_OF_INT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:real->A) (&0) = ring_0 k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0:int`) THEN
    REWRITE_TAC[int_of_num_th; RING_OF_INT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. rational x ==> (h:real->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(rational_field,k) (h:real->A)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                IN_RATIONAL_FIELD] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. rational x /\ ~(x = &0) ==> ~((h:real->A) x = ring_0 k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_monomorphism(rational_field,k) (h:real->A)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:real`; `&0`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_NUM];
    ALL_TAC] THEN
  ABBREV_TAC `EQ = ec_group(rational_field,&0,real_of_int a,&0,real_of_int b,
                            real_of_int c)` THEN
  SUBGOAL_THEN `(P:(real#real)option) IN group_carrier EQ` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  ABBREV_TAC `B0 = group_pow (EQ:((real#real)option)group) P (SUC R)` THEN
  SUBGOAL_THEN
   `(B0:(real#real)option) IN group_carrier EQ /\
    (!n. ~(n = 0) ==> ~(group_pow EQ B0 n = NONE)) /\
    (!n. group_pow EQ B0 n = group_pow EQ P (n * SUC R))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B0" THEN ASM_SIMP_TAC[GROUP_POW; GSYM GROUP_POW_MUL] THEN
    REWRITE_TAC[MULT_SYM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC R * n` o check
     (can (find_term ((=) `NONE:(real#real)option`)) o concl)) THEN
    ASM_REWRITE_TAC[MULT_EQ_0; NOT_SUC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `!n. group_pow (EQ:((real#real)option)group) B0 n =
                   group_pow EQ P (n * SUC R)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPECL [`D:num`; `N:num`; `m:num`] PRODUCT_SHIFT_SQUARE_BAD_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(U = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `coprime(0,D)` THEN
    REWRITE_TAC[COPRIME_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                `B0:(real#real)option`; `(g:num) * U`]
    EC_DENOM_MULTIPLE_EXISTS) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; MULT_EQ_0] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(B0:(real#real)option) IN group_carrier EQ` THEN
      ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP PRIME_DIVPROD o
      CONJ (ASSUME `prime p`)) THENL
     [UNDISCH_TAC `coprime(g,D)`; UNDISCH_TAC `coprime(U,D)`] THEN
    REWRITE_TAC[COPRIME_PRIME_EQ] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,
                     real_of_int c) (group_pow EQ B0 n) /\
            ~(ec_denom(group_pow (EQ:((real#real)option)group) B0 n) = 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`EQ:((real#real)option)group`; `B0:(real#real)option`;
                   `n:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                  `group_pow (EQ:((real#real)option)group) B0 n`]
      EC_DENOM_EQ_0) THEN
    ASM_SIMP_TAC[INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  ABBREV_TAC
   `e0 = ec_denom(group_pow (EQ:((real#real)option)group) B0 n0)` THEN
  SUBGOAL_THEN `~(e0 = 0) /\ 2 <= e0` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n0:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `g:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_LE_IMP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `g * U:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                `B0:(real#real)option`; `n0:num`; `2 * N + 1`]
    EC_DENOM_POWER_MULTIPLE) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; ARITH_RULE `1 <= 2 * N + 1`;
                  ARITH_RULE `(2 * N + 1) - 1 = 2 * N`] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(B0:(real#real)option) IN group_carrier EQ` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  DISCH_TAC THEN
  ABBREV_TAC `n1 = n0 * e0 EXP (2 * N)` THEN
  SUBGOAL_THEN `~(n1 = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n1" THEN ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `e1 = ec_denom(group_pow (EQ:((real#real)option)group) B0 n1)` THEN
  SUBGOAL_THEN `~(e1 = 0) /\ e0 EXP (2 * N + 1) <= e1 /\ 2 <= e1`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n1:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_LE_IMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `2 <= x ==> x <= y ==> 2 <= y`) THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `e0:num` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
    REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                `B0:(real#real)option`; `n1:num`; `n1 * m:num`]
    EC_DENOM_DIVIDES) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(B0:(real#real)option) IN group_carrier EQ` THEN
      ASM_REWRITE_TAC[IN];
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    DISCH_TAC] THEN
  ABBREV_TAC `n2 = n1 * m:num` THEN
  SUBGOAL_THEN `~(n2 = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n2" THEN ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `e2 = ec_denom(group_pow (EQ:((real#real)option)group) B0 n2)` THEN
  SUBGOAL_THEN `~(e2 = 0) /\ 2 <= e2` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n2:num` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `e1:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LE_IMP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPEC
     (mk_comb(mk_comb(mk_comb(`group_pow:((real#real)option)group->
        (real#real)option->num->(real#real)option`,
        `EQ:((real#real)option)group`),`B0:(real#real)option`),t))
     POONEN_OPTION_SOME)) [`n2:num`; `n1:num`; `n0:num`] THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X0:real` (X_CHOOSE_TAC `Y0:real`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `X1:real` (X_CHOOSE_TAC `Y1:real`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `X2:real` (X_CHOOSE_TAC `Y2:real`)) THEN
  SUBGOAL_THEN
   `ec_denom(SOME(X0:real,Y0:real)) = e0 /\
    ec_denom(SOME(X1:real,Y1:real)) = e1 /\
    ec_denom(SOME(X2:real,Y2:real)) = e2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ec_denom(group_pow (EQ:((real#real)option)group) B0 n0) =
                   e0`;
      UNDISCH_TAC `ec_denom(group_pow (EQ:((real#real)option)group) B0 n1) =
                   e1`;
      UNDISCH_TAC `ec_denom(group_pow (EQ:((real#real)option)group) B0 n2) =
                   e2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X Y n. ~(n = 0) /\ group_pow EQ B0 n = SOME(X,Y)
            ==> ec_curve(rational_field,&0,real_of_int a,&0,real_of_int b,
                         real_of_int c) (SOME(X,Y)) /\ rational X`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ec_denom:(real#real)option->num`)) (concl th))) THEN
    ASM_REWRITE_TAC[EC_CURVE_RATIONAL_SOME] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (x,y,n) ->
    FIRST_ASSUM(MP_TAC o SPECL [x; y; n] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `rational:real->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC])
   [`X0:real`,`Y0:real`,`n0:num`; `X1:real`,`Y1:real`,`n1:num`;
    `X2:real`,`Y2:real`,`n2:num`] THEN
  SUBGOAL_THEN `~(X0 = &0) /\ ~(X1 = &0) /\ ~(X2 = &0)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC POONEN_DENOM_X_NZ THENL
     [MAP_EVERY EXISTS_TAC [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                            `Y0:real`];
      MAP_EVERY EXISTS_TAC [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                            `Y1:real`];
      MAP_EVERY EXISTS_TAC [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                            `Y2:real`]] THEN
    ASM_REWRITE_TAC[INTEGER_REAL_OF_INT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                `SOME(X1:real,Y1:real)`; `m:num`; `X1:real`; `Y1:real`;
                `X2:real`; `Y2:real`] EC_XRATIO_SQUARE) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `group_pow (EQ:((real#real)option)group) B0 n1 =
                 SOME(X1,Y1)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:int`
    (X_CHOOSE_THEN `s:int` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `real_of_int c`; `X1:real`; `Y1:real`; `X2:real`; `m:num`;
                 `r:int`; `s:int`] POONEN_CONG_COMPLETE) THEN
  ASM_REWRITE_TAC[INTEGER_REAL_OF_INT] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MAP_EVERY (fun (n,xs,ys) ->
    MP_TAC(SPECL [`real_of_int a`; `real_of_int b`; `real_of_int c`;
                  `P:(real#real)option`; n] POONEN_MULTIPLE_COORDS) THEN
    ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
    DISCH_THEN(X_CHOOSE_THEN xs (X_CHOOSE_TAC ys)))
   [`n0:num`,`xs0:num->real`,`ys0:num->real`;
    `n1:num`,`xs1:num->real`,`ys1:num->real`;
    `n2:num`,`xs2:num->real`,`ys2:num->real`] THEN
  SUBGOAL_THEN
   `xs0(SUC R) = X0:real /\ ys0(SUC R) = Y0:real /\
    xs1(SUC R) = X1:real /\ ys1(SUC R) = Y1:real /\
    xs2(SUC R) = X2:real /\ ys2(SUC R) = Y2:real`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!n. group_pow (EQ:((real#real)option)group) B0 n =
          group_pow EQ P (n * SUC R)`
    ASSUME_TAC THENL
     [EXPAND_TAC "B0" THEN ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
      REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    MAP_EVERY (fun (n,xs) ->
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC R` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) xs)) (concl th)))) [`n2:num`,`xs2:num->real`;
      `n1:num`,`xs1:num->real`; `n0:num`,`xs0:num->real`] THEN
    REWRITE_TAC[ARITH_RULE `1 <= SUC R`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(ASSUME `!n. group_pow (EQ:((real#real)option)group) B0 n =
                                 group_pow EQ P (n * SUC R)`)] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = \i. if i = 0 then ring_of_num k (m EXP 2)
            else if NUMFST i = 3 then
              (if NUMSND(NUMSND i) = 0
               then ring_div k (ring_of_num k 1) (ring_of_num k g)
               else if NUMSND(NUMSND i) = 1
               then ring_div k (ring_of_num k (FACT N))
                     (ring_of_num k (nproduct(1..N) (\j. m EXP 2 + j)))
               else if NUMSND(NUMSND i) = 2
               then ring_div k ((h:real->A) X1) (h X2)
               else ring_inv k
                     (ring_pow k (ring_sub k (ring_div k (h X1) (h X2))
                                             (ring_of_num k (m EXP 2))) 2))
            else if NUMFST i = 0 then
              (if NUMSND(NUMSND i) = 0 then h(xs0(NUMFST(NUMSND i)))
               else if NUMSND(NUMSND i) = 1 then h(ys0(NUMFST(NUMSND i)))
               else qslope k (ring_of_int k a) (ring_of_int k b)
                          (h(xs0 1)) (h(ys0 1))
                          (h(xs0(NUMFST(NUMSND i))))
                          (h(ys0(NUMFST(NUMSND i)))))
            else if NUMFST i = 1 then
              (if NUMSND(NUMSND i) = 0 then h(xs1(NUMFST(NUMSND i)))
               else if NUMSND(NUMSND i) = 1 then h(ys1(NUMFST(NUMSND i)))
               else qslope k (ring_of_int k a) (ring_of_int k b)
                          (h(xs1 1)) (h(ys1 1))
                          (h(xs1(NUMFST(NUMSND i))))
                          (h(ys1(NUMFST(NUMSND i)))))
            else
              (if NUMSND(NUMSND i) = 0 then h(xs2(NUMFST(NUMSND i)))
               else if NUMSND(NUMSND i) = 1 then h(ys2(NUMFST(NUMSND i)))
               else qslope k (ring_of_int k a) (ring_of_int k b)
                          (h(xs2 1)) (h(ys2 1))
                          (h(xs2(NUMFST(NUMSND i))))
                          (h(ys2(NUMFST(NUMSND i)))))`
  THEN
  SUBGOAL_THEN
   `(z:num->A) 0 = ring_of_num k (m EXP 2) /\
    z(pidx 3 0 0) = ring_div k (ring_of_num k 1) (ring_of_num k g) /\
    z(pidx 3 0 1) = ring_div k (ring_of_num k (FACT N))
                     (ring_of_num k (nproduct(1..N) (\j. m EXP 2 + j))) /\
    z(pidx 3 0 2) = ring_div k ((h:real->A) X1) (h X2) /\
    z(pidx 3 0 3) = ring_inv k
                     (ring_pow k (ring_sub k (ring_div k (h X1) (h X2))
                                             (ring_of_num k (m EXP 2))) 2) /\
    (!j. z(pidx 0 j 0) = h(xs0 j) /\ z(pidx 0 j 1) = h(ys0 j) /\
         z(pidx 0 j 2) = qslope k (ring_of_int k a) (ring_of_int k b)
                                (h(xs0 1)) (h(ys0 1)) (h(xs0 j)) (h(ys0 j))) /\
    (!j. z(pidx 1 j 0) = h(xs1 j) /\ z(pidx 1 j 1) = h(ys1 j) /\
         z(pidx 1 j 2) = qslope k (ring_of_int k a) (ring_of_int k b)
                                (h(xs1 1)) (h(ys1 1)) (h(xs1 j)) (h(ys1 j))) /\
    (!j. z(pidx 2 j 0) = h(xs2 j) /\ z(pidx 2 j 1) = h(ys2 j) /\
         z(pidx 2 j 2) = qslope k (ring_of_int k a) (ring_of_int k b)
                                (h(xs2 1)) (h(ys2 1)) (h(xs2 j)) (h(ys2 j)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[PIDX_DECODE] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:real->A) X0 IN ring_carrier k /\ h X1 IN ring_carrier k /\
    h X2 IN ring_carrier k /\
    (!j. h((xs0:num->real) j) IN ring_carrier k /\
         h((ys0:num->real) j) IN ring_carrier k) /\
    (!j. h((xs1:num->real) j) IN ring_carrier k /\
         h((ys1:num->real) j) IN ring_carrier k) /\
    (!j. h((xs2:num->real) j) IN ring_carrier k /\
         h((ys2:num->real) j) IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `z:num->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. (z:num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN GEN_TAC THEN BETA_TAC THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[qslope] THEN
    REPEAT COND_CASES_TAC THEN
    REPEAT(FIRST [CONJ_TAC; MATCH_ACCEPT_TAC RING_OF_NUM;
                  MATCH_ACCEPT_TAC RING_OF_INT; MATCH_MP_TAC RING_INV;
                  MATCH_MP_TAC RING_POW; MATCH_MP_TAC RING_SUB;
                  MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_MUL;
                  MATCH_MP_TAC RING_DIV]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[poonen_fm; psem; pev] THEN
  MAP_EVERY (fun (n,xs,ys) ->
    CONJ_TAC THENL
     [MATCH_MP_TAC POONEN_CHAIN_COMPLETE THEN
      MAP_EVERY EXISTS_TAC [`h:real->A`; `P:(real#real)option`; n; xs; ys] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC])
   [`n0:num`,`xs0:num->real`,`ys0:num->real`;
    `n1:num`,`xs1:num->real`,`ys1:num->real`;
    `n2:num`,`xs2:num->real`,`ys2:num->real`] THEN
  SUBGOAL_THEN
   `pev k (pprod N) z =
    ring_of_num k (nproduct(1..N) (\j. m EXP 2 + j)):A`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[PEV_PPROD; POONEN_PRODUCT_NUM]; ALL_TAC] THEN
  REWRITE_TAC[PEV_PPOW; pev] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((h:real->A) X0 = ring_0 k) /\ ~(h X1 = ring_0 k) /\
                ~(h X2 = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(n = 0) ==> ~(ring_of_num k n = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_SIMP_TAC[NF_RING_OF_INT_EQ_0; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nproduct(1..N) (\j. m EXP 2 + j) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[NPRODUCT_EQ_0_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(g = 0) /\ ~(FACT N = 0) /\ ~(1 = 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FACT_NZ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_0] THEN
  REPEAT CONJ_TAC
  THENL
  [MATCH_MP_TAC FIELD_DIV_LMUL THEN ASM_SIMP_TAC[RING_OF_NUM];
   ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_OF_NUM];
   ASM_REWRITE_TAC[];
   dendiv_tac `ring_of_num k g:A` `1` THEN
   REWRITE_TAC[MULT_CLAUSES] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
   EXISTS_TAC `e0:num` THEN CONJ_TAC THENL
    [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `g * U:num` THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
     REWRITE_TAC[DIVIDES_REFL];
     REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
     REWRITE_TAC[DIVIDES_REFL]];
   ASM_SIMP_TAC[];
   MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_SIMP_TAC[RING_OF_NUM];
   ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_OF_NUM];
   ASM_REWRITE_TAC[];
   dendiv_tac `ring_of_num k (nproduct(1..N) (\j. m EXP 2 + j)):A`
              `FACT N` THEN
   MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `U * FACT N` THEN
   ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC(NUMBER_RULE
    `!U e F:num. U divides e ==> (U * F) divides (F * e)`) THEN
   MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `e0:num` THEN CONJ_TAC THENL
    [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `g * U:num` THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
     REWRITE_TAC[DIVIDES_REFL];
     REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
     REWRITE_TAC[DIVIDES_REFL]];
   ASM_SIMP_TAC[FIELD_POW_EQ_0];
   ASM_REWRITE_TAC[];
   xpow_tac `X0:real` `Y0:real` `X1:real` `Y1:real` `2 * N + 1`;
   ASM_REWRITE_TAC[];
   ASM_REWRITE_TAC[];
   xpow_tac `X1:real` `Y1:real` `X2:real` `Y2:real` `1`;
   MATCH_MP_TAC FIELD_DIV_RMUL THEN ASM_REWRITE_TAC[];
   FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
   ABBREV_TAC `w = ring_sub k (ring_div k ((h:real->A) X1) (h X2))
                              (ring_of_num k (m EXP 2))` THEN
   SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
    [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_SUB; RING_DIV; RING_OF_NUM];
     ALL_TAC] THEN
   ASM_SIMP_TAC[RING_POW_2] THEN
   ASM_CASES_TAC `ring_mul k w w = ring_0 (k:A ring)` THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
   ASM_SIMP_TAC[FIELD_MUL_LINV; RING_MUL; RING_OF_NUM_1; FIELD_INV_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The integers are diophantine over O_k.                                    *)
(* ------------------------------------------------------------------------- *)

let POONEN_SQUARE_NUM = prove
 (`!k:A ring B n.
        ring_mul k (ring_of_num k (B EXP 2)) (ring_pow k (ring_of_int k n) 2) =
        ring_of_num k ((B * num_of_int(abs n)) EXP 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_POW;
              GSYM RING_OF_INT_MUL] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_POW; GSYM INT_OF_NUM_MUL] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  REWRITE_TAC[INT_POW_MUL; INT_POW2_ABS]);;

let POONEN_RING_STEP = prove
 (`!r u y:A.
        u IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_mul r (ring_of_int r (&2)) u) y =
            ring_sub r
             (ring_sub r
               (ring_mul r u (ring_pow r (ring_add r y (ring_1 r)) 2))
                         (ring_mul r u (ring_pow r y 2)))
             u`,
  RING_TAC);;

let POONEN_SET = prove
 (`!k:A ring a b c.
        number_field k /\
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        group_rank(ec_group(rational_field,&0,real_of_int a,&0,real_of_int b,
                            real_of_int c)) = 1 /\
        finitely_generated_group(ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,
                                          ring_of_int k b,ring_of_int k c)) /\
        group_rank(ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,
                            ring_of_int k b,ring_of_int k c)) = 1
        ==> ?B s. ~(B = 0) /\ diophantine (ring_of_integers k) s /\
                  (!x. x IN s ==> ?n. x one = ring_of_int k n) /\
                  (!m. (\v:1. ring_of_num k ((B * m) EXP 2)) IN s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC o
    MATCH_MP RATIONAL_FIELD_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `real_of_int c`] EC_RANK_ONE_MULTIPLE) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(real#real)option`
    (X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `N = extension_degree (subfield_generated (k:A ring) {},k) I` THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:int`; `b:int`; `c:int`;
                 `P:(real#real)option`; `r:num`] POONEN_FM_SOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `G0:num`) THEN
  SUBGOAL_THEN
   `?d:int. real_of_int d =
            ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                    real_of_int c)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `int_of_real(ec_disc(rational_field,&0,real_of_int a,&0,
                                    real_of_int b,real_of_int c))` THEN
    REWRITE_TAC[GSYM(CONJUNCT2 int_tybij)] THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
                RATIONAL_FIELD_OPS] THEN
    MP_TAC(SPEC `a:int` INTEGER_REAL_OF_INT) THEN
    MP_TAC(SPEC `b:int` INTEGER_REAL_OF_INT) THEN
    MP_TAC(SPEC `c:int` INTEGER_REAL_OF_INT) THEN
    REPEAT DISCH_TAC THEN INTEGER_CLOSED_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                           real_of_int c) = &0)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (find_term ((=) `ec_disc:real ring#real#real#real#real#real->real`))
          (concl th))) THEN
    REWRITE_TAC[int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= num_of_int(abs d)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `D = 2 * num_of_int(abs d)` THEN
  SUBGOAL_THEN `2 <= D` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `g = D * G0 + D + 1` THEN
  SUBGOAL_THEN `2 <= g /\ coprime(g,D) /\ G0 <= g` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      REWRITE_TAC[NUMBER_RULE `!D G:num. coprime(D * G + D + 1,D)`];
      MATCH_MP_TAC(ARITH_RULE `(G0:num) <= x ==> G0 <= x + D + 1`) THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(G0:num) = 1 * G0`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p divides D)
        ==> ~rat_pmult p 1 (ec_disc(rational_field,&0,real_of_int a,&0,
                                    real_of_int b,real_of_int c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `real_of_int d`)) THEN
    ASM_SIMP_TAC[RAT_PMULT_INT] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(p divides D)` THEN REWRITE_TAC[] THEN
    EXPAND_TAC "D" THEN MATCH_MP_TAC DIVIDES_LMUL THEN
    REWRITE_TAC[num_divides] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS];
    ALL_TAC] THEN
  SUBGOAL_THEN `SUC(r - 1) = r` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `D * FACT N` THEN
  EXISTS_TAC
   `{x:1->A | x one IN ring_carrier(ring_of_integers k) /\
              ?z. (!i. z i IN ring_carrier k) /\ z 0 = x one /\
                  psem k (Por (Peq (Pvar 0) (Pconst(&0)))
                              (poonen_fm a b c g N (r - 1))) z}` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MULT_EQ_0; FACT_NZ] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC PSEM_DIOPHANTINE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:1->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `z:num->A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(z:num->A) 0 IN ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(z:num->A) 0`)) THEN
    UNDISCH_TAC `psem k (Por (Peq (Pvar 0) (Pconst(&0)))
                             (poonen_fm a b c g N (r - 1))) (z:num->A)` THEN
    REWRITE_TAC[psem; pev] THEN STRIP_TAC THENL
     [EXISTS_TAC `&0:int` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`g:num`; `r - 1`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_IN_RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV THEN
    EXISTS_TAC `\i:num. ring_0 k:A` THEN
    REWRITE_TAC[psem; pev; RING_0; RING_OF_INT_0; RING_OF_NUM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:int`; `b:int`; `c:int`;
                 `P:(real#real)option`; `g:num`; `D:num`;
                 `(D * FACT N) * m`; `r - 1`] POONEN_FM_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; FACT_NZ] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:num->A` THEN ASM_REWRITE_TAC[psem]);;

let POONEN_INTEGERS_DIOPHANTINE = prove
 (`!k:A ring a b c.
        number_field k /\
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        group_rank(ec_group(rational_field,&0,real_of_int a,&0,real_of_int b,
                            real_of_int c)) = 1 /\
        finitely_generated_group(ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,
                                          ring_of_int k b,ring_of_int k c)) /\
        group_rank(ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,
                            ring_of_int k b,ring_of_int k c)) = 1
        ==> diophantine (ring_of_integers k)
                        {x:1->A | ?n. x one = ring_of_int k n}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP POONEN_SET o check (is_conj o concl)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num`; `s:(1->A)->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:1->A | ?n. x one = ring_of_int k n} =
    {x | (!v. x v IN ring_carrier(ring_of_integers k)) /\
         (\v:1. ring_mul (ring_of_integers k)
                  (ring_of_num (ring_of_integers k) (B EXP 2))
                  (ring_pow (ring_of_integers k) (x one) 2)) IN s} INTER
    {x | (!v. x v IN ring_carrier(ring_of_integers k)) /\
         (\v:1. ring_mul (ring_of_integers k)
                  (ring_of_num (ring_of_integers k) (B EXP 2))
                  (ring_pow (ring_of_integers k)
                    (ring_add (ring_of_integers k) (x one)
                              (ring_1 (ring_of_integers k))) 2)) IN s}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; RING_OF_INTEGERS;
                FORALL_ONE_THM] THEN
    X_GEN_TAC `x:1->A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
      ASM_REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS; POONEN_SQUARE_NUM] THEN
      REWRITE_TAC[GSYM RING_OF_INT_1; GSYM RING_OF_INT_ADD;
                  POONEN_SQUARE_NUM] THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      SUBGOAL_THEN `(x:1->A) one IN ring_carrier k` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_OF_INTEGERS_ELEMENT THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY (fun (t,n) ->
        SUBGOAL_THEN
         (mk_exists(n,mk_eq(t,mk_comb(`ring_of_int (k:A ring)`,n))))
        (X_CHOOSE_TAC n) THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC (mk_abs(`v:1`,t)) o
            check (is_forall o concl)) THEN
          BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC])
       [`ring_mul k (ring_of_num k (B EXP 2)) (ring_pow k ((x:1->A) one) 2)`,
        `n1:int`;
        `ring_mul k (ring_of_num k (B EXP 2))
                   (ring_pow k (ring_add k ((x:1->A) one) (ring_1 k)) 2)`,
        `n2:int`] THEN
      MATCH_MP_TAC NF_INTEGRAL_INT_MULTIPLE THEN
      MAP_EVERY EXISTS_TAC
       [`&2 * &(B EXP 2):int`; `n2 - n1 - &(B EXP 2):int`] THEN
      ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ; EXP_EQ_0; ARITH_EQ] THEN
      REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_SUB; RING_OF_INT_OF_NUM] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_of_int k n2:A`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_of_int k n1:A`)) THEN
      REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
      MATCH_MP_TAC POONEN_RING_STEP THEN ASM_REWRITE_TAC[RING_OF_INT]];
    MATCH_MP_TAC DIOPHANTINE_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC DIOPHANTINE_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC RING_POLYFUN_MUL THEN CONJ_TAC THEN
    TRY(MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[RING_OF_NUM] THEN
        NO_TAC) THEN
    MATCH_MP_TAC RING_POLYFUN_POW THEN
    TRY(MATCH_MP_TAC RING_POLYFUN_ADD THEN CONJ_TAC) THEN
    REWRITE_TAC[RING_POLYFUN_VAR] THEN
    MATCH_MP_TAC RING_POLYFUN_CONST THEN REWRITE_TAC[RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* Without the hypothesis that E(k) is finitely generated, by Mordell-Weil   *)
(* over number fields (MORDELL_WEIL_NUMBER_FIELD of nfmw.ml).                *)
(* ------------------------------------------------------------------------- *)

let POONEN_RANK_ONE_DIOPHANTINE = prove
 (`!k:A ring a b c.
        number_field k /\
        ~(ec_disc(rational_field,&0,real_of_int a,&0,real_of_int b,
                  real_of_int c) = &0) /\
        group_rank(ec_group(rational_field,&0,real_of_int a,&0,real_of_int b,
                            real_of_int c)) = 1 /\
        group_rank(ec_group(k,ring_0 k,ring_of_int k a,ring_0 k,
                            ring_of_int k b,ring_of_int k c)) = 1
        ==> diophantine (ring_of_integers k)
                        {x:1->A | ?n. x one = ring_of_int k n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POONEN_INTEGERS_DIOPHANTINE THEN
  MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `c:int`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC o
    MATCH_MP RATIONAL_FIELD_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:int`; `b:int`; `c:int`]
    POONEN_EC_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MORDELL_WEIL_NUMBER_FIELD THEN
  ASM_REWRITE_TAC[RING_0; RING_OF_INT]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_poonen_iface;;
type_invention_error := ellport_poonen_tie;;
