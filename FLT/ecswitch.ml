(* ========================================================================= *)
(* The 3-5 switch with w' multiplicative where w is, and the Frey curve at a *)
(* good 5 (on Elliptic/rsswitch.ml).                                         *)
(*                                                                           *)
(* Elliptic's EC_THREE_FIVE_AUXILIARY_CURVE and EC_THREE_FIVE_SWITCH_CURVE   *)
(* (rsswitch.ml) give a semistable w' with E'[3] irreducible and E'[5] =     *)
(* E[5]. The same construction makes w' multiplicative at every prime where  *)
(* w is: EC_THREE_FIVE_AUXILIARY_CURVE_MULT and                              *)
(* EC_THREE_FIVE_SWITCH_CURVE_MULT add the conclusion clause                 *)
(*   (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)   *)
(*        ==> (&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6))         *)
(* to the theorems' own statements. W' is the semistable model of the        *)
(* Rubin-Silverberg member at t0 = 93312 n K m of the short model of W, as   *)
(* in rsswitch.ml (the same t0). Its coefficients A0, B0 are integers with   *)
(* A0 == a and B0 == b mod 93312 n (RS_MEMBER_INTEGER_VALUES), where a =     *)
(* -27 c4, b = -54 c6, d = 4 a^3 + 27 b^2 = -2^8 3^12 Delta and n = |30 a b  *)
(* d|. If q divides Delta and q^k exactly divides 2^8 3^12, then q^(k+1)     *)
(* divides d, hence A0 - a, B0 - b and d0 = 4 A0^3 + 27 B0^2, but not 6912   *)
(* A0^3; since c4'^3 d0 = 6912 A0^3 Delta' (equal j-invariants,              *)
(* EC_INT_SHORT_MODEL_C4_DISC), q divides Delta'                             *)
(* (EC_SHORT_MEMBER_BAD_PRIME_DIVIDES).                                      *)
(*                                                                           *)
(* FREY_TRACE_FIVE: the trace of the Frey curve at a good 5 is 2 or -2       *)
(* (FPC_FREY_GOOD: 4 divides #E(F_5); EC_TRACE_HASSE); freypkg.ml's          *)
(* FREY_TRACE_THREE is the trace 0 at a good 3.                              *)
(*                                                                           *)
(* Loads: the files rsswitch.ml's closure uses without needs lines           *)
(* (ANT/classgroup_group.ml, ANT/infinite_places.ml,                         *)
(* ANT/minkowski_theory.ml, ANT/valuation_rank_one.ml), after                *)
(* Multivariate/transcendentals.ml, then Elliptic/rsswitch.ml. Elliptic's    *)
(* files load under its real priority.                                       *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/valuation_rank_one.ml";;
needs "Elliptic/rsswitch.ml";;

(* This file assumes Elliptic's real priority. The caller's interface is  *)
(* saved here and restored at the end of the file: num first, so that a   *)
(* symbol without a real instance (divides, coprime, gcd) takes num       *)
(* whatever the caller's priority.                                        *)
let agport_ecswitch_iface = !the_interface;;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The integer values of the Rubin-Silverberg member                         *)
(* ------------------------------------------------------------------------- *)

let RS_MEMBER_INTEGER_VALUES = prove
 (`!(k:A ring) h (a:int) (b:int) l u0 ca cb (n:int) (kk:int) (m:int).
        field k /\ ring_char k = 0 /\
        ring_monomorphism(rational_field,k) h /\ integer l /\
        u0 IN ring_carrier k /\
        rs_klein_datum k (h(real_of_int a)) (h(real_of_int b)) u0 /\
        (!i. rational(ca i)) /\ (!i. rational(cb i)) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k (h (real_of_int a)) u0 (h l) t =
         ring_sum k (0..20) (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
         rs_family_b k (h (real_of_int b)) u0 (h l) t =
         ring_sum k (0..30) (\i. ring_mul k (h(cb i)) (ring_pow k t i))) /\
        (!i. 1 <= i ==> integer(ca i * real_of_int kk) /\
                        integer(cb i * real_of_int kk))
        ==> ?AA BB:int.
              sum (0..20) (\i. ca i * real_of_int(&93312 * n * kk * m) pow i) =
              real_of_int AA /\
              sum (0..30) (\i. cb i * real_of_int(&93312 * n * kk * m) pow i) =
              real_of_int BB /\
              (&93312 * n) divides (AA - a) /\
              (&93312 * n) divides (BB - b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `l:real`; `u0:A`; `ca:num->real`; `cb:num->real`]
    RSS_COEFF_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
    MATCH_MP_TAC RATIONAL_INTEGER THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`ca:num->real`; `a:int`; `&93312 * n:int`; `kk * m:int`;
                `&93312 * n * kk * m:int`; `20`] RSS_SUM_INT_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_MUL_ASSOC] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[int_mul_th; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC INTEGER_MUL THEN ASM_SIMP_TAC[INTEGER_REAL_OF_INT];
    DISCH_THEN(X_CHOOSE_THEN `AA:int` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`cb:num->real`; `b:int`; `&93312 * n:int`; `kk * m:int`;
                `&93312 * n * kk * m:int`; `30`] RSS_SUM_INT_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_MUL_ASSOC] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[int_mul_th; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC INTEGER_MUL THEN ASM_SIMP_TAC[INTEGER_REAL_OF_INT];
    DISCH_THEN(X_CHOOSE_THEN `BB:int` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC [`AA:int`; `BB:int`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* c4 and the discriminant under a change of model                           *)
(* ------------------------------------------------------------------------- *)

let EC_RATIONAL_MODEL_C4_DISC = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> ec_c4(rational_field,b1,b2,b3,b4,b6) pow 3 *
            ec_disc(rational_field,a1,a2,a3,a4,a6) =
            ec_c4(rational_field,a1,a2,a3,a4,a6) pow 3 *
            ec_disc(rational_field,b1,b2,b3,b4,b6)`,
  REWRITE_TAC[ec_rational_model] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`; `b1:real`;
                `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  UNDISCH_TAC `~(u = &0:real)` THEN CONV_TAC REAL_FIELD);;

let EC_INT_SHORT_MODEL_C4_DISC = prove
 (`!(AA:int) (BB:int) C1 C2 C3 C4 C6.
        ec_rational_model (&0,&0,&0,real_of_int AA,real_of_int BB)
         (real_of_int C1,real_of_int C2,real_of_int C3,real_of_int C4,
          real_of_int C6)
        ==> ec_c4(integer_ring,C1,C2,C3,C4,C6) pow 3 *
            --(&16 * (&4 * AA pow 3 + &27 * BB pow 2)) =
            (--(&48) * AA) pow 3 * ec_disc(integer_ring,C1,C2,C3,C4,C6)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`&0:real`; `&0:real`; `&0:real`; `real_of_int AA`;
                `real_of_int BB`; `real_of_int C1`; `real_of_int C2`;
                `real_of_int C3`; `real_of_int C4`; `real_of_int C6`]
    EC_RATIONAL_MODEL_C4_DISC) THEN
  MP_TAC(ISPECL [`rational_field`; `real_of_int AA`; `real_of_int BB`]
    EC_SHORT_INVARIANTS) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS; IN_ELIM_THM;
              RATIONAL_REAL_OF_INT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM; RATIONAL_REAL_OF_INT; HTR_C4_INT;
                  QGF_DISC_INT] THEN
  REWRITE_TAC[int_eq; int_mul_th; int_pow_th; int_neg_th; int_add_th;
              int_of_num_th; REAL_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* Bad primes of w divide the discriminant of the member                     *)
(* ------------------------------------------------------------------------- *)

let EC_SHORT_MEMBER_BAD_PRIME_DIVIDES = prove
 (`!q (c4:int) (D:int) (a:int) (b:int) (AA:int) (BB:int) (c4':int) (D':int).
        prime q /\ (&q:int) divides D /\ ~((&q:int) divides c4) /\
        a = --(&27) * c4 /\
        &4 * a pow 3 + &27 * b pow 2 = --(&136048896) * D /\
        (&4 * a pow 3 + &27 * b pow 2) divides (AA - a) /\
        (&4 * a pow 3 + &27 * b pow 2) divides (BB - b) /\
        c4' pow 3 * --(&16 * (&4 * AA pow 3 + &27 * BB pow 2)) =
        (--(&48) * AA) pow 3 * D'
        ==> (&q:int) divides D'`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "q qD qc4 a dD dA dB rel" THEN
  MP_TAC(SPECL [`136048896`; `q:num`] FACTORIZATION_INDEX) THEN
  ASM_SIMP_TAC[PRIME_GE_2; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 MP_TAC
    (MP_TAC o SPEC `k + 1`))) THEN
  REWRITE_TAC[ARITH_RULE `k < k + 1`; num_divides; GSYM INT_OF_NUM_POW] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1] THEN
  ABBREV_TAC `P = (&q:int) pow k` THEN
  DISCH_THEN(LABEL_TAC "nM") THEN
  DISCH_THEN(X_CHOOSE_THEN `M':int` (LABEL_TAC "M") o
    REWRITE_RULE[int_divides]) THEN
  SUBGOAL_THEN `~(P = &0:int)` (LABEL_TAC "P0") THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P * &q:int) divides (&4 * a pow 3 + &27 * b pow 2)`
  (LABEL_TAC "Nd") THENL
   [USE_THEN "dD" SUBST1_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `!P q M D:int. P divides M /\ q divides D ==> (P * q) divides (--M * D)`)
    THEN CONJ_TAC THENL
     [REWRITE_TAC[int_divides] THEN EXISTS_TAC `M':int` THEN
      USE_THEN "M" ACCEPT_TAC;
      USE_THEN "qD" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P * &q:int) divides (AA - a) /\
                (P * &q:int) divides (BB - b)`
  (CONJUNCTS_THEN2 (LABEL_TAC "NA") (LABEL_TAC "NB")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_TRANS THEN
    EXISTS_TAC `&4 * (a:int) pow 3 + &27 * (b:int) pow 2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P * &q:int) divides (&4 * AA pow 3 + &27 * BB pow 2)`
  (LABEL_TAC "Nd0") THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!N AA a BB b:int.
        N divides (AA - a) /\ N divides (BB - b) /\
        N divides (&4 * a pow 3 + &27 * b pow 2)
        ==> N divides (&4 * AA pow 3 + &27 * BB pow 2)`) THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `b:int`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(P * &q:int) divides (&6912 * a pow 3 * D')` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!N AA a X:int.
        N divides (AA - a) /\ N divides (&6912 * AA pow 3 * X)
        ==> N divides (&6912 * a pow 3 * X)`) THEN
    EXISTS_TAC `AA:int` THEN CONJ_TAC THENL
     [USE_THEN "NA" ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "rel" (MP_TAC o MATCH_MP (INT_RING
     `!d0 c4' AA D':int. c4' pow 3 * --(&16 * d0) = (--(&48) * AA) pow 3 * D'
        ==> d0 * c4' pow 3 = &6912 * AA pow 3 * D'`)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INT_DIVIDES_RMUL THEN USE_THEN "Nd0" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&6912 * a pow 3 * D' = P * --(M' * c4 pow 3 * D'):int`
  SUBST1_TAC THENL
   [USE_THEN "a" SUBST1_TAC THEN
    USE_THEN "M" MP_TAC THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  USE_THEN "P0" (fun th -> REWRITE_TAC[MATCH_MP INT_DIVIDES_LMUL2_EQ th]) THEN
  REWRITE_TAC[INT_DIVIDES_RNEG] THEN
  USE_THEN "q" (fun th -> REWRITE_TAC[MATCH_MP PRIME_INT_DIVPROD_EQ th]) THEN
  STRIP_TAC THENL
   [USE_THEN "nM" MP_TAC THEN USE_THEN "M" SUBST1_TAC THEN
    USE_THEN "P0" (fun th ->
      REWRITE_TAC[MATCH_MP INT_DIVIDES_LMUL2_EQ th]) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`3`; `&q:int`; `c4:int`] INT_PRIME_DIVPOW) THEN
    ASM_REWRITE_TAC[INT_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* The switch with w' multiplicative where w is                              *)
(* ------------------------------------------------------------------------- *)

(* EC_THREE_FIVE_AUXILIARY_CURVE with w' multiplicative where w is           *)
let EC_THREE_FIVE_AUXILIARY_CURVE_MULT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         5
        ==> ?C1 C2 C3 C4 C6 iso.
              ~(ec_disc(integer_ring,C1,C2,C3,C4,C6) = &0) /\
              (!q. prime q /\
                   (&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6)
                   ==> ~((&q:int) divides
                         ec_c4(integer_ring,C1,C2,C3,C4,C6))) /\
              (!q. prime q /\
                   (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
                   ==> (&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6))
                       /\
              ec_galois_irreducible (subfield_generated k {},k) I
               (k,ring_of_int k C1,ring_of_int k C2,ring_of_int k C3,
                ring_of_int k C4,ring_of_int k C6)
               3 /\
              IMAGE iso
               (ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6) 5) =
              ec_tors (k,ring_of_int k C1,ring_of_int k C2,ring_of_int k C3,
                       ring_of_int k C4,ring_of_int k C6) 5 /\
              (!R1 R2.
                 R1 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 5 /\
                 R2 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 5
                 ==> iso (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) R1 R2) =
                     ec_add (k,ring_of_int k C1,ring_of_int k C2,
                             ring_of_int k C3,ring_of_int k C4,
                             ring_of_int k C6) (iso R1) (iso R2)) /\
              (!R1 R2.
                 R1 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 5 /\
                 R2 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) 5 /\
                 iso R1 = iso R2
                 ==> R1 = R2) /\
              (!g R.
                 g IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                 R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) 5
                 ==> iso (ec_map g R) = ec_map g (iso R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!x. rational x ==> (h:real->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    EC_SEMISTABLE_C4_C6_NZ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
    SWA_INT_SHORT_DISC) THEN
  ABBREV_TAC `a = --(&27) * ec_c4(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `b = --(&54) * ec_c6(integer_ring,A1,A2,A3,A4,A6)` THEN
  ABBREV_TAC `d = &4 * (a:int) pow 3 + &27 * (b:int) pow 2` THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `~(d:int = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[th; INT_ENTIRE; INT_NEG_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  SUBGOAL_THEN `~(a:int = &0) /\ ~(b:int = &0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_NEG_EQ_0; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(&4 * real_of_int a pow 3 + &27 * real_of_int b pow 2 = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_rational_model
     (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int A4,
      real_of_int A6)
     (&0,&0,&0,real_of_int a,real_of_int b)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                  `real_of_int A4`; `real_of_int A6`] EC_SHORT_MODEL) THEN
    REWRITE_TAC[RATIONAL_REAL_OF_INT; HTR_C4_INT; TRM_EC_C6_INT] THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
    REWRITE_TAC[int_mul_th; int_neg_th; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(rational_field,&0,&0,&0,real_of_int a,real_of_int b) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SWA_SHORT_DISC_Q; REAL_NEG_EQ_0; REAL_ENTIRE;
                    REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. rational x ==> ((h:real->A) x = ring_0 k <=> x = &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `x:real`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int a = &0) /\ ~(real_of_int b = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QGF_DISC_INT; GSYM int_of_num_th; GSYM int_eq] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A)(real_of_int a)`;
                 `(h:real->A)(real_of_int b)`] RS_KLEIN_DATUM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_REAL_OF_INT] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`;
                   `real_of_int b`] SWA_SHORT_FORM_MAP) THEN
    ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT];
    DISCH_THEN(X_CHOOSE_THEN `u0:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~(rs_klein_v k (u0:A) = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `rs_klein_datum k ((h:real->A)(real_of_int a)) (h(real_of_int b)) u0` THEN
    SIMP_TAC[rs_klein_datum];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rs_beta k (u0:A)`; `rs_gamma k (u0:A)`;
                 `u0:A`] RS_INT_KLEIN_VHOM_NZ) THEN
  ASM_SIMP_TAC[KLF_BETA_GAMMA_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:int` MP_TAC) THEN
  SUBGOAL_THEN `ring_of_int k (l:int) = (h:real->A)(real_of_int l)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
      RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `real_of_int l`; `u0:A`] RS_EXISTS_POLYNOMIAL_FAMILY) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `ca:num->real` (X_CHOOSE_THEN `cb:num->real`
    (MP_TAC o MATCH_MP SWA_TRUNC_FAMILY))) THEN
  DISCH_THEN(X_CHOOSE_THEN `ca':num->real` (X_CHOOSE_THEN `cb':num->real`
    (X_CHOOSE_THEN `K:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `real_of_int l`; `u0:A`; `ca':num->real`; `cb':num->real`]
    RS_FAMILY_PSI3_NOT_ZERO) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(&4 * (ca':num->real) 20 pow 3 + &27 * (cb':num->real) 30 pow 2 =
     &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `(ca':num->real) 20`;
                   `(cb':num->real) 30`] SWA_SHORT_FORM_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`; `(h:real->A)(real_of_int a)`; `(h:real->A)(real_of_int b)`;
      `u0:A`; `(h:real->A)(real_of_int l)`;
      `\i. (h:real->A)((ca':num->real) i)`;
      `\i. (h:real->A)((cb':num->real) i)`] RS_DISC_COEFF_NZ)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RATIONAL_REAL_OF_INT] THEN
    CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `nn = num_of_int(abs(&30 * a * b * d))` THEN
  SUBGOAL_THEN `&nn:int = abs(&30 * a * b * d)` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nn = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&nn:int = abs(&30 * a * b * d)` THEN
    ASM_REWRITE_TAC[INT_ARITH `&0 = abs x <=> x:int = &0`; INT_ENTIRE;
                    INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ca':num->real`; `cb':num->real`; `93312 * nn * K`; `0`]
    PSI3_SPECIALIZATION_NO_ROOT) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (MP_TAC o CONJUNCT2)) THEN
  ABBREV_TAC `t0 = &((93312 * nn * K) * m):real` THEN
  ABBREV_TAC `A0 = sum (0..20) (\i. (ca':num->real) i * (t0:real) pow i)` THEN
  ABBREV_TAC `B0 = sum (0..30) (\i. (cb':num->real) i * (t0:real) pow i)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `rational t0` ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN REWRITE_TAC[RATIONAL_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `rational A0 /\ rational B0` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A0"; "B0"] THEN CONJ_TAC THEN
    MATCH_MP_TAC RATIONAL_SUM THEN ASM_SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&4 * (A0:real) pow 3 + &27 * (B0:real) pow 2 = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SWA_PSI3_DISC_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `a:int`; `b:int`; `d:int`; `u0:A`;
                 `real_of_int l`; `ca':num->real`; `cb':num->real`;
                 `&nn:int`; `&K:int`; `&m:int`]
    RS_MEMBER_SEMISTABLE_MODEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; int_of_num_th; INT_DIVIDES_RABS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_of_int (&93312 * &nn * &K * &m) = t0` SUBST1_TAC THENL
   [EXPAND_TAC "t0" THEN REWRITE_TAC[INT_OF_NUM_MUL; int_of_num_th] THEN
    REWRITE_TAC[MULT_ASSOC];
    ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = v then REWRITE_TAC[th]
    else failwith "rhs")) [`A0:real`; `B0:real`] THEN
  DISCH_THEN(X_CHOOSE_THEN `C4:int` (X_CHOOSE_THEN `C6:int`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
        ==> (&q:int) divides ec_disc(integer_ring,A1,A2,A3,C4,C6)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:int`; `b:int`;
                   `real_of_int l`; `u0:A`; `ca':num->real`; `cb':num->real`;
                   `&nn:int`; `&K:int`; `&m:int`] RS_MEMBER_INTEGER_VALUES)
                       THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INTEGER_REAL_OF_INT; int_of_num_th] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `real_of_int (&93312 * &nn * &K * &m) = t0` SUBST1_TAC THENL
     [EXPAND_TAC "t0" THEN REWRITE_TAC[INT_OF_NUM_MUL; int_of_num_th] THEN
      REWRITE_TAC[MULT_ASSOC];
      ALL_TAC] THEN
    MAP_EVERY (fun v -> FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = v then REWRITE_TAC[th]
      else failwith "rhs")) [`A0:real`; `B0:real`] THEN
    DISCH_THEN(X_CHOOSE_THEN `AA:int` (X_CHOOSE_THEN `BB:int`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(d:int) divides (AA - a) /\ (d:int) divides (BB - b)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_TRANS THEN
      EXISTS_TAC `&93312 * &nn:int` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INT_DIVIDES_LMUL THEN REWRITE_TAC[INT_DIVIDES_RABS] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `ec_c4(integer_ring,A1,A2,A3,A4,A6)`;
                  `ec_disc(integer_ring,A1,A2,A3,A4,A6)`; `a:int`; `b:int`;
                  `AA:int`; `BB:int`; `ec_c4(integer_ring,A1,A2,A3,C4,C6)`;
                  `ec_disc(integer_ring,A1,A2,A3,C4,C6)`]
      EC_SHORT_MEMBER_BAD_PRIME_DIVIDES) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`]
        SWA_INT_SHORT_DISC) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_INT_SHORT_MODEL_C4_DISC THEN
      UNDISCH_TAC
       `ec_rational_model (&0,&0,&0,A0,B0)
         (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int C4,
          real_of_int C6)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,&0,&0,&0,A0,B0) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SWA_SHORT_DISC_Q; REAL_NEG_EQ_0; REAL_ENTIRE;
                    REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&0:real`; `&0:real`; `&0:real`;
                 `A0:real`; `B0:real`; `A1:int`; `A2:int`; `A3:int`;
                 `C4:int`; `C6:int`] QGC_MODEL) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o
    filter (fun c -> not(is_exists(concl c))) o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&0:real`; `&0:real`; `&0:real`;
                 `A0:real`; `B0:real`]
    EC_GALOIS_IRREDUCIBLE_THREE_OF_PSI3) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_galois_irreducible (subfield_generated (k:A ring) {},k) I
     (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
      ring_of_int k C4,ring_of_int k C6) 3`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&0:real`; `&0:real`; `&0:real`;
                   `A0:real`; `B0:real`; `real_of_int A1`; `real_of_int A2`;
                   `real_of_int A3`; `real_of_int C4`; `real_of_int C6`; `3`]
      SWA_MODEL_TORS_ISO) THEN
    ASM_REWRITE_TAC[RATIONAL_NUM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j3:(A#A)option->(A#A)option`
      STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `&0:real`;
                   `&0:real`; `&0:real`; `A0:real`; `B0:real`;
                   `real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                   `real_of_int C4`; `real_of_int C6`; `3`;
                   `j3:(A#A)option->(A#A)option`]
      EC_GALOIS_IRREDUCIBLE_ISO) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_FIELD_CLAUSES; RATIONAL_NUM;
                    RATIONAL_REAL_OF_INT] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[QGF_DISC_INT; GSYM int_of_num_th; GSYM int_eq] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[SWA_IRRED_BASE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_member k ((h:real->A)(real_of_int a)) (h(real_of_int b)) u0
     (h(real_of_int l)) (h t0) =
    (k,ring_0 k,ring_0 k,ring_0 k,h A0,h B0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[rs_member; PAIR_EQ] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `ca':num->real`; `t0:real`;
                   `20`] MPS_RAT_POLY_MAP) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `cb':num->real`; `t0:real`;
                   `30`] MPS_RAT_POLY_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(rs_member k ((h:real->A)(real_of_int a)) (h(real_of_int b)) u0
              (h(real_of_int l)) (h t0)) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `A0:real`; `B0:real`]
      HFV_SHORT_DISC_RAT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `real_of_int l`; `t0:real`; `u0:A`]
    RS_MEMBER_TORSION_GALOIS_ISO) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `iso2:(A#A)option->(A#A)option`
    (LABEL_TAC "i2")) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int A1`; `real_of_int A2`;
                 `real_of_int A3`; `real_of_int A4`; `real_of_int A6`;
                 `&0:real`; `&0:real`; `&0:real`; `real_of_int a`;
                 `real_of_int b`; `5`]
    SWA_MODEL_TORS_ISO) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT; RATIONAL_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `iso1:(A#A)option->(A#A)option`
    (LABEL_TAC "i1")) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `&0:real`; `&0:real`; `&0:real`;
                 `A0:real`; `B0:real`; `real_of_int A1`; `real_of_int A2`;
                 `real_of_int A3`; `real_of_int C4`; `real_of_int C6`; `5`]
    SWA_MODEL_TORS_ISO) THEN
  ASM_REWRITE_TAC[RATIONAL_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `iso3:(A#A)option->(A#A)option` (LABEL_TAC "i3")
    o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(h:real->A)(&0) = ring_0 k` MP_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  REPEAT(DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THEN
  USE_THEN "i1" (fun th1 -> USE_THEN "i2" (fun th2 ->
    MP_TAC(MATCH_MP SWA_TORS_ISO_COMPOSE (CONJ th1 th2)))) THEN
  DISCH_THEN(fun th12 -> USE_THEN "i3" (fun th3 ->
    MP_TAC(MATCH_MP SWA_TORS_ISO_COMPOSE (CONJ th12 th3)))) THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`A1:int`; `A2:int`; `A3:int`; `C4:int`; `C6:int`;
    `(iso3:(A#A)option->(A#A)option) o (iso2:(A#A)option->(A#A)option) o
     (iso1:(A#A)option->(A#A)option)`] THEN
  ASM_REWRITE_TAC[]);;

(* EC_THREE_FIVE_SWITCH_CURVE, with w' multiplicative where w is             *)
let EC_THREE_FIVE_SWITCH_CURVE_MULT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         5
        ==> ?C1 C2 C3 C4 C6.
              ~(ec_disc(integer_ring,C1,C2,C3,C4,C6) = &0) /\
              (!q. prime q /\
                   (&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6)
                   ==> ~((&q:int) divides
                         ec_c4(integer_ring,C1,C2,C3,C4,C6))) /\
              (!q. prime q /\
                   (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
                   ==> (&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6))
                       /\
              ec_galois_irreducible (subfield_generated k {},k) I
               (k,ring_of_int k C1,ring_of_int k C2,ring_of_int k C3,
                ring_of_int k C4,ring_of_int k C6)
               3 /\
              (!q. prime q /\ ~(q = 5) /\
                   ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
                   ~((&q:int) divides ec_disc(integer_ring,C1,C2,C3,C4,C6))
                   ==> (&5:int) divides
                       (ec_trace(integer_mod_ring q,C1 rem &q,C2 rem &q,
                                 C3 rem &q,C4 rem &q,C6 rem &q) -
                        ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,
                                 A3 rem &q,A4 rem &q,A6 rem &q)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `prime 5` ASSUME_TAC THENL [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_THREE_FIVE_AUXILIARY_CURVE_MULT) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`C1:int`; `C2:int`; `C3:int`; `C4:int`; `C6:int`;
                       `iso:(A#A)option->(A#A)option`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`C1:int`; `C2:int`; `C3:int`; `C4:int`; `C6:int`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                       `A6:int`; `C1:int`; `C2:int`; `C3:int`; `C4:int`;
                       `C6:int`; `5`; `iso:(A#A)option->(A#A)option`;
                       `q:num`] EC_TRACE_CONGRUENT_OF_TORSION_ISO) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve at a good 5                                                *)
(* ------------------------------------------------------------------------- *)

let FREY_TRACE_FIVE_ARITH = prove
 (`!N. 4 divides N /\ (&5 + &1 - &N:int) pow 2 <= &4 * &5
       ==> &5 + &1 - &N:int = &2 \/ &5 + &1 - &N:int = --(&2)`,
  GEN_TAC THEN REWRITE_TAC[num_divides; int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `j:int`) ASSUME_TAC) THEN
  SUBGOAL_THEN `abs(&5 + &1 - &N:int) < abs(&5)` MP_TAC THENL
   [REWRITE_TAC[GSYM INT_NOT_LE; INT_LE_SQUARE_ABS] THEN
    ASM_INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    MP_TAC(INT_ARITH `j <= &0 \/ j = &1 \/ j = &2 \/ &3 <= j:int`) THEN
    INT_ARITH_TAC]);;

(* The Frey curve at a good 5: a_5 = 2 or -2 (freypkg.ml's                   *)
(* FREY_TRACE_THREE is a_3 = 0)                                              *)
let FREY_TRACE_FIVE = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        ~((&5:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
        ==> ec_trace(integer_mod_ring 5,A1 rem &5,A2 rem &5,A3 rem &5,
                     A4 rem &5,A6 rem &5) = &2 \/
            ec_trace(integer_mod_ring 5,A1 rem &5,A2 rem &5,A3 rem &5,
                     A4 rem &5,A6 rem &5) = --(&2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime 5` ASSUME_TAC THENL [CONV_TAC PRIME_CONV; ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `5`] FPC_FREY_GOOD) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring 5`; `(A1:int) rem &5`; `(A2:int) rem &5`;
                 `(A3:int) rem &5`; `(A4:int) rem &5`; `(A6:int) rem &5`]
    EC_TRACE_HASSE) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                  ARITH_EQ; INTEGER_MOD_RING_CARRIER_REM] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ; ec_trace] THEN
  DISCH_TAC THEN MATCH_MP_TAC FREY_TRACE_FIVE_ARITH THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface again.                                           *)
the_interface := agport_ecswitch_iface;;
