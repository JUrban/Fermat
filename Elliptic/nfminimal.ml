(* ========================================================================= *)
(* Global minimal models of elliptic curves over a number field k and the    *)
(* Weierstrass class (Silverman, AEC VIII.8).                                *)
(*                                                                           *)
(* Every model with coefficients in O = ring_of_integers k has a             *)
(* Weierstrass ideal w with (Delta) = D_min w^12, where D_min is the         *)
(* minimal discriminant ideal (NF_EC_WEIERSTRASS_IDEAL); its ideal class,    *)
(* the Weierstrass class nf_ec_weierstrass_class k a, depends only on the    *)
(* curve (NF_EC_WEIERSTRASS_CLASS, NF_EC_WEIERSTRASS_CLASS_INVARIANT), and   *)
(* its 12th power is the inverse of the class of D_min                       *)
(* (NF_EC_WEIERSTRASS_CLASS_POW12). The curve has a global minimal model,    *)
(* P-minimal at every nonzero prime P, iff the Weierstrass class is          *)
(* trivial (NF_EC_GLOBAL_MINIMAL_EXISTS; the model is built from local       *)
(* minimal models by the Chinese remainder theorem). So global minimal       *)
(* models exist when O is a principal ideal domain                           *)
(* (NF_EC_GLOBAL_MINIMAL_PID), and when the class number is prime to 12      *)
(* they exist iff D_min is principal (NF_EC_GLOBAL_MINIMAL_COPRIME12). A     *)
(* global minimal model has discriminant ideal D_min, and two of them        *)
(* differ by a unit u of O and r, s, t in O (NF_EC_GLOBAL_MINIMAL_INTEGRAL,  *)
(* NF_EC_GLOBAL_MINIMAL_UNIQUE).                                             *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nftamagawa.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfminimal_iface = !the_interface;;
let ellport_nfminimal_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A model is globally minimal if it is P-minimal at every nonzero prime P  *)
(* of O = ring_of_integers k (its coefficients are then in O).               *)

let nf_ec_global_minimal = new_definition
 `nf_ec_global_minimal (k:A ring) (a1,a2,a3,a4,a6) <=>
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            ==> nf_pminimal k P (a1,a2,a3,a4,a6)`;;

(* The Weierstrass ideal of a model with coefficients in O: the ideal w     *)
(* with (Delta) = D_min w^12, D_min the minimal discriminant ideal.          *)

let nf_ec_weierstrass_ideal = new_definition
 `nf_ec_weierstrass_ideal (k:A ring) (a1,a2,a3,a4,a6) =
        @w. ring_ideal (ring_of_integers k) w /\
            ideal_generated (ring_of_integers k) {ec_disc(k,a1,a2,a3,a4,a6)} =
            ideal_prod (ring_of_integers k)
              (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6))
              (ideal_pow (ring_of_integers k) w 12)`;;

(* The Weierstrass class of a curve: the ideal class of the Weierstrass      *)
(* ideal of any of its models with coefficients in O.                        *)

let nf_ec_weierstrass_class = new_definition
 `nf_ec_weierstrass_class (k:A ring) a =
        @c. ?b1 b2 b3 b4 b6.
               nf_ec_model k a (b1,b2,b3,b4,b6) /\
               b1 IN ring_carrier(ring_of_integers k) /\
               b2 IN ring_carrier(ring_of_integers k) /\
               b3 IN ring_carrier(ring_of_integers k) /\
               b4 IN ring_carrier(ring_of_integers k) /\
               b6 IN ring_carrier(ring_of_integers k) /\
               c = ideal_class (ring_of_integers k)
                     (nf_ec_weierstrass_ideal k (b1,b2,b3,b4,b6))`;;

(* ------------------------------------------------------------------------- *)
(* Integrality at all primes, the scaling to a P-minimal model,              *)
(* approximation of P-integral elements and the Chinese remainder theorem.   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Local facts for global minimal models: integrality at every prime, the    *)
(* change of variables from a P-integral model to a P-minimal one (u and     *)
(* r, s, t P-integral, v_P(Delta) drops by 12 v_P(u)), and approximation of  *)
(* P-integral elements by elements of O, at one prime and at finitely many   *)
(* primes at once (CRT for the comaximal powers of distinct primes).         *)
(* ------------------------------------------------------------------------- *)

let NF_INTEGRAL_PINT = prove
 (`!k:A ring x.
        number_field k /\ x IN ring_carrier k
        ==> (x IN ring_carrier(ring_of_integers k) <=>
             !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> nf_pint k P x)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_REWRITE_TAC[nf_pint; RING_0] THEN
    MP_TAC(ISPEC `ring_of_integers k:A ring` RING_0) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ASM_SIMP_TAC[nf_pint; NUMBER_FIELD_VALUATION_INTEGRAL]]);;

let NF_PMINIMAL_SCALE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6) /\
        nf_pminimal k P (b1,b2,b3,b4,b6)
        ==> nf_pint k P u /\ nf_pint k P r /\ nf_pint k P s /\
            nf_pint k P t /\
            &12 * dedekind_valuation (ring_of_integers k,k) I P u +
            dedekind_valuation (ring_of_integers k,k) I P
              (ec_disc(k,b1,b2,b3,b4,b6)) =
            dedekind_valuation (ring_of_integers k,k) I P
              (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  UNDISCH_TAC `nf_pminimal k P (b1:A,b2,b3,b4,b6)` THEN
  REWRITE_TAC[nf_pminimal] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b")))))) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(SPEC_ALL NTP_EC_COV_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REMOVE_THEN "b" (MP_TAC o SPECL
   [`ring_inv k u:A`;
    `ring_neg k (ring_mul k r (ring_pow k (ring_inv k u) 2)):A`;
    `ring_neg k (ring_mul k s (ring_inv k u)):A`;
    `ring_mul k (ring_sub k (ring_mul k r s) t)
                (ring_pow k (ring_inv k u) 3):A`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ec_disc(k:A ring,b1,b2,b3,b4,b6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_MODEL_DISC) THEN
    ASM_REWRITE_TAC[nf_ec_model] THEN ANTS_TAC THENL
     [MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pint k P (ec_disc(k:A ring,a1,a2,a3,a4,a6)) /\
    nf_pint k P (ec_disc(k:A ring,b1,b2,b3,b4,b6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN CONJ_TAC THEN
    NFR_PINT_TAC;
    NFR_CARRIER_TAC] THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P
    (ec_disc(k:A ring,b1,b2,b3,b4,b6)) =
    dedekind_valuation (ring_of_integers k,k) I P (ec_disc(k,a1,a2,a3,a4,a6)) -
    &12 * dedekind_valuation (ring_of_integers k,k) I P u`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV; NUMBER_FIELD_VALUATION_POW;
                 RING_POW; FIELD_POW_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= dedekind_valuation (ring_of_integers k,k) I P (u:A)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ec_disc(k:A ring,b1,b2,b3,b4,b6)`;
                   `ec_disc(k:A ring,a1,a2,a3,a4,a6)`] NTP_PMULT_VAL_LE) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pint k P (u:A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nf_pint]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NF_COV_PINT_RST) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* For x in O, v_P(x) >= n iff x IN P^n.                                     *)

let NWL_PMULT_IDEAL_POW = prove
 (`!k:A ring P n x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ x IN ring_carrier(ring_of_integers k)
        ==> (nf_pmult k P n x <=> x IN ideal_pow (ring_of_integers k) P n)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:A = ring_0 k` THENL
   [ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `ideal_pow (ring_of_integers k) P n:A->bool`]
      IN_RING_IDEAL_0) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  ASM_SIMP_TAC[NMH_PMULT_IDEAL_VALUATION] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `ideal_generated (ring_of_integers k) {x:A}`; `n:num`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                  RING_OF_INTEGERS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL_EQ; RING_IDEAL_IDEAL_POW; SET_RULE
   `(x:A) IN s ==> (s INTER {x} SUBSET t <=> x IN t)`]);;

let NF_PINT_APPROX = prove
 (`!k:A ring P n y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ nf_pint k P y
        ==> ?z. z IN ring_carrier(ring_of_integers k) /\
                nf_pmult k P n (ring_sub k y z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `maximal_ideal (ring_of_integers k) (P:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NF_PINT_REPRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_setadd (ring_of_integers k) P
      (ideal_generated (ring_of_integers k) {b:A}) =
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IDEAL_COMAXIMAL; RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_MINIMAL_EQ; SET_RULE
     `(x:A) IN s ==> (s INTER {x} SUBSET t <=> x IN t)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `ideal_generated (ring_of_integers k) {b:A}`; `n:num`; `1`]
    COMAXIMAL_IDEAL_POW) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IDEAL_GENERATED; RING_COMAXIMAL;
           RING_IDEAL_IDEAL_POW] THEN
  REWRITE_TAC[RING_OF_INTEGERS; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `d:A`] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC))
   ASSUME_TAC)) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k /\
    (e:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET; nf_pint]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k a e:A` THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `ring_of_integers k:A ring` RING_MUL) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k y (ring_mul k a e) = ring_mul k y (c:A)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_mul k b y = (a:A)`; `d = ring_mul k b (e:A)`;
      `ring_add k c d = ring_1 k:A`] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `(n:num) = 0 + n`] THEN
  MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[NF_PMULT_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`; `c:A`]
    NWL_PMULT_IDEAL_POW) THEN
  ASM_REWRITE_TAC[]);;

let NF_PINT_CRT = prove
 (`!k:A ring s (y:(A->bool)->A) (n:(A->bool)->num).
        number_field k /\ FINITE s /\
        (!P. P IN s
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 nf_pint k P (y P))
        ==> ?z. z IN ring_carrier(ring_of_integers k) /\
                !P. P IN s ==> nf_pmult k P (n P) (ring_sub k z (y P))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `!P. ?w:A. P IN s
              ==> w IN ring_carrier(ring_of_integers k) /\
                  nf_pmult k P (n P) (ring_sub k ((y:(A->bool)->A) P) w)`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC NF_PINT_APPROX THEN ASM_MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `w:(A->bool)->A` THEN DISCH_THEN(LABEL_TAC "w") THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `s:(A->bool)->bool`;
                 `\P:A->bool. ideal_pow (ring_of_integers k) P (n P)`;
                 `w:(A->bool)->A`] CHINESE_REMAINDER_IDEALS) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN ANTS_TAC THENL
   [REWRITE_TAC[pairwise] THEN
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `Q:A->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k}) /\
      prime_ideal (ring_of_integers k) (Q:A->bool) /\ ~(Q = {ring_0 k})`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `maximal_ideal (ring_of_integers k) (P:A->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_POW THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; MAXIMAL_IDEAL_COMAXIMAL] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`; `Q:A->bool`]
      DEDEKIND_KRULL_DIMENSION_ONE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    DISCH_THEN(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "z")))] THEN
  EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k}) /\
    nf_pint k P ((y:(A->bool)->A) P)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "w" (MP_TAC o SPEC `P:A->bool`) THEN
  REMOVE_THEN "z" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:A) IN ring_carrier k /\ (w:(A->bool)->A) P IN ring_carrier k /\
    (y:(A->bool)->A) P IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET; nf_pint]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k z ((y:(A->bool)->A) P) =
    ring_sub k (ring_sub k z (w P)) (ring_sub k (y P) (w P))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(z:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(w:(A->bool)->A) P IN ring_carrier k` THEN
    UNDISCH_TAC `(y:(A->bool)->A) P IN ring_carrier k` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub k z ((w:(A->bool)->A) P) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `ring_of_integers k:A ring` RING_SUB) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `(n:(A->bool)->num) P`;
                 `ring_sub k z ((w:(A->bool)->A) P)`] NWL_PMULT_IDEAL_POW) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass ideal and the Weierstrass class.                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Ideals of a Dedekind domain: j = d w^n from the valuations.               *)
(* ------------------------------------------------------------------------- *)

let NWW_PROD_POW_EQ_ZERO = prove
 (`!r j w:A->bool n.
        integral_domain r /\ ring_ideal r j /\ ring_ideal r w
        ==> (ideal_prod r j (ideal_pow r w n) = {ring_0 r} <=>
             j = {ring_0 r} \/ w = {ring_0 r} /\ ~(n = 0))`,
  SIMP_TAC[IDEAL_PROD_EQ_ZERO; RING_IDEAL_IDEAL_POW; IDEAL_POW_EQ_ZERO]);;

let NWW_VALUATION_PROD_POW = prove
 (`!r P j w:A->bool n.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_ideal r j /\ ~(j = {ring_0 r}) /\
        ring_ideal r w /\ ~(w = {ring_0 r})
        ==> ideal_valuation r P (ideal_prod r j (ideal_pow r w n)) =
            ideal_valuation r P j + n * ideal_valuation r P w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  ASM_SIMP_TAC[IDEAL_VALUATION_IDEAL_PROD; IDEAL_VALUATION_IDEAL_POW;
               RING_IDEAL_IDEAL_POW; IDEAL_POW_EQ_ZERO]);;

let NWW_IDEAL_ROOT = prove
 (`!r j d:A->bool n.
        dedekind_domain r /\ ~(n = 0) /\
        ring_ideal r j /\ ~(j = {ring_0 r}) /\
        ring_ideal r d /\ ~(d = {ring_0 r}) /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> ?e. ideal_valuation r P j = n * e + ideal_valuation r P d)
        ==> ?w. ring_ideal r w /\ ~(w = {ring_0 r}) /\
                j = ideal_prod r d (ideal_pow r w n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (is_forall o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(A->bool)->num` (LABEL_TAC "e")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                ~((e:(A->bool)->num) P = 0)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] DEDEKIND_IDEAL_FACTORIZATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(ideal_valuation r P (j:A->bool) = 0)` MP_TAC THENL
     [REMOVE_THEN "e" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ADD_EQ_0; MULT_EQ_0];
      ASM_SIMP_TAC[IDEAL_VALUATION_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w:A->bool. ring_ideal r w /\ ~(w = {ring_0 r}) /\
                !P. prime_ideal r P /\ ~(P = {ring_0 r})
                    ==> ideal_valuation r P w = (e:(A->bool)->num) P`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `ideal_product r
        {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
             ~((e:(A->bool)->num) P = 0)}
        (\Q. ideal_pow r Q (e Q))` THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
            ~((e:(A->bool)->num) P = 0)}`;
      `e:(A->bool)->num`] NMG_IDEAL_PRODUCT_POW_NONZERO) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [SIMP_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `{P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
            ~((e:(A->bool)->num) P = 0)}`;
      `e:(A->bool)->num`; `P:A->bool`] IDEAL_VALUATION_PRODUCT_POW) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o last o CONJUNCTS)] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `w:A->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
                 `ideal_prod r d (ideal_pow r w n):A->bool`]
    DEDEKIND_IDEAL_EQ_VALUATION) THEN
  ASM_SIMP_TAC[NWW_PROD_POW_EQ_ZERO; RING_IDEAL_IDEAL_PROD] THEN
  DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NWW_VALUATION_PROD_POW] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The discriminant ideal of an integral model, and v_P(Delta) - v_P(D_min)  *)
(* as a multiple of 12.                                                      *)
(* ------------------------------------------------------------------------- *)

let NWW_DISC_IDEAL = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        a1 IN ring_carrier(ring_of_integers k) /\
        a2 IN ring_carrier(ring_of_integers k) /\
        a3 IN ring_carrier(ring_of_integers k) /\
        a4 IN ring_carrier(ring_of_integers k) /\
        a6 IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier(ring_of_integers k) /\
            ring_ideal (ring_of_integers k)
              (ideal_generated (ring_of_integers k)
                 {ec_disc(k,a1,a2,a3,a4,a6)}) /\
            ~(ideal_generated (ring_of_integers k)
                {ec_disc(k,a1,a2,a3,a4,a6)} = {ring_0 k})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_disc(k:A ring,a1,a2,a3,a4,a6) =
      ec_disc(ring_of_integers k,a1,a2,a3,a4,a6)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RING_OF_INTEGERS];
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                     `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        NTS_INVARIANTS_CARRIER) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ec_disc(k:A ring,a1,a2,a3,a4,a6)`]
    IDEAL_GENERATED_EQ_0) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let NWW_LOCAL = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier(ring_of_integers k) /\
        a2 IN ring_carrier(ring_of_integers k) /\
        a3 IN ring_carrier(ring_of_integers k) /\
        a4 IN ring_carrier(ring_of_integers k) /\
        a6 IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?e. ideal_valuation (ring_of_integers k) P
                  (ideal_generated (ring_of_integers k)
                     {ec_disc(k,a1,a2,a3,a4,a6)}) =
                12 * e + nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pint k P (a1:A) /\ nf_pint k P a2 /\ nf_pint k P a3 /\
    nf_pint k P a4 /\ nf_pint k P a6`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NF_PINT_INTEGER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NWW_DISC_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NF_PMINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
   (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
   (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
         NF_EC_MINDISC_PORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NTS_INVARIANTS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `nf_ec_model k (a1,a2,a3,a4,a6) (b1:A,b2,b3,b4,b6)` THEN
  REWRITE_TAC[nf_ec_model] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
   (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
         NF_PMINIMAL_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P
    (ec_disc(k:A ring,b1,b2,b3,b4,b6)) =
    &(nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `nf_ec_mindisc_pord k P (a1:A,a2,a3,a4,a6)`;
                   `ec_disc(k:A ring,b1,b2,b3,b4,b6)`] NF_PMULT_VALUATION) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `nf_ec_mindisc_pord k P (a1:A,a2,a3,a4,a6) + 1`;
                   `ec_disc(k:A ring,b1,b2,b3,b4,b6)`] NF_PMULT_VALUATION) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= dedekind_valuation (ring_of_integers k,k) I P (u:A)`
    ASSUME_TAC THENL
   [UNDISCH_TAC `nf_pint k P (u:A)` THEN ASM_REWRITE_TAC[nf_pint];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ec_disc(k:A ring,a1,a2,a3,a4,a6)`]
    NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `num_of_int(dedekind_valuation (ring_of_integers k,k) I P (u:A))`
    THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass ideal.                                                    *)
(* ------------------------------------------------------------------------- *)

let NF_EC_WEIERSTRASS_IDEAL = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier(ring_of_integers k) /\
        a2 IN ring_carrier(ring_of_integers k) /\
        a3 IN ring_carrier(ring_of_integers k) /\
        a4 IN ring_carrier(ring_of_integers k) /\
        a6 IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ring_ideal (ring_of_integers k)
              (nf_ec_weierstrass_ideal k (a1,a2,a3,a4,a6)) /\
            ~(nf_ec_weierstrass_ideal k (a1,a2,a3,a4,a6) = {ring_0 k}) /\
            ideal_generated (ring_of_integers k)
              {ec_disc(k,a1,a2,a3,a4,a6)} =
            ideal_prod (ring_of_integers k)
              (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6))
              (ideal_pow (ring_of_integers k)
                 (nf_ec_weierstrass_ideal k (a1,a2,a3,a4,a6)) 12) /\
            (!w. ring_ideal (ring_of_integers k) w /\
                 ideal_generated (ring_of_integers k)
                   {ec_disc(k,a1,a2,a3,a4,a6)} =
                 ideal_prod (ring_of_integers k)
                   (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6))
                   (ideal_pow (ring_of_integers k) w 12)
                 ==> w = nf_ec_weierstrass_ideal k (a1,a2,a3,a4,a6)) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> 12 * ideal_valuation (ring_of_integers k) P
                            (nf_ec_weierstrass_ideal k (a1,a2,a3,a4,a6)) +
                     nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) =
                     ideal_valuation (ring_of_integers k) P
                       (ideal_generated (ring_of_integers k)
                          {ec_disc(k,a1,a2,a3,a4,a6)}) /\
                     (ideal_valuation (ring_of_integers k) P
                        (nf_ec_weierstrass_ideal k (a1,a2,a3,a4,a6)) = 0 <=>
                      nf_pminimal k P (a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NWW_DISC_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_MINDISC_IDEAL_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "m"))) THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k)
      (nf_ec_weierstrass_ideal k (a1:A,a2,a3,a4,a6)) /\
    ideal_generated (ring_of_integers k) {ec_disc(k,a1,a2,a3,a4,a6)} =
    ideal_prod (ring_of_integers k)
      (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6))
      (ideal_pow (ring_of_integers k)
         (nf_ec_weierstrass_ideal k (a1,a2,a3,a4,a6)) 12)`
  (LABEL_TAC "W") THENL
   [REWRITE_TAC[nf_ec_weierstrass_ideal] THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL
     [`ring_of_integers k:A ring`;
      `ideal_generated (ring_of_integers k)
         {ec_disc(k:A ring,a1,a2,a3,a4,a6)}`;
      `nf_ec_mindisc_ideal k (a1:A,a2,a3,a4,a6)`; `12`] NWW_IDEAL_ROOT) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; ARITH_EQ] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC NWW_LOCAL THEN ASM_REWRITE_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ring_ideal (ring_of_integers k) w /\
        ideal_generated (ring_of_integers k)
          {ec_disc(k:A ring,a1,a2,a3,a4,a6)} =
        ideal_prod (ring_of_integers k)
          (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6))
          (ideal_pow (ring_of_integers k) w 12)
        ==> ~(w = {ring_0 k}) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                ==> 12 * ideal_valuation (ring_of_integers k) P w +
                    nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) =
                    ideal_valuation (ring_of_integers k) P
                      (ideal_generated (ring_of_integers k)
                         {ec_disc(k,a1,a2,a3,a4,a6)})`
  (LABEL_TAC "val") THENL
   [REMOVE_THEN "W" (K ALL_TAC) THEN
    X_GEN_TAC `w:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(w = {ring_0 k:A})` ASSUME_TAC THENL
     [UNDISCH_TAC
       `~(ideal_generated (ring_of_integers k)
            {ec_disc(k:A ring,a1,a2,a3,a4,a6)} = {ring_0 k})` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                     `nf_ec_mindisc_ideal k (a1:A,a2,a3,a4,a6)`;
                     `w:A->bool`; `12`] NWW_PROD_POW_EQ_ZERO) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; ARITH_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                   `nf_ec_mindisc_ideal k (a1:A,a2,a3,a4,a6)`;
                   `w:A->bool`; `12`] NWW_VALUATION_PROD_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "W" (fun th -> USE_THEN "val" (MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vW")) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "W" (ACCEPT_TAC o CONJUNCT1);
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "W" (ACCEPT_TAC o CONJUNCT2);
    X_GEN_TAC `w:A->bool` THEN
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      USE_THEN "val" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vw")) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `w:A->bool`;
                   `nf_ec_weierstrass_ideal k (a1:A,a2,a3,a4,a6)`]
      DEDEKIND_IDEAL_EQ_VALUATION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "vw" (MP_TAC o SPEC `P:A->bool`) THEN
    REMOVE_THEN "vW" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "W" (K ALL_TAC) THEN
    REMOVE_THEN "vW" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E") THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(nf_pminimal k P (a1:A,a2,a3,a4,a6) <=>
       ~(nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6) + 1 <=
         ideal_valuation (ring_of_integers k) P
           (ideal_generated (ring_of_integers k)
              {ec_disc(k,a1,a2,a3,a4,a6)})))`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                    `a4:A`; `a6:A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
             NMH_MINDISC_PORD_MODEL) THEN
      ASM_SIMP_TAC[NF_EC_MODEL_REFL; NF_PINT_INTEGER;
                   NMH_PMULT_IDEAL_VALUATION];
      REMOVE_THEN "E" MP_TAC THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables: (y) w_a = (x) w_b for u = x / y.                    *)
(* ------------------------------------------------------------------------- *)

let NWW_PRINCIPAL_PROD_NONZERO = prove
 (`!k:A ring x w.
        field k /\
        x IN ring_carrier(ring_of_integers k) /\ ~(x = ring_0 k) /\
        ring_ideal (ring_of_integers k) w /\ ~(w = {ring_0 k})
        ==> ring_ideal (ring_of_integers k)
              (ideal_prod (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {x}) w) /\
            ~(ideal_prod (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {x}) w = {ring_0 k})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_IDEAL_IDEAL_PROD] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k) {x:A}`; `w:A->bool`]
    IDEAL_PROD_EQ_ZERO) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `x:A`]
    IDEAL_GENERATED_EQ_0) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_RING_OF_INTEGERS; RING_IDEAL_IDEAL_GENERATED;
               RING_OF_INTEGERS]);;

let NWW_PRINCIPAL_PROD = prove
 (`!k:A ring P x w.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier(ring_of_integers k) /\ ~(x = ring_0 k) /\
        ring_ideal (ring_of_integers k) w /\ ~(w = {ring_0 k})
        ==> &(ideal_valuation (ring_of_integers k) P
               (ideal_prod (ring_of_integers k)
                 (ideal_generated (ring_of_integers k) {x}) w)) =
            dedekind_valuation (ring_of_integers k,k) I P x +
            &(ideal_valuation (ring_of_integers k) P w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `P:A->bool`;
                 `ideal_generated (ring_of_integers k) {x:A}`; `w:A->bool`]
    IDEAL_VALUATION_IDEAL_PROD) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `x:A`]
    IDEAL_GENERATED_EQ_0) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_IDEAL_IDEAL_GENERATED;
               RING_OF_INTEGERS; NUMBER_FIELD_VALUATION_RING_OF_INTEGERS;
               GSYM INT_OF_NUM_ADD]);;

let NWW_WEIERSTRASS_VALUATION = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier(ring_of_integers k) /\
        a2 IN ring_carrier(ring_of_integers k) /\
        a3 IN ring_carrier(ring_of_integers k) /\
        a4 IN ring_carrier(ring_of_integers k) /\
        a6 IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> &12 * &(ideal_valuation (ring_of_integers k) P
                      (nf_ec_weierstrass_ideal k (a1,a2,a3,a4,a6))) +
            &(nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6)) =
            dedekind_valuation (ring_of_integers k,k) I P
              (ec_disc(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NWW_DISC_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_RING_OF_INTEGERS] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_WEIERSTRASS_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[]);;

let NF_EC_WEIERSTRASS_IDEAL_COV = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\
        a1 IN ring_carrier(ring_of_integers k) /\
        a2 IN ring_carrier(ring_of_integers k) /\
        a3 IN ring_carrier(ring_of_integers k) /\
        a4 IN ring_carrier(ring_of_integers k) /\
        a6 IN ring_carrier(ring_of_integers k) /\
        b1 IN ring_carrier(ring_of_integers k) /\
        b2 IN ring_carrier(ring_of_integers k) /\
        b3 IN ring_carrier(ring_of_integers k) /\
        b4 IN ring_carrier(ring_of_integers k) /\
        b6 IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> nf_ec_weierstrass_ideal k (b1,b2,b3,b4,b6) IN
            ideal_class (ring_of_integers k)
              (nf_ec_weierstrass_ideal k (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_ec_model k (a1,a2,a3,a4,a6) (b1:A,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NWW_DISC_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_disc(k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_WEIERSTRASS_IDEAL) THEN
  MP_TAC(SPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_WEIERSTRASS_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] RING_OF_INTEGERS_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k y u = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[ideal_class; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  MAP_EVERY EXISTS_TAC [`y:A`; `ring_mul k y (u:A)`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`ring_of_integers k:A ring`;
    `ideal_prod (ring_of_integers k)
       (ideal_generated (ring_of_integers k) {y:A})
       (nf_ec_weierstrass_ideal k (a1:A,a2,a3,a4,a6))`;
    `ideal_prod (ring_of_integers k)
       (ideal_generated (ring_of_integers k) {ring_mul k y (u:A)})
       (nf_ec_weierstrass_ideal k (b1:A,b2,b3,b4,b6))`]
    DEDEKIND_IDEAL_EQ_VALUATION) THEN
  ASM_SIMP_TAC[NWW_PRINCIPAL_PROD_NONZERO; RING_OF_INTEGERS] THEN
  DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[NWW_PRINCIPAL_PROD] THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`] NWW_WEIERSTRASS_VALUATION) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                `b6:A`] NWW_WEIERSTRASS_VALUATION) THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_CONDUCTOR_EXPONENT_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV; NUMBER_FIELD_VALUATION_POW;
               NUMBER_FIELD_VALUATION_MUL; RING_POW; FIELD_POW_EQ_0] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Weierstrass class.                                                    *)
(* ------------------------------------------------------------------------- *)

let NF_EC_WEIERSTRASS_CLASS = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> nf_ec_weierstrass_class k (a1,a2,a3,a4,a6) IN
            group_carrier(class_group(ring_of_integers k)) /\
            !b1 b2 b3 b4 b6.
                nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                b1 IN ring_carrier(ring_of_integers k) /\
                b2 IN ring_carrier(ring_of_integers k) /\
                b3 IN ring_carrier(ring_of_integers k) /\
                b4 IN ring_carrier(ring_of_integers k) /\
                b6 IN ring_carrier(ring_of_integers k)
                ==> nf_ec_weierstrass_class k (a1,a2,a3,a4,a6) =
                    ideal_class (ring_of_integers k)
                      (nf_ec_weierstrass_ideal k (b1,b2,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!b1 b2 b3 b4 b6.
      nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
      b1 IN ring_carrier(ring_of_integers k) /\
      b2 IN ring_carrier(ring_of_integers k) /\
      b3 IN ring_carrier(ring_of_integers k) /\
      b4 IN ring_carrier(ring_of_integers k) /\
      b6 IN ring_carrier(ring_of_integers k)
      ==> ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
          ring_ideal (ring_of_integers k)
            (nf_ec_weierstrass_ideal k (b1:A,b2,b3,b4,b6)) /\
          ~(nf_ec_weierstrass_ideal k (b1,b2,b3,b4,b6) = {ring_0 k})`
  (LABEL_TAC "id") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_MODEL_DISC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_WEIERSTRASS_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `c1:A`
   (X_CHOOSE_THEN `c2:A` (X_CHOOSE_THEN `c3:A` (X_CHOOSE_THEN `c4:A`
   (X_CHOOSE_THEN `c6:A` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `nf_ec_model k (a1,a2,a3,a4,a6) (c1:A,c2,c3,c4,c6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC
     [`u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d1 d2 d3 d4 d6.
      nf_ec_model k (a1,a2,a3,a4,a6) (d1,d2,d3,d4,d6) /\
      d1 IN ring_carrier(ring_of_integers k) /\
      d2 IN ring_carrier(ring_of_integers k) /\
      d3 IN ring_carrier(ring_of_integers k) /\
      d4 IN ring_carrier(ring_of_integers k) /\
      d6 IN ring_carrier(ring_of_integers k) /\
      nf_ec_weierstrass_class k (a1,a2,a3,a4,a6) =
      ideal_class (ring_of_integers k)
        (nf_ec_weierstrass_ideal k (d1:A,d2,d3,d4,d6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[nf_ec_weierstrass_class] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `ideal_class (ring_of_integers k)
                  (nf_ec_weierstrass_ideal k (c1:A,c2,c3,c4,c6))` THEN
    MAP_EVERY EXISTS_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "id" (MP_TAC o SPECL [`d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IDEAL_CLASS_IN_CLASS_GROUP] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN
  USE_THEN "id" (MP_TAC o SPECL [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `nf_ec_weierstrass_ideal k (d1:A,d2,d3,d4,d6)`;
                 `nf_ec_weierstrass_ideal k (b1:A,b2,b3,b4,b6)`]
    IDEAL_CLASS_EQ) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(b1:A,b2:A,b3:A,b4:A,b6:A)`) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[nf_ec_model] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A` (X_CHOOSE_THEN `r1:A`
   (X_CHOOSE_THEN `s1:A` (X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC NF_EC_WEIERSTRASS_IDEAL_COV THEN
  MAP_EVERY EXISTS_TAC [`v:A`; `r1:A`; `s1:A`; `t1:A`] THEN
  ASM_REWRITE_TAC[]);;

let NF_EC_WEIERSTRASS_CLASS_INVARIANT = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> nf_ec_weierstrass_class k (b1,b2,b3,b4,b6) =
            nf_ec_weierstrass_class k (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nf_ec_weierstrass_class] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let NF_EC_WEIERSTRASS_CLASS_POW12 = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> group_mul (class_group(ring_of_integers k))
              (group_pow (class_group(ring_of_integers k))
                 (nf_ec_weierstrass_class k (a1,a2,a3,a4,a6)) 12)
              (ideal_class (ring_of_integers k)
                 (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6))) =
            group_id(class_group(ring_of_integers k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `b1:A`
   (X_CHOOSE_THEN `b2:A` (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
   (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `nf_ec_model k (a1,a2,a3,a4,a6) (b1:A,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC
     [`u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_WEIERSTRASS_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_MINDISC_IDEAL_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_MINDISC_IDEAL_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(SPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_WEIERSTRASS_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eq") (K ALL_TAC)))) THEN
  ASM_SIMP_TAC[CLASS_GROUP_POW; CLASS_GROUP_MUL; RING_IDEAL_IDEAL_POW] THEN
  SUBGOAL_THEN
   `ideal_prod (ring_of_integers k)
      (ideal_pow (ring_of_integers k)
         (nf_ec_weierstrass_ideal k (b1:A,b2,b3,b4,b6)) 12)
      (nf_ec_mindisc_ideal k (b1,b2,b3,b4,b6)) =
    ideal_generated (ring_of_integers k) {ec_disc(k,b1,b2,b3,b4,b6)}`
  SUBST1_TAC THENL
   [REMOVE_THEN "eq" SUBST1_TAC THEN MATCH_MP_TAC IDEAL_PROD_COMM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
    REMOVE_THEN "eq" (K ALL_TAC)] THEN
  MP_TAC(SPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NWW_DISC_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `ideal_generated (ring_of_integers k)
                    {ec_disc(k:A ring,b1,b2,b3,b4,b6)}`]
    IDEAL_CLASS_EQ_ID) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; PRINCIPAL_IDEAL_IDEAL_GENERATED_SING]);;

(* ------------------------------------------------------------------------- *)
(* A global minimal model exists iff the Weierstrass class is trivial.       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Local facts: valuations from exact levels, quotients by powers of x, and  *)
(* P-minimal models with prescribed u = x and shifted r, s, t.               *)
(* ------------------------------------------------------------------------- *)

let NWA_EC_COV_EXISTS = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t.
        ?b1 b2 b3 b4 b6.
          ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)`,
  REWRITE_TAC[ec_cov; PAIR_EQ] THEN MESON_TAC[]);;

let NWA_PMULT_EXACT = prove
 (`!k:A ring P n x.
        nf_pmult k P n x /\ ~nf_pmult k P (n + 1) x
        ==> ~(x = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x = &n`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `x:A = ring_0 k` THEN
  ASM_REWRITE_TAC[NF_PMULT_ZERO] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THENL
   [ASM_SIMP_TAC[NF_PMULT_VALUATION; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[nf_pmult]]);;

let NWA_PMULT_DIV_POW = prove
 (`!k:A ring P m n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P x = &n /\
        nf_pmult k P (m * n) y
        ==> nf_pint k P (ring_div k y (ring_pow k x m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER) THEN
  REWRITE_TAC[nf_pint] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_POW]; ALL_TAC] THEN
  ASM_CASES_TAC `y:A = ring_0 k` THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; FIELD_POW_EQ_0] THEN
  UNDISCH_TAC `nf_pmult k P (m * n) (y:A)` THEN
  ASM_SIMP_TAC[NF_PMULT_VALUATION; NUMBER_FIELD_VALUATION_DIV; RING_POW;
               FIELD_POW_EQ_0; NUMBER_FIELD_VALUATION_POW;
               GSYM INT_OF_NUM_MUL] THEN
  INT_ARITH_TAC);;

let NWA_PMINIMAL_UNIT_COV = prove
 (`!k:A ring P a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pminimal k P (a1,a2,a3,a4,a6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ ~(u = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P u = &0 /\
        nf_pint k P r /\ nf_pint k P s /\ nf_pint k P t /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> nf_pminimal k P (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NF_PCOV_PMINIMAL THEN
  MAP_EVERY EXISTS_TAC
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`] THEN
  SUBGOAL_THEN `nf_pint k P (u:A) /\ ~nf_pmult k P 1 u` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nf_pint; nf_pmult] THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[nf_pcov]]);;

let NWA_PMINIMAL_SCALE_EXISTS = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        &12 * dedekind_valuation (ring_of_integers k,k) I P x +
        &(nf_ec_mindisc_pord k P (a1,a2,a3,a4,a6)) =
        dedekind_valuation (ring_of_integers k,k) I P
          (ec_disc(k,a1,a2,a3,a4,a6))
        ==> ?r s t b1 b2 b3 b4 b6.
              nf_pint k P r /\ nf_pint k P s /\ nf_pint k P t /\
              ec_cov(k,a1,a2,a3,a4,a6) (x,r,s,t) = (k,b1,b2,b3,b4,b6) /\
              nf_pminimal k P (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`] NF_PMINIMAL_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
    NF_EC_MINDISC_PORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NWA_PMULT_EXACT) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `nf_ec_model k (a1,a2,a3,a4,a6) (c1:A,c2,c3,c4,c6)` THEN
  REWRITE_TAC[nf_ec_model; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
                 `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
    NF_PMINIMAL_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers k,k) I P (u:A) =
    dedekind_valuation (ring_of_integers k,k) I P x`
  ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhs(concl th)) = `:int`))) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k x u IN ring_carrier k /\ ~(ring_div k x u = ring_0 k:A) /\
    ring_mul k u (ring_div k x u) = x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`; `ring_div k x u:A`; `u:A`]
      NTP_DIV_EQ) THEN
    ASM_SIMP_TAC[RING_DIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`;
                 `ring_div k x u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
    NWA_EC_COV_EXISTS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`r:A`; `s:A`; `t:A`; `d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `(k:A ring,d1:A,d2:A,d3:A,d4:A,d6:A)`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `(k:A ring,c1:A,c2:A,c3:A,c4:A,c6:A)`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `ring_div k x u:A`;
                   `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
      EC_COV_COMPOSE) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[PAIR_EQ; RING_MUL_RZERO; RING_ADD_RZERO; RING_POW;
                 RING_MUL; RING_0];
    MATCH_MP_TAC NWA_PMINIMAL_UNIT_COV THEN
    MAP_EVERY EXISTS_TAC
     [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`; `ring_div k x u:A`;
      `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_DIV; INT_SUB_REFL] THEN
    REWRITE_TAC[nf_pint; RING_0]]);;

let NWA_SHIFT_RING = prove
 (`!k:A ring x v r0 s0 t0 r s t.
        x IN ring_carrier k /\ v IN ring_carrier k /\
        r0 IN ring_carrier k /\ s0 IN ring_carrier k /\
        t0 IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        ring_mul k x v = ring_1 k
        ==> ring_mul k x (ring_1 k) = x /\
            ring_add k r0
             (ring_mul k (ring_pow k x 2)
               (ring_mul k (ring_sub k r r0) (ring_pow k v 2))) = r /\
            ring_add k s0
             (ring_mul k x (ring_mul k (ring_sub k s s0) (ring_pow k v 1))) =
            s /\
            ring_add k t0
             (ring_add k
               (ring_mul k (ring_pow k x 2)
                 (ring_mul k s0
                   (ring_mul k (ring_sub k r r0) (ring_pow k v 2))))
               (ring_mul k (ring_pow k x 3)
                 (ring_mul k
                   (ring_sub k (ring_sub k t t0)
                               (ring_mul k s0 (ring_sub k r r0)))
                   (ring_pow k v 3)))) = t`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let NWA_PMINIMAL_SHIFT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x n r0 s0 t0 b1 b2 b3 b4 b6 r s t
          c1 c2 c3 c4 c6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P x = &n /\
        nf_pint k P r0 /\ nf_pint k P s0 /\ nf_pint k P t0 /\
        ec_cov(k,a1,a2,a3,a4,a6) (x,r0,s0,t0) = (k,b1,b2,b3,b4,b6) /\
        nf_pminimal k P (b1,b2,b3,b4,b6) /\
        r IN ring_carrier k /\ s IN ring_carrier k /\ t IN ring_carrier k /\
        nf_pmult k P (3 * n) (ring_sub k r r0) /\
        nf_pmult k P (3 * n) (ring_sub k s s0) /\
        nf_pmult k P (3 * n) (ring_sub k t t0) /\
        ec_cov(k,a1,a2,a3,a4,a6) (x,r,s,t) = (k,c1,c2,c3,c4,c6)
        ==> nf_pminimal k P (c1,c2,c3,c4,c6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `r0:A`; `s0:A`; `t0:A`] THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `nf_pint k P (ring_div k (ring_sub k r r0) (ring_pow k x 2):A) /\
    nf_pint k P (ring_div k (ring_sub k s s0) (ring_pow k x 1):A) /\
    nf_pint k P
     (ring_div k (ring_sub k (ring_sub k t t0)
                             (ring_mul k s0 (ring_sub k r r0)))
                 (ring_pow k x 3):A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NWA_PMULT_DIV_POW THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `3 * n` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `3 * n` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC NF_PMULT_SUB THEN ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(ARITH_RULE `3 * n = 0 + 3 * n`) THEN
      MATCH_MP_TAC NF_PMULT_MUL THEN ASM_REWRITE_TAC[NF_PMULT_0]];
    ALL_TAC] THEN
  MATCH_MP_TAC NF_PCOV_PMINIMAL THEN
  MAP_EVERY EXISTS_TAC
   [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `ring_1 k:A`;
    `ring_div k (ring_sub k r r0) (ring_pow k x 2):A`;
    `ring_div k (ring_sub k s s0) (ring_pow k x 1):A`;
    `ring_div k (ring_sub k (ring_sub k t t0)
                            (ring_mul k s0 (ring_sub k r r0)))
                (ring_pow k x 3):A`] THEN
  ASM_REWRITE_TAC[nf_pcov] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NFF_PMULT_NOT_ONE; nf_pint; RING_1;
                 NUMBER_FIELD_VALUATION_1; INT_LE_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `(k:A ring,c1:A,c2:A,c3:A,c4:A,c6:A)`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    rand(concl th) = `(k:A ring,b1:A,b2:A,b3:A,b4:A,b6:A)`)) THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) EC_COV_COMPOSE (lhand w)))
  THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ; ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW] THEN MATCH_MP_TAC NWA_SHIFT_RING THEN
  ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* The two directions: a global minimal model has Weierstrass ideal O, and   *)
(* an integral model with principal Weierstrass ideal (x) gives a global     *)
(* minimal model b (x,r,s,t).                                                *)
(* ------------------------------------------------------------------------- *)

let NWA_GLOBAL_MINIMAL_IDEAL = prove
 (`!k:A ring b1 b2 b3 b4 b6.
        number_field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        nf_ec_global_minimal k (b1,b2,b3,b4,b6)
        ==> b1 IN ring_carrier(ring_of_integers k) /\
            b2 IN ring_carrier(ring_of_integers k) /\
            b3 IN ring_carrier(ring_of_integers k) /\
            b4 IN ring_carrier(ring_of_integers k) /\
            b6 IN ring_carrier(ring_of_integers k) /\
            nf_ec_weierstrass_ideal k (b1,b2,b3,b4,b6) =
            ring_carrier(ring_of_integers k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [nf_ec_global_minimal]) THEN
  DISCH_THEN(LABEL_TAC "min") THEN
  SUBGOAL_THEN
   `b1 IN ring_carrier(ring_of_integers k) /\
    b2 IN ring_carrier(ring_of_integers k) /\
    b3 IN ring_carrier(ring_of_integers k) /\
    b4 IN ring_carrier(ring_of_integers k) /\
    b6 IN ring_carrier(ring_of_integers k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_INTEGRAL_PINT] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "min" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[nf_pminimal] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_WEIERSTRASS_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (LABEL_TAC "v"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_OF_INTEGERS] o
    MATCH_MP INTEGRAL_DOMAIN_UNIT_IDEAL o
    MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `nf_ec_weierstrass_ideal k (b1:A,b2,b3,b4,b6)`;
                 `ring_carrier(ring_of_integers k):A->bool`]
    DEDEKIND_IDEAL_EQ_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ideal_valuation (ring_of_integers k) P
      (ring_carrier(ring_of_integers k):A->bool) = 0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IDEAL_VALUATION_CARRIER THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    SIMP_TAC[PROPER_IDEAL_ALT];
    ALL_TAC] THEN
  REMOVE_THEN "v" (MP_TAC o SPEC `P:A->bool`) THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let NWA_PRINCIPAL_GLOBAL_MINIMAL = prove
 (`!k:A ring b1 b2 b3 b4 b6 x.
        number_field k /\
        b1 IN ring_carrier(ring_of_integers k) /\
        b2 IN ring_carrier(ring_of_integers k) /\
        b3 IN ring_carrier(ring_of_integers k) /\
        b4 IN ring_carrier(ring_of_integers k) /\
        b6 IN ring_carrier(ring_of_integers k) /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        x IN ring_carrier(ring_of_integers k) /\
        nf_ec_weierstrass_ideal k (b1,b2,b3,b4,b6) =
        ideal_generated (ring_of_integers k) {x}
        ==> ?c1 c2 c3 c4 c6.
                nf_ec_model k (b1,b2,b3,b4,b6) (c1,c2,c3,c4,c6) /\
                nf_ec_global_minimal k (c1,c2,c3,c4,c6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `(b1:A) IN ring_carrier k /\ b2 IN ring_carrier k /\
    b3 IN ring_carrier k /\ b4 IN ring_carrier k /\
    b6 IN ring_carrier k /\ x IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_WEIERSTRASS_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (LABEL_TAC "v"))))) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `x:A`] IDEAL_GENERATED_EQ_0) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_disc(k,b1,b2,b3,b4,b6) IN ring_carrier(ring_of_integers k:A ring)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_disc(k:A ring,b1,b2,b3,b4,b6) =
      ec_disc(ring_of_integers k,b1,b2,b3,b4,b6)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RING_OF_INTEGERS];
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                     `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
        NTS_INVARIANTS_CARRIER) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> dedekind_valuation (ring_of_integers k,k) I P (x:A) =
            &(ideal_valuation (ring_of_integers k) P
                (ideal_generated (ring_of_integers k) {x})) /\
            &12 * dedekind_valuation (ring_of_integers k,k) I P x +
            &(nf_ec_mindisc_pord k P (b1,b2,b3,b4,b6)) =
            dedekind_valuation (ring_of_integers k,k) I P
              (ec_disc(k,b1,b2,b3,b4,b6)) /\
            (dedekind_valuation (ring_of_integers k,k) I P x = &0 <=>
             nf_pminimal k P (b1,b2,b3,b4,b6))`
  (LABEL_TAC "x") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "v" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`]
      NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                   `ec_disc(k:A ring,b1,b2,b3,b4,b6)`]
      NUMBER_FIELD_VALUATION_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_MUL; INT_OF_NUM_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~nf_pminimal k P (b1,b2,b3,b4,b6)
        ==> ?r s t. nf_pint k P r /\ nf_pint k P s /\ nf_pint k P t /\
                    ?d1 d2 d3 d4 d6.
                      ec_cov(k,b1,b2,b3,b4,b6) (x,r,s,t) =
                      (k,d1,d2,d3,d4,d6) /\
                      nf_pminimal k P (d1,d2,d3,d4,d6:A)`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "x" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b1:A`; `b2:A`; `b3:A`;
                   `b4:A`; `b6:A`; `x:A`] NWA_PMINIMAL_SCALE_EXISTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NF_PINT_INTEGER]; MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `rf:(A->bool)->A` (X_CHOOSE_THEN
     `sf:(A->bool)->A` (X_CHOOSE_THEN `tf:(A->bool)->A` (LABEL_TAC "loc"))) o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  ABBREV_TAC
   `S = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~nf_pminimal k P (b1:A,b2,b3,b4,b6)}` THEN
  SUBGOAL_THEN
   `!P. P IN S <=>
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~nf_pminimal k P (b1:A,b2,b3,b4,b6)`
  (LABEL_TAC "S") THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~(dedekind_valuation (ring_of_integers k,k) I P (x:A) = &0)}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_FINITE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN
    USE_THEN "S" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "x" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun (f,z) ->
    MP_TAC(ISPECL [`k:A ring`; `S:(A->bool)->bool`; f;
      `\P. 3 * ideal_valuation (ring_of_integers k) P
                 (ideal_generated (ring_of_integers k) {x:A})`]
      NF_PINT_CRT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN
      USE_THEN "S" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN z STRIP_ASSUME_TAC)])
   [`rf:(A->bool)->A`,`r:A`; `sf:(A->bool)->A`,`s:A`;
    `tf:(A->bool)->A`,`t:A`] THEN
  SUBGOAL_THEN
   `(r:A) IN ring_carrier k /\ s IN ring_carrier k /\ t IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `x:A`; `r:A`; `s:A`; `t:A`] NWA_EC_COV_EXISTS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[nf_ec_global_minimal] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `nf_pminimal k P (b1:A,b2,b3,b4,b6)` THENL
   [MATCH_MP_TAC NWA_PMINIMAL_UNIT_COV THEN
    MAP_EVERY EXISTS_TAC
     [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
      `x:A`; `r:A`; `s:A`; `t:A`] THEN
    ASM_SIMP_TAC[NF_PINT_INTEGER] THEN
    REMOVE_THEN "x" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "loc" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `d1:A` (X_CHOOSE_THEN `d2:A` (X_CHOOSE_THEN `d3:A`
     (X_CHOOSE_THEN `d4:A` (X_CHOOSE_THEN `d6:A` STRIP_ASSUME_TAC)))))))) THEN
  SUBGOAL_THEN `(P:A->bool) IN S` ASSUME_TAC THENL
   [USE_THEN "S" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "x" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC NWA_PMINIMAL_SHIFT THEN
  MAP_EVERY EXISTS_TAC
   [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `x:A`;
    `ideal_valuation (ring_of_integers k) P
       (ideal_generated (ring_of_integers k) {x:A})`;
    `(rf:(A->bool)->A) P`; `(sf:(A->bool)->A) P`; `(tf:(A->bool)->A) P`;
    `d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`; `r:A`; `s:A`; `t:A`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Global minimal models exist iff the Weierstrass class is trivial.         *)
(* ------------------------------------------------------------------------- *)

let NF_EC_GLOBAL_MINIMAL_EXISTS = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ((?b1 b2 b3 b4 b6.
                nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                nf_ec_global_minimal k (b1,b2,b3,b4,b6)) <=>
             nf_ec_weierstrass_class k (a1,a2,a3,a4,a6) =
             group_id(class_group(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
      NF_EC_MODEL_DISC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
      NWA_GLOBAL_MINIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      NF_EC_WEIERSTRASS_CLASS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[CLASS_GROUP];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `nf_ec_model k (a1,a2,a3,a4,a6) (b1:A,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nf_ec_model] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`] THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_WEIERSTRASS_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    NF_EC_WEIERSTRASS_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                 `nf_ec_weierstrass_ideal k (b1:A,b2,b3,b4,b6)`]
    IDEAL_CLASS_EQ_ID) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NWA_PRINCIPAL_GLOBAL_MINIMAL THEN
  EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Consequences: the discriminant and uniqueness of global minimal models,   *)
(* class number one, class number prime to 12.                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Global minimal models: the discriminant and uniqueness.                   *)
(* ------------------------------------------------------------------------- *)

let NF_EC_GLOBAL_MINIMAL_INTEGRAL = prove
 (`!k:A ring a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> (nf_ec_global_minimal k (b1,b2,b3,b4,b6) <=>
             b1 IN ring_carrier(ring_of_integers k) /\
             b2 IN ring_carrier(ring_of_integers k) /\
             b3 IN ring_carrier(ring_of_integers k) /\
             b4 IN ring_carrier(ring_of_integers k) /\
             b6 IN ring_carrier(ring_of_integers k) /\
             ideal_generated (ring_of_integers k)
               {ec_disc(k,b1,b2,b3,b4,b6)} =
             nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] NF_EC_MODEL_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[nf_ec_global_minimal] THEN EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "m") THEN
    SUBGOAL_THEN
     `b1 IN ring_carrier(ring_of_integers k) /\
      b2 IN ring_carrier(ring_of_integers k) /\
      b3 IN ring_carrier(ring_of_integers k) /\
      b4 IN ring_carrier(ring_of_integers k) /\
      (b6:A) IN ring_carrier(ring_of_integers k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NF_INTEGRAL_PINT] THEN REPEAT CONJ_TAC THEN
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      REMOVE_THEN "m" (MP_TAC o SPEC `P:A->bool`) THEN
      ASM_SIMP_TAC[nf_pminimal];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_MINDISC_IDEAL_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_MINDISC_IDEAL_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

let NF_EC_GLOBAL_MINIMAL_UNIQUE = prove
 (`!k:A ring a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        number_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        nf_ec_global_minimal k (a1,a2,a3,a4,a6) /\
        nf_ec_global_minimal k (b1,b2,b3,b4,b6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> u IN ring_carrier(ring_of_integers k) /\
            ring_inv k u IN ring_carrier(ring_of_integers k) /\
            r IN ring_carrier(ring_of_integers k) /\
            s IN ring_carrier(ring_of_integers k) /\
            t IN ring_carrier(ring_of_integers k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nf_ec_global_minimal] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> nf_pint k P u /\ nf_pint k P (ring_inv k u) /\
            nf_pint k P r /\ nf_pint k P s /\ nf_pint k (P:A->bool) t`
  (LABEL_TAC "c") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                  `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`; `b1:A`; `b2:A`; `b3:A`;
                  `b4:A`; `b6:A`] NF_PMINIMAL_COV) THEN
    ASM_SIMP_TAC[nf_pcov] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `P:A->bool`; `u:A`] NF_PINT_UNIT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NF_INTEGRAL_PINT; RING_INV] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "c" (MP_TAC o SPEC `P:A->bool`) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Existence when O is a PID, and when the class number is prime to 12.      *)
(* ------------------------------------------------------------------------- *)

let NF_EC_GLOBAL_MINIMAL_PID = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\ PID(ring_of_integers k) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?b1 b2 b3 b4 b6.
                nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                nf_ec_global_minimal k (b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_GLOBAL_MINIMAL_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    NF_EC_WEIERSTRASS_CLASS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPEC `ring_of_integers k:A ring` TRIVIAL_CLASS_GROUP) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; trivial_group; IN_SING]);;

let NF_EC_GLOBAL_MINIMAL_COPRIME12 = prove
 (`!k:A ring a1 a2 a3 a4 a6.
        number_field k /\ coprime(class_number(ring_of_integers k),12) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ((?b1 b2 b3 b4 b6.
                nf_ec_model k (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) /\
                nf_ec_global_minimal k (b1,b2,b3,b4,b6)) <=>
             principal_ideal (ring_of_integers k)
               (nf_ec_mindisc_ideal k (a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                  `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      NF_EC_GLOBAL_MINIMAL_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o EQ_MP th)) THEN
    REWRITE_TAC[principal_ideal] THEN
    EXISTS_TAC `ec_disc(k:A ring,b1,b2,b3,b4,b6)` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ec_disc(k:A ring,b1,b2,b3,b4,b6) =
      ec_disc(ring_of_integers k,b1,b2,b3,b4,b6)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RING_OF_INTEGERS];
      MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                     `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
        NTS_INVARIANTS_CARRIER) THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      NF_EC_GLOBAL_MINIMAL_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      NF_EC_MINDISC_IDEAL_VALUATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      NF_EC_WEIERSTRASS_CLASS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(SPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      NF_EC_WEIERSTRASS_CLASS_POW12) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`;
                   `nf_ec_mindisc_ideal k (a1:A,a2,a3,a4,a6)`]
      IDEAL_CLASS_EQ_ID) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_POW] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` HAS_SIZE_CLASS_GROUP) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`class_group(ring_of_integers(k:A ring))`;
      `nf_ec_weierstrass_class k (a1:A,a2,a3,a4,a6)`]
     GROUP_POW_GROUP_ORDER) THEN
    MP_TAC(ISPECL
     [`class_group(ring_of_integers(k:A ring))`;
      `nf_ec_weierstrass_class k (a1:A,a2,a3,a4,a6)`;
      `class_number(ring_of_integers(k:A ring))`; `12:num`]
     GROUP_POW_COPRIME_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfminimal_iface;;
type_invention_error := ellport_nfminimal_tie;;
