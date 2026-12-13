(* ========================================================================= *)
(* Degree heights of rational functions, and a Gauss lemma for quadratics.   *)
(*                                                                           *)
(* We work in a field l with a monomorphism iota from the polynomial ring    *)
(* F[t] = poly_ring f (:1) over a field f. An element z of l is a rational   *)
(* function if z * iota(b) = iota(a) for polynomials a and b <> 0, and its   *)
(* height is the least n with such a, b of degree <= n. In lowest terms the  *)
(* height is max(deg a,deg b). If z1 and z2 are the roots of a quadratic     *)
(* W0 Z^2 + W1 Z + W2 over F[t], its coefficients are a constant multiple    *)
(* of (b1 b2, -(a1 b2 + a2 b1), a1 a2), so if the W_i are coprime then       *)
(* height(z1) + height(z2) = max deg W_i.                                    *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/polytop.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ratheight_iface = !the_interface;;
let ellport_ratheight_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Coprimality of three elements, and Bezout for it.                         *)
(* ------------------------------------------------------------------------- *)

let ring_coprime3 = new_definition
 `ring_coprime3 r (a:A,b,c) <=>
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        !d. ring_divides r d a /\ ring_divides r d b /\ ring_divides r d c
            ==> ring_unit r d`;;

let BEZOUT_RING_COPRIME3 = prove
 (`!r a b c:A.
        bezout_ring r /\ ring_coprime3 r (a,b,c)
        ==> ?x y z. x IN ring_carrier r /\ y IN ring_carrier r /\
                    z IN ring_carrier r /\
                    ring_add r (ring_mul r a x)
                      (ring_add r (ring_mul r b y) (ring_mul r c z)) =
                    ring_1 r`,
  REWRITE_TAC[ring_coprime3] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `b:A`] o
    GEN_REWRITE_RULE I [BEZOUT_RING] o
    check (fun th -> concl th = `bezout_ring (r:A ring)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
    STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`d:A`; `c:A`] o
    GEN_REWRITE_RULE I [BEZOUT_RING] o
    check (fun th -> concl th = `bezout_ring (r:A ring)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
    STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ring_unit r (e:A)` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[RING_DIVIDES_TRANS];
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul r x (ring_mul r u w):A`; `ring_mul r y (ring_mul r u w):A`;
    `ring_mul r v w:A`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  UNDISCH_THEN `ring_mul r e w = ring_1 (r:A ring)` (SUBST1_TAC o SYM) THEN
  UNDISCH_THEN `ring_add r (ring_mul r d u) (ring_mul r c v) = (e:A)`
   (SUBST1_TAC o SYM) THEN
  UNDISCH_THEN `ring_add r (ring_mul r a x) (ring_mul r b y) = (d:A)`
   (SUBST1_TAC o SYM) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Rational functions and their heights.                                     *)
(* ------------------------------------------------------------------------- *)

let ratfun = new_definition
 `ratfun (f:A ring) (l:B ring) (iota:((1->num)->A)->B) z <=>
        z IN ring_carrier l /\
        ?a b. a IN ring_carrier(poly_ring f (:1)) /\
              b IN ring_carrier(poly_ring f (:1)) /\
              ~(b = ring_0(poly_ring f (:1))) /\
              ring_mul l z (iota b) = iota a`;;

let ratfun_height = new_definition
 `ratfun_height (f:A ring) (l:B ring) (iota:((1->num)->A)->B) z =
        minimal n. ?a b. a IN ring_carrier(poly_ring f (:1)) /\
                         b IN ring_carrier(poly_ring f (:1)) /\
                         ~(b = ring_0(poly_ring f (:1))) /\
                         poly_deg f a <= n /\ poly_deg f b <= n /\
                         ring_mul l z (iota b) = iota a`;;

let RATFUN_HEIGHT_COPRIME = prove
 (`!(f:A ring) (l:B ring) iota z a b.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        z IN ring_carrier l /\
        ring_coprime (poly_ring f (:1)) (a,b) /\
        ~(b = ring_0(poly_ring f (:1))) /\
        ring_mul l z (iota b) = iota a
        ==> ratfun_height f l iota z = MAX (poly_deg f a) (poly_deg f b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_coprime]) THEN
  REWRITE_TAC[ratfun_height] THEN MATCH_MP_TAC MINIMAL_UNIQUE THEN
  BETA_TAC THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:(1->num)->A`; `b:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a':(1->num)->A`; `b':(1->num)->A`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(poly_ring (f:A ring) (:1)) /\
                PID(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                 PID_POLY_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1)) a b' = ring_mul (poly_ring f (:1)) a' b:
    (1->num)->A`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      REWRITE_RULE[ring_monomorphism]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    UNDISCH_THEN `ring_mul l z ((iota:((1->num)->A)->B) b) = iota a`
     (SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `ring_mul l z ((iota:((1->num)->A)->B) b') = iota a'`
     (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(iota:((1->num)->A)->B) b IN ring_carrier l /\
                  iota b' IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; ring_monomorphism];
      RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg f (b:(1->num)->A) <= poly_deg f (b':(1->num)->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_DIVIDES_LE THEN EXISTS_TAC `(:1)` THEN
    REWRITE_TAC[POLY_CLAUSES] THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC RING_COPRIME_DIVPROD_LEFT THEN
    EXISTS_TAC `a:(1->num)->A` THEN
    ASM_SIMP_TAC[PID_IMP_BEZOUT_RING] THEN
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC `a':(1->num)->A` THEN ASM_SIMP_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg f (a:(1->num)->A) <= n` ASSUME_TAC THENL
   [ASM_CASES_TAC `a':(1->num)->A = ring_0(poly_ring f (:1))` THENL
     [SUBGOAL_THEN `a:(1->num)->A = ring_0(poly_ring f (:1))` SUBST1_TAC THENL
       [UNDISCH_TAC
         `ring_mul (poly_ring f (:1)) a b' = ring_mul (poly_ring f (:1)) a' b:
          (1->num)->A` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; INTEGRAL_DOMAIN_MUL_EQ_0];
        REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0; LE_0]];
      TRANS_TAC LE_TRANS `poly_deg f (a':(1->num)->A)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC POLY_DEG_DIVIDES_LE THEN EXISTS_TAC `(:1)` THEN
      REWRITE_TAC[POLY_CLAUSES] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      MATCH_MP_TAC RING_COPRIME_DIVPROD_RIGHT THEN
      EXISTS_TAC `b:(1->num)->A` THEN
      ASM_SIMP_TAC[PID_IMP_BEZOUT_RING] THEN CONJ_TAC THENL
       [REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
        EXISTS_TAC `b':(1->num)->A` THEN ASM_REWRITE_TAC[];
        ONCE_REWRITE_TAC[RING_COPRIME_SYM] THEN ASM_REWRITE_TAC[]]];
    ASM_ARITH_TAC]);;


let RATFUN_COPRIME_EXISTS = prove
 (`!(f:A ring) (l:B ring) iota z.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        ratfun f l iota z
        ==> ?a b. ring_coprime (poly_ring f (:1)) (a,b) /\
                  ~(b = ring_0(poly_ring f (:1))) /\
                  ring_mul l z (iota b) = iota a`,
  REWRITE_TAC[ratfun] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(poly_ring (f:A ring) (:1))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  UNDISCH_TAC `ring_mul l z ((iota:((1->num)->A)->B) b) = iota a` THEN
  UNDISCH_TAC `~(b:(1->num)->A = ring_0(poly_ring f (:1)))` THEN
  UNDISCH_TAC `(b:(1->num)->A) IN ring_carrier(poly_ring f (:1))` THEN
  UNDISCH_TAC `(a:(1->num)->A) IN ring_carrier(poly_ring f (:1))` THEN
  MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`b:(1->num)->A`; `a:(1->num)->A`] THEN
  MATCH_MP_TAC(MESON[]
   `(!n a b. poly_deg (f:A ring) b = n ==> P a b)
    ==> !a (b:(1->num)->A). (P:((1->num)->A)->((1->num)->A)->bool) a b`) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:(1->num)->A`; `b:(1->num)->A`] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ring_coprime (poly_ring f (:1)) (a:(1->num)->A,b)` THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [ring_coprime] o
    check (is_neg o concl)) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(1->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides] o
    check (fun th -> rand(concl th) = `a:(1->num)->A`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:(1->num)->A` STRIP_ASSUME_TAC o CONJUNCT2 o
    CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides] o
    check (fun th -> rand(concl th) = `b:(1->num)->A`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b1:(1->num)->A` STRIP_ASSUME_TAC o CONJUNCT2)) THEN
  SUBGOAL_THEN `~(d:(1->num)->A = ring_0(poly_ring f (:1))) /\
                ~(b1:(1->num)->A = ring_0(poly_ring f (:1)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(b:(1->num)->A = ring_0(poly_ring f (:1)))` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `poly_deg f (b1:(1->num)->A)`) THEN
  ANTS_TAC THENL
   [UNDISCH_THEN `poly_deg f (b:(1->num)->A) = n` (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_MUL o rand o snd) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POLY_RING_CLAUSES; IN_ELIM_THM;
                                SUBSET_UNIV]) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(m = 0) ==> n < m + n:num`) THEN
    MP_TAC(ISPECL [`f:A ring`; `(:1)`; `d:(1->num)->A`]
      POLY_DEG_EQ_0_UNIT) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`a1:(1->num)->A`; `b1:(1->num)->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC(ISPEC `l:B ring` INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
  EXISTS_TAC `(iota:((1->num)->A)->B) d` THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier(poly_ring f (:1))
                    ==> (iota:((1->num)->A)->B) x IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((iota:((1->num)->A)->B) d) (iota a1) = iota a /\
    ring_mul l (iota d) (iota b1) = iota b`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  UNDISCH_THEN `ring_mul l ((iota:((1->num)->A)->B) d) (iota a1) = iota a`
   SUBST1_TAC THEN
  UNDISCH_THEN `ring_mul l z ((iota:((1->num)->A)->B) b) = iota a`
   (SUBST1_TAC o SYM) THEN
  UNDISCH_THEN `ring_mul l ((iota:((1->num)->A)->B) d) (iota b1) = iota b`
   (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(iota:((1->num)->A)->B) d IN ring_carrier l /\
                iota b1 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; PURE_GEN_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss lemma for a product of two linear forms over a UFD.             *)
(* ------------------------------------------------------------------------- *)

let RING_COPRIME3_LINEAR_PRODUCT = prove
 (`!r a1 b1 a2 b2:A.
        UFD r /\ ring_coprime r (a1,b1) /\ ring_coprime r (a2,b2) /\
        ~(b1 = ring_0 r) /\ ~(b2 = ring_0 r)
        ==> ring_coprime3 r
             (ring_mul r b1 b2,
              ring_add r (ring_mul r a1 b2) (ring_mul r a2 b1),
              ring_mul r a1 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UFD_IMP_INTEGRAL_DOMAIN) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_coprime]) THEN SPLIT_ASSUM_TAC THEN
  ASM_SIMP_TAC[ring_coprime3; RING_MUL; RING_ADD] THEN
  X_GEN_TAC `d:A` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `d:A`] UFD_PRIME_FACTOR_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ring_divides]; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      rand(concl th) = `ring_mul r b1 b2:A`)) THEN
    ASM_SIMP_TAC[RING_DIVIDES_ZERO; INTEGRAL_DOMAIN_MUL_EQ_0];
    DISCH_THEN(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `p IN ring_carrier r /\ ~(ring_unit r (p:A))` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[ring_prime]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides r p (ring_mul r b1 b2) /\
    ring_divides r p (ring_add r (ring_mul r a1 b2) (ring_mul r a2 b1)) /\
    ring_divides r p (ring_mul r a1 a2:A)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_DIVIDES_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_divides r p (a1:A) /\ ring_divides r p b1) /\
    ~(ring_divides r p (a2:A) /\ ring_divides r p b2)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_divides r p (ring_mul r a1 b2) <=>
     ring_divides r p (ring_mul r a2 b1:A))`
  ASSUME_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `ring_mul r a2 b1:A =
        ring_sub r (ring_add r (ring_mul r a1 b2) (ring_mul r a2 b1))
                   (ring_mul r a1 b2)`
      SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_SUB]];
      SUBGOAL_THEN `ring_mul r a1 b2:A =
        ring_sub r (ring_add r (ring_mul r a1 b2) (ring_mul r a2 b1))
                   (ring_mul r a2 b1)`
      SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_DIVIDES_SUB]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `b1:A`; `b2:A`]
    RING_PRIME_DIVIDES_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `a1:A`; `a2:A`]
    RING_PRIME_DIVIDES_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `a1:A`; `b2:A`]
    RING_PRIME_DIVIDES_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `a2:A`; `b1:A`]
    RING_PRIME_DIVIDES_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Gauss lemma: if z1, z2 are the roots of W0 Z^2 + W1 Z + W2 then in lowest *)
(* terms z_i = a_i / b_i the coefficients are k (b1 b2, -(a1 b2 + a2 b1),    *)
(* a1 a2) for some polynomial k, by Bezout for the primitive triple.         *)
(* ------------------------------------------------------------------------- *)

let RATFUN_GAUSS_FACTOR = prove
 (`!(f:A ring) (l:B ring) iota z1 z2 w0 w1 w2 a1 b1 a2 b2.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        z1 IN ring_carrier l /\ z2 IN ring_carrier l /\
        w0 IN ring_carrier(poly_ring f (:1)) /\
        w1 IN ring_carrier(poly_ring f (:1)) /\
        w2 IN ring_carrier(poly_ring f (:1)) /\
        ring_mul l (iota w0) (ring_mul l z1 z2) = iota w2 /\
        ring_mul l (iota w0) (ring_add l z1 z2) = ring_neg l (iota w1) /\
        ring_coprime (poly_ring f (:1)) (a1,b1) /\
        ~(b1 = ring_0(poly_ring f (:1))) /\
        ring_mul l z1 (iota b1) = iota a1 /\
        ring_coprime (poly_ring f (:1)) (a2,b2) /\
        ~(b2 = ring_0(poly_ring f (:1))) /\
        ring_mul l z2 (iota b2) = iota a2
        ==> ?k. k IN ring_carrier(poly_ring f (:1)) /\
                w0 = ring_mul (poly_ring f (:1)) k
                       (ring_mul (poly_ring f (:1)) b1 b2) /\
                w1 = ring_neg (poly_ring f (:1))
                      (ring_mul (poly_ring f (:1)) k
                        (ring_add (poly_ring f (:1))
                          (ring_mul (poly_ring f (:1)) a1 b2)
                          (ring_mul (poly_ring f (:1)) a2 b1))) /\
                w2 = ring_mul (poly_ring f (:1)) k
                       (ring_mul (poly_ring f (:1)) a1 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = poly_ring (f:A ring) (:1)` THEN
  SUBGOAL_THEN `integral_domain (P:((1->num)->A)ring) /\ PID P /\ UFD P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                 PID_POLY_RING; PID_IMP_UFD];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier P ==> (iota:((1->num)->A)->B) x IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coprime3 P
     (ring_mul P b1 b2,
      ring_add P (ring_mul P a1 b2) (ring_mul P a2 b1),
      ring_mul P a1 (a2:(1->num)->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_COPRIME3_LINEAR_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`P:((1->num)->A)ring`;
                 `ring_mul P b1 (b2:(1->num)->A)`;
                 `ring_add P (ring_mul P a1 b2)
                             (ring_mul P a2 (b1:(1->num)->A))`;
                 `ring_mul P a1 (a2:(1->num)->A)`] BEZOUT_RING_COPRIME3) THEN
  ASM_SIMP_TAC[PID_IMP_BEZOUT_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(1->num)->A` (X_CHOOSE_THEN `y:(1->num)->A`
   (X_CHOOSE_THEN `z:(1->num)->A` STRIP_ASSUME_TAC))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_coprime]) THEN SPLIT_ASSUM_TAC THEN
  SUBGOAL_THEN
   `ring_mul P w0 (ring_mul P a1 a2) = ring_mul P w2 (ring_mul P b1 b2) /\
    ring_mul P w0 (ring_add P (ring_mul P a1 b2) (ring_mul P a2 b1)) =
    ring_neg P (ring_mul P w1 (ring_mul P b1 (b2:(1->num)->A)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    (FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
       GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_NEG] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th; RING_MUL; RING_ADD]) THEN
    MAP_EVERY (fun t -> UNDISCH_THEN t (SUBST1_TAC o SYM))
     [`ring_mul l z1 ((iota:((1->num)->A)->B) b1) = iota a1`;
      `ring_mul l z2 ((iota:((1->num)->A)->B) b2) = iota a2`] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      type_of(lhs(concl th)) = `:B`))) THEN
    SUBGOAL_THEN `(iota:((1->num)->A)->B) w0 IN ring_carrier l /\
                  iota w1 IN ring_carrier l /\ iota w2 IN ring_carrier l /\
                  iota b1 IN ring_carrier l /\ iota b2 IN ring_carrier l`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`(iota:((1->num)->A)->B) w0`,`W0:B`) THEN
    SPEC_TAC(`(iota:((1->num)->A)->B) w1`,`W1:B`) THEN
    SPEC_TAC(`(iota:((1->num)->A)->B) w2`,`W2:B`) THEN
    SPEC_TAC(`(iota:((1->num)->A)->B) b1`,`B1:B`) THEN
    SPEC_TAC(`(iota:((1->num)->A)->B) b2`,`B2:B`) THEN
    UNDISCH_TAC `(z1:B) IN ring_carrier l` THEN
    UNDISCH_TAC `(z2:B) IN ring_carrier l` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    SPLIT_ASSUM_TAC THEN RING_TAC);
    ALL_TAC] THEN
  ABBREV_TAC `k = ring_add P (ring_sub P (ring_mul P w0 x) (ring_mul P w1 y))
                              (ring_mul P w2 (z:(1->num)->A))` THEN
  SUBGOAL_THEN `(k:(1->num)->A) IN ring_carrier P` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `k:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `w0 = ring_mul P k (ring_mul P b1 (b2:(1->num)->A))`
  ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      type_of(lhs(concl th)) = `:(1->num)->A`))) THEN
    PURE_GEN_RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                           REWRITE_TAC[th]) o
    check (fun th -> lhs(concl th) = `w0:(1->num)->A`)) THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(ISPEC `P:((1->num)->A)ring` INTEGRAL_DOMAIN_MUL_RCANCEL) THEN
  EXISTS_TAC `ring_mul P b1 (b2:(1->num)->A)` THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_NEG; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
  RING_TAC_ON `:(1->num)->A`);;

(* ------------------------------------------------------------------------- *)
(* The degrees of the coefficients of (b1 Z - a1) (b2 Z - a2) have maximum   *)
(* max(deg a1,deg b1) + max(deg a2,deg b2): the Gauss lemma at infinity.     *)
(* ------------------------------------------------------------------------- *)

let LINEAR_FORMS_NONZERO = INTEGRAL_DOMAIN_RULE
 `!x1 y1 x2 y2:A.
    integral_domain f /\
    x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
    x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
    ~(x1 = ring_0 f /\ y1 = ring_0 f) /\ ~(x2 = ring_0 f /\ y2 = ring_0 f)
    ==> ~(ring_mul f y1 y2 = ring_0 f /\
          ring_add f (ring_mul f x1 y2) (ring_mul f x2 y1) = ring_0 f /\
          ring_mul f x1 x2 = ring_0 f)`;;

let LINEAR_PRODUCT_DEG = prove
 (`!(f:A ring) a1 b1 a2 b2.
        field f /\
        a1 IN ring_carrier(poly_ring f (:1)) /\
        b1 IN ring_carrier(poly_ring f (:1)) /\
        a2 IN ring_carrier(poly_ring f (:1)) /\
        b2 IN ring_carrier(poly_ring f (:1)) /\
        ~(b1 = ring_0(poly_ring f (:1))) /\ ~(b2 = ring_0(poly_ring f (:1)))
        ==> MAX (poly_deg f (ring_mul (poly_ring f (:1)) b1 b2))
                (MAX (poly_deg f (ring_add (poly_ring f (:1))
                                    (ring_mul (poly_ring f (:1)) a1 b2)
                                    (ring_mul (poly_ring f (:1)) a2 b1)))
                     (poly_deg f (ring_mul (poly_ring f (:1)) a1 a2))) =
            MAX (poly_deg f a1) (poly_deg f b1) +
            MAX (poly_deg f a2) (poly_deg f b2)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h1 = MAX (poly_deg f (a1:(1->num)->A))
                       (poly_deg f (b1:(1->num)->A))` THEN
  ABBREV_TAC `h2 = MAX (poly_deg f (a2:(1->num)->A))
                       (poly_deg f (b2:(1->num)->A))` THEN
  MAP_EVERY (fun (p,h) ->
    MP_TAC(ISPECL [`f:A ring`; h; p] POLY_LEAD_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC])
   [`a1:(1->num)->A`,`h1:num`; `b1:(1->num)->A`,`h1:num`;
    `a2:(1->num)->A`,`h2:num`; `b2:(1->num)->A`,`h2:num`] THEN
  SUBGOAL_THEN
   `poly_lead f (h1 + h2) (ring_mul (poly_ring f (:1)) b1 b2)
      (ring_mul f (coeff h1 b1) (coeff h2 b2)) /\
    poly_lead f (h1 + h2)
      (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) a1 b2)
                (ring_mul (poly_ring f (:1)) a2 b1))
      (ring_add f (ring_mul f (coeff h1 a1) (coeff h2 b2))
                  (ring_mul f (coeff h2 a2) (coeff h1 b1))) /\
    poly_lead f (h1 + h2) (ring_mul (poly_ring f (:1)) a1 a2)
      (ring_mul f (coeff h1 a1) (coeff h2 (a2:(1->num)->A)))`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN POLY_LEAD_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(coeff h1 (a1:(1->num)->A) = ring_0 f /\
      coeff h1 (b1:(1->num)->A) = ring_0 f) /\
    ~(coeff h2 (a2:(1->num)->A) = ring_0 f /\
      coeff h2 (b2:(1->num)->A) = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_CASES_TAC `poly_deg f (b1:(1->num)->A) = h1` THENL
       [ASM_MESON_TAC[POLY_TOP_NONZERO];
        SUBGOAL_THEN `poly_deg f (a1:(1->num)->A) = h1 /\
                      ~(a1 = ring_0(poly_ring f (:1)))`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
          UNDISCH_TAC `MAX (poly_deg f (a1:(1->num)->A))
                           (poly_deg f (b1:(1->num)->A)) = h1` THEN
          ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ASM_ARITH_TAC;
          ASM_MESON_TAC[POLY_TOP_NONZERO]]];
      ASM_CASES_TAC `poly_deg f (b2:(1->num)->A) = h2` THENL
       [ASM_MESON_TAC[POLY_TOP_NONZERO];
        SUBGOAL_THEN `poly_deg f (a2:(1->num)->A) = h2 /\
                      ~(a2 = ring_0(poly_ring f (:1)))`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
          UNDISCH_TAC `MAX (poly_deg f (a2:(1->num)->A))
                           (poly_deg f (b2:(1->num)->A)) = h2` THEN
          ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ASM_ARITH_TAC;
          ASM_MESON_TAC[POLY_TOP_NONZERO]]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff h1 (a1:(1->num)->A) IN ring_carrier f /\
    coeff h1 (b1:(1->num)->A) IN ring_carrier f /\
    coeff h2 (a2:(1->num)->A) IN ring_carrier f /\
    coeff h2 (b2:(1->num)->A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[POLY_LEAD_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`coeff h1 (a1:(1->num)->A)`; `coeff h1 (b1:(1->num)->A)`;
                 `coeff h2 (a2:(1->num)->A)`; `coeff h2 (b2:(1->num)->A)`]
    (INST [`f:A ring`,`f:A ring`] LINEAR_FORMS_NONZERO)) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `poly_lead f (h1 + h2) p (a:A)`) o concl))) THEN
  REWRITE_TAC[poly_lead] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM; ARITH_RULE
   `MAX a (MAX b c) <= n <=> a <= n /\ b <= n /\ c <= n:num`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE
   `n <= MAX a (MAX b c) <=> n <= a \/ n <= b \/ n <= c:num`] THEN
  REWRITE_TAC[GSYM IN_POLY_RING_UNIV] THEN
  ASM_SMT_TAC[COEFF_NONZERO_LE_DEG; IN_POLY_RING_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* With coprime coefficients the multiplier is a nonzero constant, and the   *)
(* heights of the two roots add up to the maximal degree of the W_i.         *)
(* ------------------------------------------------------------------------- *)

let RATFUN_GAUSS_UNIT = prove
 (`!(f:A ring) (l:B ring) iota z1 z2 w0 w1 w2.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        ratfun f l iota z1 /\ ratfun f l iota z2 /\
        ring_coprime3 (poly_ring f (:1)) (w0,w1,w2) /\
        ring_mul l (iota w0) (ring_mul l z1 z2) = iota w2 /\
        ring_mul l (iota w0) (ring_add l z1 z2) = ring_neg l (iota w1)
        ==> ?a1 b1 a2 b2 c.
              ring_coprime (poly_ring f (:1)) (a1,b1) /\
              ~(b1 = ring_0(poly_ring f (:1))) /\
              ring_mul l z1 (iota b1) = iota a1 /\
              ring_coprime (poly_ring f (:1)) (a2,b2) /\
              ~(b2 = ring_0(poly_ring f (:1))) /\
              ring_mul l z2 (iota b2) = iota a2 /\
              c IN ring_carrier f /\ ~(c = ring_0 f) /\
              w0 = ring_mul (poly_ring f (:1)) (poly_const f c)
                     (ring_mul (poly_ring f (:1)) b1 b2) /\
              w1 = ring_neg (poly_ring f (:1))
                    (ring_mul (poly_ring f (:1)) (poly_const f c)
                      (ring_add (poly_ring f (:1))
                        (ring_mul (poly_ring f (:1)) a1 b2)
                        (ring_mul (poly_ring f (:1)) a2 b1))) /\
              w2 = ring_mul (poly_ring f (:1)) (poly_const f c)
                     (ring_mul (poly_ring f (:1)) a1 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `z1:B`]
    RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:(1->num)->A` (X_CHOOSE_THEN `b1:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `z2:B`]
    RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:(1->num)->A` (X_CHOOSE_THEN `b2:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`a1:(1->num)->A`; `b1:(1->num)->A`;
    `a2:(1->num)->A`; `b2:(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(a1:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (b1:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (a2:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (b2:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_COPRIME_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`;
                 `z1:B`; `z2:B`; `w0:(1->num)->A`; `w1:(1->num)->A`;
                 `w2:(1->num)->A`; `a1:(1->num)->A`; `b1:(1->num)->A`;
                 `a2:(1->num)->A`; `b2:(1->num)->A`] RATFUN_GAUSS_FACTOR) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ratfun]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_coprime3]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(1->num)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit (poly_ring f (:1)) (k:(1->num)->A)` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ring_divides] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_mul (poly_ring f (:1)) b1 (b2:(1->num)->A)` THEN
      ASM_SIMP_TAC[RING_MUL];
      EXISTS_TAC `ring_neg (poly_ring f (:1))
                   (ring_add (poly_ring f (:1))
                     (ring_mul (poly_ring f (:1)) a1 b2)
                     (ring_mul (poly_ring f (:1)) a2 (b1:(1->num)->A)))` THEN
      CONJ_TAC THENL
       [RING_CARRIER_TAC; ASM_REWRITE_TAC[] THEN PURE_GEN_RING_TAC];
      EXISTS_TAC `ring_mul (poly_ring f (:1)) a1 (a2:(1->num)->A)` THEN
      ASM_SIMP_TAC[RING_MUL]];
    ASM_SIMP_TAC[RING_UNIT_POLY_DOMAIN; FIELD_IMP_INTEGRAL_DOMAIN;
                 FIELD_UNIT] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_THEN `k = poly_const f (c:A):(1->num)->A` SUBST_ALL_TAC THEN
    ASM_REWRITE_TAC[]]);;

let POLY_DEG_CONST_MUL = prove
 (`!(f:A ring) c p.
        field f /\ c IN ring_carrier f /\ ~(c = ring_0 f) /\
        p IN ring_carrier(poly_ring f (:1))
        ==> poly_deg f (ring_mul (poly_ring f (:1)) (poly_const f c) p) =
            poly_deg f p`,
  REWRITE_TAC[IN_POLY_RING_UNIV; POLY_RING_CLAUSES] THEN
  SIMP_TAC[POLY_DEG_CMUL; FIELD_IMP_INTEGRAL_DOMAIN]);;

let POLY_DEG_RING_NEG = prove
 (`!(f:A ring) p.
        p IN ring_carrier(poly_ring f (:1))
        ==> poly_deg f (ring_neg (poly_ring f (:1)) p) = poly_deg f p`,
  REWRITE_TAC[IN_POLY_RING_UNIV; POLY_RING_CLAUSES] THEN
  SIMP_TAC[POLY_DEG_NEG]);;

let RATFUN_GAUSS_HEIGHT = prove
 (`!(f:A ring) (l:B ring) iota z1 z2 w0 w1 w2.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        ratfun f l iota z1 /\ ratfun f l iota z2 /\
        ring_coprime3 (poly_ring f (:1)) (w0,w1,w2) /\
        ring_mul l (iota w0) (ring_mul l z1 z2) = iota w2 /\
        ring_mul l (iota w0) (ring_add l z1 z2) = ring_neg l (iota w1)
        ==> ratfun_height f l iota z1 + ratfun_height f l iota z2 =
            MAX (poly_deg f w0) (MAX (poly_deg f w1) (poly_deg f w2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`;
                `z1:B`; `z2:B`; `w0:(1->num)->A`; `w1:(1->num)->A`;
                `w2:(1->num)->A`] RATFUN_GAUSS_UNIT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a1:(1->num)->A`; `b1:(1->num)->A`; `a2:(1->num)->A`; `b2:(1->num)->A`;
    `c:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(a1:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (b1:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (a2:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (b2:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (z1:B) IN ring_carrier l /\ (z2:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_COPRIME_IN_CARRIER; ratfun]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`;
                 `z1:B`; `a1:(1->num)->A`; `b1:(1->num)->A`]
    RATFUN_HEIGHT_COPRIME) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`;
                 `z2:B`; `a2:(1->num)->A`; `b2:(1->num)->A`]
    RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1)) b1 b2 IN ring_carrier(poly_ring f (:1)) /\
    ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) a1 b2)
             (ring_mul (poly_ring f (:1)) a2 b1)
    IN ring_carrier(poly_ring f (:1)) /\
    ring_mul (poly_ring f (:1)) a1 (a2:(1->num)->A)
    IN ring_carrier(poly_ring f (:1)) /\
    poly_const f c IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL; POLY_CONST; IN_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_DEG_CONST_MUL; POLY_DEG_RING_NEG; RING_MUL] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LINEAR_PRODUCT_DEG THEN
  ASM_REWRITE_TAC[]);;

let RATFUN_HEIGHT_POLY = prove
 (`!(f:A ring) (l:B ring) iota p.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        p IN ring_carrier(poly_ring f (:1))
        ==> ratfun f l iota (iota p) /\
            ratfun_height f l iota (iota p) = poly_deg f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `(iota:((1->num)->A)->B) p IN ring_carrier l /\
                ring_mul l (iota p) (iota(ring_1(poly_ring f (:1)))) = iota p`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1(poly_ring f (:1)) = ring_0(poly_ring (f:A ring) (:1)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                  integral_domain];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ratfun] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`p:(1->num)->A`; `ring_1(poly_ring (f:A ring) (:1))`] THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`;
                 `(iota:((1->num)->A)->B) p`; `p:(1->num)->A`;
                 `ring_1(poly_ring (f:A ring) (:1))`]
    RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[ring_coprime] THEN ASM_REWRITE_TAC[RING_1] THEN
    MESON_TAC[RING_UNIT_DIVIDES];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_1] THEN ARITH_TAC]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ratheight_iface;;
type_invention_error := ellport_ratheight_tie;;
