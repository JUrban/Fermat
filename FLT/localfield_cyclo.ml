(* ========================================================================= *)
(* Local fields, roots of unity over finite extensions of Q_p. Let h make    *)
(* the field k a finite extension of Q_p, let O_k be the integral closure of *)
(* Z_p in k, M a maximal ideal of O_k (the only one, O_k being a DVR) and Q  *)
(* = |O_k/M| = p^a, a > 0 (PADIC_FINITE_EXTENSION_RESIDUE_FIELD), and let j  *)
(* make l an algebraically closed algebraic extension of k.                  *)
(* For z in l with z^n = 1 and p not dividing n, the minimal polynomial of z *)
(* over k vanishes at z^Q (PADIC_MINIMAL_POLYNOMIAL_ROOT_OF_UNITY_FROBENIUS, *)
(* for any field extension l of k), and its roots in l are the z^(Q^i)       *)
(* (PADIC_MINIMAL_POLYNOMIAL_ROOTS_FROBENIUS).                               *)
(* The field k(mu_n) generated over k by the n-th roots of unity of l is     *)
(* finite and Galois over k (ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0 of        *)
(* section 2), and [k(mu_n):k] is the order of Q modulo n                    *)
(* (PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE, the case n = p^N - 1 with 0 < N). *)
(* Every positive degree d is that of some k(mu_(p^N - 1))                   *)
(* (PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_EXISTS), and these fields grow     *)
(* with N under divisibility (PADIC_ROOTS_OF_UNITY_SUBFIELD_MONO). k(mu_n)   *)
(* has an automorphism fixing k that acts as x |-> x^Q on mu_n               *)
(* (PADIC_ROOTS_OF_UNITY_FROBENIUS_AUTOMORPHISM), and it generates the       *)
(* Galois group (PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR).                  *)
(* The extension k(mu_n)/k is unramified (PADIC_ROOTS_OF_UNITY_UNRAMIFIED),  *)
(* so an absolute value of l whose unit ball is the integral closure of Z_p  *)
(* takes the same values on k(mu_n) as on k                                  *)
(* (PADIC_ROOTS_OF_UNITY_ABSOLUTE_VALUE).                                    *)
(* Section 1 has the Frobenius on polynomials and the divisors of X^n - 1    *)
(* over a ring with a maximal ideal of finite index; section 2 conjugates of *)
(* roots of unity through residue fields, the count of Frobenius orbits, the *)
(* field k(mu_n) and absolute values on the fraction field of a DVR; and     *)
(* section 3 the case of Z_p.                                                *)
(* ========================================================================= *)

needs "FLT/localfield_qbarp.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pocklington.ml";;

(* ------------------------------------------------------------------------- *)
(* Divisors of X^n - 1. In a ring t of prime characteristic c, x |-> x^(c^a) *)
(* commutes with evaluating a polynomial whose coefficients it fixes         *)
(* (POLY_EVAL_FROBENIUS). Let f: r -> l be a monomorphism into a field, m a  *)
(* maximal ideal of r with Q = |r/m| finite, n a unit modulo m and q a monic *)
(* divisor of X^n - 1 in r[X]. Then x^Q is a root of f(q) whenever x is      *)
(* (FINITE_RESIDUE_VAR_POW_SUB_1_DIVISOR_ROOT_POW). This is                  *)
(* NUMBER_FIELD_VAR_POW_SUB_1_DIVISOR_ROOT_POW of ANT/cyclotomic_field.ml    *)
(* with r/m in place of Z/p, and the proof is the same, in a residue field   *)
(* of the integral closure of r in l, where a double root of X^n - 1 would   *)
(* make n zero (POLY_VAR_POW_SUB_1_COMMON_ROOT). For a root of unity z in an *)
(* extension l of a field k, the coefficients of the minimal polynomial of z *)
(* are integral over any r -> k (INTEGRAL_ELEMENT_MONIC_DIVISOR_GEN of       *)
(* Algebra/integral.ml), so the minimal polynomial vanishes at z^Q when Q is *)
(* the finite size of a residue field of the integral closure of r in k in   *)
(* which n is a unit (MINIMAL_POLYNOMIAL_ROOT_OF_UNITY_FROBENIUS).           *)
(* ------------------------------------------------------------------------- *)

let POLY_EVAL_FROBENIUS = prove
 (`!(t:A ring) p x a.
        prime(ring_char t) /\ p IN ring_carrier(poly_ring t (:1)) /\
        (!m. ring_pow t (p m) (ring_char t EXP a) = p m) /\
        x IN ring_carrier t
        ==> poly_eval t p (ring_pow t x (ring_char t EXP a)) =
            ring_pow t (poly_eval t p x) (ring_char t EXP a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:num` o MATCH_MP
    RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
  REWRITE_TAC[ring_endomorphism] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`t:A ring`; `t:A ring`; `x:A`;
                 `\x. ring_pow t (x:A) (ring_char t EXP a)`;
                 `p:(1->num)->A`] POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[]);;

let POLY_VAR_POW_SUB_1_IN_CARRIER = prove
 (`!(r:A ring) n.
        poly_sub r (poly_pow r (poly_var r one) n) (poly_1 r) IN
        ring_carrier(poly_ring r (:1))`,
  REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
  SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
           RING_POLYNOMIAL_1]);;

let POLY_VAR_POW_SUB_1_DIVISOR_HOMOMORPHIC_IMAGE = prove
 (`!(r:A ring) (s:B ring) h p q n.
        ring_homomorphism(r,s) h /\
        p IN ring_carrier(poly_ring r (:1)) /\
        q IN ring_carrier(poly_ring r (:1)) /\
        poly_mul r p q = poly_sub r (poly_pow r (poly_var r one) n) (poly_1 r)
        ==> h o p IN ring_carrier(poly_ring s (:1)) /\
            h o q IN ring_carrier(poly_ring s (:1)) /\
            poly_mul s (h o p) (h o q) =
            poly_sub s (poly_pow s (poly_var s one) n) (poly_1 s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(:1)`]
    RING_HOMOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPECL [`p:(1->num)->A`; `q:(1->num)->A`]
      (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ th
      (ASSUME `p IN ring_carrier(poly_ring (r:A ring) (:1))`))) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ th
      (ASSUME `q IN ring_carrier(poly_ring (r:A ring) (:1))`)))) THEN
  ASM_REWRITE_TAC[POLY_RING] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[POLY_VAR_POW_SUB_1_HOMOMORPHIC_IMAGE]);;

let ALGEBRAIC_OVER_ROOT_OF_UNITY = prove
 (`!(h:A->B) k l n x.
        field_extension(k,l) h /\ ~(n = 0) /\
        x IN ring_carrier l /\ ring_pow l x n = ring_1 l
        ==> algebraic_over (k,l) h x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[algebraic_over; CONJUNCT2 POLY_RING_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `poly_sub k (poly_pow k (poly_var k one) n) (poly_1 (k:A ring))` THEN
  REWRITE_TAC[POLY_VAR_POW_SUB_1_IN_CARRIER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; POLY_VAR_POW_SUB_1_IN_CARRIER;
                 MONIC_POLY_VAR_POW_SUB_1] THEN
    ASM_MESON_TAC[field_extension; FIELD_IMP_NONTRIVIAL_RING];
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN REWRITE_TAC[GSYM poly_eval] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n:num`]
      POLY_VAR_POW_SUB_1_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_1;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_1;
                 RING_SUB_REFL; RING_1]]);;

let INTEGRAL_ELEMENT_ROOT_OF_UNITY = prove
 (`!(r:A ring) (l:B ring) h n x.
        ring_homomorphism(r,l) h /\ ~(n = 0) /\
        x IN ring_carrier l /\ ring_pow l x n = ring_1 l
        ==> integral_element (r,l) h x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_element] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `poly_sub r (poly_pow r (poly_var r one) n) (poly_1 (r:A ring))` THEN
  ASM_SIMP_TAC[POLY_VAR_POW_SUB_1_IN_CARRIER; MONIC_POLY_VAR_POW_SUB_1;
               POLY_EXTEND_EVALUATE] THEN
  REWRITE_TAC[GSYM poly_eval] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:A->B`; `n:num`]
    POLY_VAR_POW_SUB_1_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_1;
               RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_1;
               RING_SUB_REFL; RING_1]);;

let FINITE_RESIDUE_VAR_POW_SUB_1_DIVISOR_ROOT_POW = prove
 (`!(r:A ring) (l:B ring) f m q n x.
        ring_monomorphism(r,l) f /\ field l /\ maximal_ideal r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        q IN ring_carrier(poly_ring r (:1)) /\ monic r q /\
        ring_divides (poly_ring r (:1)) q
         (poly_sub r (poly_pow r (poly_var r one) n) (poly_1 r)) /\
        ~(ring_of_num r n IN m) /\
        x IN ring_carrier l /\ poly_eval l (f o q) x = ring_0 l
        ==> poly_eval l (f o q)
             (ring_pow l x (CARD(ring_carrier(quotient_ring r m)))) =
            ring_0 l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `?g. g IN ring_carrier(poly_ring r (:1)) /\
        poly_mul r q g =
        poly_sub r (poly_pow r (poly_var r one) n) (poly_1 (r:A ring))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_divides (poly_ring r (:1)) q
       (poly_sub r (poly_pow r (poly_var r one) n) (poly_1 (r:A ring)))` THEN
    REWRITE_TAC[ring_divides; POLY_RING] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ic = {y | integral_element (r:A ring,l) (f:A->B) y}` THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    IMAGE (f:A->B) (ring_carrier r) SUBSET ic /\
    ring_homomorphism(r,subring_generated l ic) f /\
    integral_extension (r,subring_generated l ic) f`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> s) ==> p /\ q /\ s`) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "ic" THEN
      ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[integral_extension; RING_HOMOMORPHISM_INTO_SUBRING;
                 INTEGRAL_ELEMENT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "ic" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`;
                 `m:A->bool`] LYING_OVER_INTEGRAL_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
    REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`; `a:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_0 THEN ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
    DISCH_THEN(X_CHOOSE_THEN `M:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l (ic:B->bool)) M`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`;
                   `M:B->bool`] MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(quotient_ring r (m:A->bool)) /\
    field(quotient_ring (subring_generated l ic) (M:B->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`;
                 `M:B->bool`] RESIDUE_DEGREE_QUOTIENT_RING) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (subring_generated l ic) (M:B->bool)) =
    ring_char(quotient_ring r (m:A->bool)) /\
    prime(ring_char(quotient_ring r m)) /\
    ?e. ring_char(quotient_ring r m) EXP e =
        CARD(ring_carrier(quotient_ring r m))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `g':(A->bool)->(B->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `quotient_ring r (m:A->bool)`
      FINITE_FIELD_CARD_CHAR_POWER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(MATCH_MP INTEGRAL_DOMAIN_CHAR (MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN
     (ASSUME `field(quotient_ring r (m:A->bool))`))) THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `CARD(ring_carrier(quotient_ring r (m:A->bool))) =
      ring_char(quotient_ring r m) EXP e` THEN
    ASM_REWRITE_TAC[EXP_ZERO] THEN
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `ring_0(quotient_ring r (m:A->bool))` THEN REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ic` ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN REWRITE_TAC[IN_ELIM_THM; integral_element] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `q:(1->num)->A` THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN
    REWRITE_TAC[GSYM poly_eval] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l
        ==> ring_mul l (poly_eval l ((f:A->B) o q) z)
                       (poly_eval l (f o g) z) =
            ring_sub l (ring_pow l z n) (ring_1 l)`
  (LABEL_TAC "evalhom") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`; `q:(1->num)->A`;
                   `g:(1->num)->A`; `n:num`]
      POLY_VAR_POW_SUB_1_DIVISOR_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[POLY_RING; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(f:A->B) o (q:(1->num)->A)`;
                   `(f:A->B) o (g:(1->num)->A)`; `z:B`] POLY_EVAL_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_1;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (x:B) n = ring_1 l` ASSUME_TAC THENL
   [USE_THEN "evalhom"
     (MP_TAC o C MATCH_MP (ASSUME `(x:B) IN ring_carrier l`)) THEN
    REWRITE_TAC[ASSUME `poly_eval l ((f:A->B) o q) x = ring_0 l`] THEN
    SIMP_TAC[RING_MUL_LZERO; POLY_EVAL] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; RING_1];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_eval l ((f:A->B) o g)
     (ring_pow l x (CARD(ring_carrier(quotient_ring r (m:A->bool))))) =
    ring_0 l`
  ASSUME_TAC THENL
   [REMOVE_THEN "evalhom" (MP_TAC o SPEC
     `ring_pow l (x:B) (CARD(ring_carrier(quotient_ring r (m:A->bool))))`) THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE; RING_SUB_REFL; RING_1] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; POLY_EVAL;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated l ic) (M:B->bool) /\
    ring_homomorphism
     (subring_generated l (ic:B->bool),
      quotient_ring (subring_generated l ic) M)
     (ring_coset (subring_generated l ic) M) /\
    ring_homomorphism(r,quotient_ring (subring_generated l ic) M)
     (ring_coset (subring_generated l ic) M o (f:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; RING_HOMOMORPHISM_RING_COSET] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated l (ic:B->bool)` THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated l ic) (M:B->bool) (ring_0 l) =
    ring_0(quotient_ring (subring_generated l (ic:B->bool)) M) /\
    ring_coset (subring_generated l ic) M x IN
    ring_carrier(quotient_ring (subring_generated l ic) M) /\
    ring_coset (subring_generated l ic) M
     (ring_pow l x (CARD(ring_carrier(quotient_ring r (m:A->bool))))) =
    ring_pow (quotient_ring (subring_generated l ic) M)
     (ring_coset (subring_generated l ic) M x)
     (CARD(ring_carrier(quotient_ring r m)))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun th -> MP_TAC(ISPECL
      [`subring_generated l (ic:B->bool)`;
       `quotient_ring (subring_generated l ic) (M:B->bool)`;
       `ring_coset (subring_generated l ic) (M:B->bool)`] th))
     [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_IN_CARRIER;
      RING_HOMOMORPHISM_POW] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_POW_SUBRING_GENERATED;
                 CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p z. p IN ring_carrier(poly_ring r (:1)) /\ (z:B) IN ic
          ==> ring_coset (subring_generated l ic) M
               (poly_eval l ((f:A->B) o p) z) =
              poly_eval (quotient_ring (subring_generated l ic) M)
               ((ring_coset (subring_generated l ic) (M:B->bool) o f) o p)
               (ring_coset (subring_generated l ic) M z)`
  (LABEL_TAC "cosethom") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`;
                   `(:1)`; `p:(1->num)->A`]
      IN_RING_POLYNOMIAL_CARRIER_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `ic:B->bool`; `(f:A->B) o (p:(1->num)->A)`;
                   `z:B`] POLY_EVAL_SUBRING_GENERATED) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM o_ASSOC] THEN
    MATCH_MP_TAC POLY_EVAL_HOMOMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r
        ==> ring_pow (quotient_ring (subring_generated l ic) M)
             (ring_coset (subring_generated l ic) M ((f:A->B) c))
             (CARD(ring_carrier(quotient_ring r (m:A->bool)))) =
            ring_coset (subring_generated l (ic:B->bool)) (M:B->bool) (f c)`
  (LABEL_TAC "fix") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_coset (subring_generated l ic) M ((f:A->B) c) =
      (g':(A->bool)->(B->bool)) (ring_coset r (m:A->bool) c)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset r (m:A->bool) c IN ring_carrier(quotient_ring r m)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; MAXIMAL_IMP_RING_IDEAL];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`ring_coset r (m:A->bool) c`;
      `CARD(ring_carrier(quotient_ring r (m:A->bool)))`] o
      MATCH_MP RING_HOMOMORPHISM_POW o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (free_in `g':(A->bool)->(B->bool)` o concl)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`quotient_ring r (m:A->bool)`;
                   `ring_coset r (m:A->bool) c`; `1`]
      FINITE_FIELD_POW_ITERATE) THEN
    ASM_REWRITE_TAC[EXP_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring (subring_generated l ic) (M:B->bool)`;
    `ring_coset (subring_generated l ic) (M:B->bool) o (f:A->B)`;
    `q:(1->num)->A`; `g:(1->num)->A`; `n:num`]
   POLY_VAR_POW_SUB_1_DIVISOR_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `poly_eval (quotient_ring (subring_generated l ic) M)
     ((ring_coset (subring_generated l ic) M o (f:A->B)) o g)
     (ring_coset (subring_generated l (ic:B->bool)) (M:B->bool) x) =
    ring_0(quotient_ring (subring_generated l ic) M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_ring (subring_generated l ic) (M:B->bool)`;
      `(ring_coset (subring_generated l ic) (M:B->bool) o (f:A->B)) o
       (g:(1->num)->A)`;
      `ring_coset (subring_generated l ic) (M:B->bool) x`; `e:num`]
     POLY_EVAL_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `w:1->num` THEN REWRITE_TAC[o_THM] THEN
      USE_THEN "fix" MATCH_MP_TAC THEN
      UNDISCH_TAC `g IN ring_carrier(poly_ring (r:A ring) (:1))` THEN
      SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries];
      DISCH_TAC] THEN
    USE_THEN "cosethom" (MP_TAC o SPECL
     [`g:(1->num)->A`;
      `ring_pow l (x:B)
        (CARD(ring_carrier(quotient_ring r (m:A->bool))))`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 POLY_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval (quotient_ring (subring_generated l ic) M)
     ((ring_coset (subring_generated l ic) M o (f:A->B)) o q)
     (ring_coset (subring_generated l (ic:B->bool)) (M:B->bool) x) =
    ring_0(quotient_ring (subring_generated l ic) M)`
  ASSUME_TAC THENL
   [USE_THEN "cosethom" (MP_TAC o SPECL [`q:(1->num)->A`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated l ic) (M:B->bool)`;
    `(ring_coset (subring_generated l ic) (M:B->bool) o (f:A->B)) o
     (q:(1->num)->A)`;
    `(ring_coset (subring_generated l ic) (M:B->bool) o (f:A->B)) o
     (g:(1->num)->A)`;
    `n:num`; `ring_coset (subring_generated l ic) (M:B->bool) x`]
   POLY_VAR_POW_SUB_1_COMMON_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring (subring_generated l ic) (M:B->bool)`;
    `ring_coset (subring_generated l ic) (M:B->bool) o (f:A->B)`]
   RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
  SUBGOAL_THEN `(f:A->B)(ring_of_num r n) IN ic` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (f:A->B) (ring_carrier r) SUBSET ic` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num r n IN (m:A->bool))` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> rhs(concl th) = `m:A->bool`)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM]);;

let MINIMAL_POLYNOMIAL_ROOT_OF_UNITY_FROBENIUS = prove
 (`!(r:A ring) (k:B ring) (l:C ring) h j M n z.
        ring_homomorphism(r,k) h /\ field_extension(k,l) j /\
        maximal_ideal
         (subring_generated k {x | integral_element (r,k) h x}) M /\
        FINITE(ring_carrier
                (quotient_ring
                  (subring_generated k {x | integral_element (r,k) h x})
                  M)) /\
        ~(ring_of_num k n IN M) /\
        z IN ring_carrier l /\ ring_pow l z n = ring_1 l
        ==> poly_eval l (j o minimal_polynomial(k,l) j z)
             (ring_pow l z
               (CARD(ring_carrier
                 (quotient_ring
                   (subring_generated k {x | integral_element (r,k) h x})
                   M)))) =
            ring_0 l`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `ic = {x | integral_element (r:A ring,k:B ring) h x}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field(k:B ring) /\ field(l:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `(ic:B->bool) subring_of k` ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num (k:B ring) 0 IN M)` THEN
    REWRITE_TAC[RING_OF_NUM_0] THEN
    MP_TAC(ISPECL [`subring_generated k (ic:B->bool)`; `M:B->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP POLY_VAR_POW_SUB_1_HOMOMORPHIC_IMAGE
   (ASSUME `ring_homomorphism(r:A ring,k:B ring) h`)) THEN
  ASSUME_TAC(MATCH_MP POLY_VAR_POW_SUB_1_HOMOMORPHIC_IMAGE
   (ASSUME `ring_homomorphism(k:B ring,l:C ring) j`)) THEN
  SUBGOAL_THEN
   `poly_extend (k,l) (j:B->C) (\v. z)
     (poly_sub k (poly_pow k (poly_var k one) n) (poly_1 k)) = ring_0 l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN REWRITE_TAC[GSYM poly_eval] THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_1;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_1;
                 RING_SUB_REFL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (j:B->C) z` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_OVER_ROOT_OF_UNITY THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `z:C`]
    MINIMAL_POLYNOMIAL) THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `z:C`;
                 `poly_sub k (poly_pow k (poly_var k one) n)
                             (poly_1 (k:B ring))`]
    MINIMAL_POLYNOMIAL_DIVIDES) THEN
  ASM_REWRITE_TAC[POLY_VAR_POW_SUB_1_IN_CARRIER] THEN
  ABBREV_TAC `q = minimal_polynomial (k:B ring,l:C ring) j z` THEN
  REWRITE_TAC[ring_divides; CONJUNCT2 POLY_RING_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:(1->num)->B`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `monic k (u:(1->num)->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `u:(1->num)->B`; `q:(1->num)->B`]
      MONIC_POLY_MUL_EQ) THEN
    MP_TAC(ISPECL [`k:B ring`; `u:(1->num)->B`; `q:(1->num)->B`]
      POLY_MUL_SYM) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES;
                 MONIC_POLY_VAR_POW_SUB_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides (poly_ring k (:1)) q
     (poly_sub k (poly_pow k (poly_var k one) n) (poly_1 (k:B ring))) /\
    ring_divides (poly_ring k (:1)) u
     (poly_sub k (poly_pow k (poly_var k one) n) (poly_1 k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_divides; CONJUNCT2 POLY_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[POLY_VAR_POW_SUB_1_IN_CARRIER] THEN CONJ_TAC THENL
     [EXISTS_TAC `u:(1->num)->B` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `q:(1->num)->B` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> lhand(concl th) = `poly_mul k (q:(1->num)->B) u`)) THEN
      MATCH_MP_TAC POLY_MUL_SYM THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL; RING_POLYNOMIAL_IMP_POWERSERIES]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. integral_element (r,k) (h:A->B) (coeff i q) /\
        integral_element (r,k) h (coeff i u)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]
      INTEGRAL_ELEMENT_MONIC_DIVISOR_GEN) THEN
    EXISTS_TAC
     `poly_sub r (poly_pow r (poly_var r one) n) (poly_1 (r:A ring))` THEN
    ASM_SIMP_TAC[POLY_VAR_POW_SUB_1_IN_CARRIER; MONIC_POLY_VAR_POW_SUB_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `q IN ring_carrier(poly_ring (subring_generated k (ic:B->bool)) (:1)) /\
    u IN ring_carrier(poly_ring (subring_generated k ic) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_CARRIER_POLY_SUBRING_GENERATED; IN_INTER;
                 IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `m:1->num` THEN
    (SUBGOAL_THEN `m:1->num = \v. m one` SUBST1_TAC THENL
      [REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[one]; ALL_TAC]) THEN
    REWRITE_TAC[GSYM COEFF] THEN EXPAND_TAC "ic" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_RESIDUE_VAR_POW_SUB_1_DIVISOR_ROOT_POW THEN
  EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[MONIC_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
               RING_MONOMORPHISM_FROM_SUBRING_GENERATED;
               FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC
     `poly_extend (k,l) (j:B->C) (\v. z) (q:(1->num)->B) = ring_0 l` THEN
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN REWRITE_TAC[GSYM poly_eval]] THEN
  SUBGOAL_THEN
   `poly_sub (subring_generated k ic)
     (poly_pow (subring_generated k ic)
       (poly_var (subring_generated k ic) one) n)
     (poly_1 (subring_generated k (ic:B->bool))) =
    poly_sub k (poly_pow k (poly_var k one) n) (poly_1 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (ic:B->bool)`; `k:B ring`;
                   `\x:B. x`; `n:num`]
      POLY_VAR_POW_SUB_1_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION; o_DEF; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (ic:B->bool)`; `n:num`]
    POLY_VAR_POW_SUB_1_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_divides] THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `u:(1->num)->B` THEN
  ASM_SIMP_TAC[POLY_SUBRING_GENERATED_MUL] THEN
  ASM_REWRITE_TAC[CONJUNCT2 POLY_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Conjugates of roots of unity. Let s be an endomorphism of a field l that  *)
(* fixes the image of a ring r and maps a subring u of l and a maximal ideal *)
(* P of u into themselves, where P contracts to a maximal ideal M of r with  *)
(* Q = |r/M| finite. If z in u is an n-th root of unity and n is a unit      *)
(* modulo P, then s(z) = z^(Q^i) for some i                                  *)
(* (ROOT_OF_UNITY_CONJUGATE_FROBENIUS_POWER). In u/P, s induces a map fixing *)
(* r/M, which sends the residue of z to a root of its minimal polynomial     *)
(* over r/M, hence to a Q^i-th power of it (FINITE_FIELD_IRREDUCIBLE_ROOTS   *)
(* of Library/finite_fields.ml), and n-th roots of unity are determined by   *)
(* their residues (ROOTS_OF_UNITY_EQ_MOD_IDEAL of Library/ringtheory.ml). In *)
(* particular an n-th root of unity z of an integral domain r with a maximal *)
(* ideal m of finite index, n a unit modulo m, satisfies z^|r/m| = z         *)
(* (ROOT_OF_UNITY_POW_RESIDUE_CARD). An absolute value pulled back along a   *)
(* monomorphism is again one                                                 *)
(* (NONARCHIMEDEAN_ABSOLUTE_VALUE_MONOMORPHIC_PREIMAGE). If r is a DVR with  *)
(* field of fractions k, f an absolute value of k whose unit ball is the     *)
(* image of r, and t generates the maximal ideal m, then 0 < f(t) < 1 and    *)
(* f(x) = f(t)^v(x) for x nonzero, with v the valuation at m                 *)
(* (DVR_ABSOLUTE_VALUE_UNIFORMIZER_ZPOW, from                                *)
(* DVR_ABSOLUTE_VALUE_VALUATION_LE of FLT/localfield_absval.ml). If z        *)
(* generates the n-th roots of unity of l, they generate the same field over *)
(* k as z (ROOTS_OF_UNITY_SUBFIELD_GENERATED). When l is algebraically       *)
(* closed and n is nonzero, the field they generate over k is a splitting    *)
(* field of X^n - 1 (ROOTS_OF_UNITY_SPLITTING_EXTENSION, by                  *)
(* SPLITTING_EXTENSION_GENERATED_BY_ROOTS of Library/fieldtheory.ml), so it  *)
(* is finite and normal over k (ROOTS_OF_UNITY_FINITE_NORMAL_EXTENSION), and *)
(* Galois when k has characteristic 0                                        *)
(* (ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0); it grows with n under            *)
(* divisibility (ROOTS_OF_UNITY_SUBFIELD_MONO). If z has order n and q is    *)
(* prime to n, the powers z^(q^i) are as many as the order of q modulo n     *)
(* (RING_ORDER_EXP_ORBIT_HAS_SIZE). For m dividing n, q^m - 1 divides q^n -  *)
(* 1 (DIVIDES_EXP_SUB_1), and for q > 1 and n > 0 the order of q modulo q^n  *)
(* - 1 is n (ORDER_EXP_SUB_1). For p prime and q >= 2 prime to p, p^n        *)
(* divides the order of q modulo p^b once q^(p^n) <= b                       *)
(* (ORDER_PRIME_POWER_MODULUS_DIVISIBLE), and if phi(p^b) divides x e with e *)
(* nonzero and n + e < b, then p^n divides x (PHI_PRIME_POWER_DIVIDES_MUL).  *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_MONOMORPHIC_PREIMAGE = prove
 (`!(k:A ring) (l:B ring) h f.
        ring_monomorphism(k,l) h /\ nonarchimedean_absolute_value l f
        ==> nonarchimedean_absolute_value k (f o h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE; o_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]);;

let DVR_ABSOLUTE_VALUE_UNIFORMIZER_ZPOW = prove
 (`!r k (h:A->B) f m t.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        absolute_value k f /\
        (!x. x IN ring_carrier k
             ==> (f x <= &1 <=> x IN IMAGE h (ring_carrier r))) /\
        t IN ring_carrier r /\ ideal_generated r {t} = m
        ==> &0 < f(h t) /\ f(h t) < &1 /\
            !x. x IN ring_carrier k /\ ~(x = ring_0 k)
                ==> f x = f(h t) zpow dedekind_valuation (r,k) h m x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `dedekind_domain(r:A ring) /\ prime_ideal r m /\ ~(m = {ring_0 r})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN
    ASM_MESON_TAC[MAXIMAL_IDEAL_0; DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[IDEAL_GENERATED_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) t IN ring_carrier k /\ ~(h t = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_valuation (r,k) (h:A->B) m (h t) = &1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_VALUATION_IMAGE; IDEAL_VALUATION_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
          y IN ring_carrier k /\ ~(y = ring_0 k) /\
          dedekind_valuation (r,k) (h:A->B) m x =
          dedekind_valuation (r,k) h m y
          ==> (f:B->real) x = f y`
  (LABEL_TAC "veq") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`]
      DVR_ABSOLUTE_VALUE_VALUATION_LE) THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier k /\ ~(y = ring_0 k)
        ==> ring_inv k y IN ring_carrier k /\ ~(ring_inv k y = ring_0 k) /\
            (f:B->real)(ring_inv k y) = inv(f y)`
  (LABEL_TAC "finv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    MATCH_MP_TAC(REAL_FIELD `x * y = &1 ==> y = inv x`) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`y:B`; `ring_inv k y:B`] o
      CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [absolute_value]) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->real)((h:A->B) t) <= &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(h:A->B) t` o CONJUNCT1 o
      GEN_REWRITE_RULE I [absolute_value]) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_LT_LE] THEN DISCH_TAC THEN
    USE_THEN "finv" (MP_TAC o SPEC `(h:A->B) t`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_INV_1] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv k ((h:A->B) t) IN IMAGE h (ring_carrier r)`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_inv k ((h:A->B) t)` o
        check (fun th -> can (find_term ((=) `IMAGE (h:A->B)`)) (concl th) &&
                         is_forall(concl th))) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; DEDEKIND_VALUATION_INV] THEN INT_ARITH_TAC;
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. ring_pow k ((h:A->B) t) n IN ring_carrier k /\
          ~(ring_pow k (h t) n = ring_0 k) /\
          dedekind_valuation (r,k) h m (ring_pow k (h t) n) = &n /\
          (f:B->real)(ring_pow k (h t) n) = f(h t) pow n`
    (LABEL_TAC "pow") THENL
     [GEN_TAC THEN
      ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; DEDEKIND_VALUATION_POW;
                   ABSOLUTE_VALUE_POW; INT_MUL_RID; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MP_TAC(SPEC `dedekind_valuation (r,k) (h:A->B) m x` INT_IMAGE) THEN
    DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_TAC `n:num`)) THEN
    ASM_REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THENL
     [USE_THEN "pow" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      TRANS_TAC EQ_TRANS `(f:B->real)(ring_pow k ((h:A->B) t) n)` THEN
      CONJ_TAC THENL
       [REMOVE_THEN "veq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      USE_THEN "pow" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      USE_THEN "finv" (MP_TAC o SPEC `ring_pow k ((h:A->B) t) n`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      TRANS_TAC EQ_TRANS
       `(f:B->real)(ring_inv k (ring_pow k ((h:A->B) t) n))` THEN
      CONJ_TAC THENL
       [REMOVE_THEN "veq" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[DEDEKIND_VALUATION_INV];
        ASM_REWRITE_TAC[]]]]);;

let ROOT_OF_UNITY_CONJUGATE_FROBENIUS_POWER = prove
 (`!(r:A ring) (l:B ring) j u M P s n z.
        ring_homomorphism(r,l) j /\ field l /\ u subring_of l /\
        IMAGE j (ring_carrier r) SUBSET u /\
        maximal_ideal r M /\ maximal_ideal (subring_generated l u) P /\
        {x | x IN ring_carrier r /\ j x IN P} = M /\
        FINITE(ring_carrier(quotient_ring r M)) /\
        ring_homomorphism(l,l) s /\ IMAGE s u SUBSET u /\
        IMAGE s P SUBSET P /\ (!x. x IN ring_carrier r ==> s(j x) = j x) /\
        ~(ring_of_num l n IN P) /\ z IN u /\ ring_pow l z n = ring_1 l
        ==> ?i. s z =
                ring_pow l z (CARD(ring_carrier(quotient_ring r M)) EXP i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal r (M:A->bool) /\
    ring_ideal (subring_generated l u) (P:B->bool) /\
    field(quotient_ring r M) /\
    field(quotient_ring (subring_generated l u) P) /\
    ring_carrier(subring_generated l u) = (u:B->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; FIELD_QUOTIENT_RING;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier l /\ (s:B->B) z IN u /\
    !a. a IN ring_carrier r ==> (j:A->B) a IN u`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET];
      UNDISCH_TAC `IMAGE (s:B->B) u SUBSET u`;
      UNDISCH_TAC `IMAGE (j:A->B) (ring_carrier r) SUBSET u`] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num (l:B ring) 0 IN P)` THEN
    REWRITE_TAC[RING_OF_NUM_0] THEN
    MP_TAC(ISPECL [`subring_generated l (u:B->bool)`; `P:B->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l ((s:B->B) z) n = ring_1 l /\
    !e. ring_pow l (ring_pow l z e) n = ring_1 (l:B ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`z:B`; `n:num`] o
        MATCH_MP RING_HOMOMORPHISM_POW o
        check (fun th -> concl th = `ring_homomorphism(l:B ring,l) s`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,subring_generated l u) (j:A->B) /\
    ring_homomorphism(subring_generated l u,subring_generated l u)
     (s:B->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (u:B->bool)`; `j:A->B`;
                 `P:B->bool`] RESIDUE_DEGREE_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field_extension(quotient_ring r M,quotient_ring (subring_generated l u) P)
     (g:(A->bool)->(B->bool))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`subring_generated l (u:B->bool)`;
                 `subring_generated l (u:B->bool)`; `s:B->B`;
                 `P:B->bool`; `P:B->bool`]
    QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sb:(B->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
   `ring_homomorphism(quotient_ring (subring_generated l u) P,
                      quotient_ring (subring_generated l (u:B->bool)) P)
                     (sb:(B->bool)->(B->bool))`)) THEN
  SUBGOAL_THEN
   `(sb:(B->bool)->(B->bool)) (ring_coset (subring_generated l u) P z) =
    ring_coset (subring_generated l (u:B->bool)) (P:B->bool) (s z)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated l u,
                      quotient_ring (subring_generated l u) P)
                     (ring_coset (subring_generated l (u:B->bool)) P)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN u
        ==> ring_coset (subring_generated l u) (P:B->bool) x IN
            ring_carrier(quotient_ring (subring_generated l u) P)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated l (u:B->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. ring_pow (quotient_ring (subring_generated l u) P)
         (ring_coset (subring_generated l u) P z) e =
        ring_coset (subring_generated l (u:B->bool)) (P:B->bool)
         (ring_pow l z e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (u:B->bool)`;
                   `quotient_ring (subring_generated l u) (P:B->bool)`;
                   `ring_coset (subring_generated l (u:B->bool)) P`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(quotient_ring r (M:A->bool))
        ==> (sb:(B->bool)->(B->bool)) (g y) =
            (g:(A->bool)->(B->bool)) y`
  (LABEL_TAC "sbfix") THENL
   [ASM_SIMP_TAC[QUOTIENT_RING; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:(A->bool)->(B->bool)`; `quotient_ring r (M:A->bool)`;
    `quotient_ring (subring_generated l u) (P:B->bool)`; `n:num`;
    `ring_coset (subring_generated l (u:B->bool)) P z`]
   ALGEBRAIC_OVER_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_1; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`g:(A->bool)->(B->bool)`; `quotient_ring r (M:A->bool)`;
    `quotient_ring (subring_generated l u) (P:B->bool)`;
    `ring_coset (subring_generated l (u:B->bool)) P z`]
   MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `q = minimal_polynomial
         (quotient_ring r M,quotient_ring (subring_generated l u) P)
         (g:(A->bool)->(B->bool))
         (ring_coset (subring_generated l (u:B->bool)) P z)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_eval (quotient_ring (subring_generated l u) P)
     ((g:(A->bool)->(B->bool)) o (q:(1->num)->(A->bool)))
     (ring_coset (subring_generated l u) P z) =
    ring_0 (quotient_ring (subring_generated l (u:B->bool)) (P:B->bool)) /\
    poly_eval (quotient_ring (subring_generated l u) P) (g o q)
     (ring_coset (subring_generated l u) P ((s:B->B) z)) =
    ring_0 (quotient_ring (subring_generated l u) P)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `poly_extend (quotient_ring r M,quotient_ring (subring_generated l u) P)
         (g:(A->bool)->(B->bool))
         (\v. ring_coset (subring_generated l (u:B->bool)) P z)
         (q:(1->num)->(A->bool)) =
        ring_0 (quotient_ring (subring_generated l u) (P:B->bool))` THEN
      ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN REWRITE_TAC[GSYM poly_eval];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`quotient_ring (subring_generated l u) (P:B->bool)`;
      `quotient_ring (subring_generated l u) (P:B->bool)`;
      `ring_coset (subring_generated l (u:B->bool)) P z`;
      `sb:(B->bool)->(B->bool)`;
      `(g:(A->bool)->(B->bool)) o (q:(1->num)->(A->bool))`]
     POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `quotient_ring r (M:A->bool)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `w:1->num` THEN
    REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "sbfix" MATCH_MP_TAC THEN
    UNDISCH_TAC
     `q IN ring_carrier(poly_ring (quotient_ring r (M:A->bool)) (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:(A->bool)->(B->bool)`; `quotient_ring r (M:A->bool)`;
    `quotient_ring (subring_generated l u) (P:B->bool)`;
    `q:(1->num)->(A->bool)`;
    `ring_coset (subring_generated l (u:B->bool)) P z`]
   FINITE_FIELD_IRREDUCIBLE_ROOTS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `ring_coset (subring_generated l (u:B->bool)) P ((s:B->B) z)` o
    REWRITE_RULE[EXTENSION] o CONJUNCT1) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC ROOTS_OF_UNITY_EQ_MOD_IDEAL THEN
  MAP_EVERY EXISTS_TAC [`subring_generated l (u:B->bool)`; `P:B->bool`;
                        `n:num`] THEN
  ASM_SIMP_TAC[RING_OF_NUM_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
               RING_SUB_SUBRING_GENERATED; CONJUNCT2 SUBRING_GENERATED;
               IN_SUBRING_POW; INTEGRAL_DOMAIN_SUBRING_GENERATED;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPECL
   [`subring_generated l (u:B->bool)`; `P:B->bool`; `(s:B->B) z`;
    `ring_pow l (z:B) (CARD(ring_carrier(quotient_ring r (M:A->bool))) EXP i)`]
   RING_COSET_EQ) THEN
  ASM_SIMP_TAC[IN_SUBRING_POW; RING_SUB_SUBRING_GENERATED]);;

let ROOT_OF_UNITY_POW_RESIDUE_CARD = prove
 (`!r m (z:A) n.
        integral_domain r /\ maximal_ideal r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        ~(ring_of_num r n IN m) /\
        z IN ring_carrier r /\ ring_pow r z n = ring_1 r
        ==> ring_pow r z (CARD(ring_carrier(quotient_ring r m))) = z`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `q = CARD(ring_carrier(quotient_ring r (m:A->bool)))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MATCH_MP_TAC(ISPEC `r:A ring` ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
  MAP_EVERY EXISTS_TAC [`m:A->bool`; `n:num`] THEN
  ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `quotient_ring r (m:A->bool)` FINITE_FIELD_ELEMENT_POW) THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_coset r m (z:A)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_POW]);;

let ROOTS_OF_UNITY_SUBFIELD_GENERATED = prove
 (`!(h:A->B) k l n z.
        field_extension(k,l) h /\ z IN ring_carrier l /\
        ring_pow l z n = ring_1 l /\
        (!x. x IN ring_carrier l /\ ring_pow l x n = ring_1 l
             ==> ?i. x = ring_pow l z i)
        ==> subfield_generated l
             (IMAGE h (ring_carrier k) UNION
              {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}) =
            subfield_generated l (z INSERT IMAGE h (ring_carrier k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(l:B ring) /\ IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension; FIELD_EXTENSION_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`;
                 `IMAGE (h:A->B) (ring_carrier k) UNION
                  {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}`]
    SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
  MP_TAC(ISPECL [`l:B ring`; `(z:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
    SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
  REWRITE_TAC[RINGS_EQ; CONJUNCT2 SUBFIELD_GENERATED] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THENL
   [REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
      STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST1_TAC) THEN
      MATCH_MP_TAC IN_SUBFIELD_POW THEN
      ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]] THEN
    UNDISCH_TAC
     `ring_carrier l INTER ((z:B) INSERT IMAGE (h:A->B) (ring_carrier k))
      SUBSET ring_carrier(subfield_generated l (z INSERT IMAGE h
                                                 (ring_carrier k)))` THEN
    UNDISCH_TAC `(z:B) IN ring_carrier l` THEN SET_TAC[];
    UNDISCH_TAC
     `ring_carrier l INTER
      (IMAGE (h:A->B) (ring_carrier k) UNION
       {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})
      SUBSET ring_carrier(subfield_generated l
              (IMAGE h (ring_carrier k) UNION
               {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}))` THEN
    UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l` THEN
    UNDISCH_TAC `ring_pow l (z:B) n = ring_1 l` THEN
    UNDISCH_TAC `(z:B) IN ring_carrier l` THEN SET_TAC[]]);;

let ROOTS_OF_UNITY_SPLITTING_EXTENSION = prove
 (`!(h:A->B) k l n.
        field_extension(k,l) h /\ algebraically_closed_field l /\ ~(n = 0)
        ==> splitting_extension
             (k,subfield_generated l
                 (IMAGE h (ring_carrier k) UNION
                  {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})) h
             (poly_sub k (poly_pow k (poly_var k one) n) (poly_1 k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l} =
    {x | x IN ring_carrier l /\
         poly_eval l ((h:A->B) o poly_sub k (poly_pow k (poly_var k one) n)
                                            (poly_1 k)) x = ring_0 l}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP POLY_VAR_POW_SUB_1_HOMOMORPHIC_IMAGE th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_POW; POLY_EVAL_VAR; POLY_EVAL_1;
                 RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                 RING_POLYNOMIAL_1] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; RING_1];
    ALL_TAC] THEN
  MATCH_MP_TAC SPLITTING_EXTENSION_GENERATED_BY_ROOTS THEN
  ASM_REWRITE_TAC[POLY_VAR_POW_SUB_1_IN_CARRIER] THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `poly_deg (k:A ring):((1->num)->A)->num`) THEN
    ASM_SIMP_TAC[POLY_DEG_VAR_POW_SUB_1; POLY_DEG_0; FIELD_NONTRIVIAL];
    REWRITE_TAC[poly_splits_over] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP POLY_VAR_POW_SUB_1_HOMOMORPHIC_IMAGE th]) THEN
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_POLY_SPLITS THEN
    ASM_REWRITE_TAC[POLY_VAR_POW_SUB_1_IN_CARRIER]]);;

let ROOTS_OF_UNITY_FINITE_NORMAL_EXTENSION = prove
 (`!(h:A->B) k l n.
        field_extension(k,l) h /\ algebraically_closed_field l /\ ~(n = 0)
        ==> finite_extension
             (k,subfield_generated l
                 (IMAGE h (ring_carrier k) UNION
                  {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})) h /\
            normal_extension
             (k,subfield_generated l
                 (IMAGE h (ring_carrier k) UNION
                  {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})) h`,
  REWRITE_TAC[GSYM SPLITTING_EQ_FINITE_NORMAL_EXTENSION] THEN
  SMT_TAC[ROOTS_OF_UNITY_SPLITTING_EXTENSION]);;

let ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0 = prove
 (`!(h:A->B) k l n.
        field_extension(k,l) h /\ ring_char k = 0 /\
        algebraically_closed_field l /\ ~(n = 0)
        ==> finite_extension
             (k,subfield_generated l
                 (IMAGE h (ring_carrier k) UNION
                  {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})) h /\
            galois_extension
             (k,subfield_generated l
                 (IMAGE h (ring_carrier k) UNION
                  {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`]
    ROOTS_OF_UNITY_FINITE_NORMAL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[galois_extension] THEN
  MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]);;

let ROOTS_OF_UNITY_SUBFIELD_MONO = prove
 (`!(h:A->B) k l m n.
        m divides n
        ==> ring_carrier
             (subfield_generated l
               (IMAGE h (ring_carrier k) UNION
                {x | x IN ring_carrier l /\ ring_pow l x m = ring_1 l})) SUBSET
            ring_carrier
             (subfield_generated l
               (IMAGE h (ring_carrier k) UNION
                {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  MATCH_MP_TAC(SET_RULE
   `t SUBSET u ==> (s:B->bool) UNION t SUBSET s UNION u`) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE]);;

let RING_ORDER_EXP_ORBIT_HAS_SIZE = prove
 (`!(r:A ring) z n q.
        z IN ring_carrier r /\ ring_order r z = n /\ ~(n = 0) /\ coprime(n,q)
        ==> IMAGE (\i. ring_pow r z (q EXP i)) (:num) HAS_SIZE order n q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(order n q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ORDER_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. ring_pow r (z:A) (q EXP i) = ring_pow r z (q EXP j) <=>
          (i == j) (mod (order n q))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `z:A`; `q EXP i`; `q EXP j`]
      RING_POW_EQ_GEN) THEN
    ASM_SIMP_TAC[ORDER_DIVIDES_EXPDIFF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\i. ring_pow r (z:A) (q EXP i)) (:num) =
    IMAGE (\i. ring_pow r z (q EXP i)) {i | i < order n q}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
    X_GEN_TAC `y:A` THEN EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST1_TAC) THEN
    EXISTS_TAC `i MOD order n q` THEN ASM_SIMP_TAC[MOD_LT_EQ] THEN
    REWRITE_TAC[CONG_RMOD; CONG_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_MESON_TAC[CONG_IMP_EQ]);;

let DIVIDES_EXP_SUB_1 = prove
 (`!q m n. m divides n ==> (q EXP m - 1) divides (q EXP n - 1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
  REWRITE_TAC[EXP_MULT] THEN
  SPEC_TAC(`q EXP m`,`x:num`) THEN GEN_TAC THEN
  ASM_CASES_TAC `x = 0` THENL
   [ASM_REWRITE_TAC[EXP_ZERO] THEN COND_CASES_TAC THEN
    REWRITE_TAC[ARITH; DIVIDES_0];
    ALL_TAC] THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[EXP; SUB_REFL; DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `x EXP SUC d - 1 = x * (x EXP d - 1) + (x - 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP; LEFT_SUB_DISTRIB; MULT_CLAUSES] THEN
    SUBGOAL_THEN `x <= x * x EXP d` MP_TAC THENL
     [ONCE_REWRITE_TAC[ARITH_RULE `(x:num) <= x * y <=> x * 1 <= x * y`] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; EXP_EQ_0];
      UNDISCH_TAC `~(x = 0)` THEN ARITH_TAC];
    MATCH_MP_TAC DIVIDES_ADD THEN ASM_SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL]]);;

let ORDER_EXP_SUB_1 = prove
 (`!q n. 1 < q /\ 0 < n ==> order (q EXP n - 1) q = n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ORDER_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!m. ?z. q EXP m = z + 1` ASSUME_TAC THENL
   [GEN_TAC THEN EXISTS_TAC `q EXP m - 1` THEN
    MATCH_MP_TAC(ARITH_RULE `~((y:num) = 0) ==> y = (y - 1) + 1`) THEN
    REWRITE_TAC[EXP_EQ_0] THEN UNDISCH_TAC `1 < q` THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `z:num` SUBST1_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[ADD_SUB] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `q EXP m < q EXP n /\ q EXP 0 < q EXP m` MP_TAC THENL
   [REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w:num` SUBST1_TAC o SPEC `m:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:num` SUBST1_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[ADD_SUB] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:num) divides w` MP_TAC THENL
   [UNDISCH_TAC `((w:num) + 1 == 1) (mod z)` THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]);;

let ORDER_PRIME_POWER_MODULUS_DIVISIBLE = prove
 (`!p q n b. prime p /\ 2 <= q /\ coprime(p,q) /\ q EXP (p EXP n) <= b
             ==> p EXP n divides order (p EXP b) q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `q EXP (p EXP n) <= 0` THEN
    REWRITE_TAC[LE; EXP_EQ_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = order (p EXP b) q` THEN
  SUBGOAL_THEN `coprime(p EXP b,q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_LEXP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REWRITE_TAC[ORDER_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `d divides p EXP (b - 1) * (p - 1)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:num`; `p EXP b`] ORDER_DIVIDES_PHI) THEN
    ASM_SIMP_TAC[PHI_PRIMEPOW_ALT];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < p EXP b` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 < x <=> ~(x = 0) /\ ~(x = 1)`;
                EXP_EQ_0; EXP_EQ_1] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p EXP b <= q EXP d` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`q EXP d`; `1`; `p EXP b`] CONG_IMP_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "d" THEN REWRITE_TAC[ORDER_WORKS];
      REWRITE_TAC[EXP_EQ_1] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `p EXP n divides d` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `d < p EXP n` ASSUME_TAC THENL
   [MP_TAC(INST [`b - 1`,`k:num`]
      (SPEC `gcd(d,p EXP (b - 1))`
        (MATCH_MP DIVIDES_PRIMEPOW (ASSUME `prime p`)))) THEN
    REWRITE_TAC[GCD] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `d divides p EXP i * (p - 1)` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        name_of(fst(strip_comb(lhs(concl th)))) = "num_gcd")) THEN
      MATCH_MP_TAC(NUMBER_RULE
       `!d x y:num. d divides x * y ==> d divides gcd(d,x) * y`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(i:num) < n` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(p EXP n divides d)` THEN REWRITE_TAC[] THEN
      TRANS_TAC DIVIDES_TRANS `p EXP i` THEN
      ASM_SIMP_TAC[DIVIDES_EXP_LE_IMP] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        name_of(fst(strip_comb(lhs(concl th)))) = "num_gcd")) THEN
      REWRITE_TAC[GCD];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE o check (fun th ->
      concl th = `d divides p EXP i * (p - 1)`)) THEN
    REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> ~(p = 0) /\ ~(p - 1 = 0)`] THEN
    DISCH_TAC THEN TRANS_TAC LTE_TRANS `p EXP (i + 1)` THEN
    REWRITE_TAC[LE_EXP] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    TRANS_TAC LET_TRANS `p EXP i * (p - 1)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXP_ADD; EXP_1; LT_MULT_LCANCEL; EXP_EQ_0] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `q EXP d <= q EXP (p EXP n)` ASSUME_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `b:num` LT_POW2_REFL) THEN
  MP_TAC(SPECL [`2`; `p:num`; `b:num`] EXP_MONO_LE_IMP) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let PHI_PRIME_POWER_DIVIDES_MUL = prove
 (`!p n b x e. prime p /\ ~(e = 0) /\ n + e < b /\
               phi(p EXP b) divides x * e
               ==> p EXP n divides x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p EXP (b - 1) divides x * e` MP_TAC THENL
   [TRANS_TAC DIVIDES_TRANS `phi(p EXP b)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[PHI_PRIMEPOW_ALT] THEN
    REWRITE_TAC[NUMBER_RULE `!a b:num. a divides a * b`];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP PRIMEPOW_DIVIDES_PROD o
    CONJ (ASSUME `prime p`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(j:num) < e` ASSUME_TAC THENL
   [MP_TAC(SPEC `j:num` LT_POW2_REFL) THEN
    MP_TAC(SPECL [`2`; `p:num`; `j:num`] EXP_MONO_LE_IMP) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE o check (fun th ->
      concl th = `p EXP j divides e`)) THEN
    ASM_SIMP_TAC[PRIME_GE_2] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC DIVIDES_TRANS `p EXP i` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DIVIDES_EXP_LE_IMP THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The case of Z_p. Q_p has characteristic 0 (PADIC_NUMBER_FIELD_CHAR). For  *)
(* a maximal ideal M of the integral closure of Z_p in a field extension l   *)
(* of Q_p, an integer n lies in M exactly when p divides n                   *)
(* (PADIC_INTEGRAL_CLOSURE_RING_OF_NUM). When l is finite over Q_p, the      *)
(* integral closure is a DVR (PADIC_FINITE_EXTENSION_DVR) and its residue    *)
(* field has p^f elements, f > 0 (PADIC_FINITE_EXTENSION_RESIDUE_FIELD),     *)
(* both from PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA of                  *)
(* FLT/localfield_qbarp.ml. For finite extensions Q_p -> k -> l the          *)
(* relative identity e f = [l:k] holds                                       *)
(* (PADIC_FINITE_EXTENSION_RELATIVE_RAMIFICATION_INERTIA, from               *)
(* COMPLETE_DVR_INTEGRAL_CLOSURE_RELATIVE_RAMIFICATION_INERTIA of            *)
(* FLT/localfield_qbarp.ml and EXTENSION_DEGREE_TOWER_LAW). Then come the    *)
(* main statements. For the roots of the minimal polynomial, an endomorphism *)
(* of l fixing k moves z to any given root                                   *)
(* (ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM_ROOT of Library/fieldtheory.ml),   *)
(* and it preserves the absolute value of l, the unique one extending that   *)
(* of Q_p (PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE of                       *)
(* FLT/localfield_absval.ml), hence the unit ball, which is the integral     *)
(* closure of Z_p in l and a valuation ring, and its maximal ideal. For n =  *)
(* p^N - 1, N = a d gives degree d, since Q = p^a has order d modulo Q^d - 1 *)
(* = p^(a d) - 1 (ORDER_EXP_SUB_1). The Frobenius automorphism generates the *)
(* Galois group, its order being that of Q modulo n, which is [k(mu_n):k] =  *)
(* |Gal(k(mu_n)/k)| (GALOIS_EXTENSION_EQ_CARD of Library/galois.ml,          *)
(* SUBGROUP_GENERATED_ELEMENT_ORDER of Library/grouptheory.ml). For the      *)
(* ramification, a primitive n-th root of unity z satisfies z^|O_L/M_L| = z  *)
(* with |O_L/M_L| = Q^f (ROOT_OF_UNITY_POW_RESIDUE_CARD), so the order of Q  *)
(* modulo n, which is e f, divides f, and e = 1. A uniformizer of O_k is     *)
(* then one of O_L, and DVR_ABSOLUTE_VALUE_UNIFORMIZER_ZPOW gives the values *)
(* of the absolute value on k(mu_n).                                         *)
(* ------------------------------------------------------------------------- *)

let PADIC_NUMBER_FIELD_CHAR = prove
 (`!p. prime p ==> ring_char(padic_number_field p) = 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  REWRITE_TAC[GSYM INTEGER_RING_CHAR] THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS `ring_char(padic_integer_ring p)` THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THENL
   [EXISTS_TAC `padic_integer_map p`; EXISTS_TAC `padic_integer_inclusion p`]
  THEN ASM_REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                       RING_MONOMORPHISM_FRACTIONATE]);;

let PADIC_INTEGRAL_CLOSURE_RING_OF_NUM = prove
 (`!p (l:B ring) h M n.
        prime p /\ field_extension(padic_number_field p,l) h /\
        maximal_ideal
         (subring_generated l
           {x | integral_element (padic_integer_ring p,l)
                 (h o padic_integer_inclusion p) x}) M
        ==> (ring_of_num l n IN M <=> p divides n)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `ic = {x | integral_element (padic_integer_ring p,l)
               ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                padic_integer_inclusion p) x}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `ring_monomorphism(padic_integer_ring p,l)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    IMAGE ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p)
          (ring_carrier(padic_integer_ring p)) SUBSET ic`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,subring_generated l ic)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p) /\
    integral_extension (padic_integer_ring p,subring_generated l ic)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[integral_extension; RING_HOMOMORPHISM_INTO_SUBRING;
                 INTEGRAL_ELEMENT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "ic" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(padic_integer_ring p) /\
         (h:((num->int->bool)#(num->int->bool)->bool)->B)
          (padic_integer_inclusion p a) IN M} =
    ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `subring_generated l (ic:B->bool)`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->B) o
                    padic_integer_inclusion p`;
                   `M:B->bool`] MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; o_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `padic_integer_ring p` DVR) THEN
    ASM_REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num l n =
    (h:((num->int->bool)#(num->int->bool)->bool)->B)
     (padic_integer_inclusion p (ring_of_num (padic_integer_ring p) n))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `l:B ring`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->B) o
                    padic_integer_inclusion p`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})) =
    p`
  (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_CHAR) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `quotient_ring (padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`;
    `ring_coset (padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`]
   RING_HOMOMORPHISM_RING_OF_NUM) THEN
  SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED] THEN
  SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_GENERATED; RING_OF_NUM] THEN
  SUBST1_TAC(SYM(ASSUME
   `{a | a IN ring_carrier (padic_integer_ring p) /\
         (h:((num->int->bool)#(num->int->bool)->bool)->B)
          (padic_integer_inclusion p a) IN M} =
    ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`)) THEN
  REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM]);;

let PADIC_FINITE_EXTENSION_DVR = prove
 (`!p (l:B ring) h.
        prime p /\ finite_extension(padic_number_field p,l) h
        ==> DVR(subring_generated l
                 {x | integral_element (padic_integer_ring p,l)
                       (h o padic_integer_inclusion p) x})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  MP_TAC(ISPECL
   [`p:num`; `l:B ring`; `h:((num->int->bool)#(num->int->bool)->bool)->B`;
    `extension_degree(padic_number_field p,l)
      (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
    `b:num->B`] PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[finite_extension]; SIMP_TAC[]]);;

let PADIC_FINITE_EXTENSION_RESIDUE_FIELD = prove
 (`!p (l:B ring) h M.
        prime p /\ finite_extension(padic_number_field p,l) h /\
        maximal_ideal
         (subring_generated l
           {x | integral_element (padic_integer_ring p,l)
                 (h o padic_integer_inclusion p) x}) M
        ==> FINITE(ring_carrier
                    (quotient_ring
                      (subring_generated l
                        {x | integral_element (padic_integer_ring p,l)
                              (h o padic_integer_inclusion p) x}) M)) /\
            ?f. 0 < f /\
                CARD(ring_carrier
                      (quotient_ring
                        (subring_generated l
                          {x | integral_element (padic_integer_ring p,l)
                                (h o padic_integer_inclusion p) x}) M)) =
                p EXP f`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `ic = {x | integral_element (padic_integer_ring p,l)
               ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                padic_integer_inclusion p) x}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  MP_TAC(ISPECL
   [`p:num`; `l:B ring`; `h:((num->int->bool)#(num->int->bool)->bool)->B`;
    `extension_degree(padic_number_field p,l)
      (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
    `b:num->B`] PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (X_CHOOSE_THEN `M0:B->bool` (X_CHOOSE_THEN `e:num`
     (X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[DVR; local_ring; EXISTS_UNIQUE_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `M:B->bool = M0` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `f:num` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let PADIC_FINITE_EXTENSION_RELATIVE_RAMIFICATION_INERTIA = prove
 (`!p (k:B ring) (l:C ring) h j.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        finite_extension(k,l) j
        ==> ?M1 M2 e f.
              maximal_ideal
               (subring_generated k
                 {x | integral_element (padic_integer_ring p,k)
                       (h o padic_integer_inclusion p) x}) M1 /\
              maximal_ideal
               (subring_generated l
                 {x | integral_element (padic_integer_ring p,l)
                       ((j o h) o padic_integer_inclusion p) x}) M2 /\
              (!x. integral_element (padic_integer_ring p,k)
                    (h o padic_integer_inclusion p) x
                   ==> integral_element (padic_integer_ring p,l)
                        ((j o h) o padic_integer_inclusion p) (j x)) /\
              0 < e /\ 0 < f /\
              ideal_generated
               (subring_generated l
                 {x | integral_element (padic_integer_ring p,l)
                       ((j o h) o padic_integer_inclusion p) x})
               (IMAGE j M1) =
              ideal_pow
               (subring_generated l
                 {x | integral_element (padic_integer_ring p,l)
                       ((j o h) o padic_integer_inclusion p) x}) M2 e /\
              CARD(ring_carrier
                    (quotient_ring
                      (subring_generated l
                        {x | integral_element (padic_integer_ring p,l)
                              ((j o h) o padic_integer_inclusion p) x})
                      M2)) =
              CARD(ring_carrier
                    (quotient_ring
                      (subring_generated k
                        {x | integral_element (padic_integer_ring p,k)
                              (h o padic_integer_inclusion p) x}) M1)) EXP f /\
              extension_degree(k,l) j = e * f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PADIC_NUMBER_FIELD_CHAR) THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,k)
     (h:((num->int->bool)#(num->int->bool)->bool)->B) /\
    field_extension(k:B ring,l:C ring) j /\
    field_extension(padic_number_field p,l) ((j:B->C) o h) /\
    finite_extension(padic_number_field p,l) ((j:B->C) o h)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[finite_extension];
      ASM_SMT_TAC[finite_extension];
      ASM_SMT_TAC[finite_extension; FIELD_EXTENSION_TRANS];
      MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b1:num->B` o MATCH_MP FINITE_EXTENSION_FREE_BASIS o
    check (fun th -> concl th =
     `finite_extension(padic_number_field p,k)
       (h:((num->int->bool)#(num->int->bool)->bool)->B)`)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b2:num->C` o MATCH_MP FINITE_EXTENSION_FREE_BASIS o
    check (fun th -> concl th =
     `finite_extension(padic_number_field p,l)
       ((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B))`)) THEN
  SUBGOAL_THEN
   `~(extension_degree(padic_number_field p,k)
       (h:((num->int->bool)#(num->int->bool)->bool)->B) = 0) /\
    ~(extension_degree(padic_number_field p,l)
       ((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) = 0) /\
    ~(extension_degree(k,l) (j:B->C) = 0) /\
    extension_degree(padic_number_field p,l) ((j:B->C) o h) =
    extension_degree(padic_number_field p,k) h * extension_degree(k,l) j`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0];
      ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0];
      ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0];
      MATCH_MP_TAC EXTENSION_DEGREE_TOWER_LAW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (padic_integer_ring p)
     (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_ring (padic_integer_ring p)
        (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`;
      `integer_mod_ring p`] ISOMORPHIC_RING_FINITENESS) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `k:B ring`; `l:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`;
    `extension_degree(padic_number_field p,k)
      (h:((num->int->bool)#(num->int->bool)->bool)->B)`; `b1:num->B`;
    `extension_degree(padic_number_field p,l)
      ((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B))`;
    `b2:num->C`;
    `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`]
   COMPLETE_DVR_INTEGRAL_CLOSURE_RELATIVE_RAMIFICATION_INERTIA) THEN
  REWRITE_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; MULT_EQ_0;
                  EQ_MULT_LCANCEL] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN MESON_TAC[]);;

let PADIC_MINIMAL_POLYNOMIAL_ROOT_OF_UNITY_FROBENIUS = prove
 (`!p (k:B ring) (l:C ring) h j M m z.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        field_extension(k,l) j /\
        maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring p,k)
                 (h o padic_integer_inclusion p) x}) M /\
        ~(p divides m) /\ z IN ring_carrier l /\ ring_pow l z m = ring_1 l
        ==> ?a. 0 < a /\
                CARD(ring_carrier
                      (quotient_ring
                        (subring_generated k
                          {x | integral_element (padic_integer_ring p,k)
                                (h o padic_integer_inclusion p) x}) M)) =
                p EXP a /\
                poly_eval l (j o minimal_polynomial(k,l) j z)
                 (ring_pow l z (p EXP a)) = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `M:B->bool`] PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && rhs(concl th) = `(p:num) EXP a`)) THEN
  MATCH_MP_TAC MINIMAL_POLYNOMIAL_ROOT_OF_UNITY_FROBENIUS THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_extension]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    MP_TAC(ISPECL [`p:num`; `k:B ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                   `M:B->bool`; `m:num`]
      PADIC_INTEGRAL_CLOSURE_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_MINIMAL_POLYNOMIAL_ROOTS_FROBENIUS = prove
 (`!p (k:B ring) (l:C ring) h j M m z t.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring p,k)
                 (h o padic_integer_inclusion p) x}) M /\
        ~(p divides m) /\ z IN ring_carrier l /\ ring_pow l z m = ring_1 l /\
        t IN ring_carrier l /\
        poly_eval l (j o minimal_polynomial(k,l) j z) t = ring_0 l
        ==> ?i. t = ring_pow l z
                     (CARD(ring_carrier
                       (quotient_ring
                         (subring_generated k
                           {x | integral_element (padic_integer_ring p,k)
                                 (h o padic_integer_inclusion p) x}) M)) EXP
                      i)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `ick = {x | integral_element (padic_integer_ring p,k)
                ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                 padic_integer_inclusion p) x}` THEN
  ABBREV_TAC
   `icl = {x | integral_element (padic_integer_ring p,l)
                (((j:B->C) o
                  (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
                 padic_integer_inclusion p) x}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,k)
     (h:((num->int->bool)#(num->int->bool)->bool)->B) /\
    field_extension(k,l) (j:B->C) /\ field k /\ field l /\
    field_extension(padic_number_field p,l) (j o h) /\
    algebraic_extension(padic_number_field p,l) (j o h)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->B`;
                   `j:B->C`; `padic_number_field p`; `k:B ring`; `l:C ring`]
      ALGEBRAIC_EXTENSION_TRANS) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    ASM_SMT_TAC[algebraic_extension; field_extension; finite_extension];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
   (ASSUME `field_extension(k:B ring,l:C ring) j`)) THEN
  ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
   (ASSUME `field_extension(padic_number_field p,k:B ring)
             (h:((num->int->bool)#(num->int->bool)->bool)->B)`)) THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,k)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p) /\
    ring_homomorphism(padic_integer_ring p,l)
     (((j:B->C) o h) o padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN icl` ASSUME_TAC THENL
   [EXPAND_TAC "icl" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_UNITY THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN icl
        ==> integral_element (padic_integer_ring p,l)
             (((j:B->C) o
               (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
              padic_integer_inclusion p) y`
  ASSUME_TAC THENL
   [EXPAND_TAC "icl" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ick:B->bool) subring_of k /\
    IMAGE ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
           padic_integer_inclusion p)
          (ring_carrier(padic_integer_ring p)) SUBSET ick /\
    (icl:C->bool) subring_of l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ick"; "icl"] THEN
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated k ick) = (ick:B->bool) /\
    ring_carrier(subring_generated l icl) = (icl:C->bool) /\
    IMAGE (j:B->C) ick SUBSET icl`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MAP_EVERY EXPAND_TAC ["ick"; "icl"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `k:B ring`; `padic_integer_ring p`; `l:C ring`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->B) o
       padic_integer_inclusion p`;
      `((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
       padic_integer_inclusion p`;
      `I:(num->int->bool)->(num->int->bool)`;
      `j:B->C`; `y:B`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated k ick,l) (j:B->C) /\
    ring_homomorphism(subring_generated k ick,subring_generated l icl) j /\
    integral_extension(subring_generated k ick,subring_generated l icl) j`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
      DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[integral_extension] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_SUBRING_GENERATED] THEN
    SUBGOAL_THEN `(y:C) = I y` SUBST1_TAC THENL
     [REWRITE_TAC[I_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `l:C ring`;
      `subring_generated k (ick:B->bool)`; `l:C ring`;
      `((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
       padic_integer_inclusion p`;
      `j:B->C`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->B) o
       padic_integer_inclusion p`;
      `I:C->C`; `y:C`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM; o_THM] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `l:C ring`;
                 `(j:B->C) o
                  (h:((num->int->bool)#(num->int->bool)->bool)->B)`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "gint") (LABEL_TAC "uniq"))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `l:C ring`; `j:B->C`; `j:B->C`;
                 `z:C`; `t:C`] ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_monomorphism(l:C ring,l) s /\
    (!x. x IN ring_carrier l ==> (s:C->C) x IN ring_carrier l) /\
    s(ring_0 l) = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:C ring`; `l:C ring`; `s:C->C`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 l:C`) THEN REWRITE_TAC[RING_1] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1 o check
       (fun th -> concl th = `ring_homomorphism(l:C ring,l) s`)) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l ==> (g:C->real)((s:C->C) x) = g x`
  ASSUME_TAC THENL
   [REMOVE_THEN "uniq" (MP_TAC o SPEC `(g:C->real) o (s:C->C)`) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_MONOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `l:C ring` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:(num->int->bool)#(num->int->bool)->bool` THEN
      DISCH_TAC THEN AP_TERM_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier l /\ (g:C->real) x <= &1} = icl`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME
     `{x | integral_element (padic_integer_ring p,l)
            (((j:B->C) o
              (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
             padic_integer_inclusion p) x} = icl`)) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    REMOVE_THEN "gint" (K ALL_TAC)] THEN
  SUBGOAL_THEN `valuation_subring l (icl:C->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:C ring`; `g:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN icl ==> x IN ring_carrier(l:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l ==> ((s:C->C) x IN icl <=> x IN icl)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBST1_TAC(SYM(ASSUME
     `{x | x IN ring_carrier l /\ (g:C->real) x <= &1} = icl`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[MATCH_MP (ASSUME
     `!x. x IN ring_carrier l ==> (g:C->real)((s:C->C) x) = g x`)
      (ASSUME `(x:C) IN ring_carrier l`);
             MATCH_MP (ASSUME
     `!x. x IN ring_carrier l ==> (s:C->C) x IN ring_carrier l`)
      (ASSUME `(x:C) IN ring_carrier l`);
             ASSUME `(x:C) IN ring_carrier l`];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = {x | x IN icl /\
             (x = ring_0 l \/ ~(ring_inv l x IN (icl:C->bool)))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l icl) (P:C->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (s:C->C) icl SUBSET icl /\ IMAGE s P SUBSET P`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:C` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `(x:C) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_CASES_TAC `x:C = ring_0 l` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISJ2_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:C` o MATCH_MP RING_HOMOMORPHISM_INV o check
     (fun th -> concl th = `ring_homomorphism(l:C ring,l) s`)) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ick /\ (j:B->C) x IN P} = (M:B->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated k (ick:B->bool)`;
                   `subring_generated l (icl:C->bool)`; `j:B->C`; `P:C->bool`]
      MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `k:B ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`]
      PADIC_FINITE_EXTENSION_DVR) THEN
    ASM_REWRITE_TAC[DVR; local_ring; EXISTS_UNIQUE_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `l:C ring`;
                 `(j:B->C) o
                  (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
                 `P:C->bool`; `m:num`] PADIC_INTEGRAL_CLOSURE_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `M:B->bool`] PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`subring_generated k (ick:B->bool)`; `l:C ring`; `j:B->C`;
    `icl:C->bool`; `M:B->bool`; `P:C->bool`; `s:C->C`; `m:num`; `z:C`]
   ROOT_OF_UNITY_CONJUGATE_FROBENIUS_POWER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE = prove
 (`!p (k:B ring) (l:C ring) h j M n.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring p,k)
                 (h o padic_integer_inclusion p) x}) M /\
        ~(p divides n)
        ==> extension_degree
             (k,subfield_generated l
                 (IMAGE j (ring_carrier k) UNION
                  {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})) j =
            order n (CARD(ring_carrier
                       (quotient_ring
                         (subring_generated k
                           {x | integral_element (padic_integer_ring p,k)
                                 (h o padic_integer_inclusion p) x}) M)))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `Q = CARD(ring_carrier
          (quotient_ring
            (subring_generated k
              {x | integral_element (padic_integer_ring p,k)
                    ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                     padic_integer_inclusion p) x}) M))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,k)
     (h:((num->int->bool)#(num->int->bool)->bool)->B) /\
    field_extension(k,l) (j:B->C) /\ field k /\ field l /\ ~(n = 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[finite_extension];
      ASM_SMT_TAC[algebraic_extension];
      ASM_SMT_TAC[finite_extension; field_extension];
      ASM_SMT_TAC[algebraic_extension; field_extension];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0]];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
   (ASSUME `field_extension(k:B ring,l:C ring) j`)) THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0 /\ ring_char(l:C ring) = 0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PADIC_NUMBER_FIELD_CHAR) THEN
    CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THENL
     [EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
      EXISTS_TAC
       `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
      MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:C ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_pow l (z:C) n = ring_1 l /\
    !x. x IN ring_carrier l /\ ring_pow l x n = ring_1 l
        ==> ?i. x = ring_pow l z i`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:C ring`; `z:C`; `n:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (j:B->C) z` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_OVER_ROOT_OF_UNITY THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `n:num`; `z:C`]
    ROOTS_OF_UNITY_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `z:C`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_SIMPLE] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `z:C`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q = minimal_polynomial (k:B ring,l:C ring) j z` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `q:(1->num)->B`]
    POLY_SEPARABLE_ROOT_COUNT_EQ) THEN
  ASM_SIMP_TAC[POLY_IRREDUCIBLE_IMP_SEPARABLE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier l /\ ring_pow l w n = ring_1 l /\
        poly_eval l ((j:B->C) o q) w = ring_0 l
        ==> poly_eval l (j o q) (ring_pow l w Q) = ring_0 l`
  (LABEL_TAC "step") THENL
   [X_GEN_TAC `w:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `minimal_polynomial (k,l) (j:B->C) w = q` ASSUME_TAC THENL
     [MATCH_MP_TAC MINIMAL_POLYNOMIAL_UNIQUE THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALGEBRAIC_OVER_ROOT_OF_UNITY THEN
        EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN
        REWRITE_TAC[GSYM poly_eval] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                   `j:B->C`; `M:B->bool`; `n:num`; `w:C`]
      PADIC_MINIMAL_POLYNOMIAL_ROOT_OF_UNITY_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `Q = p EXP a` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. poly_eval l ((j:B->C) o q) (ring_pow l z (Q EXP i)) = ring_0 l`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[EXP; RING_POW_1] THEN
      UNDISCH_TAC
       `poly_extend (k,l) (j:B->C) (\v. z) (q:(1->num)->B) = ring_0 l` THEN
      ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN REWRITE_TAC[GSYM poly_eval];
      ALL_TAC] THEN
    REWRITE_TAC[EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
    USE_THEN "step" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier l /\ poly_eval l ((j:B->C) o q) x = ring_0 l} =
    IMAGE (\i. ring_pow l z (Q EXP i)) (:num)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `t:C` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                     `j:B->C`; `M:B->bool`; `n:num`; `z:C`; `t:C`]
        PADIC_MINIMAL_POLYNOMIAL_ROOTS_FROBENIUS) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST1_TAC) THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_CARD THEN
  MATCH_MP_TAC RING_ORDER_EXP_ORBIT_HAS_SIZE THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `M:B->bool`] PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `Q:num`)) THEN
  MATCH_MP_TAC COPRIME_EXP THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ]);;

let PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_EXISTS = prove
 (`!p (k:B ring) (l:C ring) h j M d.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring p,k)
                 (h o padic_integer_inclusion p) x}) M /\
        0 < d
        ==> ?N. 0 < N /\
                extension_degree
                 (k,subfield_generated l
                     (IMAGE j (ring_carrier k) UNION
                      {x | x IN ring_carrier l /\
                           ring_pow l x (p EXP N - 1) = ring_1 l})) j = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `M:B->bool`] PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `a * d:num` THEN
  SUBGOAL_THEN `0 < a * d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LT_MULT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `M:B->bool`; `p EXP (a * d) - 1`]
    PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `p divides p EXP (a * d)` ASSUME_TAC THENL
     [MATCH_MP_TAC DIVIDES_REXP THEN
      ASM_REWRITE_TAC[DIVIDES_REFL] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `p divides p EXP (a * d) - (p EXP (a * d) - 1)` MP_TAC THENL
     [MATCH_MP_TAC DIVIDES_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `p EXP (a * d) - (p EXP (a * d) - 1) = 1` SUBST1_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~((y:num) = 0) ==> y - (y - 1) = 1`) THEN
      REWRITE_TAC[EXP_EQ_0] THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[DIVIDES_ONE; PRIME_1]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[EXP_MULT] THEN MATCH_MP_TAC ORDER_EXP_SUB_1 THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ARITH_RULE `p EXP 0 < p EXP a ==> 1 < p EXP a`) THEN
  ASM_REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC);;

let PADIC_ROOTS_OF_UNITY_SUBFIELD_MONO = prove
 (`!p (k:B ring) (l:C ring) j N N'.
        N divides N'
        ==> ring_carrier
             (subfield_generated l
               (IMAGE j (ring_carrier k) UNION
                {x | x IN ring_carrier l /\
                     ring_pow l x (p EXP N - 1) = ring_1 l})) SUBSET
            ring_carrier
             (subfield_generated l
               (IMAGE j (ring_carrier k) UNION
                {x | x IN ring_carrier l /\
                     ring_pow l x (p EXP N' - 1) = ring_1 l}))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ROOTS_OF_UNITY_SUBFIELD_MONO THEN
  ASM_SIMP_TAC[DIVIDES_EXP_SUB_1]);;

let PADIC_ROOTS_OF_UNITY_FROBENIUS_AUTOMORPHISM = prove
 (`!p (k:B ring) (l:C ring) h j M n.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring p,k)
                 (h o padic_integer_inclusion p) x}) M /\
        ~(p divides n)
        ==> ?f a. 0 < a /\
                  CARD(ring_carrier
                        (quotient_ring
                          (subring_generated k
                            {x | integral_element (padic_integer_ring p,k)
                                  (h o padic_integer_inclusion p) x}) M)) =
                  p EXP a /\
                  ring_automorphism
                   (subfield_generated l
                     (IMAGE j (ring_carrier k) UNION
                      {x | x IN ring_carrier l /\
                           ring_pow l x n = ring_1 l})) f /\
                  (!x. x IN ring_carrier k ==> f(j x) = j x) /\
                  (!x. x IN ring_carrier l /\ ring_pow l x n = ring_1 l
                       ==> f x = ring_pow l x (p EXP a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,k)
     (h:((num->int->bool)#(num->int->bool)->bool)->B) /\
    field_extension(k,l) (j:B->C) /\ field l /\ ~(n = 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[finite_extension];
      ASM_SMT_TAC[algebraic_extension];
      ASM_SMT_TAC[algebraic_extension; field_extension];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0]];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM
   (ASSUME `field_extension(k:B ring,l:C ring) j`)) THEN
  SUBGOAL_THEN `ring_char(l:C ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PADIC_NUMBER_FIELD_CHAR) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:C ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_pow l (z:C) n = ring_1 l /\
    !x. x IN ring_carrier l /\ ring_pow l x n = ring_1 l
        ==> ?i. x = ring_pow l z i`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:C ring`; `z:C`; `n:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `M:B->bool`; `n:num`; `z:C`]
    PADIC_MINIMAL_POLYNOMIAL_ROOT_OF_UNITY_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `l:C ring`; `j:B->C`; `j:B->C`;
                 `z:C`; `ring_pow l (z:C) (p EXP a)`]
    ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM_ROOT) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`s:C->C`; `a:num`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l /\ ring_pow l x n = ring_1 l
        ==> (s:C->C) x = ring_pow l x (p EXP a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST1_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`z:C`; `i:num`] o
      MATCH_MP RING_HOMOMORPHISM_POW o check
       (fun th -> concl th = `ring_homomorphism(l:C ring,l) s`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC MULT_SYM;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (j:B->C) z` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_OVER_ROOT_OF_UNITY THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `n:num`; `z:C`]
    ROOTS_OF_UNITY_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `z:C`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `F0 = (z:C) INSERT IMAGE (j:B->C) (ring_carrier k)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o CONJUNCT1))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) &&
              rand(concl th) = `subfield_generated l (F0:C->bool)`)) THEN
  SUBGOAL_THEN `ring_monomorphism(l:C ring,l) s` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:C ring`; `l:C ring`; `s:C->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 l:C`) THEN REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1 o check
     (fun th -> concl th = `ring_homomorphism(l:C ring,l) s`)) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(subring_generated l F0)
        ==> (s:C->C) x IN ring_carrier(subring_generated l F0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`l:C ring`; `F0:C->bool`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                 SUBRING_SUBRING_GENERATED; SUBRING_GENERATED_IDEMPOT;
                 SUBSET_REFL] THEN
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `x:C = z \/ ?c. c IN ring_carrier k /\ x = (j:B->C) c`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(x:C) IN F0` THEN EXPAND_TAC "F0" THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN MESON_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_POW THEN
      ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED];
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `subring_generated l (F0:C->bool)`;
                 `s:C->C`] RING_AUTOMORPHISM_OF_ALGEBRAIC_EXTENSION) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o RAND_CONV)
   [GSYM SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_FROM_SUBRING_GENERATED; SUBSET;
               FORALL_IN_IMAGE]);;

let PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR = prove
 (`!p (k:B ring) (l:C ring) h j M n.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring p,k)
                 (h o padic_integer_inclusion p) x}) M /\
        ~(p divides n)
        ==> ?f a. 0 < a /\
                  CARD(ring_carrier
                        (quotient_ring
                          (subring_generated k
                            {x | integral_element (padic_integer_ring p,k)
                                  (h o padic_integer_inclusion p) x}) M)) =
                  p EXP a /\
                  f IN group_carrier
                        (galois_group
                          (k,subfield_generated l
                              (IMAGE j (ring_carrier k) UNION
                               {x | x IN ring_carrier l /\
                                    ring_pow l x n = ring_1 l})) j) /\
                  subgroup_generated
                   (galois_group
                     (k,subfield_generated l
                         (IMAGE j (ring_carrier k) UNION
                          {x | x IN ring_carrier l /\
                               ring_pow l x n = ring_1 l})) j) {f} =
                  galois_group
                   (k,subfield_generated l
                       (IMAGE j (ring_carrier k) UNION
                        {x | x IN ring_carrier l /\
                             ring_pow l x n = ring_1 l})) j /\
                  (!x. x IN ring_carrier l /\ ring_pow l x n = ring_1 l
                       ==> f x = ring_pow l x (p EXP a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:B ring,l:C ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0 /\ ring_char(l:C ring) = 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PADIC_NUMBER_FIELD_CHAR) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THENL
     [EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
      ASM_SMT_TAC[finite_extension; FIELD_EXTENSION_IMP_MONOMORPHISM];
      EXISTS_TAC
       `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
      MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
      ASM_SMT_TAC[finite_extension; FIELD_EXTENSION_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `n:num`]
    ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0) THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `M:B->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_FROBENIUS_AUTOMORPHISM) THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `M:B->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `kz = subfield_generated (l:C ring)
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})` THEN
  ABBREV_TAC
   `q = CARD(ring_carrier
              (quotient_ring
                (subring_generated (k:B ring)
                  {x | integral_element (padic_integer_ring p,k)
                        (h o padic_integer_inclusion p) x}) (M:B->bool)))` THEN
  DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:C->C` (X_CHOOSE_THEN `a:num`
    STRIP_ASSUME_TAC)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:C. x IN ring_carrier l /\ ring_pow l x n = ring_1 l
          ==> x IN ring_carrier kz`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "kz" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier k ==> (j:B->C) x IN ring_carrier kz`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "kz" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ASM SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `fr = \x:C. if x IN ring_carrier kz then (f0:C->C) x else x` THEN
  SUBGOAL_THEN `!x:C. x IN ring_carrier kz ==> (fr:C->C) x = (f0:C->C) x`
  ASSUME_TAC THENL
   [EXPAND_TAC "fr" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(fr:C->C) IN group_carrier(galois_group(k:B ring,kz) (j:B->C))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "fr" THEN REWRITE_TAC[RESTRICT_PERMUTES_EQ] THEN
      FIRST_X_ASSUM(MP_TAC o check
        (fun th -> concl th = `ring_automorphism kz (f0:C->C)`)) THEN
      REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN MESON_TAC[];
      MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN EXISTS_TAC `f0:C->C` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`fr:C->C`; `a:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`galois_group(k:B ring,kz) (j:B->C)`; `fr:C->C`]
    SUBGROUP_GENERATED_ELEMENT_ORDER) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `kz:C ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:C ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_pow l (z:C) n = ring_1 l /\
    !x. x IN ring_carrier l /\ ring_pow l x n = ring_1 l
        ==> ?i. x = ring_pow l z i`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zgen")) THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:C ring`; `z:C`; `n:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x:C. x IN ring_carrier l /\ ring_pow l x n = ring_1 l
            ==> group_pow (galois_group(k:B ring,kz) (j:B->C)) fr m x =
                ring_pow l x ((p EXP a) EXP m)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_0; GALOIS_GROUP; EXP; RING_POW_1; I_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[group_pow; GALOIS_GROUP; o_THM] THEN
    SUBGOAL_THEN
     `ring_pow l (x:C) ((p EXP a) EXP m) IN ring_carrier l /\
      ring_pow l (ring_pow l x ((p EXP a) EXP m)) n = ring_1 l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW] THEN
      ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_POW_MUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXP; MULT_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN X_GEN_TAC `m:num` THEN
  REWRITE_TAC[GALOIS_GROUP] THEN
  TRANS_TAC EQ_TRANS
   `ring_pow l (z:C) ((p EXP a) EXP m) = ring_pow l z 1` THEN
  CONJ_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `z:C`]) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_POW_1];
      DISCH_TAC] THEN
    MATCH_MP_TAC(ISPEC `j:B->C` GALOIS_GROUP_EQ_ON_GENERATORS) THEN
    MAP_EVERY EXISTS_TAC
     [`k:B ring`; `kz:C ring`;
      `{x:C | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}`] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "kz" THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                   ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      EXPAND_TAC "kz" THEN REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT];
      ASM_SIMP_TAC[GROUP_POW];
      MP_TAC(ISPEC `galois_group(k:B ring,kz) (j:B->C)` GROUP_ID) THEN
      REWRITE_TAC[GALOIS_GROUP];
      REWRITE_TAC[IN_ELIM_THM; I_THM] THEN X_GEN_TAC `x:C` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "zgen" (MP_TAC o SPEC `x:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST1_TAC) THEN
      SUBGOAL_THEN
       `ring_pow l (ring_pow l (z:C) i) ((p EXP a) EXP m) =
        ring_pow l (ring_pow l z ((p EXP a) EXP m)) i`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(z:C) IN ring_carrier l` THEN
        SIMP_TAC[RING_POW_POW; MULT_SYM];
        ASM_SIMP_TAC[RING_POW_1]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_EQ_GEN] THEN
  ASM_REWRITE_TAC[GSYM ORDER_DIVIDES]);;

let PADIC_ROOTS_OF_UNITY_UNRAMIFIED = prove
 (`!p (k:B ring) (l:C ring) h j n.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        ~(p divides n)
        ==> ?M1 M2.
              maximal_ideal
               (subring_generated k
                 {x | integral_element (padic_integer_ring p,k)
                       (h o padic_integer_inclusion p) x}) M1 /\
              maximal_ideal
               (subring_generated
                 (subfield_generated l
                   (IMAGE j (ring_carrier k) UNION
                    {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}))
                 {x | integral_element
                       (padic_integer_ring p,
                        subfield_generated l
                         (IMAGE j (ring_carrier k) UNION
                          {x | x IN ring_carrier l /\
                               ring_pow l x n = ring_1 l}))
                       ((j o h) o padic_integer_inclusion p) x}) M2 /\
              (!x. integral_element (padic_integer_ring p,k)
                    (h o padic_integer_inclusion p) x
                   ==> integral_element
                        (padic_integer_ring p,
                         subfield_generated l
                          (IMAGE j (ring_carrier k) UNION
                           {x | x IN ring_carrier l /\
                                ring_pow l x n = ring_1 l}))
                        ((j o h) o padic_integer_inclusion p) (j x)) /\
              ideal_generated
               (subring_generated
                 (subfield_generated l
                   (IMAGE j (ring_carrier k) UNION
                    {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l}))
                 {x | integral_element
                       (padic_integer_ring p,
                        subfield_generated l
                         (IMAGE j (ring_carrier k) UNION
                          {x | x IN ring_carrier l /\
                               ring_pow l x n = ring_1 l}))
                       ((j o h) o padic_integer_inclusion p) x})
               (IMAGE j M1) = M2 /\
              CARD(ring_carrier
                    (quotient_ring
                      (subring_generated
                        (subfield_generated l
                          (IMAGE j (ring_carrier k) UNION
                           {x | x IN ring_carrier l /\
                                ring_pow l x n = ring_1 l}))
                        {x | integral_element
                              (padic_integer_ring p,
                               subfield_generated l
                                (IMAGE j (ring_carrier k) UNION
                                 {x | x IN ring_carrier l /\
                                      ring_pow l x n = ring_1 l}))
                              ((j o h) o padic_integer_inclusion p) x})
                      M2)) =
              CARD(ring_carrier
                    (quotient_ring
                      (subring_generated k
                        {x | integral_element (padic_integer_ring p,k)
                              (h o padic_integer_inclusion p) x}) M1)) EXP
              extension_degree
               (k,subfield_generated l
                   (IMAGE j (ring_carrier k) UNION
                    {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:B ring,l:C ring) j` ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0 /\ ring_char(l:C ring) = 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP PADIC_NUMBER_FIELD_CHAR) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THENL
     [EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->B` THEN
      ASM_MESON_TAC[finite_extension; FIELD_EXTENSION_IMP_MONOMORPHISM];
      EXISTS_TAC
       `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)` THEN
      MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
      ASM_SMT_TAC[finite_extension; FIELD_EXTENSION_IMP_MONOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `n:num`]
    ROOTS_OF_UNITY_GALOIS_EXTENSION_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `kz = subfield_generated (l:C ring)
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(kz:C ring) /\ ring_carrier kz SUBSET ring_carrier l /\
    ring_pow kz = ring_pow l /\ ring_1 kz = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kz" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 RING_POW_SUBFIELD_GENERATED;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                 CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(k:B ring,kz:C ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,k)
     (h:((num->int->bool)#(num->int->bool)->bool)->B) /\
    field_extension(padic_number_field p,kz) ((j:B->C) o h) /\
    finite_extension(padic_number_field p,kz) ((j:B->C) o h) /\
    ring_homomorphism(padic_integer_ring p,kz)
     (((j:B->C) o h) o padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ c /\ (b ==> d) ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[finite_extension];
      ASM_SMT_TAC[finite_extension; FIELD_EXTENSION_TRANS];
      MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                  RING_MONOMORPHISM_FRACTIONATE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `kz:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`; `j:B->C`]
    PADIC_FINITE_EXTENSION_RELATIVE_RAMIFICATION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
   (X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`M1:B->bool`; `M2:C->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `q = CARD(ring_carrier
              (quotient_ring
                (subring_generated (k:B ring)
                  {x | integral_element (padic_integer_ring p,k)
                        ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                         padic_integer_inclusion p) x}) (M1:B->bool)))` THEN
  SUBGOAL_THEN `e = 1` SUBST_ALL_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL; MULT_CLAUSES]] THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `M1:B->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:C ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:C` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow l (z:C) n = ring_1 l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN ring_carrier kz` ASSUME_TAC THENL
   [EXPAND_TAC "kz" THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `kz:C ring`;
                 `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
                 `M2:C->bool`] PADIC_FINITE_EXTENSION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`p:num`; `kz:C ring`;
                 `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`;
                 `M2:C->bool`; `n:num`] PADIC_INTEGRAL_CLOSURE_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `integral_domain
     (subring_generated kz
       {x | integral_element (padic_integer_ring p,kz:C ring)
             (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
              padic_integer_inclusion p) x}) /\
    (z:C) IN ring_carrier
     (subring_generated kz
       {x | integral_element (padic_integer_ring p,kz:C ring)
             (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
              padic_integer_inclusion p) x})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_UNITY THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated kz
      {x | integral_element (padic_integer_ring p,kz:C ring)
            (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
             padic_integer_inclusion p) x}`;
    `M2:C->bool`; `z:C`; `n:num`] ROOT_OF_UNITY_POW_RESIDUE_CARD) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
                  CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(q EXP f == 1) (mod n)` MP_TAC THENL
   [MP_TAC(ISPECL [`l:C ring`; `z:C`; `q EXP f`; `1`] RING_POW_EQ_GEN) THEN
    ASM_SIMP_TAC[RING_POW_1];
    ALL_TAC] THEN
  REWRITE_TAC[ORDER_DIVIDES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check (fun th -> is_eq(concl th) && rhs(concl th) = `order n q`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  SUBGOAL_THEN `~(f = 0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `f = 1 * f`] THEN
  REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC);;

let PADIC_ROOTS_OF_UNITY_ABSOLUTE_VALUE = prove
 (`!p (k:B ring) (l:C ring) h j g n x.
        prime p /\ finite_extension(padic_number_field p,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        nonarchimedean_absolute_value l g /\
        (!x. x IN ring_carrier l
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,l)
                   ((j o h) o padic_integer_inclusion p) x)) /\
        ~(p divides n) /\
        x IN ring_carrier
              (subfield_generated l
                (IMAGE j (ring_carrier k) UNION
                 {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})) /\
        ~(x = ring_0 l)
        ==> ?y. y IN ring_carrier k /\ g x = g(j y)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `kz = subfield_generated (l:C ring)
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,l:C ring) j /\ field k /\ field l /\
    absolute_value l (g:C->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension;
                  nonarchimedean_absolute_value];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(kz:C ring) /\ ring_carrier kz SUBSET ring_carrier l /\
    ring_carrier kz subring_of l /\
    ring_pow kz = ring_pow l /\ ring_0 kz = ring_0 l /\
    subring_generated l (ring_carrier kz) = kz`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kz" THEN UNDISCH_TAC `field(l:C ring)` THEN
    SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
             RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
             CONJUNCT2 SUBFIELD_GENERATED;
             SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
             SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `l:C ring`; `n:num`]
    ROOTS_OF_UNITY_FINITE_NORMAL_EXTENSION) THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`; `l:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `j:B->C`; `n:num`] PADIC_ROOTS_OF_UNITY_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ick = {x | integral_element (padic_integer_ring p,k:B ring)
                ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                 padic_integer_inclusion p) x}` THEN
  POP_ASSUM(LABEL_TAC "ickdef") THEN
  ABBREV_TAC
   `icz = {x | integral_element (padic_integer_ring p,kz:C ring)
                (((j:B->C) o
                  (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
                 padic_integer_inclusion p) x}` THEN
  POP_ASSUM(LABEL_TAC "iczdef") THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
    STRIP_ASSUME_TAC)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:B ring,kz:C ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,padic_number_field p)
     (padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,k)
     (h:((num->int->bool)#(num->int->bool)->bool)->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(padic_number_field p,kz)
     ((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) /\
    field_extension(padic_number_field p,kz) ((j:B->C) o h) /\
    ring_homomorphism(padic_integer_ring p,kz)
     (((j:B->C) o h) o padic_integer_inclusion p) /\
    ring_homomorphism(padic_integer_ring p,l)
     (((j:B->C) o h) o padic_integer_inclusion p) /\
    ring_homomorphism(padic_integer_ring p,k)
     (h o padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `k:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`]
    PADIC_FINITE_EXTENSION_DVR) THEN
  MP_TAC(ISPECL [`p:num`; `kz:C ring`;
                 `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`]
    PADIC_FINITE_EXTENSION_DVR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ick:B->bool) subring_of k /\ (icz:C->bool) subring_of kz`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ick"; "icz"] THEN CONJ_TAC THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated k (ick:B->bool)) = ick /\
    ring_carrier(subring_generated kz (icz:C->bool)) = icz`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?t:B. t IN ick /\ ideal_generated (subring_generated k ick) {t} = M1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN_REWRITE_RULE I [DVR]
     (ASSUME `DVR(subring_generated (k:B ring) ick)`)) THEN
    REWRITE_TAC[PID; principal_ideal] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier k /\ (j:B->C) t IN icz`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:B) IN ick` THEN
    USE_THEN "ickdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "iczdef" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_element]) THEN
      SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (subring_generated kz (icz:C->bool)) {(j:B->C) t} = M2`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ideal_generated (subring_generated kz (icz:C->bool))
                      (IMAGE (j:B->C) M1)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    UNDISCH_THEN
     `ideal_generated (subring_generated k (ick:B->bool)) {t:B} = M1`
     (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`subring_generated k (ick:B->bool)`;
                   `subring_generated kz (icz:C->bool)`; `j:B->C`; `{t:B}`]
      IDEAL_GENERATED_IMAGE_IDEAL_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SING_SUBSET] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
        ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
        ASM_REWRITE_TAC[] THEN USE_THEN "ickdef" (SUBST1_TAC o SYM) THEN
        USE_THEN "iczdef" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IMAGE_CLAUSES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonarchimedean_absolute_value (kz:C ring) g` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:C ring`; `ring_carrier(kz:C ring)`;
                   `ring_carrier(l:C ring)`; `g:C->real`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
           padic_integer_inclusion p)
          (ring_carrier(padic_integer_ring p)) SUBSET ring_carrier kz`
  ASSUME_TAC THENL
   [ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] (ASSUME
     `ring_homomorphism(padic_integer_ring p,kz:C ring)
       (((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
        padic_integer_inclusion p)`)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier kz
        ==> ((g:C->real) x <= &1 <=>
             x IN IMAGE I (ring_carrier(subring_generated kz (icz:C->bool))))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN USE_THEN "iczdef" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `l:C ring`;
      `((j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)) o
       padic_integer_inclusion p`;
      `ring_carrier(kz:C ring)`; `y:C`]
      INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_of_fractions (subring_generated kz (icz:C->bool),kz) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `kz:C ring`;
      `(j:B->C) o (h:((num->int->bool)#(num->int->bool)->bool)->B)`]
      INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS) THEN
    REWRITE_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion] THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated kz (icz:C->bool)`; `kz:C ring`; `I:C->C`;
                 `g:C->real`; `M2:C->bool`; `(j:B->C) t`]
    DVR_ABSOLUTE_VALUE_UNIFORMIZER_ZPOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE I [nonarchimedean_absolute_value] o
      check (fun th ->
        concl th = `nonarchimedean_absolute_value (kz:C ring) g`)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(j:B->C) t IN ring_carrier l /\ ~(j t = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `&0 < (g:C->real)((j:B->C) t)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_0 l:C` o CONJUNCT1 o
      GEN_REWRITE_RULE I [absolute_value]) THEN
    SIMP_TAC[RING_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier l /\ ~(w = ring_0 l)
        ==> (g:C->real)(ring_inv l w) = inv(g w)`
  (LABEL_TAC "ginv") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_FIELD `x * y = &1 ==> y = inv x`) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`w:C`; `ring_inv l w:C`] o
      CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [absolute_value]) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(SPEC
   `dedekind_valuation (subring_generated kz (icz:C->bool),kz) I M2 x`
   INT_IMAGE) THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
  REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THENL
   [EXISTS_TAC `ring_pow k (t:B) m` THEN
    MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `j:B->C`] RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_POW; ABSOLUTE_VALUE_POW;
                                      FIELD_NONTRIVIAL]);
    EXISTS_TAC `ring_inv k (ring_pow k (t:B) m)` THEN
    ASM_SIMP_TAC[RING_INV; RING_POW] THEN
    SUBGOAL_THEN
     `(j:B->C)(ring_inv k (ring_pow k t m)) = ring_inv l (ring_pow l (j t) m)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `j:B->C`]
        FIELD_HOMOMORPHISM_INV) THEN
      MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `j:B->C`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    USE_THEN "ginv" (MP_TAC o SPEC `ring_pow l ((j:B->C) t) m`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_POW;
                                              FIELD_NONTRIVIAL]]]);;
