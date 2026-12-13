(* ========================================================================= *)
(* Supersingular elliptic curves (Silverman, AEC V.3-V.4).                   *)
(*                                                                           *)
(* An elliptic curve E over a finite field F_q of characteristic p is        *)
(* supersingular if p divides its trace a = q + 1 - #E(F_q)                  *)
(* (ec_supersingular). Over any field, ec_ptriv E says that O is the only    *)
(* point P with p P = O.                                                     *)
(* - Supersingularity is invariant under finite extensions, and E is         *)
(*   supersingular iff ec_ptriv holds over an algebraically closed field     *)
(*   containing F_q (EC_SUPERSINGULAR_PTRIV). Over F_p with p >= 5 it        *)
(*   means #E(F_p) = p + 1; in characteristic 2 it means a1 = 0.             *)
(* - The Hasse invariant: for y^2 = g(x) in odd characteristic, the trace    *)
(*   is A^((q - 1)/(p - 1)) in F_q, where A is the coefficient of x^(p-1)    *)
(*   in g^((p-1)/2) (EC_TRACE_HASSE_INVARIANT).                              *)
(* - Deuring's polynomial H_p(T) = sum_(i <= m) C(m,i)^2 T^i with            *)
(*   m = (p - 1)/2: the Hasse invariant of y^2 = x(x - 1)(x - lam) is        *)
(*   (-1)^m H_p(lam), and H_p has m distinct roots, none of them 0 or 1.     *)
(* - The Legendre form: in odd characteristic every curve over an            *)
(*   algebraically closed field is isomorphic to some                        *)
(*   y^2 = x(x - 1)(x - lam), and the number of such lam times #Aut(E)       *)
(*   is 12.                                                                  *)
(* - Over an algebraic closure of F_p, the number of supersingular           *)
(*   j-invariants is p DIV 12 plus 0, 1, 1 or 2 for p == 1, 5, 7, 11         *)
(*   (mod 12), and 1 for p = 2, 3 (SUPERSINGULAR_J_COUNT). The               *)
(*   Eichler-Deuring mass formula: the sum of 1/#Aut(E) over them is         *)
(*   (p - 1)/24 (EICHLER_DEURING_MASS).                                      *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecfrob.ml";;
needs "Elliptic/ecjinv.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_supersing_iface = !the_interface;;
let ellport_supersing_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Supersingularity, p-torsion, the Hasse invariant, the Legendre            *)
(* form and Deuring's polynomial.                                            *)
(* ------------------------------------------------------------------------- *)

(* Over a finite field of characteristic p: p divides the trace of          *)
(* Frobenius a = q + 1 - #E(F_q).                                           *)

let ec_supersingular = new_definition
 `ec_supersingular(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) <=>
        &(ring_char f) divides ec_trace(f,a1,a2,a3,a4,a6)`;;

(* Over any field: O is the only point of E killed by p = char f.           *)

let ec_ptriv = new_definition
 `ec_ptriv(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) <=>
        !P. ec_curve(f,a1,a2,a3,a4,a6) P /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) P (ring_char f) = NONE
            ==> P = NONE`;;

(* The Hasse invariant of y^2 = x^3 + a2 x^2 + a4 x + a6 in odd             *)
(* characteristic p: the coefficient of x^(p-1) in the cubic (ec_cubic of   *)
(* ecgroup.ml, which ignores a1 and a3) to the power (p - 1)/2.             *)

let ec_hasse = new_definition
 `ec_hasse (f:A ring) a2 a4 a6 =
        coeff (ring_char f - 1)
              (ring_pow (poly_ring f (:1))
                        (ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6))
                        ((ring_char f - 1) DIV 2))`;;

(* The Legendre curve y^2 = x (x - 1) (x - lambda).                         *)

let ec_legendre = new_definition
 `ec_legendre (f:A ring) (lam:A) =
        (f,ring_0 f,ring_neg f (ring_add f (ring_1 f) lam),ring_0 f,lam,
         ring_0 f)`;;

(* Deuring's polynomial H_p(T) = sum_(i <= m) C(m,i)^2 T^i, m = (p - 1)/2, *)
(* its value at lambda is poly_eval f (hasse_poly f) lam.                   *)

let hasse_poly = new_definition
 `hasse_poly (f:A ring) =
        ring_sum (poly_ring f (:1)) (0..(ring_char f - 1) DIV 2)
          (\i. ring_mul (poly_ring f (:1))
                 (poly_const f
                    (ring_of_num f (binom((ring_char f - 1) DIV 2,i) EXP 2)))
                 (ring_pow (poly_ring f (:1)) (poly_var f one) i))`;;

(* The supersingular j-invariants over a field k.                           *)

let ec_ssj = new_definition
 `ec_ssj (k:A ring) =
        {j | ?a1 a2 a3 a4 a6.
               a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
               a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
               a6 IN ring_carrier k /\
               ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
               ec_jinv(k,a1,a2,a3,a4,a6) = j /\
               ec_ptriv(k,a1,a2,a3,a4,a6)}`;;

(* ------------------------------------------------------------------------- *)
(* Supersingularity under extension, p-torsion, F_p and                      *)
(* characteristic 2.                                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The trace sequence modulo p, and supersingularity under extension.        *)
(* ------------------------------------------------------------------------- *)

let SSA_TRACE_SEQ_CONG = prove
 (`!p q a:int n.
        p divides q /\ 1 <= n ==> (ec_trace_seq q a n == a pow n) (mod p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. (ec_trace_seq q a (SUC m) == (a:int) pow (SUC m)) (mod p) /\
        (ec_trace_seq q a (SUC(SUC m)) == a pow (SUC(SUC m))) (mod p)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ec_trace_seq; INT_POW; INT_MUL_RID; INT_CONG_REFL] THEN
      UNDISCH_TAC `(p:int) divides q` THEN CONV_TAC INTEGER_RULE;
      FIRST_X_ASSUM(CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[ec_trace_seq] THEN
      ONCE_REWRITE_TAC[CONJUNCT2 INT_POW] THEN
      MATCH_MP_TAC(INTEGER_RULE
       `!p q x y z w:int. p divides q /\ (x == y) (mod p)
                          ==> (w * x - q * z == w * y) (mod p)`) THEN
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPEC `(n:num) - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> SUC(n - 1) = n`]]);;

let SSA_CONG_LEMMA = prove
 (`!p Q s b:int.
        p divides Q /\ (s == b) (mod p) ==> (Q + &1 - s == &1 - b) (mod p)`,
  CONV_TAC INTEGER_RULE);;

let SSA_DIVIDES_LEMMA = prove
 (`!p Q N b:int.
        p divides Q /\ (N == &1 - b) (mod p)
        ==> (p divides (Q + &1 - N) <=> p divides b)`,
  CONV_TAC INTEGER_RULE);;

let SSA_EXTENSION_COUNT_CONG = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 n.
        field f /\ FINITE(ring_carrier f) /\
        field k /\ FINITE(ring_carrier k) /\ ring_monomorphism(f,k) h /\
        CARD(ring_carrier k) = CARD(ring_carrier f) EXP n /\ 1 <= n /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (&(CARD(ec_curve(k,h a1,h a2,h a3,h a4,h a6))) ==
             &1 - ec_trace(f,a1,a2,a3,a4,a6) pow n) (mod &(ring_char f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`] EC_POINT_COUNT_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SSA_CONG_LEMMA THEN CONJ_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_RPOW THEN
    ASM_SIMP_TAC[GSYM num_divides; RING_CHAR_DIVIDES_ORDER] THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC SSA_TRACE_SEQ_CONG THEN
    ASM_SIMP_TAC[GSYM num_divides; RING_CHAR_DIVIDES_ORDER]]);;

let EC_SUPERSINGULAR_EXTENSION = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 n.
        field f /\ FINITE(ring_carrier f) /\
        field k /\ FINITE(ring_carrier k) /\ ring_monomorphism(f,k) h /\
        CARD(ring_carrier k) = CARD(ring_carrier f) EXP n /\ 1 <= n /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (ec_supersingular(k,h a1,h a2,h a3,h a4,h a6) <=>
             ec_supersingular(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_supersingular] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  SUBGOAL_THEN
   `(&(ring_char(k:B ring)):int) divides &(CARD(ring_carrier k))`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM num_divides; RING_CHAR_DIVIDES_ORDER]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`] SSA_EXTENSION_COUNT_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ec_trace] THEN
  TRANS_TAC EQ_TRANS
   `&(ring_char(f:A ring)) divides ec_trace(f,a1,a2,a3,a4,a6) pow n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SSA_DIVIDES_LEMMA THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `int_prime(&(ring_char(f:A ring)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_PRIME; FINITE_FIELD_CARD_CHAR_POW]; ALL_TAC] THEN
  EQ_TAC THENL [ASM_MESON_TAC[INT_PRIME_DIVPOW]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_DIVIDES_RPOW THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Points of prime order: Cauchy and Lagrange on the group of points.        *)
(* ------------------------------------------------------------------------- *)

let SSA_EC_PRIME_DIVIDES_CARD = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ prime p
        ==> (p divides CARD(ec_curve(f,a1,a2,a3,a4,a6)) <=>
             ?P. ec_curve(f,a1,a2,a3,a4,a6) P /\ ~(P = NONE) /\
                 group_pow (ec_group(f,a1,a2,a3,a4,a6)) P p = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_CARD_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. ec_curve(f:A ring,a1,a2,a3,a4,a6) P
        ==> (group_element_order (ec_group(f,a1,a2,a3,a4,a6)) P = p <=>
             ~(P = NONE) /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) P p = NONE)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `P:(A#A)option`;
                   `p:num`] GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `p:num`]
      CAUCHY_GROUP_THEOREM) THEN
    ASM_REWRITE_TAC[IN] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `P:(A#A)option`]
      GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[IN] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The finite subfield of x with x^(q^m) = x in an algebraically closed      *)
(* field, and E over it.                                                     *)
(* ------------------------------------------------------------------------- *)

let SSA_POW_FIXED_EQ = prove
 (`!r u x:A.
        u IN ring_carrier r /\ x IN ring_carrier r
        ==> (ring_add r u (ring_mul r (ring_neg r (ring_1 r)) x) = ring_0 r <=>
             u = x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LNEG; RING_1; RING_MUL_LID; GSYM ring_sub] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0]);;

let SSA_FIXED_FIELD = prove
 (`!k:B ring e s.
        algebraically_closed_field k /\ prime(ring_char k) /\ ~(e = 0) /\
        s = {x | x IN ring_carrier k /\ ring_pow k x (ring_char k EXP e) = x}
        ==> s subring_of k /\ ring_carrier(subring_generated k s) = s /\
            FINITE s /\ CARD s = ring_char k EXP e /\
            field(subring_generated k s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(s:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `\x:B. ring_pow k x (ring_char k EXP e)`]
      SUBRING_OF_FIXPOINTS) THEN
    ASM_SIMP_TAC[RING_ENDOMORPHISM_FROBENIUS_ITERATE];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:B->bool) /\ CARD s = ring_char(k:B ring) EXP e`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `ring_char(k:B ring) EXP e`;
                   `ring_neg k (ring_1 k):B`; `ring_0 k:B`]
      ALGCLOSED_XPOW_LIN_ROOTS) THEN
    SUBGOAL_THEN
     `{x | x IN ring_carrier k /\
           ring_add k (ring_pow k x (ring_char k EXP e))
                      (ring_mul k (ring_neg k (ring_1 k)) x) = ring_0 k} =
      (s:B->bool)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
      ASM_CASES_TAC `(x:B) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SSA_POW_FIXED_EQ THEN ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_1; RING_0; EXP_EQ_0; EXP_EQ_1;
                 PRIME_IMP_NZ] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num k (ring_char k EXP e) = ring_0(k:B ring)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN MATCH_MP_TAC DIVIDES_REXP THEN
      ASM_REWRITE_TAC[DIVIDES_REFL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_ADD_LZERO; RING_NEG; RING_1;
                 RING_NEG_EQ_0; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_IMP_FIELD THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN]);;

let SSA_FROBENIUS_SUBFIELD = prove
 (`!f k (h:A->B) m s.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        1 <= m /\
        s = {x | x IN ring_carrier k /\
                 ring_pow k x (CARD(ring_carrier f) EXP m) = x}
        ==> s subring_of k /\ ring_carrier(subring_generated k s) = s /\
            FINITE s /\ CARD s = CARD(ring_carrier f) EXP m /\
            field(subring_generated k s) /\
            ring_monomorphism(f,subring_generated k s) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `IMAGE (h:A->B) (ring_carrier f) SUBSET s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[FINITE_FIELD_POW_CARD_EXP_ELEMENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(f,subring_generated k s) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_CHAR_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `prime(ring_char(k:B ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `n * m:num`; `s:B->bool`] SSA_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EXP] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[EXP_EXP]);;

let SSA_EC_MAP_ID = prove
 (`!p:(A#A)option. ec_map (\x. x) p = p`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map]);;

let SSA_SUBFIELD_EC = prove
 (`!k (s:B->bool) b1 b2 b3 b4 b6.
        field k /\ s subring_of k /\ field(subring_generated k s) /\
        b1 IN s /\ b2 IN s /\ b3 IN s /\ b4 IN s /\ b6 IN s /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k)
        ==> (!x y. ec_curve(subring_generated k s,b1,b2,b3,b4,b6)
                     (SOME(x,y)) <=>
                   x IN s /\ y IN s /\
                   ec_curve(k,b1,b2,b3,b4,b6) (SOME(x,y))) /\
            ~(ec_disc(subring_generated k s,b1,b2,b3,b4,b6) =
              ring_0(subring_generated k s)) /\
            (!p n. ec_curve(subring_generated k s,b1,b2,b3,b4,b6) p
                   ==> group_pow
                         (ec_group(subring_generated k s,b1,b2,b3,b4,b6))
                         p n =
                       group_pow (ec_group(k,b1,b2,b3,b4,b6)) p n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(subring_generated k (s:B->bool),b1,b2,b3,b4,b6) =
    ec_disc(k,b1,b2,b3,b4,b6)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
                CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                RING_SUB_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(subring_generated k s,b1,b2,b3,b4,b6) =
      ring_0(subring_generated k (s:B->bool)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[ec_curve; CONJUNCT2 SUBRING_GENERATED;
                RING_POW_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x:B) IN s` THEN ASM_CASES_TAC `(y:B) IN s` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier k /\ (y:B) IN ring_carrier k`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (s:B->bool)`; `k:B ring`; `\x:B. x`;
                 `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
    EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  REWRITE_TAC[SSA_EC_MAP_ID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (s:B->bool)`;
                 `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN]);;

let SSA_SUBFIELD_TORSION = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 m.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ 1 <= m
        ==> ((?x y. ec_curve(k,h a1,h a2,h a3,h a4,h a6) (SOME(x,y)) /\
                    group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                              (SOME(x,y)) (ring_char f) = NONE /\
                    ring_pow k x (CARD(ring_carrier f) EXP m) = x /\
                    ring_pow k y (CARD(ring_carrier f) EXP m) = y) <=>
             &(ring_char f) divides &1 - ec_trace(f,a1,a2,a3,a4,a6) pow m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_FIELD_CARD_CHAR_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {x | x IN ring_carrier k /\
             ring_pow k x (CARD(ring_carrier(f:A ring)) EXP m) = (x:B)}` THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `m:num`; `s:B->bool`]
    SSA_FROBENIUS_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN s /\ h a2 IN s /\ h a3 IN s /\ h a4 IN s /\ h a6 IN s`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_carrier(subring_generated k s) = (s:B->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `f:A ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `s:B->bool`; `(h:A->B) a1`; `(h:A->B) a2`;
                 `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`]
    SSA_SUBFIELD_EC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "curve")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pow"))) THEN
  MP_TAC(ISPECL [`subring_generated k (s:B->bool)`; `(h:A->B) a1`;
                 `(h:A->B) a2`; `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`;
                 `ring_char(f:A ring)`] SSA_EC_PRIME_DIVIDES_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "div")] THEN
  MP_TAC(ISPECL [`f:A ring`; `subring_generated k (s:B->bool)`; `h:A->B`;
                 `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `m:num`]
    SSA_EXTENSION_COUNT_CONG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cong")] THEN
  SUBGOAL_THEN
   `!x y:B. ec_curve(subring_generated k s,(h:A->B) a1,h a2,h a3,h a4,h a6)
              (SOME(x,y)) <=>
            ec_curve(k,h a1,h a2,h a3,h a4,h a6) (SOME(x,y)) /\
            ring_pow k x (CARD(ring_carrier(f:A ring)) EXP m) = x /\
            ring_pow k y (CARD(ring_carrier f) EXP m) = y`
  (LABEL_TAC "curve2") THENL
   [REPEAT GEN_TAC THEN USE_THEN "curve" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check
     (can (term_match [] `GSPEC (P:B->bool)`) o lhs o concl)) THEN
    REWRITE_TAC[IN_ELIM_THM; ec_curve] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B.
      ec_curve(subring_generated k s,(h:A->B) a1,h a2,h a3,h a4,h a6)
        (SOME(x,y)) /\
      group_pow (ec_group(subring_generated k s,h a1,h a2,h a3,h a4,h a6))
                (SOME(x,y)) (ring_char(f:A ring)) = NONE <=>
      ec_curve(k,h a1,h a2,h a3,h a4,h a6) (SOME(x,y)) /\
      group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                (SOME(x,y)) (ring_char f) = NONE /\
      ring_pow k x (CARD(ring_carrier f) EXP m) = x /\
      ring_pow k y (CARD(ring_carrier f) EXP m) = y`
  (LABEL_TAC "pt") THENL
   [REPEAT GEN_TAC THEN
    ASM_CASES_TAC
     `ec_curve(subring_generated k s,(h:A->B) a1,h a2,h a3,h a4,h a6)
               (SOME(x,y))` THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "pow" (fun th -> ASM_SIMP_TAC[th]) THEN
      UNDISCH_TAC
       `ec_curve(subring_generated k s,(h:A->B) a1,h a2,h a3,h a4,h a6)
                 (SOME(x,y))` THEN
      USE_THEN "curve2" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
      UNDISCH_TAC
       `~ec_curve(subring_generated k s,(h:A->B) a1,h a2,h a3,h a4,h a6)
                  (SOME(x,y))` THEN
      USE_THEN "curve2" (fun th -> REWRITE_TAC[th]) THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_char(f:A ring) divides
    CARD(ec_curve(subring_generated k s,(h:A->B) a1,h a2,h a3,h a4,h a6))` THEN
  CONJ_TAC THENL
   [REMOVE_THEN "div" SUBST1_TAC THEN
    USE_THEN "pt" (fun th -> REWRITE_TAC[EXISTS_OPTION_THM; option_DISTINCT;
                                         EXISTS_PAIR_THM; th]);
    REWRITE_TAC[num_divides] THEN MATCH_MP_TAC INT_CONG_DIVIDES THEN
    USE_THEN "cong" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Supersingular iff no p-torsion: Fermat for one direction, a finite        *)
(* Frobenius orbit for the other.                                            *)
(* ------------------------------------------------------------------------- *)

let SSA_FERMAT_INT = prove
 (`!p a:int.
        prime p /\ ~(&p divides a) ==> &p divides &1 - a pow (2 * (p - 1))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = num_of_int(abs a)` THEN
  SUBGOAL_THEN `abs(a:int) = &n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:int) pow (2 * (p - 1)) = &((n EXP 2) EXP (p - 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_POW; GSYM INT_OF_NUM_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[GSYM INT_POW2_ABS] THEN ASM_REWRITE_TAC[INT_ABS_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!p x:int. (x == &1) (mod p) ==> p divides &1 - x`) THEN
  REWRITE_TAC[GSYM num_congruent] THEN MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN
  ASM_REWRITE_TAC[COPRIME_LEXP; ARITH_EQ] THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
  UNDISCH_TAC `~((&p:int) divides a)` THEN
  ONCE_REWRITE_TAC[GSYM INT_DIVIDES_RABS] THEN ASM_REWRITE_TAC[num_divides]);;

let SSA_FINITE_ORBIT = prove
 (`!(g:A->A) s x.
        FINITE s /\ (!y. y IN s ==> g y IN s) /\
        (!y z. y IN s /\ z IN s /\ g y = g z ==> y = z) /\ x IN s
        ==> ?n. 1 <= n /\ ITER n g x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n y. y IN s ==> ITER n (g:A->A) y IN s` (LABEL_TAC "in")
  THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n y z. y IN s /\ z IN s /\ ITER n (g:A->A) y = ITER n g z ==> y = z`
  (LABEL_TAC "inj") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m d. ITER m (g:A->A) x = ITER (m + d) g x ==> ITER d g x = x`
  (LABEL_TAC "per") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inj" (MATCH_MP_TAC o SPEC `m:num`) THEN
    ASM_REWRITE_TAC[ITER_ADD] THEN USE_THEN "in" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(!i j. ITER i (g:A->A) x = ITER j g x ==> i = j)`
  MP_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `(:num)` o MATCH_MP
     (BETA_RULE(ISPEC `\n. ITER n (g:A->A) x` INFINITE_IMAGE_INJ))) THEN
    REWRITE_TAC[num_INFINITE; INFINITE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `n:num` THEN USE_THEN "in" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`)) THENL
   [EXISTS_TAC `j - i:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "per" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
    SUBGOAL_THEN `i + (j - i):num = j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    EXISTS_TAC `i - j:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "per" MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
    SUBGOAL_THEN `j + (i - j):num = i` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]]);;

let SSA_ITER_EC_MAP_POW = prove
 (`!r (x:A) y q n.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ITER n (ec_map (\z. ring_pow r z q)) (SOME(x,y)) =
            SOME(ring_pow r x (q EXP n),ring_pow r y (q EXP n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; EXP; ec_map] THEN
  ASM_SIMP_TAC[RING_POW_1; RING_POW_POW] THEN REWRITE_TAC[MULT_SYM]);;

let SSA_FROB_MONO = prove
 (`!f k (h:A->B).
        field f /\ FINITE(ring_carrier f) /\ field k /\
        ring_monomorphism(f,k) h
        ==> ring_monomorphism(k,k) (\x. ring_pow k x (CARD(ring_carrier f)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `1`]
    RING_ENDOMORPHISM_POW_CARD) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; EXP_1] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[ring_endomorphism] o CONJUNCT1) THEN
  ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
               FIELD_IMP_NONTRIVIAL_RING]);;

let SSA_EC_MAP_INJ = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 p q.
        ring_monomorphism(k,k') h /\
        ec_curve(k,a1,a2,a3,a4,a6) p /\ ec_curve(k,a1,a2,a3,a4,a6) q /\
        ec_map h p = ec_map h q
        ==> p = q`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
              option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[]);;

let SSA_PTRIV_IMP_SUPERSINGULAR = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (!P. ec_curve(k,h a1,h a2,h a3,h a4,h a6) P /\
             group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) P
                       (ring_char f) = NONE
             ==> P = NONE)
        ==> &(ring_char f) divides ec_trace(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "pt" o check (is_forall o concl)) THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_FIELD_CARD_CHAR_POW]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `2 * (ring_char(f:A ring) - 1)`]
    SSA_SUBFIELD_TORSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `ring_char(f:A ring)` PRIME_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `b /\ ~a ==> (a <=> b) ==> F`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SSA_FERMAT_INT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[NOT_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    STRIP_TAC THEN REMOVE_THEN "pt" (MP_TAC o SPEC `SOME(x:B,y:B)`) THEN
    ASM_REWRITE_TAC[option_DISTINCT]]);;

let SSA_SUPERSINGULAR_IMP_PTRIV = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6 x y.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        &(ring_char f) divides ec_trace(f,a1,a2,a3,a4,a6) /\
        ec_curve(k,h a1,h a2,h a3,h a4,h a6) (SOME(x,y))
        ==> ~(group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) (SOME(x,y))
                        (ring_char f) = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_FIELD_CARD_CHAR_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier k /\ (y:B) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
    h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\ h a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier f
        ==> ring_pow k ((h:A->B) a) (CARD(ring_carrier f)) = h a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[FINITE_FIELD_POW_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`] SSA_FROB_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. ec_curve(k,(h:A->B) a1,h a2,h a3,h a4,h a6) P
        ==> ec_curve(k,h a1,h a2,h a3,h a4,h a6)
              (ec_map (\z. ring_pow k z (CARD(ring_carrier(f:A ring)))) P)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `k:B ring`;
                   `\z:B. ring_pow k z (CARD(ring_carrier(f:A ring)))`;
                   `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `P:(B#B)option`]
      EC_CURVE_MAP) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P n. ec_curve(k,(h:A->B) a1,h a2,h a3,h a4,h a6) P
          ==> group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                (ec_map (\z. ring_pow k z (CARD(ring_carrier(f:A ring)))) P)
                n =
              ec_map (\z. ring_pow k z (CARD(ring_carrier f)))
                (group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) P n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `k:B ring`;
                   `\z:B. ring_pow k z (CARD(ring_carrier(f:A ring)))`;
                   `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`]
      EC_MAP_GROUP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[IN] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_map (\z:B. ring_pow k z (CARD(ring_carrier(f:A ring))))`;
    `{P | ec_curve(k,(h:A->B) a1,h a2,h a3,h a4,h a6) P /\
          group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) P
                    (ring_char(f:A ring)) = NONE}`;
    `SOME(x:B,y:B)`] SSA_FINITE_ORBIT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`;
                     `(h:A->B) a3`; `(h:A->B) a4`; `(h:A->B) a6`;
                     `ring_char(f:A ring)`] EC_TORSION_CARD_LE) THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ];
      X_GEN_TAC `P:(B#B)option` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ec_map];
      MAP_EVERY X_GEN_TAC [`P:(B#B)option`; `Q:(B#B)option`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:B ring`; `k:B ring`;
        `\z:B. ring_pow k z (CARD(ring_carrier(f:A ring)))`;
        `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
        `(h:A->B) a4`; `(h:A->B) a6`; `P:(B#B)option`; `Q:(B#B)option`]
       SSA_EC_MAP_INJ) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `x:B`; `y:B`; `CARD(ring_carrier(f:A ring))`;
                 `N:num`] SSA_ITER_EC_MAP_POW) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `N:num`] SSA_SUBFIELD_TORSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ ~b ==> (a <=> b) ==> F`) THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`x:B`; `y:B`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(&(ring_char(f:A ring)):int) divides &1` MP_TAC THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!p b:int. p divides &1 - b /\ p divides b ==> p divides &1`) THEN
    EXISTS_TAC `ec_trace(f:A ring,a1,a2,a3,a4,a6) pow N` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_DIVIDES_RPOW THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `1 <= N` THEN ARITH_TAC;
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1]]);;

let EC_SUPERSINGULAR_PTRIV = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (ec_ptriv(k,h a1,h a2,h a3,h a4,h a6) <=>
             ec_supersingular(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[ec_ptriv; ec_supersingular] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] SSA_PTRIV_IMP_SUPERSINGULAR) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `x:B`; `y:B`]
      SSA_SUPERSINGULAR_IMP_PTRIV) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Over a prime field with p >= 5: p | a and a^2 <= 4p force a = 0.          *)
(* ------------------------------------------------------------------------- *)

let EC_SUPERSINGULAR_CARD_PRIME = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        CARD(ring_carrier f) = ring_char f /\ 5 <= ring_char f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (ec_supersingular(f,a1,a2,a3,a4,a6) <=>
             CARD(ec_curve(f,a1,a2,a3,a4,a6)) = ring_char f + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_TRACE_HASSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[ec_supersingular] THEN
  SUBGOAL_THEN
   `CARD(ec_curve(f:A ring,a1,a2,a3,a4,a6)) = ring_char f + 1 <=>
    ec_trace(f,a1,a2,a3,a4,a6) = &0`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ec_trace; GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[INT_DIVIDES_0]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  REWRITE_TAC[INT_LE_SQUARE_ABS] THEN
  SUBGOAL_THEN `&5 <= (&(ring_char(f:A ring)):int)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&5 * &(ring_char(f:A ring)) <= (&(ring_char f):int) pow 2`
  MP_TAC THENL
   [REWRITE_TAC[INT_POW_2] THEN MATCH_MP_TAC INT_LE_RMUL THEN
    ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  UNDISCH_TAC `&5 <= (&(ring_char(f:A ring)):int)` THEN
  UNDISCH_TAC
   `ec_trace(f:A ring,a1,a2,a3,a4,a6) pow 2 <= &4 * &(ring_char f)` THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 2: a point of order 2 exists iff a1 <> 0.                  *)
(* ------------------------------------------------------------------------- *)

let SSA_CHAR2_DOUBLE = prove
 (`!f y:A.
        ring_char f = 2 /\ y IN ring_carrier f ==> ring_add f y y = ring_0 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_add f y y = ring_mul f (ring_of_num f 2) (y:A)`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num f 2:A = ring_0 f` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL];
    ASM_SIMP_TAC[RING_MUL_LZERO]]);;

let SSA_CHAR2_ADD_SELF = prove
 (`!f y w:A.
        ring_char f = 2 /\ y IN ring_carrier f /\ w IN ring_carrier f
        ==> ring_add f y (ring_add f y w) = w`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_ASSOC; SSA_CHAR2_DOUBLE] THEN
  ASM_SIMP_TAC[RING_ADD_LZERO]);;

let SSA_CHAR2_DISC = prove
 (`!f a2 a4 a6:A.
        ring_char f = 2 /\
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_disc(f,ring_0 f,a2,ring_0 f,a4,a6) = ring_0 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2:A = ring_0 f` MP_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let SSA_CURVE_LINE_LEMMA = prove
 (`!f a1 a3 x y c:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\ c IN ring_carrier f /\
        ring_add f (ring_mul f a1 x) a3 = ring_0 f
        ==> ring_add f c
             (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
            c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y) =
    ring_mul f (ring_add f (ring_mul f a1 x) a3) (y:A)`
  SUBST1_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO]]);;

let SSA_CHAR2_ORDER2 = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ring_char f = 2 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ((?P. ec_curve(f,a1,a2,a3,a4,a6) P /\ ~(P = NONE) /\
                  group_pow (ec_group(f,a1,a2,a3,a4,a6)) P 2 = NONE) <=>
             (?x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                    ring_add f (ring_mul f a1 x) a3 = ring_0 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y:A. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
            ==> (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) 2 =
                 NONE <=>
                 ring_add f (ring_mul f a1 x) a3 = ring_0 f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`]
      GROUP_POW_2) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EC_ADD_EQ_NONE] THEN
    MATCH_MP_TAC(MESON[] `!x y z:A. x = y ==> (x = z <=> y = z)`) THEN
    MATCH_MP_TAC SSA_CHAR2_ADD_SELF THEN ASM_REWRITE_TAC[] THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_OPTION_THM; option_DISTINCT; EXISTS_PAIR_THM] THEN
  FIRST_X_ASSUM(fun th -> MESON_TAC[th]));;

let EC_SUPERSINGULAR_CHAR2 = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\ ring_char f = 2 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (ec_supersingular(f,a1,a2,a3,a4,a6) <=> a1 = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) divides &(CARD(ring_carrier(f:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:A ring` RING_CHAR_DIVIDES_ORDER) THEN
    ASM_REWRITE_TAC[num_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&2:int) divides &1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_supersingular; ec_trace; INT_2_DIVIDES_SUB;
                  INT_2_DIVIDES_ADD] THEN
  REWRITE_TAC[GSYM num_divides] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `2`]
    SSA_EC_PRIME_DIVIDES_CARD) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    SSA_CHAR2_ORDER2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `a1:A = ring_0 f` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check ((=) `a1:A = ring_0 f` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
    UNDISCH_TAC
     `ring_add f (ring_mul f (ring_0 f) x) a3 = ring_0(f:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ec_disc(f,ring_0 f,a2,ring_0 f,a4,a6) = ring_0(f:A ring))` THEN
    ASM_SIMP_TAC[SSA_CHAR2_DISC];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_IMP_PERFECT) THEN
  ASM_REWRITE_TAC[perfect_field; ARITH_EQ] THEN
  ABBREV_TAC `x0 = ring_div f a3 (a1:A)` THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add f (ring_mul f a1 x0) a3 = ring_0 (f:A ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN ASM_SIMP_TAC[FIELD_DIV_LMUL; SSA_CHAR2_DOUBLE];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_add f (ring_pow f x0 3)
          (ring_add f (ring_mul f a2 (ring_pow f x0 2))
                      (ring_add f (ring_mul f a4 x0) a6)):A` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  MATCH_MP_TAC SSA_CURVE_LINE_LEMMA THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphic curves: changes of variables commute with powers of all        *)
(* points on the curve, singular ones included.                              *)
(* ------------------------------------------------------------------------- *)

let SSA_EC_COV_GROUP_POW = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t (p:(A#A)option) n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_covs f /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6) /\
        ec_curve(f,a1,a2,a3,a4,a6) p
        ==> ec_curve(f,b1,b2,b3,b4,b6) (ec_cov_point f (u,r,s,t) p) /\
            ec_cov_point f (u,r,s,t)
              (group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n) =
            group_pow (ec_group(f,b1,b2,b3,b4,b6))
              (ec_cov_point f (u,r,s,t) p) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
    b4 IN ring_carrier f /\ (b6:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_COEFFS) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`; `p:(A#A)option`]
      EC_COV_CURVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ec_curve(f,a1,a2,a3,a4,a6)
          (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (p:(A#A)option) n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ec_curve] THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow; ec_cov_point] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `p:(A#A)option`;
                 `group_pow (ec_group(f,a1,a2,a3,a4,a6)) (p:(A#A)option) n`]
    EC_COV_ADD) THEN
  ASM_REWRITE_TAC[]);;

let SSA_PTRIV_COV = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6) /\
        ec_ptriv(f,b1,b2,b3,b4,b6)
        ==> ec_ptriv(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_isomorphic; ec_ptriv] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "b" o check (is_forall o concl)) THEN
  X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`; `p:(A#A)option`;
                 `ring_char(f:A ring)`] SSA_EC_COV_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  REMOVE_THEN "b"
   (MP_TAC o SPEC `ec_cov_point f (u,r,s,t) (p:(A#A)option)`) THEN
  ASM_REWRITE_TAC[ec_cov_point] THEN
  SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point] THEN
  REWRITE_TAC[option_DISTINCT]);;

let EC_PTRIV_ISOMORPHIC = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6)
        ==> (ec_ptriv(f,b1,b2,b3,b4,b6) <=> ec_ptriv(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC SSA_PTRIV_COV THEN
    MAP_EVERY EXISTS_TAC [`b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC SSA_PTRIV_COV THEN
    MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_ISOMORPHIC_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_ISOMORPHIC_SYM THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The trace as a power of the Hasse invariant.                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finite fields of odd characteristic: basic counting facts.                *)
(* ------------------------------------------------------------------------- *)

let SSB_RING_OF_NUM_NSUM = prove
 (`!(r:A ring) (n:K->num) s.
        FINITE s
        ==> ring_of_num r (nsum s n) = ring_sum r s (\x. ring_of_num r (n x))`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NSUM_CLAUSES; RING_SUM_CLAUSES; RING_OF_NUM_0; RING_OF_NUM_ADD;
           RING_OF_NUM]);;

let SSB_CARD_CHAR_0 = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> ring_of_num f (CARD(ring_carrier f)) = ring_0 f`,
  SIMP_TAC[RING_OF_NUM_EQ_0; RING_CHAR_DIVIDES_ORDER]);;

let SSB_CHAR_ODD = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2)
        ==> prime(ring_char f) /\ ?m. ring_char f = 2 * m + 1 /\ ~(m = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_CHAR_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_ODD) THEN
  ASM_REWRITE_TAC[ODD_EXISTS; ADD1] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `prime(ring_char(f:A ring))` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[PRIME_1]);;

let SSB_CARD_ODD = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2)
        ==> ?h. CARD(ring_carrier f) = 2 * h + 1 /\ ~(h = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_CHAR_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ODD(CARD(ring_carrier(f:A ring))) /\
                ~(CARD(ring_carrier(f:A ring)) = 1)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[ODD_EXP; EXP_EQ_1] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[PRIME_1];
    POP_ASSUM_LIST(K ALL_TAC)] THEN
  REWRITE_TAC[ODD_EXISTS; ADD1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `h:num`) ASSUME_TAC) THEN
  EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `h = 0` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A primitive element of a finite field, and the power sums                 *)
(* sum_x x^d, which are -1 if 0 < d and (q - 1) | d, else 0.                 *)
(* ------------------------------------------------------------------------- *)

let SSB_PRIMITIVE = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> ?g. g IN ring_carrier f /\ ~(g = ring_0 f) /\
                (!n. ring_pow f g n = ring_1 f <=>
                     (CARD(ring_carrier f) - 1) divides n) /\
                (!x. x IN ring_carrier f /\ ~(x = ring_0 f)
                     ==> ?k. ring_pow f g k = x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_PRIMITIVE_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:A` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_EQ_1] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_GE_2) THEN
  UNDISCH_TAC
   `ring_order f (ring_0 f) = CARD(ring_carrier(f:A ring)) - 1` THEN
  ASM_SIMP_TAC[RING_ORDER_0; FIELD_IMP_NONTRIVIAL_RING] THEN ARITH_TAC);;

let SSB_POWER_SUM = prove
 (`!(f:A ring) d.
        field f /\ FINITE(ring_carrier f)
        ==> ring_sum f (ring_carrier f) (\x. ring_pow f x d) =
            if ~(d = 0) /\ (CARD(ring_carrier f) - 1) divides d
            then ring_neg f (ring_1 f) else ring_0 f`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[RING_POW_0; RING_SUM_CONST; RING_1; SSB_CARD_CHAR_0;
                 RING_MUL_LZERO];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum f (ring_carrier f)
        (\x:A. ring_sub f (ring_1 f)
                 (if x = ring_0 f then ring_1 f else ring_0 f))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_POW_ZERO; RING_SUB_REFL; RING_1; RING_SUB_RZERO] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST1_TAC o
        REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[RING_POW_MUL; FINITE_FIELD_POW_CARD_1; RING_POW_ONE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. (if x = ring_0 f then ring_1 f else ring_0 f) IN ring_carrier f`
    ASSUME_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_SUB; RING_1; RING_SUM_CONST; SSB_CARD_CHAR_0;
                 RING_MUL_LZERO; RING_SUM_DELTA; RING_0; RING_SUB_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` SSB_PRIMITIVE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_sum f (ring_carrier f) (\x:A. ring_pow f (ring_mul f g x) d) =
    ring_sum f (ring_carrier f) (\x:A. ring_pow f x d)`
  MP_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC `\x:A. ring_mul f g x` THEN
    EXISTS_TAC `\y:A. ring_mul f (ring_inv f g) y` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_ASSOC; FIELD_MUL_LINV;
                 FIELD_MUL_RINV; RING_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_SUM_LMUL; RING_POW] THEN
  MP_TAC(ISPECL [`f:A ring`;
                 `ring_sum f (ring_carrier f) (\x:A. ring_pow f x d)`;
                 `ring_pow f (g:A) d`; `ring_1 f:A`]
         INTEGRAL_DOMAIN_MUL_RCANCEL_EQ) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUM; RING_POW; RING_1;
               RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Euler's criterion in F_q, and the number of square roots of t,            *)
(* which is 1 + t^((q-1)/2) in F_q.                                          *)
(* ------------------------------------------------------------------------- *)

let SSB_CARD_HALF = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2)
        ==> 2 * ((CARD(ring_carrier f) - 1) DIV 2) =
            CARD(ring_carrier f) - 1 /\
            ~((CARD(ring_carrier f) - 1) DIV 2 = 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `f:A ring` SSB_CARD_ODD) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `(2 * h + 1) - 1 = 2 * h`] THEN
  ASM_SIMP_TAC[DIV_MULT; ARITH_EQ]);;

let SSB_SQRT_ONE = prove
 (`!r z:A.
        integral_domain r /\ z IN ring_carrier r /\
        ring_pow r z 2 = ring_1 r /\ ~(z = ring_1 r)
        ==> z = ring_neg r (ring_1 r)`,
  INTEGRAL_DOMAIN_TAC);;

let SSB_EULER = prove
 (`!f t:A.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        t IN ring_carrier f /\ ~(t = ring_0 f) /\
        (!y. y IN ring_carrier f ==> ~(ring_pow f y 2 = t))
        ==> ring_pow f t ((CARD(ring_carrier f) - 1) DIV 2) =
            ring_neg f (ring_1 f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` SSB_CARD_HALF) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h = (CARD(ring_carrier(f:A ring)) - 1) DIV 2` THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` SSB_PRIMITIVE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC SSB_SQRT_ONE THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_FIELD_POW_CARD_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (SUBST_ALL_TAC o SYM)) THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN
  UNDISCH_TAC `2 * h = CARD(ring_carrier(f:A ring)) - 1` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISJ_CASES_TAC(SPEC `k:num` EVEN_OR_ODD) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
      REWRITE_RULE[EVEN_EXISTS]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_pow f (g:A) j`) THEN
    ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
    REWRITE_RULE[ODD_EXISTS; ADD1]) THEN
  REWRITE_TAC[ARITH_RULE `(2 * j + 1) * h = (2 * h) * j + h`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NUMBER_RULE
   `!d j h:num. d divides d * j + h ==> d divides h`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let SSB_RING_OF_NUM_2 = prove
 (`!r:A ring. ring_of_num r 2 = ring_add r (ring_1 r) (ring_1 r)`,
  REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1]);;

let SSB_SQRT_COUNT = prove
 (`!f t:A.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        t IN ring_carrier f
        ==> ring_of_num f
             (CARD {y | y IN ring_carrier f /\ ring_pow f y 2 = t}) =
            ring_add f (ring_1 f)
                     (ring_pow f t ((CARD(ring_carrier f) - 1) DIV 2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPEC `f:A ring` SSB_CARD_HALF) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h = (CARD(ring_carrier(f:A ring)) - 1) DIV 2` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `t:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `{y | y IN ring_carrier f /\ ring_pow f y 2 = ring_0 f} =
                  {ring_0 f:A}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `y:A` THEN EQ_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RING_0; RING_POW_ZERO; ARITH_EQ] THEN
      UNDISCH_TAC `ring_pow f y 2 = ring_0 (f:A ring)` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
      ASM_REWRITE_TAC[CARD_SING; RING_OF_NUM_1; RING_POW_ZERO] THEN
      SIMP_TAC[RING_ADD_RZERO; RING_1]];
    ALL_TAC] THEN
  ASM_CASES_TAC `?y0:A. y0 IN ring_carrier f /\ ring_pow f y0 2 = t` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `~(y0:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(ring_pow f (ring_0 f) 2 = ring_0 (f:A ring))` THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(y0:A = ring_neg f y0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPEC `f:A ring` FIELD_TWO_NZ) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul f (ring_of_num f 2) y0 = ring_0 (f:A ring)`
      MP_TAC THENL
       [UNDISCH_TAC `(y0:A) = ring_neg f y0` THEN
        UNDISCH_TAC `(y0:A) IN ring_carrier f` THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{y | y IN ring_carrier f /\ ring_pow f y 2 = ring_pow f y0 2} =
      {y0:A, ring_neg f y0}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      X_GEN_TAC `y:A` THEN EQ_TAC THENL
       [STRIP_TAC THEN MP_TAC(ISPECL [`f:A ring`; `y:A`; `y0:A`]
          (INTEGRAL_DOMAIN_RULE
            `!r y y0:A. integral_domain r /\ y IN ring_carrier r /\
                        y0 IN ring_carrier r
                        ==> (ring_pow r y 2 = ring_pow r y0 2 <=>
                             y = y0 \/ y = ring_neg r y0)`)) THEN
        ASM_SIMP_TAC[];
        STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_POW_NEG; ARITH_EVEN]];
      ALL_TAC] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[SSB_RING_OF_NUM_2] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RING_POW_POW] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_FIELD_POW_CARD_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{y | y IN ring_carrier f /\ ring_pow f y 2 = t} = {}:A->bool`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CARD_CLAUSES; RING_OF_NUM_0] THEN
  MP_TAC(ISPECL [`f:A ring`; `t:A`] SSB_EULER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_ADD_RNEG; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The trace of y^2 = g(x) is minus sum_x g(x)^((q-1)/2), and a sum of       *)
(* polynomial values over F_q is minus the coefficient of x^(q-1) when the   *)
(* degree is below 2(q - 1).                                                 *)
(* ------------------------------------------------------------------------- *)

let SSB_TRACE_SUM = prove
 (`!f a2 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_of_int f (ec_trace(f,ring_0 f,a2,ring_0 f,a4,a6)) =
            ring_neg f
             (ring_sum f (ring_carrier f)
               (\x. ring_pow f
                     (ring_add f (ring_pow f x 3)
                       (ring_add f (ring_mul f a2 (ring_pow f x 2))
                                   (ring_add f (ring_mul f a4 x) a6)))
                     ((CARD(ring_carrier f) - 1) DIV 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `ring_0 f:A`; `a4:A`;
                 `a6:A`] EC_CARD_FIBRES) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier f
          ==> {y | y IN ring_carrier f /\
                   ring_add f (ring_pow f y 2)
                    (ring_mul f (ring_add f (ring_mul f (ring_0 f) x)
                                            (ring_0 f)) y) =
                   ring_add f (ring_pow f x 3)
                    (ring_add f (ring_mul f a2 (ring_pow f x 2))
                                (ring_add f (ring_mul f a4 x) a6))} =
              {y | y IN ring_carrier f /\
                   ring_pow f y 2 =
                   ring_add f (ring_pow f x 3)
                    (ring_add f (ring_mul f a2 (ring_pow f x 2))
                                (ring_add f (ring_mul f a4 x) a6))}`
  (fun th -> SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `y:A` THEN ASM_CASES_TAC `(y:A) IN ring_carrier f` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW; RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[ec_trace] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD;
              INT_ARITH `a + &1 - (b + &1):int = a - b`] THEN
  REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_OF_NUM] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier f
          ==> ring_add f (ring_pow f x 3)
               (ring_add f (ring_mul f a2 (ring_pow f x 2))
                           (ring_add f (ring_mul f a4 x) a6)) IN
              ring_carrier f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SSB_CARD_CHAR_0; SSB_RING_OF_NUM_NSUM; SSB_SQRT_COUNT;
               RING_ADD; RING_POW; RING_MUL] THEN
  ASM_SIMP_TAC[RING_SUM_ADD; RING_1; RING_POW; RING_ADD; RING_MUL;
               RING_SUM_CONST; SSB_CARD_CHAR_0; RING_MUL_LZERO;
               RING_ADD_LZERO; RING_SUM; RING_SUB_LZERO]);;

let SSB_DIVIDES_SMALL = prove
 (`!m d n. m divides d /\ ~(d = 0) /\ d <= n /\ n < 2 * m ==> d = m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `k = 1` (fun th -> REWRITE_TAC[th; MULT_CLAUSES]) THEN
  ASM_CASES_TAC `k = 0` THENL
   [UNDISCH_TAC `~(m * k = 0)` THEN ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  ASM_CASES_TAC `k = 1` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `m * 2 <= m * k` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let SSB_SUM_POLY = prove
 (`!f (p:(1->num)->A) n.
        field f /\ FINITE(ring_carrier f) /\
        p IN ring_carrier(poly_ring f (:1)) /\
        poly_deg f p <= n /\ n < 2 * (CARD(ring_carrier f) - 1)
        ==> ring_sum f (ring_carrier f) (\x. poly_eval f p x) =
            ring_neg f (coeff (CARD(ring_carrier f) - 1) p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial f (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_POLY_RING_UNIV]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (ring_carrier f)
     (\x:A. ring_sum f (0..n)
             (\d. ring_mul f (coeff d p) (ring_pow f x d)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[POLY_EVAL_COEFF]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; COEFF_IN_CARRIER_ALT] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; COEFF_IN_CARRIER_ALT; RING_POW] THEN
  ASM_SIMP_TAC[SSB_POWER_SUM] THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_GE_2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (0..n)
     (\d. if d = CARD(ring_carrier f) - 1
          then ring_neg f (coeff (CARD(ring_carrier f) - 1) (p:(1->num)->A))
          else ring_0 f)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_CASES_TAC `d = CARD(ring_carrier(f:A ring)) - 1` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[DIVIDES_REFL; ARITH_RULE `2 <= n ==> ~(n - 1 = 0)`;
                   RING_MUL_RNEG; RING_MUL_RID; COEFF_IN_CARRIER_ALT; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(~(d = 0) /\ (CARD(ring_carrier(f:A ring)) - 1) divides d)`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO; COEFF_IN_CARRIER_ALT]) THEN
    STRIP_TAC THEN UNDISCH_TAC `~(d = CARD(ring_carrier(f:A ring)) - 1)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SSB_DIVIDES_SMALL THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[RING_NEG; COEFF_IN_CARRIER_ALT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `coeff (CARD(ring_carrier f) - 1) (p:(1->num)->A) = ring_0 f`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COEFF_GT_DEG THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[RING_NEG_0]]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius on polynomials in characteristic p: the coefficients            *)
(* of a^p and of a^p b, for deg b <= 2p - 2.                                 *)
(* ------------------------------------------------------------------------- *)

let SSB_COEFF_MONOMIAL_POW = prove
 (`!f (a:A) i n d.
        a IN ring_carrier f
        ==> coeff d (ring_pow (poly_ring f (:1))
                      (ring_mul (poly_ring f (:1)) (poly_const f a)
                        (ring_pow (poly_ring f (:1)) (poly_var f one) i)) n) =
            if d = i * n then ring_pow f a n else ring_0 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring f (:1))
      (ring_mul (poly_ring f (:1)) (poly_const f a)
        (ring_pow (poly_ring f (:1)) (poly_var f one) i)) n =
    ring_mul (poly_ring f (:1)) (poly_const f (ring_pow f (a:A) n))
      (ring_pow (poly_ring f (:1)) (poly_var f one) (i * n))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; POLY_CONST; RING_POW; POLY_VAR_UNIV;
                 RING_POW_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
     (MATCH_MP RING_HOMOMORPHISM_POW
       (ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[COEFF_POLY_LMUL; RING_POW; RING_POWERSERIES_POW;
               RING_POWERSERIES_VAR; COEFF_POLY_VARPOW] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_POW]);;

let SSB_RING_SUM_DELTA = prove
 (`!r s (j:K) (g:K->A).
        ring_sum r s (\i. if i = j then g i else ring_0 r) =
        if j IN s /\ g j IN ring_carrier r then g j else ring_0 r`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS `ring_sum r s (\i:K. if i = j then (g:K->A) j
                                          else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_SUM_DELTA]]);;

let SSB_MULT_EQ_CANCEL = prove
 (`!c i j. ~(c = 0) ==> (c * j = i * c <=> i = j)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [MULT_SYM] THEN
  ASM_REWRITE_TAC[EQ_MULT_RCANCEL] THEN MESON_TAC[]);;

let SSB_COEFF_FROB = prove
 (`!f (p:(1->num)->A) d.
        prime(ring_char f) /\ p IN ring_carrier(poly_ring f (:1))
        ==> coeff d (ring_pow (poly_ring f (:1)) p (ring_char f)) =
            if ring_char f divides d
            then ring_pow f (coeff (d DIV ring_char f) p) (ring_char f)
            else ring_0 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial f (p:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_POLY_RING_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`] POLY_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
  MP_TAC(ISPEC `poly_ring (f:A ring) (:1)` RING_ENDOMORPHISM_FROBENIUS) THEN
  ASM_REWRITE_TAC[RING_CHAR_POLY_RING; ring_endomorphism] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`\i. ring_mul (poly_ring f (:1)) (poly_const f (coeff i (p:(1->num)->A)))
              (ring_pow (poly_ring f (:1)) (poly_var f one) i)`;
    `0..poly_deg f (p:(1->num)->A)`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  REWRITE_TAC[FINITE_NUMSEG; o_DEF] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[POLY_CONST; RING_POW; POLY_VAR_UNIV; COEFF_IN_CARRIER_ALT];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; GSYM IN_POLY_RING_UNIV] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POW THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[POLY_CONST; RING_POW; POLY_VAR_UNIV; COEFF_IN_CARRIER_ALT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[SSB_COEFF_MONOMIAL_POW; COEFF_IN_CARRIER_ALT] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o
      REWRITE_RULE[divides]) THEN
    ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ; SSB_MULT_EQ_CANCEL] THEN
    REWRITE_TAC[SSB_RING_SUM_DELTA; IN_NUMSEG; LE_0] THEN
    ASM_SIMP_TAC[RING_POW; COEFF_IN_CARRIER_ALT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coeff j (p:(1->num)->A) = ring_0 f` SUBST1_TAC THENL
     [MATCH_MP_TAC COEFF_GT_DEG THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[RING_POW_ZERO; PRIME_IMP_NZ]];
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(ring_char (f:A ring) divides d)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[divides] THEN MESON_TAC[MULT_SYM]]);;

let SSB_DIGIT_ARITH = prove
 (`!c u j. ~(c = 0) /\ c * j <= c * u + (c - 1) /\ ~(j = u)
           ==> 2 * c - 2 < (c * u + (c - 1)) - c * j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(j:num) < u` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `c * (u + 1) <= c * (j:num)` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC];
    SUBGOAL_THEN `c * (j + 1) <= c * (u:num)` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
      REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC]]);;

let SSB_COEFF_FROB_MUL = prove
 (`!f (a:(1->num)->A) b u.
        prime(ring_char f) /\
        a IN ring_carrier(poly_ring f (:1)) /\
        b IN ring_carrier(poly_ring f (:1)) /\
        poly_deg f b <= 2 * ring_char f - 2
        ==> coeff (ring_char f * u + (ring_char f - 1))
             (ring_mul (poly_ring f (:1))
               (ring_pow (poly_ring f (:1)) a (ring_char f)) b) =
            ring_mul f (ring_pow f (coeff u a) (ring_char f))
                       (coeff (ring_char f - 1) b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial f (a:(1->num)->A) /\
                ring_polynomial f (b:(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_POLY_RING_UNIV]; ALL_TAC] THEN
  REWRITE_TAC[el 6 (CONJUNCTS POLY_RING_CLAUSES); COEFF_POLY_MUL] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (0..ring_char f * u + (ring_char f - 1))
     (\i. if i = ring_char f * u
          then ring_mul f (ring_pow f (coeff u (a:(1->num)->A)) (ring_char f))
                          (coeff (ring_char f - 1) b)
          else ring_0 f)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[SSB_COEFF_FROB] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ; EQ_MULT_LCANCEL] THEN
      ASM_CASES_TAC `j:num = u` THEN ASM_REWRITE_TAC[] THENL
       [AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `coeff ((ring_char f * u + (ring_char f - 1)) - ring_char f * j)
              (b:(1->num)->A) = ring_0 f`
      SUBST1_TAC THENL
       [MATCH_MP_TAC COEFF_GT_DEG THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LET_TRANS THEN
        EXISTS_TAC `2 * ring_char(f:A ring) - 2` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SSB_DIGIT_ARITH THEN
        ASM_SIMP_TAC[PRIME_IMP_NZ];
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; COEFF_IN_CARRIER_ALT]];
      SUBGOAL_THEN `~(i = ring_char(f:A ring) * u)`
      (fun th -> REWRITE_TAC[th]) THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(ring_char f divides ring_char (f:A ring) * u)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
        REWRITE_TAC[DIVIDES_REFL];
        ASM_SIMP_TAC[RING_MUL_LZERO; COEFF_IN_CARRIER_ALT]]];
    REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0; LE_ADD] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; COEFF_IN_CARRIER_ALT]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient of x^(q-1) in g^((q-1)/2) is A^(1 + p + ... + p^(r-1)),   *)
(* where A is the coefficient of x^(p-1) in g^((p-1)/2) (AEC V.4.1(a)).      *)
(* ------------------------------------------------------------------------- *)

let SSB_ITER_ARITH = prove
 (`!m e. (2 * m + 1) * (2 * m * e + 1) =
         2 * m * ((2 * m + 1) * e + 1) + 1 /\
         (2 * m + 1) * (2 * m * e + 1) - 1 =
         (2 * m + 1) * ((2 * m * e + 1) - 1) + ((2 * m + 1) - 1) /\
         m * ((2 * m + 1) * e + 1) = (m * e) * (2 * m + 1) + m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ADD_SUB] THEN ARITH_TAC);;

let SSB_COEFF_POW_ITER = prove
 (`!f (g:(1->num)->A) p m.
        prime p /\ ring_char f = p /\ 2 * m + 1 = p /\
        g IN ring_carrier(poly_ring f (:1)) /\ poly_deg f g <= 3
        ==> !n. ?e. p EXP (n + 1) = 2 * m * e + 1 /\
                    coeff (p EXP (n + 1) - 1)
                          (ring_pow (poly_ring f (:1)) g (m * e)) =
                    ring_pow f (coeff (p - 1)
                                 (ring_pow (poly_ring f (:1)) g m)) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_polynomial f (g:(1->num)->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_POLY_RING_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f (ring_pow (poly_ring f (:1)) (g:(1->num)->A) m) <= 2 * p - 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `m * poly_deg f (g:(1->num)->A)` THEN
    ASM_SIMP_TAC[POLY_DEG_POW_LE] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `m * 3` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring f (:1)) (g:(1->num)->A) m IN
    ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ABBREV_TAC
   `a = coeff (p - 1) (ring_pow (poly_ring f (:1)) (g:(1->num)->A) m)` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_MESON_TAC[IN_POLY_RING_UNIV];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [EXISTS_TAC `1` THEN
    ASM_SIMP_TAC[ADD_CLAUSES; EXP_1; MULT_CLAUSES; RING_POW_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p * e + 1` THEN
  SUBGOAL_THEN `p EXP (SUC n + 1) = p * p EXP (n + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; EXP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `p * (2 * m * e + 1) = 2 * m * (p * e + 1) + 1 /\
    p * (2 * m * e + 1) - 1 = p * ((2 * m * e + 1) - 1) + (p - 1) /\
    m * (p * e + 1) = (m * e) * p + m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `2 * m + 1 = p` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SSB_ITER_ARITH];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring f (:1)) (g:(1->num)->A) ((m * e) * p + m) =
    ring_mul (poly_ring f (:1))
     (ring_pow (poly_ring f (:1)) (ring_pow (poly_ring f (:1)) g (m * e)) p)
     (ring_pow (poly_ring f (:1)) g m)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`;
                 `ring_pow (poly_ring f (:1)) (g:(1->num)->A) (m * e)`;
                 `ring_pow (poly_ring f (:1)) (g:(1->num)->A) m`;
                 `(2 * m * e + 1) - 1`] SSB_COEFF_FROB_MUL) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `coeff (p EXP (n + 1) - 1)
          (ring_pow (poly_ring f (:1)) (g:(1->num)->A) (m * e)) =
    ring_pow f a e` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW; RING_POW_ADD; RING_POW_1] THEN
  REWRITE_TAC[MULT_SYM]);;

let SSB_EC_CUBIC = prove
 (`!f a2 a4 a6:A.
        field f /\
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6) IN
            ring_carrier(poly_ring f (:1)) /\
            poly_deg f (ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6)) <= 3 /\
            !x. x IN ring_carrier f
                ==> poly_eval f (ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6)) x =
                    ring_add f (ring_pow f x 3)
                     (ring_add f (ring_mul f a2 (ring_pow f x 2))
                                 (ring_add f (ring_mul f a4 x) a6))`,
  SIMP_TAC[EC_LINEAR_CUBIC; EC_CUBIC_DEG; POLY_EVAL_EC_LINEAR_CUBIC; RING_0;
           LE_REFL]);;

let SSB_DIV_ARITH = prove
 (`!m e. ~(m = 0)
         ==> ((2 * m + 1) - 1) DIV 2 = m /\
             ((2 * m * e + 1) - 1) DIV 2 = m * e /\
             ((2 * m * e + 1) - 1) DIV ((2 * m + 1) - 1) = e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ADD_SUB] THENL
   [SIMP_TAC[DIV_MULT; ARITH_EQ];
    SIMP_TAC[DIV_MULT; ARITH_EQ];
    REWRITE_TAC[MULT_ASSOC] THEN MATCH_MP_TAC DIV_MULT THEN
    ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ]]);;

let SSB_HASSE_COEFF = prove
 (`!f (g:(1->num)->A).
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        g IN ring_carrier(poly_ring f (:1)) /\ poly_deg f g <= 3
        ==> coeff (CARD(ring_carrier f) - 1)
             (ring_pow (poly_ring f (:1)) g
                       ((CARD(ring_carrier f) - 1) DIV 2)) =
            ring_pow f
             (coeff (ring_char f - 1)
               (ring_pow (poly_ring f (:1)) g ((ring_char f - 1) DIV 2)))
             ((CARD(ring_carrier f) - 1) DIV (ring_char f - 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` SSB_CHAR_ODD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
      ASSUME_TAC))) THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_CHAR_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `g:(1->num)->A`; `ring_char(f:A ring)`;
                 `m:num`] SSB_COEFF_POW_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `r - 1`) THEN
  ASM_SIMP_TAC[SUB_ADD; LE_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
  UNDISCH_TAC
   `coeff (ring_char f EXP r - 1)
          (ring_pow (poly_ring f (:1)) (g:(1->num)->A) (m * e)) =
    ring_pow f (coeff (ring_char f - 1) (ring_pow (poly_ring f (:1)) g m))
             e` THEN
  UNDISCH_TAC `ring_char(f:A ring) EXP r = 2 * m * e + 1` THEN
  UNDISCH_TAC `CARD(ring_carrier(f:A ring)) = ring_char f EXP r` THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `2 * m + 1 = ring_char(f:A ring)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[SSB_DIV_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The trace of Frobenius modulo p is a power of the Hasse                   *)
(* invariant, which vanishes iff E is supersingular.                         *)
(* ------------------------------------------------------------------------- *)

let EC_TRACE_HASSE_INVARIANT = prove
 (`!f a2 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a2,ring_0 f,a4,a6) = ring_0 f)
        ==> ring_of_int f (ec_trace(f,ring_0 f,a2,ring_0 f,a4,a6)) =
            ring_pow f (ec_hasse f a2 a4 a6)
                     ((CARD(ring_carrier f) - 1) DIV (ring_char f - 1))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SSB_TRACE_SUM] THEN
  MP_TAC(ISPECL [`f:A ring`; `a2:A`; `a4:A`; `a6:A`] SSB_EC_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ec_hasse] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6:A)`]
    SSB_HASSE_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `f:A ring` SSB_CARD_HALF) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `h = (CARD(ring_carrier(f:A ring)) - 1) DIV 2` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_polynomial f (ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6:A))`
  ASSUME_TAC THENL [ASM_MESON_TAC[IN_POLY_RING_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `ring_pow (poly_ring f (:1))
              (ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6:A)) h`;
    `3 * h`] SSB_SUM_POLY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES] THEN MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC
       `h * poly_deg f (ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6:A))` THEN
      ASM_SIMP_TAC[POLY_DEG_POW_LE] THEN
      GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (f:A ring) (ring_carrier f)
     (\x. poly_eval f
           (ring_pow (poly_ring f (:1))
                     (ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6)) h) x) =
    ring_sum f (ring_carrier f)
     (\x. ring_pow f
           (ring_add f (ring_pow f x 3)
             (ring_add f (ring_mul f a2 (ring_pow f x 2))
                         (ring_add f (ring_mul f a4 x) a6))) h)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_EVAL_POW];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_NEG_NEG THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
  REWRITE_TAC[GSYM IN_POLY_RING_UNIV] THEN ASM_SIMP_TAC[RING_POW]);;

let SSB_DIV_NZ = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f)
        ==> ~((CARD(ring_carrier f) - 1) DIV (ring_char f - 1) = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring` FINITE_FIELD_CARD_CHAR_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `ring_char(f:A ring) EXP 1 <= ring_char f EXP r` MP_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC; REWRITE_TAC[EXP_1]] THEN
  UNDISCH_TAC
   `(CARD(ring_carrier(f:A ring)) - 1) DIV (ring_char f - 1) = 0` THEN
  ASM_SIMP_TAC[DIV_EQ_0; ARITH_RULE `2 <= p ==> ~(p - 1 = 0)`] THEN
  ASM_ARITH_TAC);;

let EC_SUPERSINGULAR_HASSE = prove
 (`!f a2 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        a2 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,a2,ring_0 f,a4,a6) = ring_0 f)
        ==> (ec_supersingular(f,ring_0 f,a2,ring_0 f,a4,a6) <=>
             ec_hasse f a2 a4 a6 = ring_0 f)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_supersingular; GSYM RING_OF_INT_EQ_0] THEN
  ASM_SIMP_TAC[EC_TRACE_HASSE_INVARIANT] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_hasse f a2 a4 (a6:A)`;
                 `(CARD(ring_carrier(f:A ring)) - 1) DIV (ring_char f - 1)`]
         INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; SSB_DIV_NZ] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[ec_hasse] THEN
  MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
  REWRITE_TAC[GSYM IN_POLY_RING_UNIV] THEN MATCH_MP_TAC RING_POW THEN
  ASM_SIMP_TAC[SSB_EC_CUBIC]);;

(* ------------------------------------------------------------------------- *)
(* Deuring's polynomial: the Legendre Hasse invariant and the                *)
(* distinct roots.                                                           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generalities.                                                             *)
(* ------------------------------------------------------------------------- *)

let SSC_ODD_PRIME = prove
 (`!p. prime p /\ ~(p = 2) ==> p = 2 * ((p - 1) DIV 2) + 1`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP PRIME_ODD)
    ASSUME_TAC) THEN
  ASM_REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `SUC(2 * m) - 1 = 2 * m`] THEN
  SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC);;

let SSC_COEFF_SUM = prove
 (`!(r:A ring) a n i.
        (!j. a j IN ring_carrier r)
        ==> coeff i (ring_sum (poly_ring r (:1)) (0..n)
                      (\j. ring_mul (poly_ring r (:1)) (poly_const r (a j))
                             (ring_pow (poly_ring r (:1)) (poly_var r one)
                                       j))) =
            if i <= n then a i else ring_0 r`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) COEFF_POLY_SUM o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG; RING_POLYNOMIAL] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_POW; POLY_CONST; POLY_VAR_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r (0..n) (\j. if j = i then (a:num->A) i else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; COEFF_POLY_LMUL; RING_POWERSERIES_POW;
                 RING_POWERSERIES_VAR; COEFF_POLY_VARPOW] THEN
    ASM_CASES_TAC `j:num = i` THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    ASM_REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG; LE_0]]);;

let SSC_RING_MUL_SWAP = prove
 (`!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r a (ring_mul r b c) = ring_mul r (ring_mul r a c) b`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SSC_COEFF_X_MINUS_POW = prove
 (`!(r:A ring) c n i.
        c IN ring_carrier r
        ==> coeff i (poly_pow r (poly_sub r (poly_var r one)
                                            (poly_const r c)) n) =
            if i <= n
            then ring_mul r (ring_of_num r (binom(n,i)))
                            (ring_pow r (ring_neg r c) (n - i))
            else ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_pow (r:A ring) (poly_sub r (poly_var r one) (poly_const r c)) n =
    ring_sum (poly_ring r (:1)) (0..n)
     (\j. ring_mul (poly_ring r (:1))
           (poly_const r (ring_mul r (ring_of_num r (binom(n,j)))
                                     (ring_pow r (ring_neg r c) (n - j))))
           (ring_pow (poly_ring r (:1)) (poly_var r one) j))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
     [`r:A ring`;
      `\j. ring_mul (r:A ring) (ring_of_num r (binom(n,j)))
                               (ring_pow r (ring_neg r c) (n - j))`;
      `n:num`; `i:num`] SSC_COEFF_SUM) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW; RING_NEG]] THEN
  REWRITE_TAC[POLY_CLAUSES; ring_sub] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `n:num`;
                 `poly_var (r:A ring) one`;
                 `ring_neg (poly_ring r (:1)) (poly_const (r:A ring) c)`]
                RING_BINOMIAL_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[POLY_VAR_UNIV; RING_NEG; POLY_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                    MATCH_MP RING_HOMOMORPHISM_POW th;
                                    MATCH_MP RING_HOMOMORPHISM_NEG th;
                                    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                                    RING_OF_NUM; RING_POW; RING_NEG]) THEN
  MATCH_MP_TAC SSC_RING_MUL_SWAP THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_POW; POLY_VAR_UNIV; RING_NEG; POLY_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients and values of H_p.                                           *)
(* ------------------------------------------------------------------------- *)

let SSC_HASSE_POLY = prove
 (`!r:A ring. hasse_poly r IN ring_carrier(poly_ring r (:1))`,
  REWRITE_TAC[hasse_poly; RING_SUM]);;

let SSC_COEFF_HASSE_POLY = prove
 (`!(r:A ring) i.
        coeff i (hasse_poly r) =
        ring_of_num r (binom((ring_char r - 1) DIV 2,i) EXP 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hasse_poly] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\i. ring_of_num (r:A ring) (binom((ring_char r - 1) DIV 2,i) EXP 2)`;
    `(ring_char (r:A ring) - 1) DIV 2`; `i:num`] SSC_COEFF_SUM) THEN
  REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_LE]) THEN
  ASM_SIMP_TAC[BINOM_LT; ARITH_EQ; EXP_ZERO; RING_OF_NUM_0]);;

let SSC_DEG_HASSE_POLY = prove
 (`!k:A ring.
        field k ==> poly_deg k (hasse_poly k) = (ring_char k - 1) DIV 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN
  REWRITE_TAC[SSC_COEFF_HASSE_POLY; BINOM_REFL] THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL;
               SSC_HASSE_POLY; EXP_ONE; RING_OF_NUM_1; FIELD_NONTRIVIAL] THEN
  X_GEN_TAC `d:num` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_LE] THEN
  SIMP_TAC[BINOM_LT; ARITH_EQ; EXP_ZERO; RING_OF_NUM_0]);;

let SSC_HASSE_EVAL_SUM = prove
 (`!(r:A ring) lam.
        lam IN ring_carrier r
        ==> poly_eval r (hasse_poly r) lam =
            ring_sum r (0..(ring_char r - 1) DIV 2)
             (\i. ring_mul r
                   (ring_of_num r (binom((ring_char r - 1) DIV 2,i) EXP 2))
                   (ring_pow r lam i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hasse_poly] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN
    SIMP_TAC[RING_POW; POLY_CONST; POLY_VAR_UNIV; RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[POLY_EVAL_MUL; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_POW;
               RING_POLYNOMIAL_VAR; RING_OF_NUM; POLY_EVAL_CONST;
               POLY_EVAL_POW; POLY_EVAL_VAR]);;

(* ------------------------------------------------------------------------- *)
(* The Hasse invariant of the Legendre curve is (-1)^m H_p(lambda).          *)
(* ------------------------------------------------------------------------- *)

let SSC_CUBIC_RING = prove
 (`!r x l:A.
        x IN ring_carrier r /\ l IN ring_carrier r
        ==> ring_add r (ring_pow r x 3)
             (ring_add r
               (ring_mul r (ring_neg r (ring_add r (ring_1 r) l))
                           (ring_pow r x 2))
               (ring_add r (ring_mul r l x) (ring_0 r))) =
            ring_mul r x (ring_mul r (ring_sub r x (ring_1 r))
                                     (ring_sub r x l))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SSC_SIGN_RING = prove
 (`!r b x:A i j.
        b IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r (ring_mul r b (ring_pow r (ring_neg r (ring_1 r)) i))
                       (ring_mul r b (ring_pow r (ring_neg r x) j)) =
            ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i + j))
                       (ring_mul r (ring_pow r b 2) (ring_pow r x j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_neg r x = ring_mul r (ring_neg r (ring_1 r)) (x:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_LNEG; RING_MUL_LID; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_POW_ADD; RING_NEG; RING_1] THEN
  RING_TAC);;

let SSC_EC_HASSE_ALT = prove
 (`!f a2 a4 a6:A.
        prime(ring_char f) /\ ~(ring_char f = 2)
        ==> ec_hasse f a2 a4 a6 =
            coeff ((ring_char f - 1) DIV 2 + (ring_char f - 1) DIV 2)
                  (ring_pow (poly_ring f (:1))
                            (ec_cubic(f,ring_0 f,a2,ring_0 f,a4,a6))
                            ((ring_char f - 1) DIV 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_hasse] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC `ring_char(f:A ring)` SSC_ODD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let HASSE_LEGENDRE = prove
 (`!f lam:A.
        field f /\ prime(ring_char f) /\ ~(ring_char f = 2) /\
        lam IN ring_carrier f
        ==> ec_hasse f (ring_neg f (ring_add f (ring_1 f) lam)) lam
                     (ring_0 f) =
            ring_mul f (ring_pow f (ring_neg f (ring_1 f))
                                 ((ring_char f - 1) DIV 2))
                       (poly_eval f (hasse_poly f) lam)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SSC_EC_HASSE_ALT; SSC_HASSE_EVAL_SUM] THEN
  ABBREV_TAC `m = (ring_char(f:A ring) - 1) DIV 2` THEN
  SUBGOAL_THEN
   `ec_cubic(f,ring_0 f,ring_neg f (ring_add f (ring_1 f) lam),ring_0 f,lam,
             ring_0 f) =
    ring_mul (poly_ring f (:1)) (poly_var f one)
     (ring_mul (poly_ring f (:1))
       (ring_sub (poly_ring f (:1)) (poly_var f one)
                 (ring_1 (poly_ring f (:1))))
       (ring_sub (poly_ring f (:1)) (poly_var (f:A ring) one)
                 (poly_const f (lam:A))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[ec_cubic] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_0 th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1; RING_ADD]) THEN
    MATCH_MP_TAC SSC_CUBIC_RING THEN
    ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_MUL; RING_SUB; POLY_VAR_UNIV; POLY_CONST;
               RING_1] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; GSYM POLY_CONST_1] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ring_powerseries f
             (poly_pow f (poly_sub f (poly_var f one) (poly_const f c))
                       m:(1->num)->A)`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_POWERSERIES_POW; RING_POWERSERIES_SUB;
             RING_POWERSERIES_VAR; RING_POWERSERIES_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COEFF_POLY_VARPOW_MUL; RING_POWERSERIES_MUL; RING_1;
               ARITH_RULE `~(m + m < m:num)`;
               ARITH_RULE `(m + m) - m:num = m`] THEN
  REWRITE_TAC[COEFF_POLY_MUL] THEN
  ASM_SIMP_TAC[SSC_COEFF_X_MINUS_POW; RING_1] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_NEG; RING_1; FINITE_NUMSEG; RING_MUL;
                 RING_OF_NUM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `m - a <= m:num`; BINOM_SYM;
               ARITH_RULE `a <= m ==> m - (m - a) = a:num`] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_of_num f (binom(m,a)):A`; `lam:A`;
                 `m - a:num`; `a:num`] SSC_SIGN_RING) THEN
  ASM_SIMP_TAC[RING_OF_NUM; SUB_ADD; RING_OF_NUM_EXP]);;

(* ------------------------------------------------------------------------- *)
(* The differential equation 4T(1-T)H'' + 4(1-2T)H' = H over F_p.           *)
(* ------------------------------------------------------------------------- *)

let SSC_BINOM_CONG = prove
 (`!m i. (4 * (i + 1) EXP 2 * binom(m,i + 1) EXP 2 ==
          (2 * i + 1) EXP 2 * binom(m,i) EXP 2) (mod (2 * m + 1))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `4 * (i + 1) EXP 2 * binom(m,i + 1) EXP 2 =
                (2 * (m - i)) EXP 2 * binom(m,i) EXP 2`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`m:num`; `i:num`] BINOM_BOTTOM_STEP) THEN
    SPEC_TAC(`m - i:num`,`d:num`) THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:num. 4 * x EXP 2`) THEN
    REWRITE_TAC[] THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `i:num <= m` THENL
   [FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE
     `i:num <= m ==> 2 * m + 1 = 2 * (m - i) + (2 * i + 1)`)) THEN
    REWRITE_TAC[NUMBER_RULE
     `!u v c:num. (u EXP 2 * c == v EXP 2 * c) (mod (u + v))`];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_LE]) THEN
    ASM_SIMP_TAC[BINOM_LT; ARITH_EQ; EXP_ZERO; MULT_CLAUSES; CONG_REFL]]);;

let SSC_HASSE_REC = prove
 (`!(k:A ring) i.
        prime(ring_char k) /\ ~(ring_char k = 2)
        ==> ring_mul k (ring_of_num k (4 * (i + 1) EXP 2))
                       (coeff (i + 1) (hasse_poly k)) =
            ring_mul k (ring_of_num k ((2 * i + 1) EXP 2))
                       (coeff i (hasse_poly k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SSC_COEFF_HASSE_POLY; GSYM RING_OF_NUM_MUL; RING_OF_NUM_EQ] THEN
  MP_TAC(SPEC `ring_char(k:A ring)` SSC_ODD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(ring_char(k:A ring) - 1) DIV 2`,`m:num`) THEN
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM MULT_ASSOC; SSC_BINOM_CONG]);;

let SSC_ODE_EXPAND = prove
 (`!r x h1 h2:A.
        x IN ring_carrier r /\ h1 IN ring_carrier r /\ h2 IN ring_carrier r
        ==> ring_add r
             (ring_mul r (ring_mul r (ring_of_num r 4)
                                     (ring_sub r x (ring_pow r x 2))) h2)
             (ring_mul r (ring_mul r (ring_of_num r 4)
                (ring_sub r (ring_1 r) (ring_mul r (ring_of_num r 2) x))) h1) =
            ring_sub r
             (ring_add r (ring_mul r (ring_of_num r 4) (ring_mul r x h2))
                         (ring_mul r (ring_of_num r 4) h1))
             (ring_add r (ring_mul r (ring_of_num r 4)
                                     (ring_mul r (ring_pow r x 2) h2))
                         (ring_mul r (ring_of_num r 8) (ring_mul r x h1)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SSC_HASSE_ODE = prove
 (`!k:A ring.
        field k /\ prime(ring_char k) /\ ~(ring_char k = 2)
        ==> ring_add (poly_ring k (:1))
             (ring_mul (poly_ring k (:1))
               (ring_mul (poly_ring k (:1))
                 (ring_of_num (poly_ring k (:1)) 4)
                 (ring_sub (poly_ring k (:1)) (poly_var k one)
                    (ring_pow (poly_ring k (:1)) (poly_var k one) 2)))
               (poly_deriv k (poly_deriv k (hasse_poly k))))
             (ring_mul (poly_ring k (:1))
               (ring_mul (poly_ring k (:1))
                 (ring_of_num (poly_ring k (:1)) 4)
                 (ring_sub (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
                    (ring_mul (poly_ring k (:1))
                      (ring_of_num (poly_ring k (:1)) 2) (poly_var k one))))
               (poly_deriv k (hasse_poly k))) =
            hasse_poly k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_deriv k (hasse_poly k) IN ring_carrier(poly_ring k (:1)) /\
    poly_deriv k (poly_deriv k (hasse_poly k)) IN
    ring_carrier(poly_ring (k:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[POLY_DERIV_IN_CARRIER; SSC_HASSE_POLY]; ALL_TAC] THEN
  ASM_SIMP_TAC[SSC_ODE_EXPAND; POLY_VAR_UNIV] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; RING_OF_NUM_POLY_RING] THEN
  GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[COEFF_POLY_SUB; COEFF_POLY_ADD] THEN
  SUBGOAL_THEN
   `ring_powerseries k (poly_deriv k (hasse_poly k)) /\
    ring_powerseries k (poly_deriv k (poly_deriv k (hasse_poly (k:A ring))))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COEFF_POLY_LMUL; RING_OF_NUM; RING_POWERSERIES_MUL;
               RING_POWERSERIES_VAR; RING_POWERSERIES_POW;
               COEFF_POLY_VAR_MUL; COEFF_POLY_VARPOW_MUL;
               COEFF_POLY_DERIV] THEN
  SUBGOAL_THEN `!n. coeff n (hasse_poly k) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SSC_COEFF_HASSE_POLY; RING_OF_NUM]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` SSC_HASSE_REC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  SUBGOAL_THEN `i = 0 \/ i = 1 \/ ?j. i = j + 2` MP_TAC THENL
   [MP_TAC(ARITH_RULE `i = 0 \/ i = 1 \/ i = (i - 2) + 2`) THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `j:num` SUBST1_TAC))) THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; RING_OF_NUM_ADD] THEN
    FIRST_X_ASSUM(fun th -> MAP_EVERY (MP_TAC o C SPEC th) [`0`; `1`]) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; RING_OF_NUM_ADD] THEN
    FIRST_X_ASSUM(fun th -> MAP_EVERY (MP_TAC o C SPEC th) [`1`; `2`]) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    REWRITE_TAC[ARITH_RULE
     `~(j + 2 = 0) /\ ~(j + 2 < 2) /\
      (j + 2) - 1 + 1 = j + 2 /\ (j + 2) - 2 + 1 = j + 1 /\
      (j + 1) + 1 = j + 2 /\ (j + 2) + 1 = j + 3`] THEN
    REWRITE_TAC[ARITH_RULE
     `(j + 2) - 1 + 2 = j + 3 /\ (j + 2) - 2 + 2 = j + 2`] THEN
    REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; RING_OF_NUM_ADD] THEN
    FIRST_X_ASSUM(fun th ->
      MAP_EVERY (MP_TAC o C SPEC th) [`j + 2`; `j + 3`]) THEN
    REPEAT DISCH_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Differentiating n times, in any ring with a derivation d.                 *)
(* ------------------------------------------------------------------------- *)

let SSC_DERIV_ITER = prove
 (`!r (d:A->A) a b h.
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_add r x y) = ring_add r (d x) (d y)) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> d(ring_mul r x y) =
                   ring_add r (ring_mul r (d x) y) (ring_mul r x (d y))) /\
        (!x. x IN ring_carrier r ==> d x IN ring_carrier r) /\
        (!n. d(ring_of_num r n) = ring_0 r) /\
        a IN ring_carrier r /\ b IN ring_carrier r /\ h IN ring_carrier r /\
        d a = b /\ d b = ring_neg r (ring_of_num r 8) /\
        ring_add r (ring_mul r a (d(d h))) (ring_mul r b (d h)) = h
        ==> !n. ring_add r (ring_mul r a (ITER (SUC(SUC n)) d h))
                  (ring_mul r (ring_of_num r (SUC n))
                              (ring_mul r b (ITER (SUC n) d h))) =
                ring_mul r (ring_of_num r ((2 * n + 1) EXP 2)) (ITER n d h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ITER n (d:A->A) h IN ring_carrier r` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[RING_OF_NUM_1; RING_MUL_LID; RING_MUL];
    ALL_TAC] THEN
  POP_ASSUM(MP_TAC o AP_TERM `d:A->A` o REWRITE_RULE[ITER]) THEN
  SUBGOAL_THEN `(d:A->A) (ITER n d h) IN ring_carrier r /\
                d (d (ITER n d h)) IN ring_carrier r /\
                d (d (d (ITER n d h))) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
  REWRITE_TAC[ADD1; RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_EXP;
              RING_OF_NUM_1] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  DISCH_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The iterated equation for H_p, from the formal derivative.               *)
(* ------------------------------------------------------------------------- *)

let SSC_POLY_DERIVATION = prove
 (`!r:A ring.
        (!x y. x IN ring_carrier(poly_ring r (:1)) /\
               y IN ring_carrier(poly_ring r (:1))
               ==> poly_deriv r (ring_add (poly_ring r (:1)) x y) =
                   ring_add (poly_ring r (:1)) (poly_deriv r x)
                                               (poly_deriv r y)) /\
        (!x y. x IN ring_carrier(poly_ring r (:1)) /\
               y IN ring_carrier(poly_ring r (:1))
               ==> poly_deriv r (ring_mul (poly_ring r (:1)) x y) =
                   ring_add (poly_ring r (:1))
                    (ring_mul (poly_ring r (:1)) (poly_deriv r x) y)
                    (ring_mul (poly_ring r (:1)) x (poly_deriv r y))) /\
        (!x. x IN ring_carrier(poly_ring r (:1))
             ==> poly_deriv r x IN ring_carrier(poly_ring r (:1))) /\
        (!n. poly_deriv r (ring_of_num (poly_ring r (:1)) n) =
             ring_0 (poly_ring r (:1)))`,
  GEN_TAC THEN REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; RING_OF_NUM_POLY_RING; POLY_DERIV_CONST] THEN
  SIMP_TAC[POLY_DERIV_ADD; POLY_DERIV_MUL; RING_POLYNOMIAL_IMP_POWERSERIES;
           RING_POLYNOMIAL_POLY_DERIV]);;

let SSC_POLY_DERIV_A = prove
 (`!r:A ring.
        poly_deriv r
         (ring_mul (poly_ring r (:1)) (ring_of_num (poly_ring r (:1)) 4)
           (ring_sub (poly_ring r (:1)) (poly_var r one)
              (ring_pow (poly_ring r (:1)) (poly_var r one) 2))) =
        ring_mul (poly_ring r (:1)) (ring_of_num (poly_ring r (:1)) 4)
         (ring_sub (poly_ring r (:1)) (ring_1 (poly_ring r (:1)))
           (ring_mul (poly_ring r (:1)) (ring_of_num (poly_ring r (:1)) 2)
              (poly_var r one)))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (:1)`; `poly_var (r:A ring) one`]
                RING_POW_1) THEN
  REWRITE_TAC[POLY_VAR_UNIV; POLY_RING_CLAUSES; RING_OF_NUM_POLY_RING] THEN
  DISCH_TAC THEN
  SIMP_TAC[POLY_DERIV_CMUL; RING_OF_NUM; RING_POWERSERIES_SUB;
           RING_POWERSERIES_VAR; RING_POWERSERIES_POW; POLY_DERIV_SUB;
           POLY_DERIV_VAR; POLY_DERIV_VAR_POW] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[POLY_CONST_1]);;

let SSC_RING_EIGHT = prove
 (`!r:A ring.
        ring_mul r (ring_of_num r 4)
         (ring_sub r (ring_0 r) (ring_mul r (ring_of_num r 2) (ring_1 r))) =
        ring_neg r (ring_of_num r 8)`,
  GEN_TAC THEN RING_TAC);;

let SSC_POLY_DERIV_B = prove
 (`!r:A ring.
        poly_deriv r
         (ring_mul (poly_ring r (:1)) (ring_of_num (poly_ring r (:1)) 4)
           (ring_sub (poly_ring r (:1)) (ring_1 (poly_ring r (:1)))
             (ring_mul (poly_ring r (:1)) (ring_of_num (poly_ring r (:1)) 2)
                (poly_var r one)))) =
        ring_neg (poly_ring r (:1)) (ring_of_num (poly_ring r (:1)) 8)`,
  GEN_TAC THEN
  MP_TAC(ISPEC `poly_ring (r:A ring) (:1)` SSC_RING_EIGHT) THEN
  REWRITE_TAC[POLY_RING_CLAUSES; RING_OF_NUM_POLY_RING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[POLY_DERIV_CMUL; RING_OF_NUM; RING_POWERSERIES_SUB;
           RING_POWERSERIES_1; RING_POWERSERIES_MUL; RING_POWERSERIES_CONST;
           RING_POWERSERIES_VAR; POLY_DERIV_SUB; POLY_DERIV_1;
           POLY_DERIV_VAR; POLY_CONST_1]);;

let SSC_HASSE_ODE_ITER = prove
 (`!k:A ring.
        field k /\ prime(ring_char k) /\ ~(ring_char k = 2)
        ==> !n. ring_add (poly_ring k (:1))
                 (ring_mul (poly_ring k (:1))
                   (ring_mul (poly_ring k (:1))
                     (ring_of_num (poly_ring k (:1)) 4)
                     (ring_sub (poly_ring k (:1)) (poly_var k one)
                        (ring_pow (poly_ring k (:1)) (poly_var k one) 2)))
                   (ITER (SUC(SUC n)) (poly_deriv k) (hasse_poly k)))
                 (ring_mul (poly_ring k (:1))
                   (ring_of_num (poly_ring k (:1)) (SUC n))
                   (ring_mul (poly_ring k (:1))
                     (ring_mul (poly_ring k (:1))
                       (ring_of_num (poly_ring k (:1)) 4)
                       (ring_sub (poly_ring k (:1))
                         (ring_1 (poly_ring k (:1)))
                         (ring_mul (poly_ring k (:1))
                           (ring_of_num (poly_ring k (:1)) 2)
                           (poly_var k one))))
                     (ITER (SUC n) (poly_deriv k) (hasse_poly k)))) =
                ring_mul (poly_ring k (:1))
                 (ring_of_num (poly_ring k (:1)) ((2 * n + 1) EXP 2))
                 (ITER n (poly_deriv k) (hasse_poly k))`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SSC_DERIV_ITER THEN
  REWRITE_TAC[SSC_POLY_DERIV_A; SSC_POLY_DERIV_B; SSC_HASSE_POLY] THEN
  ASM_SIMP_TAC[SSC_HASSE_ODE; SSC_POLY_DERIVATION; RING_MUL; RING_SUB;
               RING_POW; RING_OF_NUM; RING_1; POLY_VAR_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* Evaluating the iterated equation, and the Taylor argument.               *)
(* ------------------------------------------------------------------------- *)

let SSC_ITER_DERIV_CARRIER = prove
 (`!(r:A ring) p n.
        p IN ring_carrier(poly_ring r (:1))
        ==> ITER n (poly_deriv r) p IN ring_carrier(poly_ring r (:1))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ITER; POLY_DERIV_IN_CARRIER]);;

let SSC_HASSE_EVAL_REC = prove
 (`!k:A ring t.
        field k /\ prime(ring_char k) /\ ~(ring_char k = 2) /\
        t IN ring_carrier k
        ==> !n. ring_add k
                 (ring_mul k
                   (ring_mul k (ring_of_num k 4)
                               (ring_sub k t (ring_pow k t 2)))
                   (poly_eval k (ITER (SUC(SUC n)) (poly_deriv k)
                                      (hasse_poly k)) t))
                 (ring_mul k (ring_of_num k (SUC n))
                   (ring_mul k
                     (ring_mul k (ring_of_num k 4)
                       (ring_sub k (ring_1 k)
                                   (ring_mul k (ring_of_num k 2) t)))
                     (poly_eval k (ITER (SUC n) (poly_deriv k)
                                        (hasse_poly k)) t))) =
                ring_mul k (ring_of_num k ((2 * n + 1) EXP 2))
                 (poly_eval k (ITER n (poly_deriv k) (hasse_poly k)) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(ISPEC `k:A ring` SSC_HASSE_ODE_ITER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o
    AP_TERM `\p:(1->num)->A. poly_eval k p t` o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `ring_sub (poly_ring k (:1)) (poly_var k one)
      (ring_pow (poly_ring k (:1)) (poly_var k one) 2) IN
    ring_carrier (poly_ring k (:1)) /\
    ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 4)
     (ring_sub (poly_ring k (:1)) (poly_var k one)
       (ring_pow (poly_ring k (:1)) (poly_var k one) 2)) IN
    ring_carrier (poly_ring k (:1)) /\
    ring_sub (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
     (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 2)
               (poly_var k one)) IN
    ring_carrier (poly_ring k (:1)) /\
    ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 4)
     (ring_sub (poly_ring k (:1)) (ring_1 (poly_ring k (:1)))
       (ring_mul (poly_ring k (:1)) (ring_of_num (poly_ring k (:1)) 2)
                 (poly_var (k:A ring) one))) IN
    ring_carrier (poly_ring k (:1)) /\
    (!n. ITER n (poly_deriv k) (hasse_poly k) IN
         ring_carrier (poly_ring k (:1)))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SSC_ITER_DERIV_CARRIER; SSC_HASSE_POLY; RING_MUL; RING_SUB;
             RING_POW; RING_OF_NUM; RING_1; POLY_VAR_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(:1)`; `t:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC(map (BETA_RULE o C MATCH_MP th)
   [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB;
    RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM;
    RING_HOMOMORPHISM_1] @
   [RING_MUL; RING_OF_NUM; RING_POW; RING_SUB; RING_1; POLY_VAR_UNIV;
    POLY_EVAL_VAR])));;

let SSC_VANISH_TWO = prove
 (`!k (e:num->A) u v.
        field k /\ u IN ring_carrier k /\ v IN ring_carrier k /\
        ~(u = ring_0 k) /\ (!n. e n IN ring_carrier k) /\
        (!n. ring_add k (ring_mul k u (e(SUC(SUC n))))
                        (ring_mul k (ring_of_num k (SUC n))
                                    (ring_mul k v (e(SUC n)))) =
             ring_mul k (ring_of_num k ((2 * n + 1) EXP 2)) (e n)) /\
        e 0 = ring_0 k /\ e 1 = ring_0 k
        ==> !n. e n = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. e n = ring_0 k /\ e(SUC n) = ring_0 (k:A ring)`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[GSYM ONE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_ADD_RZERO; RING_MUL] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0]);;

let SSC_VANISH_ONE = prove
 (`!k (e:num->A) v.
        field k /\ v IN ring_carrier k /\ ~(v = ring_0 k) /\
        (!n. e n IN ring_carrier k) /\
        (!n. ring_add k (ring_mul k (ring_0 k) (e(SUC(SUC n))))
                        (ring_mul k (ring_of_num k (SUC n))
                                    (ring_mul k v (e(SUC n)))) =
             ring_mul k (ring_of_num k ((2 * n + 1) EXP 2)) (e n)) /\
        e 0 = ring_0 k
        ==> !n. n < ring_char k ==> e n = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `SUC n < ring_char(k:A ring)` THEN ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~(ring_char(k:A ring) divides SUC n)` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `SUC n < ring_char(k:A ring)` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_MUL;
               RING_OF_NUM] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL; RING_OF_NUM; RING_OF_NUM_EQ_0]);;

let SSC_DEG0_ZERO = prove
 (`!(k:A ring) p t.
        p IN ring_carrier(poly_ring k (:1)) /\ poly_deg k p = 0 /\
        t IN ring_carrier k /\ poly_eval k p t = ring_0 k
        ==> p = poly_0 k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] POLY_DEG_EQ_0) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[POLY_CONST_EQ_0] THEN
  UNDISCH_TAC `poly_eval k (poly_const k c) (t:A) = ring_0 k` THEN
  ASM_SIMP_TAC[POLY_EVAL_CONST]);;

let SSC_DERIV_ZERO_DEG = prove
 (`!(k:A ring) p.
        field k /\ p IN ring_carrier(poly_ring k (:1)) /\
        poly_deriv k p = poly_0 k /\ poly_deg k p < ring_char k
        ==> poly_deg k p = 0`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[ARITH_RULE `n = 0 <=> n <= 0`] THEN
  MATCH_MP_TAC POLY_DEG_LE_COEFF THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL];
    ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `d <= poly_deg k (p:(1->num)->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC COEFF_NONZERO_LE_DEG THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `d <= 0 <=> d = 0`] THEN
  ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(coeff d p = ring_0 (k:A ring))` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC POLY_DERIV_EQ_0_COEFF THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  MAP_EVERY UNDISCH_TAC
   [`d <= poly_deg k (p:(1->num)->A)`; `poly_deg k (p:(1->num)->A) <
     ring_char k`; `~(d = 0)`] THEN
  ARITH_TAC);;

let SSC_TAYLOR_ZERO = prove
 (`!(k:A ring) t N p.
        field k /\ t IN ring_carrier k /\
        p IN ring_carrier(poly_ring k (:1)) /\
        poly_deg k p <= N /\ N < ring_char k /\
        (!n. n <= N ==> poly_eval k (ITER n (poly_deriv k) p) t = ring_0 k)
        ==> p = poly_0 k`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SSC_DEG0_ZERO THEN EXISTS_TAC `t:A` THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ITER; LE_0] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `poly_deg k (p:(1->num)->A) <= 0` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SSC_DERIV_ZERO_DEG THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY UNDISCH_TAC
     [`poly_deg k (p:(1->num)->A) <= SUC N`; `SUC N < ring_char(k:A ring)`]
    THEN ARITH_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] POLY_DEG_DERIV_LE) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
    UNDISCH_TAC `poly_deg k (p:(1->num)->A) <= SUC N` THEN ARITH_TAC;
    UNDISCH_TAC `SUC N < ring_char(k:A ring)` THEN ARITH_TAC;
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN
    ASM_REWRITE_TAC[LE_SUC; ITER_ALT]]);;

(* ------------------------------------------------------------------------- *)
(* H_p has (p - 1)/2 distinct roots, none of them 0 or 1.                   *)
(* ------------------------------------------------------------------------- *)

let SSC_PRIME_NDIV = prove
 (`!p. prime p /\ ~(p = 2) ==> ~(p divides 2) /\ ~(p divides 4)`,
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    UNDISCH_TAC `p divides 4` THEN REWRITE_TAC[ARITH_RULE `4 = 2 * 2`] THEN
    ASM_MESON_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME; PRIME_2]]);;

let SSC_RING_NEG4 = prove
 (`!r:A ring.
        ring_mul r (ring_of_num r 4)
         (ring_sub r (ring_1 r) (ring_mul r (ring_of_num r 2) (ring_1 r))) =
        ring_neg r (ring_of_num r 4)`,
  GEN_TAC THEN RING_TAC);;

let SSC_RING_TSQ = prove
 (`!r t:A.
        t IN ring_carrier r
        ==> ring_sub r t (ring_pow r t 2) =
            ring_mul r t (ring_sub r (ring_1 r) t)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let HASSE_POLY_ROOTS = prove
 (`!k:A ring.
        algebraically_closed_field k /\ prime(ring_char k) /\
        ~(ring_char k = 2)
        ==> FINITE {lam | lam IN ring_carrier k /\
                          poly_eval k (hasse_poly k) lam = ring_0 k} /\
            CARD {lam | lam IN ring_carrier k /\
                        poly_eval k (hasse_poly k) lam = ring_0 k} =
            (ring_char k - 1) DIV 2 /\
            ~(poly_eval k (hasse_poly k) (ring_0 k) = ring_0 k) /\
            ~(poly_eval k (hasse_poly k) (ring_1 k) = ring_0 k)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC `ring_char(k:A ring)` SSC_PRIME_NDIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ring_char(k:A ring) - 1) DIV 2 < ring_char k`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `ring_char(k:A ring)` SSC_ODD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SSC_DEG_HASSE_POLY] THEN
  ABBREV_TAC `m = (ring_char(k:A ring) - 1) DIV 2` THEN
  SUBGOAL_THEN `poly_deg k (hasse_poly (k:A ring)) = m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SSC_DEG_HASSE_POLY]; ALL_TAC] THEN
  SUBGOAL_THEN `~(hasse_poly k = poly_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `coeff m:((1->num)->A)->A`) THEN
    ASM_REWRITE_TAC[SSC_COEFF_HASSE_POLY; COEFF_POLY_0; BINOM_REFL;
                    EXP_ONE; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_eval k (hasse_poly k) (ring_0 k) = ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EVAL_AT_0; SSC_HASSE_POLY; SSC_COEFF_HASSE_POLY;
                 binom] THEN
    REWRITE_TAC[EXP_ONE; RING_OF_NUM_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_eval k (hasse_poly k) (ring_1 k) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`;
      `\n. poly_eval k (ITER n (poly_deriv k) (hasse_poly k))
                     (ring_1 (k:A ring))`;
      `ring_mul k (ring_of_num k 4)
        (ring_sub k (ring_1 k) (ring_mul k (ring_of_num k 2)
                                           (ring_1 (k:A ring))))`]
     SSC_VANISH_ONE)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        SIMP_TAC[RING_MUL; RING_OF_NUM; RING_SUB; RING_1];
        ASM_SIMP_TAC[SSC_RING_NEG4; RING_NEG_EQ_0; RING_OF_NUM;
                     RING_OF_NUM_EQ_0];
        REWRITE_TAC[POLY_EVAL];
        MP_TAC(ISPECL [`k:A ring`; `ring_1 (k:A ring)`]
                      SSC_HASSE_EVAL_REC) THEN
        ASM_SIMP_TAC[RING_1; RING_POW_ONE; RING_SUB_REFL; RING_MUL_RZERO;
                     RING_OF_NUM];
        ASM_REWRITE_TAC[ITER]];
      DISCH_TAC THEN UNDISCH_TAC `~(hasse_poly k = poly_0 (k:A ring))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC SSC_TAYLOR_ZERO THEN
      MAP_EVERY EXISTS_TAC [`ring_1 (k:A ring)`; `m:num`] THEN
      ASM_SIMP_TAC[RING_1; SSC_HASSE_POLY; LE_REFL] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier k /\ poly_eval k (hasse_poly k) t = ring_0 k
        ==> ~(ring_divides (poly_ring k (:1))
               (poly_pow k (poly_sub k (poly_var k one) (poly_const k t)) 2)
               (hasse_poly (k:A ring)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:A` THEN STRIP_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `poly_eval k (poly_deriv k (hasse_poly k)) (t:A) = ring_0 k`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REPEATED_ROOT_POLY_DERIV_ZERO THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(t = ring_0 (k:A ring)) /\ ~(ring_1 k = t)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN(SUBST_ALL_TAC o GSYM) THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`;
      `\n. poly_eval k (ITER n (poly_deriv k) (hasse_poly k)) (t:A)`;
      `ring_mul k (ring_of_num k 4) (ring_sub k t (ring_pow k t 2)):A`;
      `ring_mul k (ring_of_num k 4)
        (ring_sub k (ring_1 k) (ring_mul k (ring_of_num k 2) t)):A`]
     SSC_VANISH_TWO)) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_SUB; RING_POW];
        ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_SUB; RING_1];
        ASM_SIMP_TAC[SSC_RING_TSQ; FIELD_MUL_EQ_0; RING_OF_NUM; RING_SUB;
                     RING_1; RING_MUL; RING_OF_NUM_EQ_0; RING_SUB_EQ_0];
        REWRITE_TAC[POLY_EVAL];
        MATCH_MP_TAC SSC_HASSE_EVAL_REC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[ITER];
        ASM_REWRITE_TAC[ITER_1]];
      DISCH_TAC THEN UNDISCH_TAC `~(hasse_poly k = poly_0 (k:A ring))` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC SSC_TAYLOR_ZERO THEN
      MAP_EVERY EXISTS_TAC [`t:A`; `m:num`] THEN
      ASM_SIMP_TAC[SSC_HASSE_POLY; LE_REFL]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `hasse_poly (k:A ring)`] POLY_ROOT_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; SSC_HASSE_POLY;
                 POLY_RING_CLAUSES] THEN
    MESON_TAC[];
    MATCH_MP_TAC POLY_SQUAREFREE_ROOT_COUNT_EXPLICIT THEN
    ASM_REWRITE_TAC[SSC_HASSE_POLY; POLY_RING_CLAUSES];
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Legendre form and its fibres over the j-line.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Small facts: 2 is invertible, the Legendre curve is nonsingular.          *)
(* ------------------------------------------------------------------------- *)

let SSD_RING_OF_NUM_2POW = prove
 (`!f:A ring n.
        field f /\ ~(ring_char f = 2)
        ==> ~(ring_of_num f (2 EXP n) = ring_0 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_TWO_NZ];
    UNDISCH_TAC `ring_of_num f (2 EXP n) = ring_0 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_OF_NUM_EXP; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM]]);;

let EC_LEGENDRE_NONSINGULAR = prove
 (`!f lam:A.
        field f /\ ~(ring_char f = 2) /\ lam IN ring_carrier f
        ==> (~(ec_disc(ec_legendre f lam) = ring_0 f) <=>
             ~(lam = ring_0 f) /\ ~(lam = ring_1 f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_disc(ec_legendre f lam) =
    ring_mul f (ring_of_num f (2 EXP 4))
     (ring_mul f (ring_pow f lam 2)
                 (ring_pow f (ring_sub f lam (ring_1 f)) 2)):A`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_legendre; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain (f:A ring) /\
    ring_sub f lam (ring_1 f) IN ring_carrier f /\
    ring_pow f lam 2 IN ring_carrier f /\
    ring_pow f (ring_sub f lam (ring_1 f)) 2 IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_POW; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               RING_OF_NUM; RING_MUL; RING_POW; RING_SUB; RING_1;
               SSD_RING_OF_NUM_2POW; RING_SUB_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[DE_MORGAN_THM]);;

let SSD_LEGENDRE_CARRIER = prove
 (`!f lam:A.
        lam IN ring_carrier f
        ==> ring_0 f IN ring_carrier f /\
            ring_neg f (ring_add f (ring_1 f) lam) IN ring_carrier f`,
  SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Every curve is isomorphic to a Legendre curve: move a 2-torsion point to  *)
(* the origin (EC_COV_TWO_TORSION), then scale.                              *)
(* ------------------------------------------------------------------------- *)

let SSD_ALGCLOSED_CUBIC_ROOT = prove
 (`!f:A ring a b c.
        algebraically_closed_field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f
        ==> ?x. x IN ring_carrier f /\
                ring_add f (ring_pow f x 3)
                  (ring_add f (ring_mul f a (ring_pow f x 2))
                              (ring_mul f b x)) = c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_polynomial f (poly_pow f (poly_var f one) 3:(1->num)->A) /\
    ring_polynomial f (poly_mul f (poly_const f a)
                         (poly_pow f (poly_var f one) 2):(1->num)->A) /\
    ring_polynomial f (poly_mul f (poly_const f b)
                         (poly_var f one):(1->num)->A) /\
    ring_polynomial f (poly_const f c:(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_MUL;
                 RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `poly_sub f
     (poly_add f (poly_pow f (poly_var f one) 3)
       (poly_add f
         (poly_mul f (poly_const f a) (poly_pow f (poly_var f one) 2))
         (poly_mul f (poly_const f b) (poly_var f one))))
     (poly_const f c):(1->num)->A` o
   CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  ASM_SIMP_TAC[IN_POLY_RING_UNIV; RING_POLYNOMIAL_SUB;
               RING_POLYNOMIAL_ADD] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `3 <= n ==> ~(n:num = 0)`) THEN
    MATCH_MP_TAC POLY_DEG_GE_COEFF THEN EXISTS_TAC `3:num` THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_ADD; LE_REFL] THEN
    ASM_SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_ADD; COEFF_POLY_LMUL;
                 COEFF_POLY_CONST; COEFF_POLY_VARPOW; COEFF_POLY_VAR;
                 RING_POWERSERIES_POW; RING_POWERSERIES_VAR; ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_SUB_RZERO; RING_1;
                 RING_0; FIELD_NONTRIVIAL];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_ADD; RING_POLYNOMIAL_ADD] THEN
    ASM_SIMP_TAC[POLY_EVAL_POW; POLY_EVAL_MUL; POLY_EVAL_VAR;
                 POLY_EVAL_CONST; RING_POLYNOMIAL_POW;
                 RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR] THEN
    RING_TAC]);;

let SSD_COV_EQNS = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        (u,r,s,t) IN ec_covs f
        ==> (ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6) <=>
             ring_add f a1 (ring_mul f (ring_of_num f 2) s) =
             ring_mul f u b1 /\
             ring_sub f
              (ring_add f (ring_sub f a2 (ring_mul f s a1))
                          (ring_mul f (ring_of_num f 3) r))
              (ring_pow f s 2) =
             ring_mul f (ring_pow f u 2) b2 /\
             ring_add f (ring_add f a3 (ring_mul f r a1))
                        (ring_mul f (ring_of_num f 2) t) =
             ring_mul f (ring_pow f u 3) b3 /\
             ring_sub f
              (ring_add f
                (ring_sub f
                  (ring_add f (ring_sub f a4 (ring_mul f s a3))
                              (ring_mul f (ring_of_num f 2)
                                          (ring_mul f r a2)))
                  (ring_mul f (ring_add f t (ring_mul f r s)) a1))
                (ring_mul f (ring_of_num f 3) (ring_pow f r 2)))
              (ring_mul f (ring_of_num f 2) (ring_mul f s t)) =
             ring_mul f (ring_pow f u 4) b4 /\
             ring_sub f
              (ring_sub f
                (ring_sub f
                  (ring_add f
                    (ring_add f (ring_add f a6 (ring_mul f r a4))
                                (ring_mul f (ring_pow f r 2) a2))
                    (ring_pow f r 3))
                  (ring_mul f t a3))
                (ring_pow f t 2))
              (ring_mul f r (ring_mul f t a1)) =
             ring_mul f (ring_pow f u 6) b6)`,
  let lemma = prove
   (`!f x y z:A.
          field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
          z IN ring_carrier f /\ ~(y = ring_0 f)
          ==> (ring_div f x y = z <=> x = ring_mul f y z)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_PULL_DIV] THEN
    ASM_MESON_TAC[RING_MUL_SYM])
  and numerators_tac =
    W(fun (asl,w) ->
      let divs = find_terms
       (fun t -> match t with
          Comb(Comb(Comb(Const("ring_div",_),_),_),_) -> true
        | _ -> false) w in
      MAP_EVERY (fun t ->
        let f = rand(rator(rator t)) and x = rand(rator t) in
        SUBGOAL_THEN
         (list_mk_icomb "IN" [x; list_mk_icomb "ring_carrier" [f]])
        ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) divs) in
  REWRITE_TAC[IN_EC_COVS] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; PAIR_EQ] THEN numerators_tac THEN
  ASM_SIMP_TAC[lemma; RING_POW; FIELD_POW_EQ_0; ARITH_EQ]);;

let SSD_ISOG2_FORM = prove
 (`!k a1 a2 a3 a4 a6:A.
        algebraically_closed_field k /\ ~(ring_char k = 2) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                  ec_isomorphic (k,a1,a2,a3,a4,a6)
                                (k,ring_0 k,a,ring_0 k,b,ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_TWO_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?h:A. h IN ring_carrier k /\ ring_mul k (ring_of_num k 2) h = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv k (ring_of_num k 2):A` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_mul k (ring_add k (ring_pow k a1 2)
                            (ring_mul k (ring_of_num k 4) a2))
                (ring_pow k h 2):A`;
    `ring_mul k (ring_add k (ring_mul k (ring_of_num k 2) a4)
                            (ring_mul k a1 a3)) h:A`;
    `ring_neg k (ring_mul k (ring_add k (ring_pow k a3 2)
                                        (ring_mul k (ring_of_num k 4) a6))
                            (ring_pow k h 2)):A`]
   SSD_ALGCLOSED_CUBIC_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x0:A`;
                 `ring_neg k (ring_mul k (ring_add k (ring_mul k a1 x0) a3)
                                         h):A`]
         EC_COV_TWO_TORSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_curve; ec_neg; option_INJ; PAIR_EQ] THEN
    REPEAT CONJ_TAC THENL [RING_CARRIER_TAC; RING_TAC; RING_TAC];
    DISCH_THEN(X_CHOOSE_THEN `a:A`
     (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))] THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[ec_isomorphic] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_1 k:A`; `x0:A`; `ring_neg k (ring_div k a1 (ring_of_num k 2)):A`;
    `ring_neg k (ring_mul k (ring_add k (ring_mul k a1 x0) a3) h):A`] THEN
  ASM_REWRITE_TAC[IN_EC_COVS] THEN ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
  CONJ_TAC THEN RING_CARRIER_TAC);;

let SSD_DISC_ISOG2 = prove
 (`!f a b:A.
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> ec_disc(f,ring_0 f,a,ring_0 f,b,ring_0 f) =
            ring_mul f (ring_of_num f 16)
             (ring_mul f (ring_pow f b 2)
               (ring_sub f (ring_pow f a 2)
                           (ring_mul f (ring_of_num f 4) b)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let SSD_ISOG2_LEGENDRE = prove
 (`!k a b:A.
        algebraically_closed_field k /\ ~(ring_char k = 2) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,ring_0 k) = ring_0 k)
        ==> ?lam. lam IN ring_carrier k /\
                  ec_isomorphic (k,ring_0 k,a,ring_0 k,b,ring_0 k)
                                (ec_legendre k lam)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(b = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ec_disc(k,ring_0 k,a,ring_0 k,ring_0 k,ring_0 k) =
        ring_0 (k:A ring))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
    ASM_SIMP_TAC[SSD_DISC_ISOG2] THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `ring_neg k b:A`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(e = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(b = ring_0 (k:A ring))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `2`; `e:A`] ALGCLOSED_POW_ROOT) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(u = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~(e = ring_0 (k:A ring))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?v:A. v IN ring_carrier k /\ ring_mul k u v = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv k u:A` THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k (ring_neg k (ring_add k a e)) (ring_pow k v 2):A` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_legendre; EC_ISOMORPHIC_ALT] THEN
  EXISTS_TAC `(u,ring_0 k,ring_0 k,ring_0 k):A#A#A#A` THEN
  SUBGOAL_THEN `(u,ring_0 k,ring_0 k,ring_0 k) IN ec_covs (k:A ring)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_EC_COVS; RING_0]; ASM_REWRITE_TAC[]] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) SSD_COV_EQNS w)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_LEGENDRE_FORM = prove
 (`!k a1 a2 a3 a4 a6:A.
        algebraically_closed_field k /\ ~(ring_char k = 2) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ?lam. lam IN ring_carrier k /\
                  ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                  ec_isomorphic (ec_legendre k lam) (k,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    SSD_ISOG2_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `ring_0 k:A`]
    EC_ISOMORPHIC_JINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] SSD_ISOG2_LEGENDRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `lam:A` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_legendre]) THEN
  SUBGOAL_THEN
   `ec_isomorphic (k,a1,a2,a3,a4,a6)
      (k,ring_0 k,ring_neg k (ring_add k (ring_1 k) lam),ring_0 k,lam,
       ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_ISOMORPHIC_TRANS THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`; `ring_0 k:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 k:A`; `ring_neg k (ring_add k (ring_1 k) lam):A`;
                 `ring_0 k:A`; `lam:A`; `ring_0 k:A`]
    EC_ISOMORPHIC_JINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `lam:A`] EC_LEGENDRE_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_legendre] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_legendre] THEN
  MATCH_MP_TAC EC_ISOMORPHIC_SYM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables from E_mu to E_lam: s = t = 0, and x = u^2 x' + r    *)
(* maps the roots {0,1,lam} of E_lam onto the roots {0,1,mu} of E_mu.        *)
(* ------------------------------------------------------------------------- *)

let SSD_COV_LEGENDRE = prove
 (`!f mu lam u r s t:A.
        field f /\ ~(ring_char f = 2) /\
        mu IN ring_carrier f /\ lam IN ring_carrier f /\
        (u,r,s,t) IN ec_covs f
        ==> (ec_cov (ec_legendre f mu) (u,r,s,t) = ec_legendre f lam <=>
             s = ring_0 f /\ t = ring_0 f /\
             ring_add f (ring_mul f (ring_of_num f 3) r)
                        (ring_mul f (ring_add f (ring_1 f) lam)
                                    (ring_pow f u 2)) =
             ring_add f (ring_1 f) mu /\
             ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f r 2)) mu =
             ring_add f (ring_mul f (ring_of_num f 2)
                                    (ring_mul f (ring_add f (ring_1 f) mu) r))
                        (ring_mul f lam (ring_pow f u 4)) /\
             ring_mul f r (ring_mul f (ring_sub f r (ring_1 f))
                                      (ring_sub f r mu)) = ring_0 f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_TWO_NZ]; ALL_TAC] THEN
  REWRITE_TAC[ec_legendre] THEN
  W(fun (asl,w) ->
    MP_TAC(PART_MATCH (lhand o rand) SSD_COV_EQNS (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `s = ring_0 f:A` SUBST_ALL_TAC THENL
     [UNDISCH_TAC
       `ring_add f (ring_0 f) (ring_mul f (ring_of_num f 2) s) =
        ring_mul f u (ring_0 f):A` THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL_RZERO; RING_MUL; RING_OF_NUM;
                   INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `t = ring_0 f:A` SUBST_ALL_TAC THENL
     [UNDISCH_TAC
       `ring_add f (ring_add f (ring_0 f) (ring_mul f r (ring_0 f)))
                   (ring_mul f (ring_of_num f 2) t) =
        ring_mul f (ring_pow f u 3) (ring_0 f):A` THEN
      ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL_RZERO; RING_MUL; RING_OF_NUM;
                   RING_0; INTEGRAL_DOMAIN_MUL_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; RING_POW];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    REPEAT CONJ_TAC THEN RING_TAC]);;

let SSD_ROOTS3 = prove
 (`!f x lam:A.
        integral_domain f /\ x IN ring_carrier f /\ lam IN ring_carrier f
        ==> (ring_mul f x (ring_mul f (ring_sub f x (ring_1 f))
                                      (ring_sub f x lam)) = ring_0 f <=>
             x = ring_0 f \/ x = ring_1 f \/ x = lam)`,
  REPEAT GEN_TAC THEN CONV_TAC INTEGRAL_DOMAIN_RULE);;

let SSD_LEGENDRE_SHIFT = prove
 (`!f mu lam u r x:A.
        mu IN ring_carrier f /\ lam IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\ x IN ring_carrier f /\
        ring_add f (ring_mul f (ring_of_num f 3) r)
                   (ring_mul f (ring_add f (ring_1 f) lam) (ring_pow f u 2)) =
        ring_add f (ring_1 f) mu /\
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f r 2)) mu =
        ring_add f (ring_mul f (ring_of_num f 2)
                               (ring_mul f (ring_add f (ring_1 f) mu) r))
                   (ring_mul f lam (ring_pow f u 4)) /\
        ring_mul f r (ring_mul f (ring_sub f r (ring_1 f)) (ring_sub f r mu)) =
        ring_0 f
        ==> ring_mul f (ring_add f r (ring_mul f (ring_pow f u 2) x))
             (ring_mul f
               (ring_sub f (ring_add f r (ring_mul f (ring_pow f u 2) x))
                           (ring_1 f))
               (ring_sub f (ring_add f r (ring_mul f (ring_pow f u 2) x))
                           mu)) =
            ring_mul f (ring_pow f u 6)
             (ring_mul f x (ring_mul f (ring_sub f x (ring_1 f))
                                       (ring_sub f x lam)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SSD_LEGENDRE_ROOT = prove
 (`!f mu lam u r x:A.
        field f /\
        mu IN ring_carrier f /\ lam IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\ x IN ring_carrier f /\
        ~(u = ring_0 f) /\
        ring_add f (ring_mul f (ring_of_num f 3) r)
                   (ring_mul f (ring_add f (ring_1 f) lam) (ring_pow f u 2)) =
        ring_add f (ring_1 f) mu /\
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f r 2)) mu =
        ring_add f (ring_mul f (ring_of_num f 2)
                               (ring_mul f (ring_add f (ring_1 f) mu) r))
                   (ring_mul f lam (ring_pow f u 4)) /\
        ring_mul f r (ring_mul f (ring_sub f r (ring_1 f)) (ring_sub f r mu)) =
        ring_0 f /\
        (ring_add f r (ring_mul f (ring_pow f u 2) x) = ring_0 f \/
         ring_add f r (ring_mul f (ring_pow f u 2) x) = ring_1 f)
        ==> x = ring_0 f \/ x = ring_1 f \/ x = lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:A ring`; `mu:A`; `lam:A`; `u:A`; `r:A`; `x:A`]
    SSD_LEGENDRE_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
  (SUBGOAL_THEN
    `ring_mul f x (ring_mul f (ring_sub f x (ring_1 f)) (ring_sub f x lam))
     IN ring_carrier f /\ ring_pow f u 6 IN ring_carrier (f:A ring)`
   STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_REFL; RING_MUL_RZERO; RING_1;
               RING_SUB; RING_0; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_POW_EQ_0;
               SSD_ROOTS3; ARITH_EQ]);;

let SSD_LEGENDRE_COV_NONSING = prove
 (`!k mu lam g:A#A#A#A.
        field k /\ ~(ring_char k = 2) /\
        mu IN ring_carrier k /\ lam IN ring_carrier k /\
        ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
        g IN ec_covs k /\ ec_cov (ec_legendre k mu) g = ec_legendre k lam
        ==> ~(mu = ring_0 k) /\ ~(mu = ring_1 k) /\
            ec_isomorphic (ec_legendre k mu) (ec_legendre k lam)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_isomorphic (ec_legendre k mu) (ec_legendre k (lam:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ec_cov (ec_legendre k mu) g = ec_legendre k (lam:A)` THEN
    REWRITE_TAC[ec_legendre; EC_ISOMORPHIC_ALT] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `mu:A`] EC_LEGENDRE_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `lam:A`] EC_LEGENDRE_NONSINGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ec_isomorphic (ec_legendre k mu) (ec_legendre k (lam:A))` THEN
  REWRITE_TAC[ec_legendre] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_0 k:A`; `ring_neg k (ring_add k (ring_1 k) lam):A`;
    `ring_0 k:A`; `lam:A`; `ring_0 k:A`;
    `ring_0 k:A`; `ring_neg k (ring_add k (ring_1 k) mu):A`;
    `ring_0 k:A`; `mu:A`; `ring_0 k:A`] EC_ISOMORPHIC_JINV) THEN
  ASM_SIMP_TAC[SSD_LEGENDRE_CARRIER; RING_0] THEN
  MATCH_MP_TAC EC_ISOMORPHIC_SYM THEN
  ASM_SIMP_TAC[SSD_LEGENDRE_CARRIER; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* The pairs (mu,g) with ec_cov E_mu g = E_lam are indexed by the ordered    *)
(* pair (e1,e2) of roots of E_lam sent to 0 and 1 and a square root u of     *)
(* 1/(e2 - e1): 12 of them.                                                  *)
(* ------------------------------------------------------------------------- *)

let SSD_ROOTSET_CARRIER = prove
 (`!k lam:A.
        lam IN ring_carrier k
        ==> !e. e IN {ring_0 k, ring_1 k, lam} ==> e IN ring_carrier k`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_0; RING_1]);;

let SSD_PAIR_WITNESS = prove
 (`!k u v r:A.
        u IN ring_carrier k /\ v IN ring_carrier k /\ r IN ring_carrier k /\
        ring_mul k u v = ring_1 k
        ==> ring_neg k (ring_mul k (ring_pow k u 2)
                          (ring_neg k (ring_mul k r (ring_pow k v 2)))) = r /\
            ring_add k r (ring_mul k (ring_pow k u 2)
                           (ring_neg k (ring_mul k r (ring_pow k v 2)))) =
            ring_0 k /\
            ring_add k r (ring_mul k (ring_pow k u 2)
                           (ring_mul k (ring_sub k (ring_1 k) r)
                                       (ring_pow k v 2))) =
            ring_1 k /\
            ring_mul k (ring_pow k u 2)
             (ring_sub k (ring_mul k (ring_sub k (ring_1 k) r)
                                     (ring_pow k v 2))
                         (ring_neg k (ring_mul k r (ring_pow k v 2)))) =
            ring_1 k /\
            (ring_mul k (ring_sub k (ring_1 k) r) (ring_pow k v 2) =
             ring_neg k (ring_mul k r (ring_pow k v 2))
             ==> ring_1 k = ring_0 k)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SSD_PAIR_MU = prove
 (`!k lam0 mu u v r:A.
        lam0 IN ring_carrier k /\ mu IN ring_carrier k /\
        u IN ring_carrier k /\ v IN ring_carrier k /\ r IN ring_carrier k /\
        ring_mul k u v = ring_1 k /\
        ring_add k (ring_mul k (ring_of_num k 3) r)
                   (ring_mul k (ring_add k (ring_1 k) lam0) (ring_pow k u 2)) =
        ring_add k (ring_1 k) mu
        ==> mu = ring_mul k (ring_pow k u 2)
                  (ring_sub k
                    (ring_sub k (ring_add k (ring_1 k) lam0)
                      (ring_mul k (ring_sub k (ring_1 k) r) (ring_pow k v 2)))
                    (ring_mul k (ring_of_num k 2)
                      (ring_neg k (ring_mul k r (ring_pow k v 2)))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SSD_TRIPLE_EQNS = prove
 (`!k lam e1 e2 w r mu:A.
        lam IN ring_carrier k /\ w IN ring_carrier k /\
        e1 IN {ring_0 k, ring_1 k, lam} /\ e2 IN {ring_0 k, ring_1 k, lam} /\
        ring_mul k (ring_pow k w 2) (ring_sub k e2 e1) = ring_1 k /\
        r = ring_neg k (ring_mul k (ring_pow k w 2) e1) /\
        mu = ring_mul k (ring_pow k w 2)
              (ring_sub k (ring_sub k (ring_add k (ring_1 k) lam) e2)
                          (ring_mul k (ring_of_num k 2) e1))
        ==> ring_add k (ring_mul k (ring_of_num k 3) r)
                       (ring_mul k (ring_add k (ring_1 k) lam)
                                   (ring_pow k w 2)) =
            ring_add k (ring_1 k) mu /\
            ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k r 2)) mu =
            ring_add k (ring_mul k (ring_of_num k 2)
                                   (ring_mul k (ring_add k (ring_1 k) mu) r))
                       (ring_mul k lam (ring_pow k w 4)) /\
            ring_mul k r (ring_mul k (ring_sub k r (ring_1 k))
                                     (ring_sub k r mu)) = ring_0 k`,
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o
                check (is_disj o concl)) THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o
                check (is_disj o concl)) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let SSD_LEGENDRE_PAIRS = prove
 (`!k lam0:A.
        field k /\ ~(ring_char k = 2) /\
        lam0 IN ring_carrier k /\ ~(lam0 = ring_0 k) /\ ~(lam0 = ring_1 k)
        ==> {(mu,h) | mu IN ring_carrier k /\ h IN ec_covs k /\
                      ec_cov (ec_legendre k mu) h = ec_legendre k lam0} =
            IMAGE (\(e1,e2,w).
                     ring_mul k (ring_pow k w 2)
                      (ring_sub k (ring_sub k (ring_add k (ring_1 k) lam0) e2)
                                  (ring_mul k (ring_of_num k 2) e1)),
                     (w,ring_neg k (ring_mul k (ring_pow k w 2) e1),
                      ring_0 k,ring_0 k))
                  {(e1,e2,u) | e1 IN {ring_0 k, ring_1 k, lam0} /\
                               e2 IN {ring_0 k, ring_1 k, lam0} /\
                               ~(e2 = e1) /\ u IN ring_carrier k /\
                               ring_mul k (ring_pow k u 2) (ring_sub k e2 e1) =
                               ring_1 k}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
              EXISTS_PAIR_THM] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[PAIR_EQ; IN_ELIM_TRIPLE_THM] THEN
  MAP_EVERY X_GEN_TAC [`mu:A`; `u:A`; `r:A`; `s:A`; `t:A`] THEN EQ_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC
     `ec_cov (ec_legendre k mu) (u,r,s,t) = ec_legendre k (lam0:A)` THEN
    ASM_SIMP_TAC[SSD_COV_LEGENDRE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
    SUBGOAL_THEN `?v:A. v IN ring_carrier k /\ ring_mul k u v = ring_1 k`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `ring_inv k u:A` THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_neg k (ring_mul k r (ring_pow k v 2)):A`;
      `ring_mul k (ring_sub k (ring_1 k) r) (ring_pow k v 2):A`; `u:A`] THEN
    MP_TAC(SPECL [`k:A ring`; `u:A`; `v:A`; `r:A`] SSD_PAIR_WITNESS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SSD_PAIR_MU THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `mu:A`; `lam0:A`; `u:A`; `r:A`;
                     `ring_neg k (ring_mul k r (ring_pow k v 2)):A`]
             SSD_LEGENDRE_ROOT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN RING_CARRIER_TAC;
      MP_TAC(ISPECL [`k:A ring`; `mu:A`; `lam0:A`; `u:A`; `r:A`;
                     `ring_mul k (ring_sub k (ring_1 k) r) (ring_pow k v 2):A`]
             SSD_LEGENDRE_ROOT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN RING_CARRIER_TAC;
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    DISCH_THEN(X_CHOOSE_THEN `e1:A` (X_CHOOSE_THEN `e2:A`
      (X_CHOOSE_THEN `w:A` MP_TAC))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC)
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(e1:A) IN ring_carrier k /\ (e2:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `lam0:A`] SSD_ROOTSET_CARRIER) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w = ring_0 (k:A ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul k (ring_pow k w 2) (ring_sub k e2 e1) =
        ring_1 (k:A ring)` THEN
      ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO; RING_SUB;
                   FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(w,ring_neg k (ring_mul k (ring_pow k w 2) e1),ring_0 k,ring_0 k) IN
      ec_covs (k:A ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_EC_COVS] THEN ASM_SIMP_TAC[RING_0] THEN
      RING_CARRIER_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k w 2)
       (ring_sub k (ring_sub k (ring_add k (ring_1 k) lam0) e2)
                   (ring_mul k (ring_of_num k 2) e1)) IN
      ring_carrier (k:A ring)`
    ASSUME_TAC THENL [RING_CARRIER_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[SSD_COV_LEGENDRE] THEN
    MATCH_MP_TAC SSD_TRIPLE_EQNS THEN
    MAP_EVERY EXISTS_TAC [`e1:A`; `e2:A`] THEN ASM_REWRITE_TAC[]]);;

let SSD_SQRT_CASES = prove
 (`!k v w c:A.
        integral_domain k /\
        v IN ring_carrier k /\ w IN ring_carrier k /\ c IN ring_carrier k /\
        ring_mul k (ring_pow k v 2) c = ring_1 k /\
        ring_mul k (ring_pow k w 2) c = ring_1 k
        ==> v = w \/ v = ring_neg k w`,
  REPEAT GEN_TAC THEN CONV_TAC INTEGRAL_DOMAIN_RULE);;

let SSD_SQRT_DISTINCT = prove
 (`!k w c:A.
        w IN ring_carrier k /\ c IN ring_carrier k /\
        ring_mul k (ring_pow k w 2) c = ring_1 k /\ w = ring_neg k w
        ==> ring_of_num k 2 = ring_0 k`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let SSD_SQRT_HAS_SIZE = prove
 (`!k c:A.
        algebraically_closed_field k /\ ~(ring_char k = 2) /\
        c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> {u | u IN ring_carrier k /\
                 ring_mul k (ring_pow k u 2) c = ring_1 k} HAS_SIZE 2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier k /\ ring_mul k (ring_pow k w 2) c = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `2`; `ring_inv k c:A`] ALGCLOSED_POW_ROOT) THEN
    ASM_SIMP_TAC[RING_INV; ARITH_EQ] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `w:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[FIELD_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{u | u IN ring_carrier k /\ ring_mul k (ring_pow k u 2) c = ring_1 k} =
    {w, ring_neg k w:A}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `v:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC SSD_SQRT_CASES THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_NEG] THEN RING_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`; `c:A`] SSD_SQRT_DISTINCT) THEN
  ASM_SIMP_TAC[FIELD_TWO_NZ] THEN DISCH_TAC THEN
  REWRITE_TAC[HAS_SIZE] THEN
  SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES; IN_INSERT;
           NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

let SSD_TRIPLES_HAS_SIZE = prove
 (`!k lam:A.
        algebraically_closed_field k /\ ~(ring_char k = 2) /\
        lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k)
        ==> {(e1,e2,u) | e1 IN {ring_0 k, ring_1 k, lam} /\
                         e2 IN {ring_0 k, ring_1 k, lam} /\ ~(e2 = e1) /\
                         u IN ring_carrier k /\
                         ring_mul k (ring_pow k u 2) (ring_sub k e2 e1) =
                         ring_1 k} HAS_SIZE 12`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `{ring_0 k, ring_1 k, lam:A} HAS_SIZE 3` ASSUME_TAC THENL
   [REWRITE_TAC[HAS_SIZE] THEN
    SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES; IN_INSERT;
             NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `!e:A. e IN {ring_0 k, ring_1 k, lam} ==> e IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{ring_0 k, ring_1 k, lam:A}`;
    `\e1:A. {ring_0 k, ring_1 k, lam:A} DELETE e1`;
    `\e1 e2:A. {u | u IN ring_carrier k /\
                    ring_mul k (ring_pow k u 2) (ring_sub k e2 e1) =
                    ring_1 k}`;
    `3`; `2`; `2`] HAS_SIZE_TRIPLE_DEPENDENT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `e1:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HAS_SIZE] o check
       (fun th -> rator(concl th) =
                  `(HAS_SIZE) {ring_0 k, ring_1 k, lam:A}`)) THEN
      ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE] THEN
      CONV_TAC NUM_REDUCE_CONV;
      MAP_EVERY X_GEN_TAC [`e1:A`; `e2:A`] THEN REWRITE_TAC[IN_DELETE] THEN
      STRIP_TAC THEN MATCH_MP_TAC SSD_SQRT_HAS_SIZE THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ;
                IN_DELETE] THEN
    MESON_TAC[]]);;

let SSD_TRIPLE_INJ = prove
 (`!k lam e1 e2 w e1' e2':A.
        lam IN ring_carrier k /\ e1 IN ring_carrier k /\
        e2 IN ring_carrier k /\ w IN ring_carrier k /\
        e1' IN ring_carrier k /\ e2' IN ring_carrier k /\
        ring_mul k (ring_pow k w 2) (ring_sub k e2 e1) = ring_1 k /\
        ring_neg k (ring_mul k (ring_pow k w 2) e1) =
        ring_neg k (ring_mul k (ring_pow k w 2) e1') /\
        ring_mul k (ring_pow k w 2)
         (ring_sub k (ring_sub k (ring_add k (ring_1 k) lam) e2)
                     (ring_mul k (ring_of_num k 2) e1)) =
        ring_mul k (ring_pow k w 2)
         (ring_sub k (ring_sub k (ring_add k (ring_1 k) lam) e2')
                     (ring_mul k (ring_of_num k 2) e1'))
        ==> e1 = e1' /\ e2 = e2'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `e1:A = e1'` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && is_comb(rand(lhs(concl th))))) THEN
    RING_TAC;
    REWRITE_TAC[] THEN RING_TAC]);;

let SSD_LEGENDRE_PAIRS_HAS_SIZE = prove
 (`!k lam0:A.
        algebraically_closed_field k /\ ~(ring_char k = 2) /\
        lam0 IN ring_carrier k /\ ~(lam0 = ring_0 k) /\ ~(lam0 = ring_1 k)
        ==> {(mu,h) | mu IN ring_carrier k /\ h IN ec_covs k /\
                      ec_cov (ec_legendre k mu) h = ec_legendre k lam0}
            HAS_SIZE 12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[SSD_LEGENDRE_PAIRS] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
  ASM_SIMP_TAC[SSD_TRIPLES_HAS_SIZE] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_TRIPLE_THM] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`e1:A`; `e2:A`; `w:A`; `e1':A`; `e2':A`; `w':A`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> concl th = `w:A = w'`)) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SSD_TRIPLE_INJ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `lam0:A`; `w:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `lam0:A`] SSD_ROOTSET_CARRIER) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The double count: each fibre is a coset of the automorphism group.        *)
(* ------------------------------------------------------------------------- *)

let SSD_COV_FIBRE = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ec_covs f /\ ec_cov(f,a1,a2,a3,a4,a6) g = (f,b1,b2,b3,b4,b6)
        ==> {h | h IN ec_covs f /\
                 ec_cov(f,a1,a2,a3,a4,a6) h = (f,b1,b2,b3,b4,b6)} =
            IMAGE (ec_cov_mul f g) (ec_aut(f,b1,b2,b3,b4,b6))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
    b4 IN ring_carrier f /\ (b6:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
          EC_ISOMORPHIC_COEFFS) THEN
    REWRITE_TAC[EC_ISOMORPHIC_ALT] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov_inv f (g:A#A#A#A) IN ec_covs f /\
    ec_cov(f,b1,b2,b3,b4,b6) (ec_cov_inv f g) = (f,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:A#A#A#A`] EC_COV_INV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_EC_AUT_GEN] THEN
  X_GEN_TAC `h:A#A#A#A` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `ec_cov_mul f (ec_cov_inv f g) (h:A#A#A#A)` THEN
    ASM_SIMP_TAC[EC_COVS_MUL; EC_COVS_INV] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ec_cov_group f:(A#A#A#A)group`; `g:A#A#A#A`;
                     `h:A#A#A#A`]
       (GROUP_RULE
         `group_mul G x (group_mul G (group_inv G x) y) = y:A`)) THEN
      ASM_SIMP_TAC[EC_COV_GROUP];
      MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                     `ec_cov_inv f (g:A#A#A#A)`; `h:A#A#A#A`] EC_COV_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:A#A#A#A`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[EC_COVS_MUL] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:A#A#A#A`; `c:A#A#A#A`] EC_COV_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

let SSD_COV_FIBRE_HAS_SIZE = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6) /\
        ec_aut(f,b1,b2,b3,b4,b6) HAS_SIZE n
        ==> {h | h IN ec_covs f /\
                 ec_cov(f,a1,a2,a3,a4,a6) h = (f,b1,b2,b3,b4,b6)}
            HAS_SIZE n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_ISOMORPHIC_ALT] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:A#A#A#A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `g:A#A#A#A`]
        SSD_COV_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[IN_EC_AUT_GEN] THEN
  MAP_EVERY X_GEN_TAC [`x:A#A#A#A`; `y:A#A#A#A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_cov_group f:(A#A#A#A)group`; `g:A#A#A#A`;
                 `x:A#A#A#A`; `y:A#A#A#A`] GROUP_MUL_LCANCEL) THEN
  ASM_SIMP_TAC[EC_COV_GROUP]);;

let SSD_DOUBLE_COUNT = prove
 (`!(L:A->bool) (fib:A->B->bool) n m.
        (!x. x IN L ==> fib x HAS_SIZE n) /\
        (!x. x IN L ==> ?y. y IN fib x) /\
        {(x,y) | x IN L /\ y IN fib x} HAS_SIZE m
        ==> FINITE L /\ CARD L * n = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(L:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE FST {(x:A,y:B) | x IN L /\ y IN fib x}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_MESON_TAC[HAS_SIZE];
      REWRITE_TAC[SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o
        check (is_exists o rand o snd o strip_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y:B`) THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `y:B`] THEN ASM_REWRITE_TAC[FST]];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`L:A->bool`; `CARD(L:A->bool)`; `fib:A->B->bool`; `n:num`]
    HAS_SIZE_PRODUCT_DEPENDENT) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ASM_MESON_TAC[HAS_SIZE_CARD]);;

let SSD_LEGENDRE_FIBER = prove
 (`!k lam0:A.
        algebraically_closed_field k /\ ~(ring_char k = 2) /\
        lam0 IN ring_carrier k /\ ~(lam0 = ring_0 k) /\ ~(lam0 = ring_1 k)
        ==> FINITE {lam | lam IN ring_carrier k /\
                          ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                          ec_isomorphic (ec_legendre k lam)
                                        (ec_legendre k lam0)} /\
            CARD {lam | lam IN ring_carrier k /\
                        ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                        ec_isomorphic (ec_legendre k lam)
                                      (ec_legendre k lam0)} *
            CARD(ec_aut(ec_legendre k lam0)) = 12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `FINITE(ec_aut(ec_legendre k (lam0:A)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `lam0:A`] EC_LEGENDRE_NONSINGULAR) THEN
    ASM_REWRITE_TAC[ec_legendre] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`;
                   `ring_neg k (ring_add k (ring_1 k) lam0):A`;
                   `ring_0 k:A`; `lam0:A`; `ring_0 k:A`] EC_AUT_CARD) THEN
    ASM_SIMP_TAC[SSD_LEGENDRE_CARRIER; RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:A#A#A#A`,`:B`] SSD_DOUBLE_COUNT) THEN
  EXISTS_TAC `\mu:A. {h | h IN ec_covs k /\
                         ec_cov (ec_legendre k mu) h =
                         ec_legendre k lam0}` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `mu:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ec_isomorphic (ec_legendre k mu) (ec_legendre k (lam0:A))` THEN
    UNDISCH_TAC `FINITE(ec_aut(ec_legendre k (lam0:A)))` THEN
    REWRITE_TAC[ec_legendre] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC SSD_COV_FIBRE_HAS_SIZE THEN
    ASM_SIMP_TAC[SSD_LEGENDRE_CARRIER; RING_0; HAS_SIZE];
    X_GEN_TAC `mu:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ec_isomorphic (ec_legendre k mu) (ec_legendre k (lam0:A))` THEN
    REWRITE_TAC[ec_legendre; EC_ISOMORPHIC_ALT];
    MP_TAC(ISPECL [`k:A ring`; `lam0:A`] SSD_LEGENDRE_PAIRS_HAS_SIZE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`mu:A`; `h:A#A#A#A`] THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `mu:A`; `lam0:A`; `h:A#A#A#A`]
      SSD_LEGENDRE_COV_NONSING) THEN
    ASM_SIMP_TAC[]]);;

let EC_LEGENDRE_FIBER_AUT = prove
 (`!k a1 a2 a3 a4 a6:A.
        algebraically_closed_field k /\ ~(ring_char k = 2) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> FINITE {lam | lam IN ring_carrier k /\
                          ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                          ec_isomorphic (ec_legendre k lam)
                                        (k,a1,a2,a3,a4,a6)} /\
            CARD {lam | lam IN ring_carrier k /\
                        ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                        ec_isomorphic (ec_legendre k lam) (k,a1,a2,a3,a4,a6)} *
            CARD(ec_aut(k,a1,a2,a3,a4,a6)) = 12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_LEGENDRE_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam0:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[ec_legendre]) THEN
  SUBGOAL_THEN
   `ec_isomorphic (k,a1,a2,a3,a4,a6)
      (k,ring_0 k,ring_neg k (ring_add k (ring_1 k) lam0),ring_0 k,lam0,
       ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_ISOMORPHIC_SYM THEN
    ASM_SIMP_TAC[SSD_LEGENDRE_CARRIER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{lam | lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
           ec_isomorphic (ec_legendre k lam) (k,a1,a2,a3,a4,a6)} =
    {lam | lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
           ec_isomorphic (ec_legendre k lam) (ec_legendre k (lam0:A))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `lam:A` THEN
    ASM_CASES_TAC `(lam:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(r <=> s) ==> (p /\ q /\ r <=> p /\ q /\ s)`) THEN
    REWRITE_TAC[ec_legendre] THEN EQ_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_ISOMORPHIC_TRANS THENL
     [MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`];
      MAP_EVERY EXISTS_TAC
       [`ring_0 k:A`; `ring_neg k (ring_add k (ring_1 k) lam0):A`;
        `ring_0 k:A`; `lam0:A`; `ring_0 k:A`]] THEN
    ASM_SIMP_TAC[SSD_LEGENDRE_CARRIER; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ec_aut(k,a1,a2,a3,a4,a6)) = CARD(ec_aut(ec_legendre k (lam0:A)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_AUT_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REWRITE_TAC[ec_legendre] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_0 k:A`; `ring_neg k (ring_add k (ring_1 k) lam0):A`;
                   `ring_0 k:A`; `lam0:A`; `ring_0 k:A`]
      EC_AUT_ISOMORPHIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SSD_LEGENDRE_FIBER THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The number of supersingular j-invariants and the mass formula.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finite subfields of a field whose elements are all Frobenius-periodic.    *)
(* ------------------------------------------------------------------------- *)

let SSE_FROBENIUS_MULTIPLE = prove
 (`!k (x:A) n m.
        x IN ring_carrier k /\ ring_pow k x (ring_char k EXP n) = x
        ==> ring_pow k x (ring_char k EXP (n * m)) = x`,
  REPLICATE_TAC 3 GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[MULT_CLAUSES; EXP; RING_POW_1] THEN
  ASM_SIMP_TAC[EXP_ADD; GSYM RING_POW_POW]);;

let SSE_FROBENIUS_COMMON = prove
 (`!k (s:A->bool).
        FINITE s /\
        (!x. x IN s
             ==> x IN ring_carrier k /\
                 ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x)
        ==> ?N. 1 <= N /\
                !x. x IN s ==> ring_pow k x (ring_char k EXP N) = x`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `1` THEN REWRITE_TAC[NOT_IN_EMPTY; LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n * N:num` THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[SSE_FROBENIUS_MULTIPLE] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[SSE_FROBENIUS_MULTIPLE]]);;

let SSE_FINITE_SUBFIELD = prove
 (`!k (s:A->bool).
        field k /\ prime(ring_char k) /\ FINITE s /\
        (!x. x IN s
             ==> x IN ring_carrier k /\
                 ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x)
        ==> ?f. field f /\ FINITE(ring_carrier f) /\
                s SUBSET ring_carrier f /\ ring_monomorphism(f,k) (\x. x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] SSE_FROBENIUS_COMMON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `\x:A. ring_pow k x (ring_char k EXP N)`]
    SUBFIELD_OF_FIXPOINTS) THEN
  ASM_SIMP_TAC[RING_ENDOMORPHISM_FROBENIUS_ITERATE] THEN
  ABBREV_TAC
   `t = {x:A | x IN ring_carrier k /\
               ring_pow k x (ring_char k EXP N) = x}` THEN
  DISCH_TAC THEN EXISTS_TAC `subring_generated k (t:A->bool)` THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
               RING_MONOMORPHISM_INCLUSION] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[subfield_of];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_0 k INSERT
                {x:A | x IN ring_carrier k /\
                       ring_pow k x (ring_char k EXP N - 1) = ring_1 k}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_INSERT] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_char(k:A ring) EXP N - 1`]
        ROOTS_OF_UNITY_BOUND) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      MATCH_MP_TAC(ARITH_RULE `2 <= n ==> 1 <= n - 1`) THEN
      TRANS_TAC LE_TRANS `ring_char(k:A ring)` THEN
      ASM_SIMP_TAC[PRIME_GE_2] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN
      REWRITE_TAC[LE_EXP] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    EXISTS_TAC `k:A ring` THEN EXISTS_TAC `x:A` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1;
                 RING_MUL_LID] THEN
    TRANS_TAC EQ_TRANS `ring_pow k (x:A) (ring_char k EXP N - 1 + 1)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_char(k:A ring) EXP N - 1 + 1 = ring_char k EXP N`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 + 1 = n`) THEN
    REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Deuring's polynomial evaluated, and along ring homomorphisms.             *)
(* ------------------------------------------------------------------------- *)

let SSE_HASSE_EVAL_HOM = prove
 (`!f k (h:A->B) lam.
        ring_homomorphism(f,k) h /\ ring_char k = ring_char f /\
        lam IN ring_carrier f
        ==> poly_eval k (hasse_poly k) (h lam) =
            h(poly_eval f (hasse_poly f) lam)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `lam:A`; `h:A->B`;
                 `hasse_poly(f:A ring)`] POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SSC_HASSE_POLY] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM FUN_EQ_COEFF; COEFF_COMPOSE; SSC_COEFF_HASSE_POLY] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Trivial p-torsion over k from a finite field of definition.               *)
(* ------------------------------------------------------------------------- *)

let SSE_LEGENDRE_PTRIV = prove
 (`!f k (h:A->B) lam.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        lam IN ring_carrier f /\ ~(lam = ring_0 f) /\ ~(lam = ring_1 f)
        ==> (ec_ptriv(ec_legendre k (h lam)) <=>
             poly_eval k (hasse_poly k) (h lam) = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `prime(ring_char(f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTEGRAL_DOMAIN_CHAR; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`f:A ring`; `lam:A`] EC_LEGENDRE_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_legendre] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_neg f (ring_add f (ring_1 f) lam) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_ADD; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_neg f (ring_add f (ring_1 f) lam)) =
    ring_neg k (ring_add k (ring_1 k) (h lam))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
     ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                  MATCH_MP RING_HOMOMORPHISM_ADD th;
                  MATCH_MP RING_HOMOMORPHISM_1 th; RING_ADD; RING_1]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `ring_0 f:A`;
                 `ring_neg f (ring_add f (ring_1 f) lam):A`; `ring_0 f:A`;
                 `lam:A`; `ring_0 f:A`] EC_SUPERSINGULAR_PTRIV) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_add f (ring_1 f) lam):A`;
                 `lam:A`; `ring_0 f:A`] EC_SUPERSINGULAR_HASSE) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `lam:A`] HASSE_LEGENDRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `lam:A`]
    SSE_HASSE_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `poly_eval f (hasse_poly f) (lam:A) IN ring_carrier f`
  ASSUME_TAC THENL [REWRITE_TAC[POLY_EVAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_POW; RING_NEG; RING_1; INTEGRAL_DOMAIN_POW_EQ_0;
               RING_NEG_EQ_0; FIELD_NONTRIVIAL] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`;
                 `poly_eval f (hasse_poly f) (lam:A)`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let SSE_PTRIV_CHAR2 = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\ ring_char f = 2 /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (ec_ptriv(k,h a1,h a2,h a3,h a4,h a6) <=> h a1 = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_SUPERSINGULAR_PTRIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_SUPERSINGULAR_CHAR2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `k:B ring`; `h:A->B`; `a1:A`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

let SSE_LEGENDRE_PTRIV_K = prove
 (`!k lam:A.
        algebraically_closed_field k /\ prime(ring_char k) /\
        ~(ring_char k = 2) /\
        (!x. x IN ring_carrier k
             ==> ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x) /\
        lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k)
        ==> (ec_ptriv(ec_legendre k lam) <=>
             poly_eval k (hasse_poly k) lam = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `{lam:A}`] SSE_FINITE_SUBFIELD) THEN
  ASM_SIMP_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2; SING_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A ring` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:A ring`; `\x:A. x`; `lam:A`]
    SSE_LEGENDRE_PTRIV) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[]);;

let SSE_CHAR2_PTRIV_K = prove
 (`!k a1 a2 a3 a4 a6:A.
        algebraically_closed_field k /\ ring_char k = 2 /\
        (!x. x IN ring_carrier k
             ==> ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (ec_ptriv(k,a1,a2,a3,a4,a6) <=> a1 = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `{a1:A,a2,a3,a4,a6}`] SSE_FINITE_SUBFIELD) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY; INSERT_SUBSET; EMPTY_SUBSET; PRIME_2] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A ring` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:A ring`; `\x:A. x`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`f:A ring`; `k:A ring`; `\x:A. x`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] SSE_PTRIV_CHAR2) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A nonsingular curve has supersingular j iff it has trivial p-torsion.     *)
(* ------------------------------------------------------------------------- *)

let SSE_SSJ_IFF = prove
 (`!k a1 a2 a3 a4 a6:A.
        algebraically_closed_field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (ec_jinv(k,a1,a2,a3,a4,a6) IN ec_ssj k <=>
             ec_ptriv(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[ec_ssj; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b1:A` (X_CHOOSE_THEN `b2:A`
     (X_CHOOSE_THEN `b3:A` (X_CHOOSE_THEN `b4:A`
     (X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_PTRIV_ISOMORPHIC) THEN
    MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_JINV_ISOMORPHIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC
     [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 2: only j = 0 is supersingular.                            *)
(* ------------------------------------------------------------------------- *)

let SSE_CHAR2_SSJ = prove
 (`!k:A ring.
        algebraically_closed_field k /\ ring_char k = 2 /\
        (!x. x IN ring_carrier k
             ==> ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x)
        ==> ec_ssj k = {ring_0 k}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `j:A` THEN EQ_TAC THENL
   [REWRITE_TAC[ec_ssj; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `a2:A`
     (X_CHOOSE_THEN `a3:A` (X_CHOOSE_THEN `a4:A`
     (X_CHOOSE_THEN `a6:A` STRIP_ASSUME_TAC))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      SSE_CHAR2_PTRIV_K) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CHAR2_JINV_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_1 k:A`; `ring_0 k:A`;
                 `ring_0 k:A`] EC_CHAR2_JINV) THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_POW_ONE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_1 k:A`;
                 `ring_0 k:A`; `ring_0 k:A`] SSE_SSJ_IFF) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `ring_0 k:A`; `ring_1 k:A`;
                 `ring_0 k:A`; `ring_0 k:A`] SSE_CHAR2_PTRIV_K) THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic for the count: residues mod 12 and the fibre equation.         *)
(* ------------------------------------------------------------------------- *)

let SSE_MOD12_CASES = prove
 (`!p. ~(2 divides p) /\ ~(3 divides p)
       ==> p MOD 12 = 1 \/ p MOD 12 = 5 \/ p MOD 12 = 7 \/ p MOD 12 = 11`,
  GEN_TAC THEN REWRITE_TAC[DIVIDES_MOD] THEN
  MP_TAC(SPECL [`p:num`; `2`; `6`] MOD_MOD) THEN
  MP_TAC(SPECL [`p:num`; `3`; `4`] MOD_MOD) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(SPECL [`p:num`; `12`] MOD_LT_EQ) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
  SPEC_TAC(`p MOD 12`,`r:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

let SSE_COUNT_ARITH = prove
 (`!p c a b.
        ~(2 divides p) /\ ~(3 divides p) /\ a <= 1 /\ b <= 1 /\
        c * 6 = (p - 1) DIV 2 + 4 * a + 3 * b
        ==> c = p DIV 12 +
                (if p MOD 12 = 1 then 0
                 else if p MOD 12 = 11 then 2 else 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` SSE_MOD12_CASES) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ARITH_RULE `(a:num) <= 1 ==> a = 0 \/ a = 1`) THEN
  MP_TAC(ARITH_RULE `(b:num) <= 1 ==> b = 0 \/ b = 1`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`p:num`; `12`] DIVISION) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `c * 6 = (p - 1) DIV 2 + 4 * a + 3 * b` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`p DIV 12`,`q:num`) THEN SPEC_TAC(`p MOD 12`,`r:num`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  REPLICATE_TAC 3 (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(ARITH_RULE
   `(c:num) <= q \/ c = q + 1 \/ c = q + 2 \/ q + 3 <= c`) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Odd characteristic: the Legendre parameters of supersingular curves are   *)
(* the roots of Deuring's polynomial, so the fibres over ec_ssj k add up to  *)
(* (p - 1) / 2.                                                              *)
(* ------------------------------------------------------------------------- *)

let SSE_CARD_FIBRES = prove
 (`!(f:A->B) s.
        FINITE s
        ==> CARD s = nsum (IMAGE f s) (\y. CARD {x | x IN s /\ f x = y})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `(\x. 1):A->num`; `s:A->bool`] NSUM_IMAGE_GEN) THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT]);;

let SSE_LEGENDRE_ISO_JINV = prove
 (`!k lam a1 a2 a3 a4 a6:A.
        algebraically_closed_field k /\ ~(ring_char k = 2) /\
        lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> (ec_isomorphic (ec_legendre k lam) (k,a1,a2,a3,a4,a6) <=>
             ec_jinv(ec_legendre k lam) = ec_jinv(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `lam:A`] EC_LEGENDRE_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_legendre] THEN DISCH_TAC THEN
  MATCH_MP_TAC EC_JINV_ISOMORPHIC THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD]);;

let SSE_ODD_CORE = prove
 (`!k c1 c2 c3 c4 c6:A->A.
        algebraically_closed_field k /\ prime(ring_char k) /\
        ~(ring_char k = 2) /\
        (!x. x IN ring_carrier k
             ==> ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x) /\
        (!j. j IN ec_ssj k
             ==> c1 j IN ring_carrier k /\ c2 j IN ring_carrier k /\
                 c3 j IN ring_carrier k /\ c4 j IN ring_carrier k /\
                 c6 j IN ring_carrier k /\
                 ~(ec_disc(k,c1 j,c2 j,c3 j,c4 j,c6 j) = ring_0 k) /\
                 ec_jinv(k,c1 j,c2 j,c3 j,c4 j,c6 j) = j)
        ==> FINITE(ec_ssj k) /\
            nsum (ec_ssj k)
             (\j. CARD {lam | lam IN ring_carrier k /\
                              ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                              ec_isomorphic (ec_legendre k lam)
                                (k,c1 j,c2 j,c3 j,c4 j,c6 j)}) =
            (ring_char k - 1) DIV 2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "c"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` HASSE_POLY_ROOTS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `H = {lam:A | lam IN ring_carrier k /\
                 poly_eval k (hasse_poly k) lam = ring_0 k}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!lam:A. lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ ~(lam = ring_1 k)
            ==> ~(ec_disc(ec_legendre k lam) = ring_0 k) /\
                (ec_jinv(ec_legendre k lam) IN ec_ssj k <=> lam IN H)`
  (LABEL_TAC "key") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `lam:A`] SSE_LEGENDRE_PTRIV_K) THEN
    MP_TAC(ISPECL [`k:A ring`; `lam:A`] EC_LEGENDRE_NONSINGULAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "H" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    POP_ASSUM(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `~(ec_disc (ec_legendre k lam) = ring_0 (k:A ring))` THEN
    REWRITE_TAC[ec_legendre] THEN DISCH_TAC THEN
    MATCH_MP_TAC SSE_SSJ_IFF THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lam:A. lam IN H
            ==> lam IN ring_carrier k /\ ~(lam = ring_0 k) /\
                ~(lam = ring_1 k)`
  (LABEL_TAC "H01") THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN ec_ssj k
        ==> {lam | lam IN ring_carrier k /\
                   ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                   ec_isomorphic (ec_legendre k lam)
                     (k,c1 j,c2 j,c3 j,c4 j,c6 j)} =
            {lam:A | lam IN H /\ ec_jinv(ec_legendre k lam) = j}`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `j:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `lam:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `lam:A`; `(c1:A->A) j`; `(c2:A->A) j`;
                     `(c3:A->A) j`; `(c4:A->A) j`; `(c6:A->A) j`]
        SSE_LEGENDRE_ISO_JINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "key" (MP_TAC o SPEC `lam:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      USE_THEN "H01" (fun th ->
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
      MP_TAC(ISPECL [`k:A ring`; `lam:A`; `(c1:A->A) j`; `(c2:A->A) j`;
                     `(c3:A->A) j`; `(c4:A->A) j`; `(c6:A->A) j`]
        SSE_LEGENDRE_ISO_JINV) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_ssj k = IMAGE (\lam:A. ec_jinv(ec_legendre k lam)) H`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `j:A` THEN
    REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "c" (MP_TAC o SPEC `j:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `(c1:A->A) j`; `(c2:A->A) j`;
                     `(c3:A->A) j`; `(c4:A->A) j`; `(c6:A->A) j`]
        EC_LEGENDRE_FORM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `lam:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `lam:A` THEN
      MP_TAC(ISPECL [`k:A ring`; `lam:A`; `(c1:A->A) j`; `(c2:A->A) j`;
                     `(c3:A->A) j`; `(c4:A->A) j`; `(c6:A->A) j`]
        SSE_LEGENDRE_ISO_JINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "key" (MP_TAC o SPEC `lam:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `lam:A`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "H01" (fun th ->
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
      USE_THEN "key" (MP_TAC o SPEC `lam:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `nsum (ec_ssj k)
     (\j. CARD {lam:A | lam IN H /\ ec_jinv(ec_legendre k lam) = j})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    REMOVE_THEN "fib" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `ec_ssj (k:A ring)`)) THEN
  MP_TAC(ISPECL [`\lam:A. ec_jinv(ec_legendre k lam)`; `H:A->bool`]
    SSE_CARD_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Abstract counting: fibre sizes 12 / #Aut and the classes mod 12.          *)
(* ------------------------------------------------------------------------- *)

let SSE_PRIME_NDIV23 = prove
 (`!p. prime p /\ ~(p = 2) /\ ~(p = 3) ==> ~(2 divides p) /\ ~(3 divides p)`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN SIMP_TAC[]);;

let SSE_COUNT_ONE = prove
 (`!s (g:A->num) a.
        FINITE s /\ nsum s g = 1 /\ (!j. j IN s ==> g j * a j = 12)
        ==> CARD s = 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j:A. j IN s ==> ~(g j = 0)` ASSUME_TAC THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(g:A->num) j = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(\j. 1):A->num`; `g:A->num`; `s:A->bool`] NSUM_LE) THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
  SUBGOAL_THEN `~(CARD(s:A->bool) = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `nsum {} (g:A->num) = 1` THEN
    REWRITE_TAC[NSUM_CLAUSES] THEN ARITH_TAC;
    ARITH_TAC]);;

let SSE_COUNT_ABSTRACT = prove
 (`!s p (g:A->num) a z w.
        FINITE s /\ nsum s g = (p - 1) DIV 2 /\
        (!j. j IN s
             ==> g j * a j = 12 /\
                 a j = (if ~(j = z) /\ ~(j = w) then 2
                        else if j = z then 6 else 4)) /\
        ~(z = w) /\ ~(2 divides p) /\ ~(3 divides p)
        ==> CARD s = p DIV 12 +
                     (if p MOD 12 = 1 then 0
                      else if p MOD 12 = 11 then 2 else 1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SSE_COUNT_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`if (z:A) IN s then 1 else 0`; `if (w:A) IN s then 1 else 0`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
    check (fun th -> rator(lhand(concl th)) = `nsum (s:A->bool)`)) THEN
  ASM_SIMP_TAC[GSYM NSUM_DELTA; GSYM NSUM_LMUL; GSYM NSUM_ADD] THEN
  ASM_SIMP_TAC[GSYM NSUM_CONST] THEN MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `j:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:A`) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `j:A = z` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `j:A = w` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The number of supersingular j-invariants over an algebraic closure of     *)
(* F_p, and the Eichler-Deuring mass formula.                                *)
(* ------------------------------------------------------------------------- *)

let SSE_INV12 = prove
 (`!x y:real. x * y = &12 ==> inv y = x / &12`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `y = &0` THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD);;

let SUPERSINGULAR_J_COUNT = prove
 (`!k:A ring.
        algebraically_closed_field k /\ prime(ring_char k) /\
        (!x. x IN ring_carrier k
             ==> ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x)
        ==> FINITE(ec_ssj k) /\
            CARD(ec_ssj k) =
            ring_char k DIV 12 +
            (if ring_char k MOD 12 = 1 then 0
             else if ring_char k MOD 12 = 11 then 2 else 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `ring_char(k:A ring) = 2` THENL
   [MP_TAC(ISPEC `k:A ring` SSE_CHAR2_SSJ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FINITE_SING; CARD_SING] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c1 c2 c3 c4 c6:A->A.
      !j. j IN ec_ssj k
          ==> c1 j IN ring_carrier k /\ c2 j IN ring_carrier k /\
              c3 j IN ring_carrier k /\ c4 j IN ring_carrier k /\
              c6 j IN ring_carrier k /\
              ~(ec_disc(k,c1 j,c2 j,c3 j,c4 j,c6 j) = ring_0 k) /\
              ec_jinv(k,c1 j,c2 j,c3 j,c4 j,c6 j) = j`
  (X_CHOOSE_THEN `c1:A->A` (X_CHOOSE_THEN `c2:A->A`
    (X_CHOOSE_THEN `c3:A->A` (X_CHOOSE_THEN `c4:A->A`
      (X_CHOOSE_THEN `c6:A->A` (LABEL_TAC "c")))))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REWRITE_TAC[ec_ssj; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:A->A`; `c2:A->A`; `c3:A->A`; `c4:A->A`;
                 `c6:A->A`] SSE_ODD_CORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j. j IN ec_ssj k
        ==> CARD {lam | lam IN ring_carrier k /\
                        ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                        ec_isomorphic (ec_legendre k lam)
                          (k,(c1:A->A) j,c2 j,c3 j,c4 j,c6 j)} *
            CARD(ec_aut(k,c1 j,c2 j,c3 j,c4 j,c6 j)) = 12 /\
            CARD(ec_aut(k,c1 j,c2 j,c3 j,c4 j,c6 j)) =
            (if ~(j = ring_0 k) /\ ~(j = ring_of_num k 1728) then 2
             else if ring_char k = 2 then 24
             else if ring_char k = 3 then 12
             else if j = ring_0 k then 6 else 4)`
  (LABEL_TAC "fa") THENL
   [X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `j:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(c1:A->A) j`; `(c2:A->A) j`; `(c3:A->A) j`;
                   `(c4:A->A) j`; `(c6:A->A) j`] EC_LEGENDRE_FIBER_AUT) THEN
    MP_TAC(ISPECL [`k:A ring`; `(c1:A->A) j`; `(c2:A->A) j`; `(c3:A->A) j`;
                   `(c4:A->A) j`; `(c6:A->A) j`] EC_AUT_CARD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(k:A ring) = 3` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ISPECL
     [`ec_ssj (k:A ring)`;
      `\j. CARD {lam | lam IN ring_carrier k /\
                       ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                       ec_isomorphic (ec_legendre k lam)
                         (k,(c1:A->A) j,c2 j,c3 j,c4 j,c6 j)}`;
      `\j. CARD(ec_aut(k,(c1:A->A) j,c2 j,c3 j,c4 j,c6 j))`]
     SSE_COUNT_ONE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    USE_THEN "fa" (MP_TAC o SPEC `j:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_ssj (k:A ring)`; `ring_char (k:A ring)`;
    `\j. CARD {lam | lam IN ring_carrier k /\
                     ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                     ec_isomorphic (ec_legendre k lam)
                       (k,(c1:A->A) j,c2 j,c3 j,c4 j,c6 j)}`;
    `\j. CARD(ec_aut(k,(c1:A->A) j,c2 j,c3 j,c4 j,c6 j))`;
    `ring_0 k:A`; `ring_of_num k 1728:A`] SSE_COUNT_ABSTRACT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SSE_PRIME_NDIV23] THEN
  MP_TAC(ISPECL [`k:A ring`; `6`; `3`] FIELD_OF_NUM_NZ23) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  MESON_TAC[]);;

let EICHLER_DEURING_MASS = prove
 (`!k c1 c2 c3 c4 c6:A->A.
        algebraically_closed_field k /\ prime(ring_char k) /\
        (!x. x IN ring_carrier k
             ==> ?n. 1 <= n /\ ring_pow k x (ring_char k EXP n) = x) /\
        (!j. j IN ec_ssj k
             ==> c1 j IN ring_carrier k /\ c2 j IN ring_carrier k /\
                 c3 j IN ring_carrier k /\ c4 j IN ring_carrier k /\
                 c6 j IN ring_carrier k /\
                 ~(ec_disc(k,c1 j,c2 j,c3 j,c4 j,c6 j) = ring_0 k) /\
                 ec_jinv(k,c1 j,c2 j,c3 j,c4 j,c6 j) = j)
        ==> sum (ec_ssj k)
                (\j. inv(&(CARD(ec_aut(k,c1 j,c2 j,c3 j,c4 j,c6 j))))) =
            (&(ring_char k) - &1) / &24`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC `ring_char(k:A ring) = 2` THENL
   [MP_TAC(ISPEC `k:A ring` SSE_CHAR2_SSJ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[SUM_SING] THEN
    REMOVE_THEN "c" (MP_TAC o SPEC `ring_0 k:A`) THEN
    REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(c1:A->A)(ring_0 k)`; `(c2:A->A)(ring_0 k)`;
                   `(c3:A->A)(ring_0 k)`; `(c4:A->A)(ring_0 k)`;
                   `(c6:A->A)(ring_0 k)`] EC_AUT_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:A->A`; `c2:A->A`; `c3:A->A`; `c4:A->A`;
                 `c6:A->A`] SSE_ODD_CORE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (ec_ssj k)
     (\j. &(CARD {lam | lam IN ring_carrier k /\
                        ~(lam = ring_0 k) /\ ~(lam = ring_1 k) /\
                        ec_isomorphic (ec_legendre k lam)
                          (k,(c1:A->A) j,c2 j,c3 j,c4 j,c6 j)}) / &12)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "c" (MP_TAC o SPEC `j:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(c1:A->A) j`; `(c2:A->A) j`; `(c3:A->A) j`;
                   `(c4:A->A) j`; `(c6:A->A) j`] EC_LEGENDRE_FIBER_AUT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_num` o CONJUNCT2) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    MATCH_ACCEPT_TAC SSE_INV12;
    ALL_TAC] THEN
  REWRITE_TAC[real_div; SUM_RMUL] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUM] THEN
  MP_TAC(SPEC `ring_char(k:A ring)` PRIME_ODD) THEN
  ASM_REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `(SUC(2 * m) - 1) DIV 2 = m`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_MUL] THEN
  CONV_TAC REAL_FIELD);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_supersing_iface;;
type_invention_error := ellport_supersing_tie;;
