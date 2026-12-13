(* ========================================================================= *)
(* The Rubin-Silverberg family, part 5: p-integrality and semistable         *)
(* integral models of the members.                                           *)
(*                                                                           *)
(*   for integers a, b, l and a prime p not dividing 30 a b (4a^3 + 27b^2),  *)
(*   the coefficients of the family are p-integral                           *)
(*   (RS_FAMILY_COEFF_P_INTEGRAL) and at integers t0 the values pa(t0),      *)
(*   pb(t0) are not both divisible by p (RS_FAMILY_VALUES_NOT_BOTH_DIV)      *)
(*   for a semistable integral model W (a = -27 c4, b = -54 c6) and          *)
(*   t0 = 93312 n K m (n divisible by the primes of 30 a b (4a^3 + 27b^2),   *)
(*   K clearing denominators), the member at t0 has a semistable integral    *)
(*   model with the same a1, a2, a3 as W (RS_MEMBER_SEMISTABLE_MODEL)        *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/rsdescent.ml";;
needs "Elliptic/ecmultvelu.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_rsintegral_iface = !the_interface;;
let ellport_rsintegral_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* p-integrality of the coefficients of the family.                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Coefficients: uniqueness from agreement on an infinite subset, and the    *)
(* family as polynomials with coefficients in a subring v containing a, b,   *)
(* l, u0, rs_beta(u0), rs_gamma(u0), 1/H(u0) and 1/T(u0).                    *)
(* ------------------------------------------------------------------------- *)

(* Membership of ring expressions in a subring s of k, given s subring_of k *)
(* and the membership of the atoms (possibly quantified) as assumptions.     *)

let PIN_VIN_TAC =
  let thms = [IN_SUBRING_ADD; IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_NEG;
              IN_SUBRING_POW; IN_SUBRING_NUM; IN_SUBRING_INT; IN_SUBRING_0;
              IN_SUBRING_1] in
  REPEAT(FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
         (FIRST(map MATCH_MP_TAC thms) THEN REPEAT CONJ_TAC));;

let PIN_POLY_ZERO_ON_INFINITE = prove
 (`!(r:A ring) s p.
        integral_domain r /\ INFINITE s /\ s SUBSET ring_carrier r /\
        p IN ring_carrier(poly_ring r (:1)) /\
        (!x. x IN s ==> poly_eval r p x = ring_0 r)
        ==> p = ring_0 (poly_ring r (:1))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:(1->num)->A`] POLY_ROOT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET) o
    CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o SPEC `s:A->bool`) THEN
  MATCH_MP_TAC(TAUT `a /\ ~b ==> (a ==> b) ==> F`) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[GSYM INFINITE]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]]);;

let PIN_COEFF_UNIQUE_SUBSET = prove
 (`!(k:A ring) s n c c'.
        integral_domain k /\ INFINITE s /\ s SUBSET ring_carrier k /\
        (!i. c i IN ring_carrier k) /\ (!i. c' i IN ring_carrier k) /\
        (!t. t IN s
             ==> ring_sum k (0..n) (\i. ring_mul k (c i) (ring_pow k t i)) =
                 ring_sum k (0..n) (\i. ring_mul k (c' i) (ring_pow k t i)))
        ==> !i. i <= n ==> c i = c' i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `0..n = {j:num | j < n + 1}` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `\j. ring_sub k ((c:num->A) j) (c' j)`;
                 `n + 1`] COEFF_RING_SUM_MONOMIALS) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  SUBGOAL_THEN
   `ring_sum (poly_ring k (:1)) {j:num | j < n + 1}
     (\j. ring_mul (poly_ring k (:1))
           (poly_const k (ring_sub k (c j) (c' j)))
           (ring_pow (poly_ring k (:1)) (poly_var k one) j)) =
    ring_0 (poly_ring (k:A ring) (:1))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PIN_POLY_ZERO_ON_INFINITE THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_SUM o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW;
                   POLY_CONST; POLY_VAR_UNIV; RING_SUB];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[FPD_POLY_EVAL_MONOMIAL; RING_SUB] THEN
    ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_POW] THEN
    ASM_SIMP_TAC[RING_SUM_SUB; FINITE_NUMSEG_LT; RING_MUL; RING_POW] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[ARITH_RULE `(i:num) <= n ==> i < n + 1`] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[RING_SUB_EQ_0]);;

let PIN_FORMS_SUBRING = prove
 (`!(k:A ring) s n d.
        rs_klein_hhom (subring_generated k s) n d = rs_klein_hhom k n d /\
        rs_klein_thom (subring_generated k s) n d = rs_klein_thom k n d`,
  REWRITE_TAC[rs_klein_hhom; rs_klein_thom; CONJUNCT2 SUBRING_GENERATED;
              RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED]);;

let PIN_SUM_SUBRING = prove
 (`!(k:A ring) v n c t.
        v subring_of k /\ (!i. c i IN v) /\ t IN v
        ==> ring_sum (subring_generated k v) (0..n)
             (\i. ring_mul k (c i) (ring_pow k t i)) =
            ring_sum k (0..n) (\i. ring_mul k (c i) (ring_pow k t i))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  ASM_MESON_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]);;

let PIN_FAMILY_COEFFS_V = prove
 (`!(k:A ring) v a b l u0.
        v subring_of k /\ a IN v /\ b IN v /\ l IN v /\ u0 IN v /\
        rs_beta k u0 IN v /\ rs_gamma k u0 IN v /\
        ring_inv k (rs_klein_h k u0) IN v /\
        ring_inv k (rs_klein_t k u0) IN v
        ==> ?c d. (!i. c i IN v) /\ (!i. d i IN v) /\
                  !t. t IN v
                      ==> rs_family_a k a u0 l t =
                          ring_sum k (0..20)
                           (\i. ring_mul k (c i) (ring_pow k t i)) /\
                          rs_family_b k b u0 l t =
                          ring_sum k (0..30)
                           (\i. ring_mul k (d i) (ring_pow k t i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                 `ring_add k (rs_beta k u0) (ring_mul k l u0):A`;
                 `ring_add k (rs_gamma k u0) l:A`; `u0:A`] FPD_FORMS_POLY) THEN
  ASM_REWRITE_TAC[PIN_FORMS_SUBRING; CONJUNCT2 SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED] THEN
  ANTS_TAC THENL [CONJ_TAC THEN PIN_VIN_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (X_CHOOSE_THEN `d:num->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(!i. (c:num->A) i IN ring_carrier k) /\
                (!i. (d:num->A) i IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
                l IN ring_carrier k /\ u0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k a (rs_klein_h k u0) IN ring_carrier k /\
                ring_div k b (rs_klein_t k u0) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; ICG_FORMS_CARRIER]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\i. ring_mul k (ring_div k a (rs_klein_h k u0)) ((c:num->A) i)`;
    `\i. ring_mul k (ring_div k b (rs_klein_t k u0)) ((d:num->A) i)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ring_div] THEN PIN_VIN_TAC;
    GEN_TAC THEN REWRITE_TAC[ring_div] THEN PIN_VIN_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `t:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[rs_family_a; rs_family_b; rs_num; rs_den] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[PIN_SUM_SUBRING] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[FPD_DIV_MUL; RING_SUM; FPD_SUM_SCALE; ICG_FORMS_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Identities. V and H are coprime with the integral certificate             *)
(* (u^4 h1 A) V + (3125 - w h1 B) H = 3125 (w = u^5), and a Klein datum      *)
(* reversed in w = 1/u^5 gives D = w S, S integral in w, a and D.            *)
(* ------------------------------------------------------------------------- *)

let PIN_VH_COPRIME = prove
 (`!(k:A ring) s u.
        s subring_of k /\ u IN s
        ==> ?c1 c2. c1 IN s /\ c2 IN s /\
                    ring_add k (ring_mul k c1 (rs_klein_v k u))
                     (ring_mul k c2 (rs_klein_h k u)) =
                    ring_of_num k 3125`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `ring_mul k (ring_pow k u 4)
     (ring_mul k
       (ring_add k
         (ring_add k
           (ring_sub k (ring_pow k u 15)
             (ring_mul k (ring_of_num k 228) (ring_pow k u 10)))
           (ring_mul k (ring_of_num k 494) (ring_pow k u 5)))
         (ring_of_num k 228))
       (ring_add k
         (ring_add k
           (ring_sub k (ring_mul k (ring_of_num k 11) (ring_pow k u 15))
             (ring_mul k (ring_of_num k 2507) (ring_pow k u 10)))
           (ring_mul k (ring_of_num k 5206) (ring_pow k u 5)))
         (ring_of_num k 3003))):A` THEN
  EXISTS_TAC
   `ring_sub k (ring_of_num k 3125)
     (ring_mul k (ring_pow k u 5)
       (ring_mul k
         (ring_add k
           (ring_add k
             (ring_sub k (ring_pow k u 15)
               (ring_mul k (ring_of_num k 228) (ring_pow k u 10)))
             (ring_mul k (ring_of_num k 494) (ring_pow k u 5)))
           (ring_of_num k 228))
         (ring_add k (ring_mul k (ring_of_num k 11) (ring_pow k u 5))
           (ring_of_num k 122)))):A` THEN
  REPEAT CONJ_TAC THENL [PIN_VIN_TAC; PIN_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` MP_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN DISCH_TAC THEN
  REWRITE_TAC[rs_klein_v; rs_klein_h] THEN RING_TAC);;

let PIN_REV_CORE = prove
 (`!(k:A ring) s uu ww a dd.
        s subring_of k /\ uu IN ring_carrier k /\ ww IN s /\ a IN s /\
        dd IN s /\ ring_mul k ww uu = ring_1 k /\
        ring_add k
         (ring_mul k
           (ring_pow k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_sub k (ring_pow k uu 4)
                     (ring_mul k (ring_of_num k 228) (ring_pow k uu 3)))
                   (ring_mul k (ring_of_num k 494) (ring_pow k uu 2)))
                 (ring_mul k (ring_of_num k 228) uu))
               (ring_1 k))
             3)
           dd)
         (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
           (ring_mul k uu
             (ring_pow k
               (ring_sub k (ring_add k (ring_pow k uu 2)
                             (ring_mul k (ring_of_num k 11) uu))
                 (ring_1 k))
               5))) = ring_0 k
        ==> ?c. c IN s /\ dd = ring_mul k ww c`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `ring_sub k
     (ring_mul k dd
       (ring_mul k
         (ring_sub k
           (ring_sub k
             (ring_sub k (ring_of_num k 228)
               (ring_mul k (ring_of_num k 494) ww))
             (ring_mul k (ring_of_num k 228) (ring_pow k ww 2)))
           (ring_pow k ww 3))
         (ring_add k
           (ring_add k (ring_1 k)
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_sub k (ring_1 k) (ring_mul k (ring_of_num k 228) ww))
                   (ring_mul k (ring_of_num k 494) (ring_pow k ww 2)))
                 (ring_mul k (ring_of_num k 228) (ring_pow k ww 3)))
               (ring_pow k ww 4)))
           (ring_pow k
             (ring_add k
               (ring_add k
                 (ring_add k
                   (ring_sub k (ring_1 k) (ring_mul k (ring_of_num k 228) ww))
                   (ring_mul k (ring_of_num k 494) (ring_pow k ww 2)))
                 (ring_mul k (ring_of_num k 228) (ring_pow k ww 3)))
               (ring_pow k ww 4))
             2))))
     (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
       (ring_pow k
         (ring_sub k (ring_add k (ring_1 k) (ring_mul k (ring_of_num k 11) ww))
           (ring_pow k ww 2))
         5)):A` THEN
  CONJ_TAC THENL [PIN_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(ww:A) IN ring_carrier k /\ a IN ring_carrier k /\
                dd IN ring_carrier k` MP_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `ring_mul k ww uu = ring_1 (k:A ring)` THEN
  UNDISCH_TAC `(uu:A) IN ring_carrier k` THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A valuation subring v with maximal ideal m: membership in m of products,  *)
(* powers and negatives, numerals built from 2, 3 and 5, and the forms in u0 *)
(* written in u0^5.                                                          *)
(* ------------------------------------------------------------------------- *)

let PIN_VAL_MUL_IN = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ y IN v
        ==> (ring_mul k x y IN m <=> x IN m \/ y IN m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `x:A`;
                 `y:A`] RING_MUL_IN_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; CONJUNCT2 SUBRING_GENERATED]);;

let PIN_VAL_POW_IN = prove
 (`!(k:A ring) v m x n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v
        ==> (ring_pow k x n IN m <=> ~(n = 0) /\ x IN m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `x:A`;
                 `n:num`] RING_POW_IN_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; RING_POW_SUBRING_GENERATED]);;

let PIN_VAL_NEG_IN = prove
 (`!(k:A ring) v m x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k
        ==> (ring_neg k x IN m <=> x IN m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THEN ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `x = ring_neg k (ring_neg k x):A` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_NEG]; ASM_SIMP_TAC[]]);;

let PIN_VAL_ADD_EQ_0 = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k x y = ring_0 k
        ==> (x IN m <=> y IN m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `y = ring_neg k x:A` SUBST1_TAC THENL
   [ASM_MESON_TAC[RING_ADD_EQ_0]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC PIN_VAL_NEG_IN THEN
  ASM_MESON_TAC[]);;

let PIN_VAL_RULES = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!x y. x IN v /\ y IN v
                   ==> (ring_mul k x y IN m <=> x IN m \/ y IN m)) /\
            (!x n. x IN v ==> (ring_pow k x n IN m <=> ~(n = 0) /\ x IN m)) /\
            (!x. x IN ring_carrier k ==> (ring_neg k x IN m <=> x IN m))`,
  SMT_TAC[PIN_VAL_MUL_IN; PIN_VAL_POW_IN; PIN_VAL_NEG_IN]);;

let PIN_NUM_NOTIN = prove
 (`!(k:A ring) v m i j l.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 2 IN m) /\ ~(ring_of_num k 3 IN m) /\
        ~(ring_of_num k 5 IN m)
        ==> ~(ring_of_num k (2 EXP i * 3 EXP j * 5 EXP l) IN m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_of_num k (2 EXP i * 3 EXP j * 5 EXP l) IN (m:A->bool)` THEN
  REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] PIN_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!n. ring_of_num k n IN (v:A->bool)) /\
                (!n e. ring_pow k (ring_of_num k n) e IN (v:A->bool))`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN REPEAT GEN_TAC THEN PIN_VIN_TAC;
                          ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL]);;

let PIN_HV_FIFTH = prove
 (`!(k:A ring) u.
        u IN ring_carrier k
        ==> rs_klein_h k u =
            ring_add k
             (ring_add k
               (ring_add k
                 (ring_sub k (ring_pow k (ring_pow k u 5) 4)
                   (ring_mul k (ring_of_num k 228)
                     (ring_pow k (ring_pow k u 5) 3)))
                 (ring_mul k (ring_of_num k 494)
                   (ring_pow k (ring_pow k u 5) 2)))
               (ring_mul k (ring_of_num k 228) (ring_pow k u 5)))
             (ring_1 k) /\
            ring_pow k (rs_klein_v k u) 5 =
            ring_mul k (ring_pow k u 5)
             (ring_pow k
               (ring_sub k (ring_add k (ring_pow k (ring_pow k u 5) 2)
                             (ring_mul k (ring_of_num k 11)
                               (ring_pow k u 5)))
                 (ring_1 k))
               5)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_h; rs_klein_v] THEN RING_TAC);;

let PIN_U0_REV = prove
 (`!(k:A ring) s a dd u x.
        s subring_of k /\ a IN s /\ dd IN s /\ x IN s /\ u IN ring_carrier k /\
        ring_mul k x u = ring_1 k /\
        ring_add k (ring_mul k (ring_pow k (rs_klein_h k u) 3) dd)
         (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
           (ring_pow k (rs_klein_v k u) 5)) = ring_0 k
        ==> ?c. c IN s /\ dd = ring_mul k x c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `ring_pow k u 5:A`;
                 `ring_pow k x 5:A`; `a:A`; `dd:A`] PIN_REV_CORE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; IN_SUBRING_POW] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_mul k x u = ring_1 (k:A ring)` THEN
      UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
      UNDISCH_TAC `(u:A) IN ring_carrier k` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      ASM_SIMP_TAC[PIN_HV_FIFTH]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul k (ring_pow k x 4) c:A` THEN
  CONJ_TAC THENL [PIN_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` MP_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* At a valuation subring v with residue characteristic not 2, 3, 5, where   *)
(* a, b and D = 4 a^3 + 27 b^2 are units: u0 is in v, V(u0), H(u0), T(u0)    *)
(* are units, rs_beta(u0) and rs_gamma(u0) are in v, and so are the          *)
(* coefficients of the family.                                               *)
(* ------------------------------------------------------------------------- *)

let PIN_U0_IN_V = prove
 (`!(k:A ring) v m a b u0.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN v /\ b IN v /\
        ~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
           (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) IN m) /\
        u0 IN ring_carrier k /\ rs_klein_datum k a b u0
        ==> u0 IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u0:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TAUT `p \/ ~q <=> q ==> p`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `u0 = ring_0 k:A` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
       (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) IN (m:A->bool))` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rs_klein_datum]) THEN
  SUBGOAL_THEN `ring_inv k u0 IN (v:A->bool)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k (ring_inv k u0) u0 = ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
     (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) IN (v:A->bool)`
  ASSUME_TAC THENL [PIN_VIN_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `a:A`;
                 `ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
                   (ring_mul k (ring_of_num k 27) (ring_pow k b 2)):A`;
                 `u0:A`; `ring_inv k u0:A`] PIN_U0_REV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* MP_TAC the instance of PIN_VAL_ADD_EQ_0 for an equation x + y = 0.     *)

let PIN_ADD0_TAC vm th =
  let l = lhs(concl th) in
  let f,y = dest_comb l in
  let f',x = dest_comb f in
  MP_TAC(ISPECL ([rand f'] @ vm @ [x; y]) PIN_VAL_ADD_EQ_0);;

let PIN_FORMS_UNITS = prove
 (`!(k:A ring) v m a b u0.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 2 IN m) /\ ~(ring_of_num k 3 IN m) /\
        ~(ring_of_num k 5 IN m) /\
        a IN v /\ ~(a IN m) /\ b IN v /\ ~(b IN m) /\
        ~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
           (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) IN m) /\
        u0 IN v /\ rs_klein_datum k a b u0
        ==> ~(rs_klein_v k u0 IN m) /\ ~(rs_klein_h k u0 IN m) /\
            ~(rs_klein_t k u0 IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] PIN_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rs_klein_v k u0 IN v /\ rs_klein_h k u0 IN v /\
    rs_klein_t k u0 IN (v:A->bool)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_klein_v; rs_klein_h; rs_klein_t] THEN
    REPEAT CONJ_TAC THEN PIN_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
     (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) IN (v:A->bool)`
  ASSUME_TAC THENL [PIN_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
                u0 IN ring_carrier k /\ rs_klein_h k u0 IN ring_carrier k /\
                rs_klein_t k u0 IN ring_carrier k /\
                rs_klein_v k u0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k 6912 IN (m:A->bool)) /\
    ~(ring_of_num k 3125 IN (m:A->bool)) /\
    ~(ring_of_num k 27 IN (m:A->bool)) /\ ~(ring_of_num k 4 IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun (i,j,l) ->
      MP_TAC(SPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; i; j; l]
        PIN_NUM_NOTIN))
     [`8`,`3`,`0`; `0`,`0`,`5`; `0`,`3`,`0`; `2`,`0`,`0`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `(!n. ring_of_num k n IN (v:A->bool)) /\
                (!x n. x IN v ==> ring_pow k x n IN (v:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THEN PIN_VIN_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rs_klein_datum]) THEN
  SUBGOAL_THEN `(rs_klein_h k u0 IN m <=> rs_klein_v k u0 IN (m:A->bool))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(PIN_ADD0_TAC [`v:A->bool`; `m:A->bool`] o
      check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL] THEN REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_klein_v k u0 IN m /\ rs_klein_h k u0 IN (m:A->bool))`
  ASSUME_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `u0:A`] PIN_VH_COPRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A` (X_CHOOSE_THEN `c2:A`
      STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `~(ring_of_num k 3125 IN (m:A->bool))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_klein_v k u0 IN m) /\ ~(rs_klein_h k u0 IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_pow k (rs_klein_t (k:A ring) u0) 2)
     (ring_pow k (rs_klein_h k u0) 3) =
    ring_mul k (ring_of_num k 1728) (ring_pow k (rs_klein_v k u0) 5)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RS_KLEIN_IDENTITY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `rs_klein_h k u0:A`;
                 `rs_klein_t k u0:A`; `rs_klein_v k u0:A`] FPD_DATUM_E) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(PIN_ADD0_TAC [`v:A->bool`; `m:A->bool`] o
    check (is_eq o concl)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL] THEN REWRITE_TAC[ARITH_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* rs_beta(u0), rs_gamma(u0) in v; all coefficients in v; the target.        *)
(* ------------------------------------------------------------------------- *)

let PIN_BETA_GAMMA_V = prove
 (`!(k:A ring) v m u0.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 2 IN m) /\ ~(ring_of_num k 3 IN m) /\
        ~(ring_of_num k 5 IN m) /\
        u0 IN v /\ ~(rs_klein_v k u0 IN m)
        ==> rs_beta k u0 IN v /\ rs_gamma k u0 IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN v /\ ~(x IN m) ==> ring_inv k x IN (v:A->bool)`
  ASSUME_TAC THENL [ASM_MESON_TAC[ZCC_VAL_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 144 IN (m:A->bool))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `4`; `2`; `0`]
      PIN_NUM_NOTIN) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] PIN_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `f = ring_sub k (ring_add k (ring_pow k u0 10)
                    (ring_mul k (ring_of_num k 11) (ring_pow k u0 5)))
         (ring_1 k):A` THEN
  SUBGOAL_THEN `(f:A) IN v` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN PIN_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~((u0:A) IN m) /\ ~((f:A) IN m)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(rs_klein_v k u0 IN (m:A->bool))` THEN
    ASM_REWRITE_TAC[rs_klein_v] THEN ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  REWRITE_TAC[rs_beta; rs_gamma; ring_div] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[rs_klein_t] THEN PIN_VIN_TAC;
     FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
      [PIN_VIN_TAC; ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW;
                                 IN_SUBRING_NUM] THEN
                    REWRITE_TAC[ARITH_EQ]]]));;

let PIN_CORE = prove
 (`!(k:A ring) v m a b l u0 c d.
        (!t. t IN ring_carrier k
             ==> rs_family_a k a u0 l t =
                 ring_sum k (0..20) (\i. ring_mul k (c i) (ring_pow k t i)) /\
                 rs_family_b k b u0 l t =
                 ring_sum k (0..30) (\i. ring_mul k (d i) (ring_pow k t i))) /\
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 2 IN m) /\ ~(ring_of_num k 3 IN m) /\
        ~(ring_of_num k 5 IN m) /\
        a IN v /\ ~(a IN m) /\ b IN v /\ ~(b IN m) /\ l IN v /\
        ~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
           (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) IN m) /\
        u0 IN ring_carrier k /\ rs_klein_datum k a b u0 /\
        (!i. c i IN ring_carrier k) /\ (!i. d i IN ring_carrier k)
        ==> (!i. i <= 20 ==> c i IN v) /\ (!i. i <= 30 ==> d i IN v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fam") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`; `b:A`;
                 `u0:A`] PIN_U0_IN_V) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`; `b:A`;
                 `u0:A`] PIN_FORMS_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u0:A`]
    PIN_BETA_GAMMA_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rs_klein_h k u0 IN v /\ rs_klein_t k u0 IN (v:A->bool)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_klein_h; rs_klein_t] THEN CONJ_TAC THEN PIN_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (rs_klein_h k u0) IN v /\
                ring_inv k (rs_klein_t k u0) IN (v:A->bool)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ZCC_VAL_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `a:A`; `b:A`; `l:A`; `u0:A`]
    PIN_FAMILY_COEFFS_V) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':num->A` (X_CHOOSE_THEN `d':num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "fam2"))))) THEN
  SUBGOAL_THEN
   `!t. t IN v
        ==> ring_sum k (0..20) (\i. ring_mul k (c i) (ring_pow k t i)) =
            ring_sum k (0..20) (\i. ring_mul k (c' i) (ring_pow k t i)) /\
            ring_sum k (0..30) (\i. ring_mul k (d i) (ring_pow k t i)) =
            ring_sum k (0..30) (\i. ring_mul k ((d':num->A) i)
                                     (ring_pow k t i))`
  (LABEL_TAC "eq") THENL
   [X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "fam" (MP_TAC o SPEC `t:A`) THEN
    REMOVE_THEN "fam2" (MP_TAC o SPEC `t:A`) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `INFINITE(v:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `subring_generated k (v:A->bool)` RING_CHAR_INFINITE) THEN
    ASM_REWRITE_TAC[RING_CHAR_SUBRING_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(!i. (c':num->A) i IN ring_carrier k) /\
                (!i. (d':num->A) i IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(!i. i <= 20 ==> (c:num->A) i = c' i) /\
                (!i. i <= 30 ==> (d:num->A) i = d' i)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC PIN_COEFF_UNIQUE_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    USE_THEN "eq" (MP_TAC o SPEC `t:A`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let RS_FAMILY_COEFF_P_INTEGRAL = prove
 (`!(k:A ring) h a b l u0 ca cb p.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_monomorphism(rational_field,k) h /\ integer a /\ integer b /\
        integer l /\ u0 IN ring_carrier k /\ rs_klein_datum k (h a) (h b) u0 /\
        (!i. rational(ca i)) /\ (!i. rational(cb i)) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k (h a) u0 (h l) t =
         ring_sum k (0..20) (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
         rs_family_b k (h b) u0 (h l) t =
         ring_sum k (0..30) (\i. ring_mul k (h(cb i)) (ring_pow k t i))) /\
        prime p /\ ~(p divides 30) /\ ~rat_pmult p 1 a /\ ~rat_pmult p 1 b /\
        ~rat_pmult p 1 (&4 * a pow 3 + &27 * b pow 2)
        ==> (!i. i <= 20 ==> rat_pint p (ca i)) /\
            (!i. i <= 30 ==> rat_pint p (cb i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hint" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MAP_EVERY UNDISCH_TAC [`integer l`; `integer b`; `integer a`] THEN
  REWRITE_TAC[INTEGER_AS_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `ia:int` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `ib:int` SUBST_ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `il:int` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ZCC_VAL_FACTS o
    CONJ (ASSUME `valuation_subring (k:A ring) v`)) THEN
  SUBGOAL_THEN `~(p divides 2) /\ ~(p divides 3) /\ ~(p divides 5)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(p divides 30)` THEN REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((&p:int) divides ia) /\ ~((&p:int) divides ib) /\
    ~((&p:int) divides (&4 * ia pow 3 + &27 * ib pow 2))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~rat_pmult p 1
         (&4 * real_of_int ia pow 3 + &27 * real_of_int ib pow 2)`;
      `~rat_pmult p 1 (real_of_int ib)`;
      `~rat_pmult p 1 (real_of_int ia)`] THEN
    ASM_SIMP_TAC[GSYM RAT_PMULT_INT] THEN
    REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `(h:real->A)(real_of_int ia)`;
    `(h:real->A)(real_of_int ib)`; `(h:real->A)(real_of_int il)`; `u0:A`;
    `\i:num. (h:real->A)(ca i)`; `\i:num. (h:real->A)(cb i)`] PIN_CORE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "hint" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[IN_SUBRING_INT] THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_POW;
                GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_ADD] THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN CONJ_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC ORA_RAT_PINT_V THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:real->A`; `v:A->bool`; `m:A->bool`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Values of the family at integers are not both divisible by p.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Pure ring identities over plain variables.                                *)
(* ------------------------------------------------------------------------- *)

(* The homogeneous form of KLX's certificate: with                           *)
(* f = n^10 + 11 n^5 d^5 - d^10 (VHom = n d f),                              *)
(* (11 n^5 + 122 d^5) HHom - (11 n^15 - 2507 n^10 d^5 + 5206 n^5 d^10 +      *)
(* 3003 d^15) f = 3125 d^25.                                                 *)

let PND_VH_CERT = prove
 (`!(k:A ring) n d.
        n IN ring_carrier k /\ d IN ring_carrier k
        ==> ring_mul k (ring_of_num k 3125) (ring_pow k d 25) =
            ring_sub k
             (ring_mul k
               (ring_add k (ring_mul k (ring_of_num k 11) (ring_pow k n 5))
                 (ring_mul k (ring_of_num k 122) (ring_pow k d 5)))
               (rs_klein_hhom k n d))
             (ring_mul k
               (ring_add k
                 (ring_add k
                   (ring_sub k
                     (ring_mul k (ring_of_num k 11) (ring_pow k n 15))
                     (ring_mul k (ring_of_num k 2507)
                       (ring_mul k (ring_pow k n 10) (ring_pow k d 5))))
                   (ring_mul k (ring_of_num k 5206)
                     (ring_mul k (ring_pow k n 5) (ring_pow k d 10))))
                 (ring_mul k (ring_of_num k 3003) (ring_pow k d 15)))
               (ring_sub k
                 (ring_add k (ring_pow k n 10)
                   (ring_mul k (ring_of_num k 11)
                     (ring_mul k (ring_pow k n 5) (ring_pow k d 5))))
                 (ring_pow k d 10)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_hhom] THEN RING_TAC);;

(* n^20 and d^20 differ from HHom(n,d) by multiples of d and of n.          *)

let PND_HHOM_SPLIT = prove
 (`!(k:A ring) v n d.
        v subring_of k /\ n IN v /\ d IN v
        ==> ?x y. x IN v /\ y IN v /\
                  ring_pow k n 20 =
                  ring_sub k (rs_klein_hhom k n d) (ring_mul k d x) /\
                  ring_pow k d 20 =
                  ring_sub k (rs_klein_hhom k n d) (ring_mul k n y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier k /\ d IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add k
      (ring_add k
        (ring_sub k
          (ring_mul k (ring_of_num k 494)
            (ring_mul k (ring_pow k n 10) (ring_pow k d 9)))
          (ring_mul k (ring_of_num k 228)
            (ring_mul k (ring_pow k n 15) (ring_pow k d 4))))
        (ring_mul k (ring_of_num k 228)
          (ring_mul k (ring_pow k n 5) (ring_pow k d 14))))
      (ring_pow k d 19):A`;
    `ring_add k
      (ring_add k
        (ring_sub k (ring_pow k n 19)
          (ring_mul k (ring_of_num k 228)
            (ring_mul k (ring_pow k n 14) (ring_pow k d 5))))
        (ring_mul k (ring_of_num k 494)
          (ring_mul k (ring_pow k n 9) (ring_pow k d 10))))
      (ring_mul k (ring_of_num k 228)
        (ring_mul k (ring_pow k n 4) (ring_pow k d 15))):A`] THEN
  REPEAT CONJ_TAC THENL
   [ZCC_VIN_TAC; ZCC_VIN_TAC;
    REWRITE_TAC[rs_klein_hhom] THEN RING_TAC;
    REWRITE_TAC[rs_klein_hhom] THEN RING_TAC]);;

(* With u w = 1: w^20 H(u) = HHom(1,w) and w^12 V(u) = VHom(1,w).            *)

let PND_INV_FORMS = prove
 (`!(k:A ring) u w.
        u IN ring_carrier k /\ w IN ring_carrier k /\
        ring_mul k u w = ring_1 k
        ==> ring_mul k (ring_pow k w 20) (rs_klein_h k u) =
            rs_klein_hhom k (ring_1 k) w /\
            ring_mul k (ring_pow k w 12) (rs_klein_v k u) =
            rs_klein_vhom k (ring_1 k) w`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rs_klein_h; rs_klein_hhom; rs_klein_v; rs_klein_vhom] THEN
  RING_TAC);;

let PND_DATUM_SCALE = prove
 (`!(k:A ring) w hh vv c e.
        w IN ring_carrier k /\ hh IN ring_carrier k /\
        vv IN ring_carrier k /\ c IN ring_carrier k /\ e IN ring_carrier k
        ==> ring_mul k (ring_pow k w 60)
             (ring_add k (ring_mul k (ring_pow k hh 3) c)
               (ring_mul k e (ring_pow k vv 5))) =
            ring_add k
             (ring_mul k (ring_pow k (ring_mul k (ring_pow k w 20) hh) 3) c)
             (ring_mul k e (ring_pow k (ring_mul k (ring_pow k w 12) vv) 5))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* The datum and Klein's identity give 27 b^2 H^3 = -4 a^3 T^2.             *)

let PND_BT_IDENTITY = prove
 (`!(k:A ring) a b hh tt vv.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        hh IN ring_carrier k /\ tt IN ring_carrier k /\
        vv IN ring_carrier k /\
        ring_add k
         (ring_mul k (ring_pow k hh 3)
           (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
             (ring_mul k (ring_of_num k 27) (ring_pow k b 2))))
         (ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k a 3))
           (ring_pow k vv 5)) = ring_0 k /\
        ring_sub k (ring_pow k tt 2) (ring_pow k hh 3) =
        ring_mul k (ring_of_num k 1728) (ring_pow k vv 5)
        ==> ring_mul k (ring_of_num k 27)
             (ring_mul k (ring_pow k b 2) (ring_pow k hh 3)) =
            ring_neg k (ring_mul k (ring_of_num k 4)
                         (ring_mul k (ring_pow k a 3) (ring_pow k tt 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* The determinant of [[be + l u, u], [ga + l, 1]] is be - u ga.             *)

let PND_DET_IDENTITY = prove
 (`!(k:A ring) be ga u l t.
        be IN ring_carrier k /\ ga IN ring_carrier k /\
        u IN ring_carrier k /\ l IN ring_carrier k /\ t IN ring_carrier k
        ==> ring_sub k
             (ring_mul k (ring_add k be (ring_mul k l u))
               (ring_add k (ring_mul k (ring_add k ga l) t) (ring_1 k)))
             (ring_mul k (ring_add k ga l)
               (ring_add k (ring_mul k (ring_add k be (ring_mul k l u)) t)
                 u)) =
            ring_sub k be (ring_mul k u ga)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A valuation subring v of k with maximal ideal m: powers, units (elements  *)
(* of v outside m), quotients, and the numerals 2^i 3^j 5^l.                 *)
(* ------------------------------------------------------------------------- *)

let PND_VAL_POW_IN = prove
 (`!(k:A ring) v m z n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        z IN m /\ ~(n = 0)
        ==> ring_pow k z n IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
  REWRITE_TAC[ring_pow] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_POW THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let PND_UNIT_MUL = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (x IN v /\ ~(x IN m)) /\ (y IN v /\ ~(y IN m))
        ==> ring_mul k x y IN v /\ ~(ring_mul k x y IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    ZCC_VAL_NOTIN_MUL) THEN
  ASM_REWRITE_TAC[]);;

let PND_UNIT_POW = prove
 (`!(k:A ring) v m x n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (x IN v /\ ~(x IN m))
        ==> ring_pow k x n IN v /\ ~(ring_pow k x n IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_POW] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `n:num`]
    MRA_VAL_POW_M) THEN
  ASM_REWRITE_TAC[]);;

let PND_UNIT_NEG = prove
 (`!(k:A ring) v m x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (x IN v /\ ~(x IN m))
        ==> ring_neg k x IN v /\ ~(ring_neg k x IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_NEG] THEN DISCH_TAC THEN
  UNDISCH_TAC `~((x:A) IN m)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `x = ring_neg k (ring_neg k x):A` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_NEG_NEG THEN ASM SET_TAC[];
    ASM_SIMP_TAC[]]);;

let PND_DIV_IN_V = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ y IN v /\ ~(y IN m)
        ==> ring_div k x y IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `y:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[IN_SUBRING_MUL]);;

let PND_DIV_IN_M = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k /\ y IN v /\ ~(y IN m) /\ ring_div k x y IN m
        ==> x IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `y:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `x = ring_mul k (ring_div k x y) (y:A)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_RMUL THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let PND_UNIT_DIV = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (x IN v /\ ~(x IN m)) /\ (y IN v /\ ~(y IN m))
        ==> ring_div k x y IN v /\ ~(ring_div k x y IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    PND_DIV_IN_V) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    PND_DIV_IN_M) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let PND_NUMS_NOTIN = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 2 IN m) /\ ~(ring_of_num k 3 IN m) /\
        ~(ring_of_num k 5 IN m)
        ==> ~(ring_of_num k 4 IN m) /\ ~(ring_of_num k 27 IN m) /\
            ~(ring_of_num k 144 IN m) /\ ~(ring_of_num k 1728 IN m) /\
            ~(ring_of_num k 3125 IN m) /\ ~(ring_of_num k 6912 IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num k 2 IN (v:A->bool) /\ ring_of_num k 3 IN v /\
    ring_of_num k 5 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j l. ring_of_num k (2 EXP i * 3 EXP j * 5 EXP l) IN (v:A->bool) /\
            ~(ring_of_num k (2 EXP i * 3 EXP j * 5 EXP l) IN (m:A->bool))`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP] THEN
    MAP_EVERY (fun (c,e) ->
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; c; e]
        PND_UNIT_POW) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC)
     [`ring_of_num k 2:A`,`i:num`; `ring_of_num k 3:A`,`j:num`;
      `ring_of_num k 5:A`,`l:num`] THEN
    MATCH_MP_TAC PND_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PND_UNIT_MUL THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      MAP_EVERY (fun (i,j,l) -> MP_TAC(CONJUNCT2(SPECL [i; j; l] th)))
       [`2`,`0`,`0`; `0`,`3`,`0`; `4`,`2`,`0`; `6`,`3`,`0`;
        `0`,`0`,`5`; `8`,`3`,`0`]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The embedding h of Q: sums, integers and multiples of p at v.             *)
(* ------------------------------------------------------------------------- *)

let PND_RATIONAL_FIELD_SUM = prove
 (`!n f. (!i. rational(f i))
         ==> ring_sum rational_field (0..n) f = sum (0..n) f`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG;
                  IN_RATIONAL_FIELD; LE_0] THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES]);;

let PND_H_SUM = prove
 (`!(k:A ring) h c t n.
        ring_homomorphism(rational_field,k) h /\ (!i. rational(c i)) /\
        rational t
        ==> h(sum (0..n) (\i. c i * t pow i)) =
            ring_sum k (0..n) (\i. ring_mul k (h(c i)) (ring_pow k (h t) i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum (0..n) (\i. c i * t pow i) =
    ring_sum rational_field (0..n)
     (\i. ring_mul rational_field (c i) (ring_pow rational_field t i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC PND_RATIONAL_FIELD_SUM THEN
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `0..n`;
                 `c:num->real`; `ring_pow rational_field (t:real)`]
    RING_HOMOMORPHISM_SUM_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG; IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th; IN_RATIONAL_FIELD]));;

let PND_H_INT = prove
 (`!(k:A ring) h v m p x.
        field k /\ ring_homomorphism(rational_field,k) h /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\ prime p /\ integer x
        ==> h x IN v /\ (h x IN m <=> rat_pmult p 1 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `x = real_of_int(int_of_real x)` SUBST1_TAC THENL
   [ASM_MESON_TAC[int_tybij]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RAT_PMULT_INT] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_INT]);;

let PND_H_PMULT = prove
 (`!(k:A ring) h v m p x.
        field k /\ ring_homomorphism(rational_field,k) h /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &p divides n) /\ prime p /\
        rat_pmult p 1 x
        ==> h x IN m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rat_pmult; rat_pint; REAL_POW_1] THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPLICATE_TAC 6 DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `c:int`] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(c:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&p:int) divides &0)` THEN REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = real_of_int(&p * a) / real_of_int c` SUBST1_TAC THENL
   [UNDISCH_TAC `x / &p = real_of_int a / real_of_int c` THEN
    REWRITE_TAC[int_mul_th; int_of_num_th] THEN
    SUBGOAL_THEN `~(&p = &0) /\ ~(real_of_int c = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_EQ; PRIME_IMP_NZ] THEN
      ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    QGA_RATIONAL_FIELD_HOMOMORPHISM_FRAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`&p * a:int`; `c:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k c:A`] ZCC_VAL_UNIT) THEN
  ASM_SIMP_TAC[IN_SUBRING_INT] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_div] THEN
  USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[INT_DIVIDES_RMUL; INT_DIVIDES_REFL]);;

let PND_H_DISC = prove
 (`!(k:A ring) h a b.
        ring_homomorphism(rational_field,k) h /\ rational a /\ rational b
        ==> h(&4 * a pow 3 + &27 * b pow 2) =
            ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k (h a) 3))
             (ring_mul k (ring_of_num k 27) (ring_pow k (h b) 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&4 * a pow 3 + &27 * b pow 2 =
    ring_add rational_field
     (ring_mul rational_field (ring_of_num rational_field 4)
       (ring_pow rational_field a 3))
     (ring_mul rational_field (ring_of_num rational_field 27)
       (ring_pow rational_field b 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th [IN_RATIONAL_FIELD]));;

(* ------------------------------------------------------------------------- *)
(* Units of v: x IN v /\ ~(x IN m) for products, powers, negations and       *)
(* quotients of units (atoms from the assumptions, numerals by               *)
(* IN_SUBRING_NUM).                                                          *)
(* ------------------------------------------------------------------------- *)

let PND_UNIT_TAC =
  let acc = FIRST_ASSUM ACCEPT_TAC in
  let rec tac (asl,w as g) =
    let x = lhand(lhand w) in
    let f,args = strip_comb x in
    let fname = if is_const f then fst(dest_const f) else "" in
    (if fname = "ring_mul" && length args = 3 then
       MATCH_MP_TAC PND_UNIT_MUL THEN
       CONJ_TAC THENL [acc; CONJ_TAC THENL [acc; CONJ_TAC THENL [tac; tac]]]
     else if fname = "ring_div" && length args = 3 then
       MATCH_MP_TAC PND_UNIT_DIV THEN
       CONJ_TAC THENL [acc; CONJ_TAC THENL [acc; CONJ_TAC THENL [tac; tac]]]
     else if fname = "ring_pow" && length args = 3 then
       MATCH_MP_TAC PND_UNIT_POW THEN
       CONJ_TAC THENL [acc; CONJ_TAC THENL [acc; tac]]
     else if fname = "ring_neg" && length args = 2 then
       MATCH_MP_TAC PND_UNIT_NEG THEN
       CONJ_TAC THENL [acc; CONJ_TAC THENL [acc; tac]]
     else
       CONJ_TAC THENL
        [acc ORELSE (MATCH_MP_TAC IN_SUBRING_NUM THEN acc); acc]) g in
  tac;;

(* If x + y is in m, x is in m iff y is.                                     *)

let PND_ADD_IN_M = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ring_add k x y IN m
        ==> (x IN m <=> y IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `y = ring_sub k (ring_add k x y) (x:A)` SUBST1_TAC THENL
     [ZCC_PURE_RING_TAC; ASM_SIMP_TAC[]];
    SUBGOAL_THEN `x = ring_sub k (ring_add k x y) (y:A)` SUBST1_TAC THENL
     [ZCC_PURE_RING_TAC; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* VHom and HHom have no common zero mod m at (n,d) unless n, d are in m     *)
(* (3125 is a unit at v).                                                    *)
(* ------------------------------------------------------------------------- *)

let PND_VH_CORE = prove
 (`!(k:A ring) v m n d f hh aa bb.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 3125 IN m) /\ n IN v /\ d IN v /\ f IN v /\
        aa IN v /\ bb IN v /\ hh IN m
        ==> ring_mul k (ring_mul k n d) f IN m
            ==> ring_mul k (ring_of_num k 3125) (ring_pow k d 25) =
                ring_sub k (ring_mul k bb hh) (ring_mul k aa f)
            ==> n IN m \/ d IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_mul k n d:A`;
                 `f:A`] ZCC_VAL_PRIME) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `n:A`; `d:A`]
      ZCC_VAL_PRIME) THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 3125) (ring_pow k d 25) IN (m:A->bool)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN CONJ_TAC THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `d:A`; `25`]
    MRA_VAL_POW_M) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_num k 3125:A`; `ring_pow k d 25:A`]
    ZCC_VAL_PRIME) THEN
  ASM_SIMP_TAC[IN_SUBRING_NUM; IN_SUBRING_POW]);;

let PND_VH_COMMON = prove
 (`!(k:A ring) v m n d.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 3125 IN m) /\ n IN v /\ d IN v /\
        rs_klein_vhom k n d IN m /\ rs_klein_hhom k n d IN m
        ==> n IN m /\ d IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier k /\ d IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(n:A) IN m \/ d IN m` MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `n:A`; `d:A`] PND_VH_CERT) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `rs_klein_vhom k n d IN (m:A->bool)` THEN
    REWRITE_TAC[rs_klein_vhom] THEN
    MATCH_MP_TAC PND_VH_CORE THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `n:A`; `d:A`] PND_HHOM_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `d:A`; `20`]
      MRA_VAL_POW_M);
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `n:A`; `20`]
      MRA_VAL_POW_M)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A Klein datum u of y^2 = x^3 + a x + b with a, b in v and D a unit is in  *)
(* v: otherwise w = 1/u is in m, and w^60 times the datum is                 *)
(* HHom(1,w)^3 D + 6912 a^3 VHom(1,w)^5 = 0 with VHom(1,w) in m, so          *)
(* HHom(1,w) is in m, while HHom(1,w) = 1 mod w.                             *)
(* ------------------------------------------------------------------------- *)

(* c x^n is in m iff x is, for a unit c.                                     *)

let PND_UNIT_FACTOR = prove
 (`!(k:A ring) v m c x n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (c IN v /\ ~(c IN m)) /\ x IN v /\ ~(n = 0)
        ==> (ring_mul k (ring_pow k x n) c IN m <=> x IN m) /\
            (ring_mul k c (ring_pow k x n) IN m <=> x IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow k x n IN (v:A->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k x n IN (m:A->bool) <=> x IN m` ASSUME_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `n:num`]
        MRA_VAL_POW_M);
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `n:num`]
        PND_VAL_POW_IN)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_pow k x n:A`; `c:A`] ZCC_VAL_PRIME) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `c:A`; `ring_pow k x n:A`] ZCC_VAL_PRIME) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At a Klein datum u of y^2 = x^3 + a x + b with a, b, D units of v (2, 3,  *)
(* 5 units): u, H(u), T(u) are units, rs_beta(u) and rs_gamma(u) are in v    *)
(* and rs_beta(u) - u rs_gamma(u) = -T H/(144 u^4 f^4) is a unit.            *)
(* ------------------------------------------------------------------------- *)

let PND_DATUM_UNITS = prove
 (`!(k:A ring) v m a b u.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 2 IN m) /\ ~(ring_of_num k 3 IN m) /\
        ~(ring_of_num k 5 IN m) /\
        a IN v /\ b IN v /\ ~(a IN m) /\ ~(b IN m) /\
        ~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
            (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) IN m) /\
        u IN ring_carrier k /\ rs_klein_datum k a b u
        ==> u IN v /\
            (rs_klein_h k u IN v /\ ~(rs_klein_h k u IN m)) /\
            (rs_klein_t k u IN v /\ ~(rs_klein_t k u IN m)) /\
            rs_beta k u IN v /\ rs_gamma k u IN v /\
            ~(ring_sub k (rs_beta k u) (ring_mul k u (rs_gamma k u)) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] PND_NUMS_NOTIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`; `b:A`; `u:A`]
    PIN_U0_IN_V) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `rs_klein_v k u IN (v:A->bool) /\ rs_klein_h k u IN v /\
    rs_klein_t k u IN v /\
    ring_sub k (ring_add k (ring_pow k u 10)
                 (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
     (ring_1 k) IN v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_klein_v; rs_klein_h; rs_klein_t] THEN
    REPEAT CONJ_TAC THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
    rs_klein_v k u IN ring_carrier k /\ rs_klein_h k u IN ring_carrier k /\
    rs_klein_t k u IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> concl th = `(v:A->bool) SUBSET ring_carrier k`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_klein_v k u IN (m:A->bool) /\ rs_klein_h k u IN m)`
  ASSUME_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u:A`;
                   `ring_1 k:A`] PND_VH_COMMON) THEN
    ASM_SIMP_TAC[RS_KLEIN_VHOM_ONE; RS_KLEIN_HHOM_ONE; IN_SUBRING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(rs_klein_v k u IN (m:A->bool)) /\ ~(rs_klein_h k u IN m)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `~(p /\ q) /\ (q <=> p) ==> ~p /\ ~q`) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rs_klein_datum]) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ring_mul k (ring_pow k (rs_klein_h k u) 3)
        (ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
          (ring_mul k (ring_of_num k 27) (ring_pow k (b:A) 2)))`;
      `ring_mul k (ring_mul k (ring_of_num k 6912) (ring_pow k (a:A) 3))
        (ring_pow k (rs_klein_v k u) 5)`] PND_ADD_IN_M) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
        (ring_mul k (ring_of_num k 27) (ring_pow k (b:A) 2))`;
      `rs_klein_h k (u:A)`; `3`] PND_UNIT_FACTOR) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ring_mul k (ring_of_num k 6912) (ring_pow k (a:A) 3)`;
      `rs_klein_v k (u:A)`; `5`] PND_UNIT_FACTOR) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
    CONJ_TAC THENL [PND_UNIT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL [ZCC_VIN_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:A) IN v /\ ~(u IN m) /\
    ring_sub k (ring_add k (ring_pow k u 10)
                 (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
     (ring_1 k) IN v /\
    ~(ring_sub k (ring_add k (ring_pow k u 10)
                   (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
       (ring_1 k) IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(rs_klein_v k u IN (m:A->bool))` THEN
    REWRITE_TAC[rs_klein_v] THENL
     [USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS);
      USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(rs_klein_t k u IN (m:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `rs_klein_h k (u:A)`;
                   `rs_klein_t k (u:A)`; `rs_klein_v k (u:A)`]
      PND_BT_IDENTITY) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RS_KLEIN_IDENTITY] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [rs_klein_datum]);
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_num k 27)
       (ring_mul k (ring_pow k b 2) (ring_pow k (rs_klein_h k u) 3)) IN
      (v:A->bool) /\
      ~(ring_mul k (ring_of_num k 27)
         (ring_mul k (ring_pow k b 2) (ring_pow k (rs_klein_h k u) 3)) IN m)`
    MP_TAC THENL [PND_UNIT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    CONJ_TAC THENL [ZCC_VIN_TAC; ALL_TAC] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    CONJ_TAC THENL [ZCC_VIN_TAC; ALL_TAC] THEN
    MATCH_MP_TAC PND_VAL_POW_IN THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ring_mul k (ring_mul k (ring_of_num k 144) (ring_pow k u 4))
      (ring_pow k
        (ring_sub k (ring_add k (ring_pow k u 10)
                      (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
          (ring_1 k)) 4) IN (v:A->bool) /\
     ~(ring_mul k (ring_mul k (ring_of_num k 144) (ring_pow k u 4))
        (ring_pow k
          (ring_sub k (ring_add k (ring_pow k u 10)
                        (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
            (ring_1 k)) 4) IN m)) /\
    (ring_mul k (ring_of_num k 144)
      (ring_pow k
        (ring_sub k (ring_add k (ring_pow k u 10)
                      (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
          (ring_1 k)) 4) IN v /\
     ~(ring_mul k (ring_of_num k 144)
        (ring_pow k
          (ring_sub k (ring_add k (ring_pow k u 10)
                        (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
            (ring_1 k)) 4) IN m))`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN PND_UNIT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rs_beta] THEN MATCH_MP_TAC PND_DIV_IN_V THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
    REWRITE_TAC[rs_gamma] THEN MATCH_MP_TAC PND_DIV_IN_V THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] RS_BETA_SUB_GAMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_neg k (ring_mul k (rs_klein_t k u) (rs_klein_h k u)))
     (ring_mul k (ring_mul k (ring_of_num k 144) (ring_pow k u 4))
       (ring_pow k
         (ring_sub k (ring_add k (ring_pow k u 10)
                       (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
           (ring_1 k)) 4)) IN (v:A->bool) /\
    ~(ring_div k (ring_neg k (ring_mul k (rs_klein_t k u) (rs_klein_h k u)))
       (ring_mul k (ring_mul k (ring_of_num k 144) (ring_pow k u 4))
         (ring_pow k
           (ring_sub k (ring_add k (ring_pow k u 10)
                         (ring_mul k (ring_of_num k 11) (ring_pow k u 5)))
             (ring_1 k)) 4)) IN m)`
  (fun th -> REWRITE_TAC[th]) THEN
  PND_UNIT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The core: at such a place the two values are not both in m. Otherwise     *)
(* HHom(N,D), THom(N,D) and so VHom(N,D) are in m (N = rs_num, D = rs_den),  *)
(* so N, D are in m; but the determinant rs_beta - u0 rs_gamma of (N,D) in   *)
(* terms of (t,1) is a unit.                                                 *)
(* ------------------------------------------------------------------------- *)

let PND_DET_NUM_DEN = prove
 (`!(k:A ring) u l t.
        u IN ring_carrier k /\ l IN ring_carrier k /\ t IN ring_carrier k
        ==> ring_sub k
             (ring_mul k (ring_add k (rs_beta k u) (ring_mul k l u))
               (rs_den k u l t))
             (ring_mul k (ring_add k (rs_gamma k u) l) (rs_num k u l t)) =
            ring_sub k (rs_beta k u) (ring_mul k u (rs_gamma k u))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_num; rs_den] THEN
  MATCH_MP_TAC PND_DET_IDENTITY THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[rs_beta; rs_gamma; rs_klein_t] THEN CONJ_TAC THEN
  RING_CARRIER_TAC);;

let PND_CORE = prove
 (`!(k:A ring) v m a b u0 l t.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 2 IN m) /\ ~(ring_of_num k 3 IN m) /\
        ~(ring_of_num k 5 IN m) /\
        a IN v /\ b IN v /\ ~(a IN m) /\ ~(b IN m) /\
        ~(ring_add k (ring_mul k (ring_of_num k 4) (ring_pow k a 3))
            (ring_mul k (ring_of_num k 27) (ring_pow k b 2)) IN m) /\
        l IN v /\ t IN v /\ u0 IN ring_carrier k /\ rs_klein_datum k a b u0
        ==> ~(rs_family_a k a u0 l t IN m /\ rs_family_b k b u0 l t IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] PND_NUMS_NOTIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`; `b:A`;
                 `u0:A`] PND_DATUM_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `rs_num k u0 l t IN (v:A->bool) /\ rs_den k u0 l t IN v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_num; rs_den] THEN CONJ_TAC THEN ZCC_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_klein_vhom k (rs_num k u0 l t) (rs_den k u0 l t) IN (v:A->bool) /\
    rs_klein_hhom k (rs_num k u0 l t) (rs_den k u0 l t) IN v /\
    rs_klein_thom k (rs_num k u0 l t) (rs_den k u0 l t) IN v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_klein_vhom; rs_klein_hhom; rs_klein_thom] THEN
    REPEAT CONJ_TAC THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
    l IN ring_carrier k /\ t IN ring_carrier k /\
    rs_num k u0 l t IN ring_carrier k /\ rs_den k u0 l t IN ring_carrier k /\
    rs_klein_hhom k (rs_num k u0 l t) (rs_den k u0 l t) IN ring_carrier k /\
    rs_klein_thom k (rs_num k u0 l t) (rs_den k u0 l t) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> concl th = `(v:A->bool) SUBSET ring_carrier k`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rs_family_a; rs_family_b] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rs_klein_hhom k (rs_num k u0 l t) (rs_den k u0 l t) IN (m:A->bool) /\
    rs_klein_thom k (rs_num k u0 l t) (rs_den k u0 l t) IN m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
        `ring_mul k a (rs_klein_hhom k (rs_num k u0 l t)
                        (rs_den k u0 l t)):A`;
        `rs_klein_h k (u0:A)`] PND_DIV_IN_M) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`;
        `rs_klein_hhom k (rs_num k u0 l t) (rs_den k u0 l t):A`]
        ZCC_VAL_PRIME);
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
        `ring_mul k b (rs_klein_thom k (rs_num k u0 l t)
                        (rs_den k u0 l t)):A`;
        `rs_klein_t k (u0:A)`] PND_DIV_IN_M) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `b:A`;
        `rs_klein_thom k (rs_num k u0 l t) (rs_den k u0 l t):A`]
        ZCC_VAL_PRIME)] THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_klein_vhom k (rs_num k u0 l t) (rs_den k u0 l t) IN (m:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ring_of_num k 1728:A`;
      `rs_klein_vhom k (rs_num k u0 l t) (rs_den k u0 l t):A`; `5`]
      PND_UNIT_FACTOR) THEN
    ASM_SIMP_TAC[IN_SUBRING_NUM; ARITH_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `rs_num k u0 l t:A`; `rs_den k u0 l t:A`]
      FPD_KLEIN_HOM_IDENTITY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
    CONJ_TAC THEN MATCH_MP_TAC PND_VAL_POW_IN THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `rs_num k u0 l t:A`;
                 `rs_den k u0 l t:A`] PND_VH_COMMON) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `~(ring_sub k (rs_beta k u0) (ring_mul k u0 (rs_gamma k u0)) IN
      (m:A->bool))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`; `l:A`; `t:A`] PND_DET_NUM_DEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
  CONJ_TAC THEN USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: a place (v,m) of k over p                               *)
(* (VALUATION_SUBRING_OVER_PRIME) and PND_CORE at h a, h b, h l, h t0.       *)
(* ------------------------------------------------------------------------- *)

let PND_NDIV_30 = prove
 (`!p:num. ~(p divides 30)
           ==> ~(p divides 2) /\ ~(p divides 3) /\ ~(p divides 5)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((p:num) divides 30)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THENL
   [EXISTS_TAC `2`; EXISTS_TAC `3`; EXISTS_TAC `5`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV);;

let RS_FAMILY_VALUES_NOT_BOTH_DIV = prove
 (`!(k:A ring) h a b l u0 ca cb p t0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_monomorphism(rational_field,k) h /\ integer a /\ integer b /\
        integer l /\ u0 IN ring_carrier k /\ rs_klein_datum k (h a) (h b) u0 /\
        (!i. rational(ca i)) /\ (!i. rational(cb i)) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k (h a) u0 (h l) t =
         ring_sum k (0..20) (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
         rs_family_b k (h b) u0 (h l) t =
         ring_sum k (0..30) (\i. ring_mul k (h(cb i)) (ring_pow k t i))) /\
        prime p /\ ~(p divides 30) /\ ~rat_pmult p 1 a /\ ~rat_pmult p 1 b /\
        ~rat_pmult p 1 (&4 * a pow 3 + &27 * b pow 2) /\ integer t0
        ==> ~(rat_pmult p 1 (sum (0..20) (\i. ca i * t0 pow i)) /\
              rat_pmult p 1 (sum (0..30) (\i. cb i * t0 pow i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num k 2 IN (m:A->bool)) /\ ~(ring_of_num k 3 IN m) /\
    ~(ring_of_num k 5 IN m)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN
    MATCH_MP_TAC PND_NDIV_30 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `integer(&4 * a pow 3 + &27 * b pow 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  MAP_EVERY (fun x ->
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `v:A->bool`; `m:A->bool`;
                   `p:num`; x] PND_H_INT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`a:real`; `b:real`; `l:real`; `t0:real`;
    `&4 * a pow 3 + &27 * b pow 2`] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:real`; `b:real`] PND_H_DISC) THEN
  ASM_SIMP_TAC[RATIONAL_INTEGER] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN
   `rs_family_a k ((h:real->A) a) u0 (h l) (h t0) =
    h(sum (0..20) (\i. ca i * t0 pow i)) /\
    rs_family_b k (h b) u0 (h l) (h t0) =
    h(sum (0..30) (\i. cb i * t0 pow i))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `ca:num->real`; `t0:real`;
                   `20`] PND_H_SUM) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `cb:num->real`; `t0:real`;
                   `30`] PND_H_SUM) THEN
    ASM_SIMP_TAC[RATIONAL_INTEGER] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> concl th = `(v:A->bool) SUBSET ring_carrier k`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `(h:real->A) a`;
                 `(h:real->A) b`; `u0:A`; `(h:real->A) l`; `(h:real->A) t0`]
    PND_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC PND_H_PMULT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `p:num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Semistable integral models of the members.                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Sums at t = 0 and the values at t0 = s e as integers congruent mod s.     *)
(* ------------------------------------------------------------------------- *)

let RSS_RING_SUM_AT_ZERO = prove
 (`!(k:A ring) c N.
        (!i. c i IN ring_carrier k)
        ==> ring_sum k (0..N)
             (\i. ring_mul k (c i) (ring_pow k (ring_0 k) i)) = c 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`N:num`,`N:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES_NUMSEG; RING_POW_ZERO; NOT_SUC; LE_0;
               RING_MUL_RID; RING_MUL_RZERO; RING_0; RING_ADD_RZERO]);;

let RSS_SUM_INT_SHIFT = prove
 (`!(c:num->real) (a:int) (s:int) (e:int) (t0:int) N.
        t0 = s * e /\ c 0 = real_of_int a /\
        (!i. 1 <= i ==> integer(c i * real_of_int e))
        ==> ?A:int. sum (0..N) (\i. c i * real_of_int t0 pow i) =
                    real_of_int A /\
                    s divides (A - a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "int"))) THEN
  SPEC_TAC(`N:num`,`N:num`) THEN INDUCT_TAC THENL
   [EXISTS_TAC `a:int` THEN
    ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; real_pow; REAL_MUL_RID] THEN
    REWRITE_TAC[INT_SUB_REFL; INT_DIVIDES_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `A0:int` STRIP_ASSUME_TAC) THEN
  USE_THEN "int" (MP_TAC o SPEC `SUC N`) THEN
  REWRITE_TAC[ARITH_RULE `1 <= SUC N`; int_rep] THEN
  ABBREV_TAC `j = int_of_real(c(SUC N) * real_of_int e)` THEN DISCH_TAC THEN
  EXISTS_TAC `(A0 + s * j * (s * e) pow N):int` THEN
  ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; real_pow] THEN
    REAL_ARITH_TAC;
    UNDISCH_TAC `s divides (A0 - a:int)` THEN
    SPEC_TAC(`(j * (s * e) pow N):int`,`w:int`) THEN CONV_TAC INTEGER_RULE]);;

let RSS_DIVIDES_FACTORS = prove
 (`!q x a b d:int.
        ~(q divides (x * a * b * d))
        ==> ~(q divides x) /\ ~(q divides a) /\ ~(q divides b) /\
            ~(q divides d)`,
  MESON_TAC[INT_DIVIDES_LMUL; INT_DIVIDES_RMUL]);;

let RSS_SHIFT_DIVIDES_A = prove
 (`!n x y c:int.
        (&93312 * n) divides (x - y) /\ y = --(&27) * c
        ==> (&46656 * n) divides (x + &27 * c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `z:int`) SUBST_ALL_TAC) THEN
  EXISTS_TAC `&2 * z:int` THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let RSS_SHIFT_DIVIDES_B = prove
 (`!n x y c:int.
        (&93312 * n) divides (x - y) /\ y = --(&54) * c
        ==> (&93312 * n) divides (x + &54 * c)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The family at t = 0 is (a, b), so ca 0 = a and cb 0 = b.                  *)
(* ------------------------------------------------------------------------- *)

let RSS_FAMILY_AT_ZERO = prove
 (`!(k:A ring) a b u0 l.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ l IN ring_carrier k /\
        rs_klein_datum k a b u0
        ==> rs_family_a k a u0 l (ring_0 k) = a /\
            rs_family_b k b u0 l (ring_0 k) = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k 2 = ring_0 (k:A ring)) /\
                ~(ring_of_num k 3 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `rs_beta k u0 IN ring_carrier k /\
                rs_gamma k u0 IN ring_carrier k /\
                rs_klein_h k u0 IN ring_carrier k /\
                rs_klein_t k (u0:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_beta; rs_gamma; rs_klein_h; rs_klein_t] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rs_num k u0 l (ring_0 k) = u0 /\
                rs_den k u0 l (ring_0 k) = ring_1 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_num; rs_den] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD; RING_MUL; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rs_family_a; rs_family_b; RS_KLEIN_HHOM_ONE;
               RS_KLEIN_THOM_ONE] THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `a = ring_0 (k:A ring)` THENL
     [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
      MATCH_MP_TAC FIELD_DIV_MUL_CANCEL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RS_KLEIN_DATUM_H_NZ THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[]];
    ASM_CASES_TAC `b = ring_0 (k:A ring)` THENL
     [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
      MATCH_MP_TAC FIELD_DIV_MUL_CANCEL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RS_KLEIN_DATUM_T_NZ THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[]]]);;

let RSS_COEFF_ZERO = prove
 (`!(k:A ring) h a b l u0 ca cb.
        field k /\ ring_char k = 0 /\
        ring_monomorphism(rational_field,k) h /\ rational a /\ rational b /\
        rational l /\ u0 IN ring_carrier k /\
        rs_klein_datum k (h a) (h b) u0 /\
        (!i. rational(ca i)) /\ (!i. rational(cb i)) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k (h a) u0 (h l) t =
         ring_sum k (0..20) (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
         rs_family_b k (h b) u0 (h l) t =
         ring_sum k (0..30) (\i. ring_mul k (h(cb i)) (ring_pow k t i)))
        ==> ca 0 = a /\ cb 0 = b`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fld ch mono ra rb rl u0 dat rca rcb fam" THEN
  SUBGOAL_THEN `!x. rational x ==> (h:real->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:real->A) a = h(ca 0) /\ (h:real->A) b = h(cb 0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fam" (MP_TAC o SPEC `ring_0 (k:A ring)`) THEN
    REWRITE_TAC[RING_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a`; `(h:real->A) b`; `u0:A`;
                   `(h:real->A) l`] RSS_FAMILY_AT_ZERO) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\i:num. (h:real->A)(ca i)`; `20`]
      RSS_RING_SUM_AT_ZERO)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\i:num. (h:real->A)(cb i)`; `30`]
      RSS_RING_SUM_AT_ZERO)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "mono" (MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism]) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integer form of RS_FAMILY_VALUES_NOT_BOTH_DIV; the semistable model   *)
(* by congruence.                                                            *)
(* ------------------------------------------------------------------------- *)

let RSS_NOT_BOTH_DIV_INT = prove
 (`!(k:A ring) h (a:int) (b:int) l u0 ca cb (t0:int) (AA:int) (BB:int) q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_monomorphism(rational_field,k) h /\ integer l /\
        u0 IN ring_carrier k /\
        rs_klein_datum k (h(real_of_int a)) (h(real_of_int b)) u0 /\
        (!i. rational(ca i)) /\ (!i. rational(cb i)) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k (h (real_of_int a)) u0 (h l) t =
         ring_sum k (0..20) (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
         rs_family_b k (h (real_of_int b)) u0 (h l) t =
         ring_sum k (0..30) (\i. ring_mul k (h(cb i)) (ring_pow k t i))) /\
        sum (0..20) (\i. ca i * real_of_int t0 pow i) = real_of_int AA /\
        sum (0..30) (\i. cb i * real_of_int t0 pow i) = real_of_int BB /\
        prime q /\
        ~((&q:int) divides (&30 * a * b * (&4 * a pow 3 + &27 * b pow 2))) /\
        (&q:int) divides AA
        ==> ~((&q:int) divides BB)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&q:int`; `&30:int`; `a:int`; `b:int`;
                 `(&4 * a pow 3 + &27 * b pow 2):int`]
    RSS_DIVIDES_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `l:real`; `u0:A`; `ca:num->real`; `cb:num->real`; `q:num`;
                 `real_of_int t0`] RS_FAMILY_VALUES_NOT_BOTH_DIV) THEN
  SUBGOAL_THEN
   `&4 * real_of_int a pow 3 + &27 * real_of_int b pow 2 =
    real_of_int(&4 * a pow 3 + &27 * b pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RAT_PMULT_INT; num_divides; INTEGER_REAL_OF_INT]);;

let RSS_CORE = prove
 (`!A1 A2 A3 A4 A6 (a:int) (b:int) (d:int) (n:int) (AA:int) (BB:int).
        (!q. prime q /\
         (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) ==>
         ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        a = --(&27) * ec_c4(integer_ring,A1,A2,A3,A4,A6) /\
        b = --(&54) * ec_c6(integer_ring,A1,A2,A3,A4,A6) /\
        (!q. prime q /\
         (&q:int) divides (&30 * a * b * d) ==> (&q:int) divides n) /\
        (&93312 * n) divides (AA - a) /\ (&93312 * n) divides (BB - b) /\
        (!q. prime q /\ ~((&q:int) divides (&30 * a * b * d)) /\
             (&q:int) divides AA ==> ~((&q:int) divides BB))
        ==> ?C4 C6. ec_rational_model
             (&0,&0,&0,real_of_int AA,real_of_int BB)
             (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int C4,
              real_of_int C6) /\
            (!q. prime q /\
             (&q:int) divides ec_disc(integer_ring,A1,A2,A3,C4,C6) ==>
             ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,C4,C6)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ss a b n dA dB nd" THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `AA:int`;
                `BB:int`; `n:int`] EC_INTEGRAL_MODEL_OF_SHORT_CONGRUENT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RSS_SHIFT_DIVIDES_A THEN EXISTS_TAC `a:int`;
      MATCH_MP_TAC RSS_SHIFT_DIVIDES_B THEN EXISTS_TAC `b:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C4:int` (X_CHOOSE_THEN `C6:int`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "A")
      (LABEL_TAC "B"))))))) THEN
  MAP_EVERY EXISTS_TAC [`C4:int`; `C6:int`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                `A1:int`; `A2:int`; `A3:int`; `C4:int`; `C6:int`; `n:int`]
    EC_SEMISTABLE_OF_CONGRUENT) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[INT_CONG_REFL] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&q:int) divides AA /\ (&q:int) divides BB`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "A" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "B" (SUBST1_TAC o SYM) THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "n" (MP_TAC o SPEC `q:num`) THEN
  REMOVE_THEN "nd" (MP_TAC o SPEC `q:num`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let RS_MEMBER_SEMISTABLE_MODEL = prove
 (`!(k:A ring) h A1 A2 A3 A4 A6 (a:int) (b:int) (d:int) u0 l ca cb n K m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_monomorphism(rational_field,k) h /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (!q. prime q /\
         (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) ==>
         ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))) /\
        a = --(&27) * ec_c4(integer_ring,A1,A2,A3,A4,A6) /\
        b = --(&54) * ec_c6(integer_ring,A1,A2,A3,A4,A6) /\
        d = &4 * a pow 3 + &27 * b pow 2 /\ integer l /\
        u0 IN ring_carrier k /\
        rs_klein_datum k (h(real_of_int a)) (h(real_of_int b)) u0 /\
        (!i. rational(ca i)) /\ (!i. rational(cb i)) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k (h (real_of_int a)) u0 (h l) t =
         ring_sum k (0..20) (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
         rs_family_b k (h (real_of_int b)) u0 (h l) t =
         ring_sum k (0..30) (\i. ring_mul k (h(cb i)) (ring_pow k t i))) /\
        (!q. prime q /\
         (&q:int) divides (&30 * a * b * d) ==> (&q:int) divides n) /\
        (!i. 1 <= i ==> integer(ca i * real_of_int K) /\
                        integer(cb i * real_of_int K))
        ==> ?C4 C6. ec_rational_model
             (&0,&0,&0,
              sum (0..20) (\i. ca i * real_of_int(&93312 * n * K * m) pow i),
              sum (0..30) (\i. cb i * real_of_int(&93312 * n * K * m) pow i))
             (real_of_int A1,real_of_int A2,real_of_int A3,real_of_int C4,
              real_of_int C6) /\
            (!q. prime q /\
             (&q:int) divides ec_disc(integer_ring,A1,A2,A3,C4,C6) ==>
             ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,C4,C6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th -> let c = concl th in
    if is_eq c && is_var(lhs c) && not(is_var(rhs c)) then SYM th else th) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int a`; `real_of_int b`;
                 `l:real`; `u0:A`; `ca:num->real`; `cb:num->real`]
    RSS_COEFF_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
    MATCH_MP_TAC RATIONAL_INTEGER THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`ca:num->real`; `a:int`; `&93312 * n:int`; `K * m:int`;
                `&93312 * n * K * m:int`; `20`] RSS_SUM_INT_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_MUL_ASSOC] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[int_mul_th; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC INTEGER_MUL THEN ASM_SIMP_TAC[INTEGER_REAL_OF_INT];
    DISCH_THEN(X_CHOOSE_THEN `AA:int` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`cb:num->real`; `b:int`; `&93312 * n:int`; `K * m:int`;
                `&93312 * n * K * m:int`; `30`] RSS_SUM_INT_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_MUL_ASSOC] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[int_mul_th; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC INTEGER_MUL THEN ASM_SIMP_TAC[INTEGER_REAL_OF_INT];
    DISCH_THEN(X_CHOOSE_THEN `BB:int` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `a:int`;
                `b:int`; `d:int`; `n:int`; `AA:int`; `BB:int`] RSS_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a:int`; `b:int`; `l:real`;
                   `u0:A`; `ca:num->real`; `cb:num->real`;
                   `&93312 * n * K * m:int`; `AA:int`; `BB:int`; `q:num`]
      RSS_NOT_BOTH_DIV_INT) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_rsintegral_iface;;
type_invention_error := ellport_rsintegral_tie;;
