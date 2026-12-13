(* ========================================================================= *)
(* The Rubin-Silverberg family, part 4: psi_3 of the generic curves has no   *)
(* root.                                                                     *)
(*                                                                           *)
(*   rational function fields K(tt) (ec_ratfunc_field): Moebius images of    *)
(*   the generator are generators (RS_RATFUNC_MOEBIUS), and K[tt] is         *)
(*   integrally closed in K(tt) (RS_RATFUNC_INTEGRAL_ROOT)                   *)
(*   psi_3 of the Klein curve over K(tt) has no root                         *)
(*   (RS_KLEIN_PSI3_NO_ROOT): a root is a polynomial of degree <= 10 whose   *)
(*   rotations by fifth roots of unity are again roots, so it only has       *)
(*   exponents 0, 5, 10, and no such polynomial is a root                    *)
(*   the same for the generic member (RS_MEMBER_PSI3_NO_ROOT) and, pointwise *)
(*   over Q, for the rational family (RS_FAMILY_PSI3_NOT_ZERO)               *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/rsgeneric.ml";;
needs "Elliptic/ecthreefive.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_rspsi3_iface = !the_interface;;
let ellport_rspsi3_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definition: the rational function field K(tt).                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Definition: the rational function field K(tt).                            *)
(* ------------------------------------------------------------------------- *)

(* L is the rational function field K(tt): iota embeds K, tt is              *)
(* transcendental over K, and every element of L is a quotient of            *)
(* polynomials in tt.                                                        *)
let ec_ratfunc_field = new_definition
 `ec_ratfunc_field (K:A ring,L:C ring) (iota:A->C) (tt:C) <=>
        field K /\
        field L /\
        ring_monomorphism(K,L) iota /\
        tt IN ring_carrier L /\
        (!p. p IN ring_carrier(poly_ring K (:1)) /\
         poly_extend (K,L) iota (\v. tt) p = ring_0 L ==>
         p = ring_0 (poly_ring K (:1))) /\
        (!f. f IN ring_carrier L ==>
         ?p q. p IN ring_carrier(poly_ring K (:1)) /\
         q IN ring_carrier(poly_ring K (:1)) /\
         ~(q = ring_0 (poly_ring K (:1))) /\
         ring_mul L (poly_extend (K,L) iota (\v. tt) q) f =
         poly_extend (K,L) iota (\v. tt) p)`;;

(* ------------------------------------------------------------------------- *)
(* Rational function fields: Moebius generators, integral closure.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* One term of a homogenized sum.                                            *)
(* ------------------------------------------------------------------------- *)

let RFG_TERM_LEMMA = prove
 (`!(L:C ring) c v z i j.
        c IN ring_carrier L /\ v IN ring_carrier L /\ z IN ring_carrier L
        ==> ring_mul L c (ring_mul L (ring_pow L (ring_mul L v z) i)
                                     (ring_pow L v j)) =
            ring_mul L (ring_pow L v (i + j)) (ring_mul L c (ring_pow L z i))`,
  SIMP_TAC[RING_MUL_POW; RING_POW_ADD] THEN REPEAT STRIP_TAC THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Evaluating the homogenized substitution of p.                             *)
(* ------------------------------------------------------------------------- *)

let RFG_HOMOG_EXTEND = prove
 (`!(K:A ring) (L:C ring) (iota:A->C) p n aa bb y z.
        ring_homomorphism(K,L) iota /\
        p IN ring_carrier(poly_ring K (:1)) /\ poly_deg K p <= n /\
        aa IN ring_carrier(poly_ring K (:1)) /\
        bb IN ring_carrier(poly_ring K (:1)) /\
        y IN ring_carrier L /\ z IN ring_carrier L /\
        ring_mul L (poly_extend (K,L) iota (\v. y) bb) z =
        poly_extend (K,L) iota (\v. y) aa
        ==> poly_extend (K,L) iota (\v. y)
             (ring_sum (poly_ring K (:1)) (0..n)
               (\i. ring_mul (poly_ring K (:1)) (poly_const K (coeff i p))
                     (ring_mul (poly_ring K (:1))
                       (ring_pow (poly_ring K (:1)) aa i)
                       (ring_pow (poly_ring K (:1)) bb (n - i))))) =
            ring_mul L (ring_pow L (poly_extend (K,L) iota (\v. y) bb) n)
                       (poly_extend (K,L) iota (\v. z) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. y))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. coeff i (p:(1->num)->A) IN ring_carrier K` ASSUME_TAC THENL
   [ASM_MESON_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier K ==> (iota:A->C) c IN ring_carrier L`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `\v:1. (z:C)`;
                 `p:(1->num)->A`] POLY_EXTEND_UNIVARIATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ring_sum L (0..poly_deg K (p:(1->num)->A))
     (\i. ring_mul L ((iota:A->C) (coeff i p)) (ring_pow L (z:C) i)) =
   ring_sum L (0..n)
     (\i. ring_mul L (iota (coeff i p)) (ring_pow L z i))` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `p:(1->num)->A`; `i:num`] COEFF_GT_DEG) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism(K:A ring,L:C ring) iota`)] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM
   (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. y))`)) o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; POLY_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; POLY_EXTEND];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG; o_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. y))`);
    MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. y))`);
    RING_MUL; RING_POW; POLY_CONST; POLY_EXTEND_CONST] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN `(n:num) = i + (n - i)` (fun th ->
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RFG_TERM_LEMMA THEN ASM_SIMP_TAC[POLY_EXTEND]);;

(* ------------------------------------------------------------------------- *)
(* Linear polynomials a X + b and their values.                              *)
(* ------------------------------------------------------------------------- *)

let RFG_LINEAR_EXTEND = prove
 (`!(K:A ring) (L:C ring) (iota:A->C) a b y.
        ring_homomorphism(K,L) iota /\ a IN ring_carrier K /\
        b IN ring_carrier K /\ y IN ring_carrier L
        ==> ring_add (poly_ring K (:1))
             (ring_mul (poly_ring K (:1)) (poly_const K a) (poly_var K one))
             (poly_const K b) IN ring_carrier(poly_ring K (:1)) /\
            poly_extend (K,L) iota (\v. y)
             (ring_add (poly_ring K (:1))
               (ring_mul (poly_ring K (:1)) (poly_const K a) (poly_var K one))
               (poly_const K b)) =
            ring_add L (ring_mul L (iota a) y) (iota b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. y))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; POLY_CONST; POLY_VAR_UNIV] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. y))`);
    MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. y))`);
    RING_ADD; RING_MUL; POLY_CONST; POLY_VAR_UNIV;
    POLY_EXTEND_CONST; POLY_EXTEND_VAR]);;

(* ------------------------------------------------------------------------- *)
(* a tt + b <> 0 unless a = b = 0 (transcendence of tt).                     *)
(* ------------------------------------------------------------------------- *)

let RFG_LINEAR_NONZERO = prove
 (`!(K:A ring) (L:C ring) iota tt a b.
        ec_ratfunc_field (K,L) iota tt /\ a IN ring_carrier K /\
        b IN ring_carrier K /\ ~(a = ring_0 K /\ b = ring_0 K)
        ==> ~(ring_add L (ring_mul L (iota a) tt) (iota b) = ring_0 L)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_ratfunc_field] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `a:A`; `b:A`; `tt:C`]
    RFG_LINEAR_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_add (poly_ring K (:1))
      (ring_mul (poly_ring K (:1)) (poly_const K a) (poly_var K one))
      (poly_const (K:A ring) b)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier K ==>
        ring_add K (ring_mul K a c) b = ring_0 (K:A ring)`
  MP_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `K:A ring`; `I:A->A`; `a:A`; `b:A`; `c:A`]
      RFG_LINEAR_EXTEND) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 POLY_CLAUSES))] THEN
    SIMP_TAC[POLY_EXTEND_0; RING_HOMOMORPHISM_I];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 K:A`) THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_ADD_LZERO];
      DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 K:A`) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_RID; RING_ADD_RZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities for w = (a t + b)/(g t + dd).                             *)
(* ------------------------------------------------------------------------- *)

let RFG_MOEB_IDS_W = prove
 (`!(L:C ring) a b g dd t w.
        a IN ring_carrier L /\ b IN ring_carrier L /\ g IN ring_carrier L /\
        dd IN ring_carrier L /\ t IN ring_carrier L /\ w IN ring_carrier L /\
        ring_mul L (ring_add L (ring_mul L g t) dd) w =
        ring_add L (ring_mul L a t) b
        ==> ring_mul L (ring_add L (ring_mul L (ring_neg L g) w) a) t =
            ring_add L (ring_mul L dd w) (ring_neg L b) /\
            ring_mul L (ring_add L (ring_mul L (ring_neg L g) w) a)
                       (ring_add L (ring_mul L g t) dd) =
            ring_sub L (ring_mul L a dd) (ring_mul L b g)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Ring identities for the inverse point s.                                  *)
(* ------------------------------------------------------------------------- *)

let RFG_MOEB_IDS_S = prove
 (`!(L:C ring) a b g dd t s.
        a IN ring_carrier L /\ b IN ring_carrier L /\ g IN ring_carrier L /\
        dd IN ring_carrier L /\ t IN ring_carrier L /\ s IN ring_carrier L /\
        ring_mul L (ring_add L (ring_mul L (ring_neg L g) t) a) s =
        ring_add L (ring_mul L dd t) (ring_neg L b)
        ==> ring_mul L (ring_add L (ring_mul L g s) dd) t =
            ring_add L (ring_mul L a s) b /\
            ring_mul L (ring_add L (ring_mul L g s) dd)
                       (ring_add L (ring_mul L (ring_neg L g) t) a) =
            ring_sub L (ring_mul L a dd) (ring_mul L b g)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Transcendence of w from that of tt.                                       *)
(* ------------------------------------------------------------------------- *)

let RFG_TRANSC_TRANSFER = prove
 (`!(K:A ring) (L:C ring) iota tt w s aa bb.
        ec_ratfunc_field (K,L) iota tt /\
        aa IN ring_carrier(poly_ring K (:1)) /\
        bb IN ring_carrier(poly_ring K (:1)) /\
        w IN ring_carrier L /\ s IN ring_carrier L /\
        ring_mul L (poly_extend (K,L) iota (\v. tt) bb) w =
        poly_extend (K,L) iota (\v. tt) aa /\
        ring_mul L (poly_extend (K,L) iota (\v. s) bb) tt =
        poly_extend (K,L) iota (\v. s) aa /\
        ~(poly_extend (K,L) iota (\v. s) bb = ring_0 L)
        ==> !p. p IN ring_carrier(poly_ring K (:1)) /\
                poly_extend (K,L) iota (\v. w) p = ring_0 L
                ==> p = ring_0(poly_ring K (:1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_ratfunc_field] THEN
  STRIP_TAC THEN X_GEN_TAC `p:(1->num)->A` THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `integral_domain(L:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. s))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `n = poly_deg K (p:(1->num)->A)` THEN
  ABBREV_TAC `H = ring_sum (poly_ring K (:1)) (0..n)
     (\i. ring_mul (poly_ring K (:1))
           (poly_const K (coeff i (p:(1->num)->A)))
       (ring_mul (poly_ring K (:1)) (ring_pow (poly_ring K (:1)) aa i)
         (ring_pow (poly_ring K (:1)) bb (n - i))))` THEN
  SUBGOAL_THEN `H IN ring_carrier(poly_ring (K:A ring) (:1))` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `p:(1->num)->A`;
                 `n:num`; `aa:(1->num)->A`;
                 `bb:(1->num)->A`; `tt:C`; `w:C`] RFG_HOMOG_EXTEND) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; POLY_EXTEND] THEN DISCH_TAC THEN
  SUBGOAL_THEN `H = ring_0(poly_ring (K:A ring) (:1))` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `p:(1->num)->A`;
                 `n:num`; `aa:(1->num)->A`;
                 `bb:(1->num)->A`; `s:C`; `tt:C`] RFG_HOMOG_EXTEND) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
   (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. s))`)] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; POLY_EXTEND;
               INTEGRAL_DOMAIN_POW_EQ_0] THEN
  DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* K(w) contains everything when tt is a Moebius image of w.                 *)
(* ------------------------------------------------------------------------- *)

let RFG_GEN_TRANSFER = prove
 (`!(K:A ring) (L:C ring) iota tt w aa bb.
        ec_ratfunc_field (K,L) iota tt /\
        aa IN ring_carrier(poly_ring K (:1)) /\
        bb IN ring_carrier(poly_ring K (:1)) /\
        w IN ring_carrier L /\
        ring_mul L (poly_extend (K,L) iota (\v. w) bb) tt =
        poly_extend (K,L) iota (\v. w) aa /\
        ~(poly_extend (K,L) iota (\v. w) bb = ring_0 L)
        ==> !f. f IN ring_carrier L
                ==> ?p q. p IN ring_carrier(poly_ring K (:1)) /\
                          q IN ring_carrier(poly_ring K (:1)) /\
                          ~(q = ring_0 (poly_ring K (:1))) /\
                          ring_mul L (poly_extend (K,L) iota (\v. w) q) f =
                          poly_extend (K,L) iota (\v. w) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_ratfunc_field] THEN
  STRIP_TAC THEN X_GEN_TAC `f:C` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `integral_domain(L:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. w))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:(1->num)->A`
   (X_CHOOSE_THEN `q0:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `n = poly_deg K (p0:(1->num)->A) + poly_deg K (q0:(1->num)->A)` THEN
  ABBREV_TAC `Hp = ring_sum (poly_ring K (:1)) (0..n)
     (\i. ring_mul (poly_ring K (:1))
           (poly_const K (coeff i (p0:(1->num)->A)))
       (ring_mul (poly_ring K (:1)) (ring_pow (poly_ring K (:1)) aa i)
         (ring_pow (poly_ring K (:1)) bb (n - i))))` THEN
  ABBREV_TAC `Hq = ring_sum (poly_ring K (:1)) (0..n)
     (\i. ring_mul (poly_ring K (:1))
           (poly_const K (coeff i (q0:(1->num)->A)))
       (ring_mul (poly_ring K (:1)) (ring_pow (poly_ring K (:1)) aa i)
         (ring_pow (poly_ring K (:1)) bb (n - i))))` THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `p0:(1->num)->A`;
                 `n:num`; `aa:(1->num)->A`;
                 `bb:(1->num)->A`; `w:C`; `tt:C`] RFG_HOMOG_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "n" THEN ARITH_TAC; DISCH_THEN(LABEL_TAC "ep")] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `q0:(1->num)->A`;
                 `n:num`; `aa:(1->num)->A`;
                 `bb:(1->num)->A`; `w:C`; `tt:C`] RFG_HOMOG_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "n" THEN ARITH_TAC; DISCH_THEN(LABEL_TAC "eq")] THEN
  EXISTS_TAC `Hp:(1->num)->A` THEN EXISTS_TAC `Hq:(1->num)->A` THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "Hp" THEN REWRITE_TAC[RING_SUM];
    EXPAND_TAC "Hq" THEN REWRITE_TAC[RING_SUM];
    DISCH_TAC THEN REMOVE_THEN "eq" MP_TAC THEN
    ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
       (poly_extend (K,L) (iota:A->C) (\v:1. w))`)] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; POLY_EXTEND;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(q0 = ring_0(poly_ring (K:A ring) (:1)))` THEN
    REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "ep" SUBST1_TAC THEN REMOVE_THEN "eq" SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; POLY_EXTEND]]);;

(* ------------------------------------------------------------------------- *)
(* A factor of a nonzero product is nonzero.                                 *)
(* ------------------------------------------------------------------------- *)

let RFG_MUL_NONZERO = prove
 (`!(L:C ring) x y z.
        y IN ring_carrier L /\ ring_mul L x y = z /\ ~(z = ring_0 L)
        ==> ~(x = ring_0 L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(z = ring_0(L:C ring))` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Target: Moebius images of tt are generators.                              *)
(* ------------------------------------------------------------------------- *)

let RS_RATFUNC_MOEBIUS = prove
 (`!(K:A ring) (L:C ring) iota tt al be ga de.
        ec_ratfunc_field (K,L) iota tt /\ al IN ring_carrier K /\
        be IN ring_carrier K /\ ga IN ring_carrier K /\ de IN ring_carrier K /\
        ~(ring_sub K (ring_mul K al de) (ring_mul K be ga) = ring_0 K)
        ==> ~(ring_add L (ring_mul L (iota ga) tt) (iota de) = ring_0 L) /\
            ec_ratfunc_field (K,L)
             iota
             (ring_div L (ring_add L (ring_mul L (iota al) tt) (iota be))
               (ring_add L (ring_mul L (iota ga) tt) (iota de)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_ratfunc_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(iota:A->C) al IN ring_carrier L /\ iota be IN ring_carrier L /\
    iota ga IN ring_carrier L /\ iota de IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_sub L (ring_mul L ((iota:A->C) al) (iota de))
                 (ring_mul L (iota be) (iota ga)) = ring_0 L)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`;
      `ring_sub K (ring_mul K al de) (ring_mul K be ga):A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism(K:A ring,L:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(K:A ring,L:C ring) iota`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add L (ring_mul L ((iota:A->C) ga) tt) (iota de) = ring_0 L)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RFG_LINEAR_NONZERO THEN EXISTS_TAC `K:A ring` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `~(ring_sub K (ring_mul K al de) (ring_mul K be ga) =
        ring_0(K:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `~(ring_add L (ring_mul L (ring_neg L ((iota:A->C) ga)) tt) (iota al) =
      ring_0 L)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `tt:C`;
                   `ring_neg K ga:A`; `al:A`] RFG_LINEAR_NONZERO) THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0;
      MATCH_MP RING_HOMOMORPHISM_NEG
       (ASSUME `ring_homomorphism(K:A ring,L:C ring) iota`)] THEN
    DISCH_THEN MATCH_MP_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC
     `~(ring_sub K (ring_mul K al de) (ring_mul K be ga) =
        ring_0(K:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_SUB_REFL; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add L (ring_mul L (ring_neg L ((iota:A->C) ga)) tt) (iota al) IN
    ring_carrier L /\
    ring_add L (ring_mul L ((iota:A->C) de) tt) (ring_neg L (iota be)) IN
    ring_carrier L /\
    ring_add L (ring_mul L ((iota:A->C) ga) tt) (iota de) IN
    ring_carrier L /\
    ring_add L (ring_mul L ((iota:A->C) al) tt) (iota be) IN
    ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?s. s IN ring_carrier L /\
        ring_mul L
         (ring_add L (ring_mul L (ring_neg L ((iota:A->C) ga)) tt) (iota al))
         s =
        ring_add L (ring_mul L (iota de) tt) (ring_neg L (iota be))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `ring_div L
       (ring_add L (ring_mul L ((iota:A->C) de) tt) (ring_neg L (iota be)))
       (ring_add L (ring_mul L (ring_neg L (iota ga)) tt) (iota al))` THEN
    ASM_SIMP_TAC[RING_DIV; RING_ADD; RING_MUL; RING_NEG; FIELD_DIV_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div L (ring_add L (ring_mul L ((iota:A->C) al) tt) (iota be))
               (ring_add L (ring_mul L (iota ga) tt) (iota de)) IN
    ring_carrier L /\
    ring_mul L (ring_add L (ring_mul L ((iota:A->C) ga) tt) (iota de))
     (ring_div L (ring_add L (ring_mul L ((iota:A->C) al) tt) (iota be))
                 (ring_add L (ring_mul L (iota ga) tt) (iota de))) =
    ring_add L (ring_mul L (iota al) tt) (iota be)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_ADD; RING_MUL; FIELD_DIV_LMUL]; ALL_TAC] THEN
  SPEC_TAC
   (`ring_div L (ring_add L (ring_mul L ((iota:A->C) al) tt) (iota be))
                (ring_add L (ring_mul L (iota ga) tt) (iota de))`,
    `w:C`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:C ring`; `(iota:A->C) al`; `(iota:A->C) be`;
                 `(iota:A->C) ga`; `(iota:A->C) de`; `tt:C`; `s:C`]
    RFG_MOEB_IDS_S) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`; `(iota:A->C) al`; `(iota:A->C) be`;
                 `(iota:A->C) ga`; `(iota:A->C) de`; `tt:C`; `w:C`]
    RFG_MOEB_IDS_W) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[ec_ratfunc_field] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THENL
   [MATCH_MP_TAC RFG_TRANSC_TRANSFER THEN
    MAP_EVERY EXISTS_TAC
     [`tt:C`; `s:C`;
      `ring_add (poly_ring K (:1))
        (ring_mul (poly_ring K (:1)) (poly_const K al) (poly_var K one))
        (poly_const (K:A ring) be)`;
      `ring_add (poly_ring K (:1))
        (ring_mul (poly_ring K (:1)) (poly_const K ga) (poly_var K one))
        (poly_const (K:A ring) de)`] THEN
    ASM_SIMP_TAC[RFG_LINEAR_EXTEND; RING_ADD; RING_MUL; POLY_CONST;
                 POLY_VAR_UNIV] THEN
    MATCH_MP_TAC RFG_MUL_NONZERO THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add L (ring_mul L (ring_neg L ((iota:A->C) ga)) tt) (iota al)`;
      `ring_sub L (ring_mul L ((iota:A->C) al) (iota de))
                  (ring_mul L (iota be) (iota ga))`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RFG_GEN_TRANSFER THEN
    MAP_EVERY EXISTS_TAC
     [`tt:C`;
      `ring_add (poly_ring K (:1))
        (ring_mul (poly_ring K (:1)) (poly_const K de) (poly_var K one))
        (poly_const (K:A ring) (ring_neg K be))`;
      `ring_add (poly_ring K (:1))
        (ring_mul (poly_ring K (:1)) (poly_const K (ring_neg K ga))
                  (poly_var K one))
        (poly_const (K:A ring) al)`] THEN
    ASM_SIMP_TAC[RFG_LINEAR_EXTEND; RING_NEG; RING_ADD; RING_MUL;
      POLY_CONST; POLY_VAR_UNIV;
      MATCH_MP RING_HOMOMORPHISM_NEG
       (ASSUME `ring_homomorphism(K:A ring,L:C ring) iota`)] THEN
    MATCH_MP_TAC RFG_MUL_NONZERO THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add L (ring_mul L ((iota:A->C) ga) tt) (iota de)`;
      `ring_sub L (ring_mul L ((iota:A->C) al) (iota de))
                  (ring_mul L (iota be) (iota ga))`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Homogenizing a monic relation of x = p/q at q.                            *)
(* ------------------------------------------------------------------------- *)

let RFG_HOMOG_RELATION = prove
 (`!(L:C ring) cc x q n.
        x IN ring_carrier L /\ q IN ring_carrier L /\
        (!i. cc i IN ring_carrier L) /\ ~(n = 0) /\
        ring_add L (ring_pow L x n)
         (ring_sum L (0..n-1) (\i. ring_mul L (cc i) (ring_pow L x i))) =
        ring_0 L
        ==> ring_add L (ring_pow L (ring_mul L q x) n)
             (ring_sum L {i | i < n}
               (\i. ring_mul L (cc i)
                     (ring_mul L (ring_pow L (ring_mul L q x) i)
                                 (ring_pow L q (n - i))))) =
            ring_0 L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `{i | i < n} = 0..n-1` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum L (0..n-1)
     (\i. ring_mul L ((cc:num->C) i)
           (ring_mul L (ring_pow L (ring_mul L q (x:C)) i)
                       (ring_pow (L:C ring) q (n - i)))) =
    ring_sum L (0..n-1)
     (\i. ring_mul L (ring_pow L q n) (ring_mul L (cc i) (ring_pow L x i)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(n:num) = i + (n - i)` (fun th ->
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RFG_TERM_LEMMA THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; FINITE_NUMSEG; RING_MUL; RING_POW;
               RING_MUL_POW] THEN
  ASM_SIMP_TAC[GSYM RING_ADD_LDISTRIB; RING_POW; RING_SUM; RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Target: K[tt] is integrally closed in K(tt).                              *)
(* ------------------------------------------------------------------------- *)

let RS_RATFUNC_INTEGRAL_ROOT = prove
 (`!(K:A ring) (L:C ring) iota tt n c x.
        ec_ratfunc_field (K,L) iota tt /\ ~(n = 0) /\
        (!i. c i IN ring_carrier(poly_ring K (:1))) /\ x IN ring_carrier L /\
        ring_add L (ring_pow L x n)
         (ring_sum L (0..n-1)
           (\i. ring_mul L (poly_extend (K,L) iota (\v. tt) (c i))
             (ring_pow L x i))) = ring_0 L
        ==> ?p. p IN ring_carrier(poly_ring K (:1)) /\
            x = poly_extend (K,L) iota (\v. tt) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_ratfunc_field] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
     (poly_extend (K,L) (iota:A->C) (\v:1. tt))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(L:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A`
   (X_CHOOSE_THEN `q:(1->num)->A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eq")))))) THEN
  SUBGOAL_THEN `ring_divides (poly_ring K (:1)) q (p:(1->num)->A)`
  MP_TAC THENL
   [MP_TAC(ISPEC `poly_ring (K:A ring) (:1)` INTEGRALLY_CLOSED_ALT) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[PID_IMP_INTEGRALLY_CLOSED; PID_POLY_RING]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    EXISTS_TAC `c:num->(1->num)->A` THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_POW; RING_SUM] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
         (poly_extend (K,L) (iota:A->C) (\v:1. tt))`);
      MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
         (poly_extend (K,L) (iota:A->C) (\v:1. tt))`);
      RING_POW; RING_SUM] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_SUM
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
         (poly_extend (K,L) (iota:A->C) (\v:1. tt))`)) o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_POW];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
         (poly_extend (K,L) (iota:A->C) (\v:1. tt))`);
      MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
         (poly_extend (K,L) (iota:A->C) (\v:1. tt))`);
      RING_POW; RING_MUL] THEN
    USE_THEN "eq" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC RFG_HOMOG_RELATION THEN
    ASM_REWRITE_TAC[POLY_EXTEND];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->A` STRIP_ASSUME_TAC o CONJUNCT2 o
    CONJUNCT2) THEN
  EXISTS_TAC `s:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  EXISTS_TAC `L:C ring` THEN
  EXISTS_TAC `poly_extend (K,L) (iota:A->C) (\v:1. tt) q` THEN
  ASM_REWRITE_TAC[POLY_EXTEND] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(q = ring_0(poly_ring (K:A ring) (:1)))` THEN
    REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(poly_ring (K:A ring) (:1),L:C ring)
         (poly_extend (K,L) (iota:A->C) (\v:1. tt))`)]]);;

(* ------------------------------------------------------------------------- *)
(* psi_3 of the Klein curve over K(tt).                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* psi_3 of y^2 = x^3 + a4 x + a6 scaled: 6912 psi_3(x) is the monic quartic *)
(* Q(y) = y^4 - 6 h y^2 + 8 t y - 3 h^2 at y = 12 x, h = -48 a4, t = 864 a6. *)
(* ------------------------------------------------------------------------- *)

let KPS_PSI3_SCALE = prove
 (`!(r:A ring) a4 a6 x.
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r (ring_of_num r 6912)
             (ec_psi3 (r,ring_0 r,ring_0 r,ring_0 r,a4,a6) x) =
            ring_sub r
             (ring_add r
               (ring_sub r (ring_pow r (ring_mul r (ring_of_num r 12) x) 4)
                 (ring_mul r (ring_of_num r 6)
                   (ring_mul r
                     (ring_neg r (ring_mul r (ring_of_num r 48) a4))
                     (ring_pow r (ring_mul r (ring_of_num r 12) x) 2))))
               (ring_mul r (ring_of_num r 8)
                 (ring_mul r (ring_mul r (ring_of_num r 864) a6)
                   (ring_mul r (ring_of_num r 12) x))))
             (ring_mul r (ring_of_num r 3)
               (ring_pow r (ring_neg r (ring_mul r (ring_of_num r 48) a4))
                 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Ring homomorphisms commute with H, T and the quartic Q.                   *)
(* ------------------------------------------------------------------------- *)

let KPS_KLEIN_HT_HOM = prove
 (`!(r:A ring) (r':B ring) f u.
        ring_homomorphism(r,r') f /\ u IN ring_carrier r
        ==> f(rs_klein_h r u) = rs_klein_h r' (f u) /\
            f(rs_klein_t r u) = rs_klein_t r' (f u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_h; rs_klein_t] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let KPS_QFORM_HOM = prove
 (`!(r:A ring) (r':B ring) f h t y.
        ring_homomorphism(r,r') f /\ h IN ring_carrier r /\
        t IN ring_carrier r /\ y IN ring_carrier r
        ==> f(ring_sub r
               (ring_add r
                 (ring_sub r (ring_pow r y 4)
                   (ring_mul r (ring_of_num r 6)
                     (ring_mul r h (ring_pow r y 2))))
                 (ring_mul r (ring_of_num r 8) (ring_mul r t y)))
               (ring_mul r (ring_of_num r 3) (ring_pow r h 2))) =
            ring_sub r'
             (ring_add r'
               (ring_sub r' (ring_pow r' (f y) 4)
                 (ring_mul r' (ring_of_num r' 6)
                   (ring_mul r' (f h) (ring_pow r' (f y) 2))))
               (ring_mul r' (ring_of_num r' 8) (ring_mul r' (f t) (f y))))
             (ring_mul r' (ring_of_num r' 3) (ring_pow r' (f h) 2))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

(* ------------------------------------------------------------------------- *)
(* The quartic has no 5 distinct roots: divided differences G1, G2, G3.      *)
(* ------------------------------------------------------------------------- *)

let KPS_CANCEL = prove
 (`!(r:A ring) a b c.
        integral_domain r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ ~(a = b) /\
        ring_mul r (ring_sub r a b) c = ring_0 r
        ==> c = ring_0 r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_sub r a b:A`; `c:A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]);;

let KPS_DD1_ZERO = prove
 (`!(r:A ring) h t x y.
        integral_domain r /\ h IN ring_carrier r /\ t IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ ~(x = y) /\
        ring_sub r
         (ring_add r
           (ring_sub r (ring_pow r x 4)
             (ring_mul r (ring_of_num r 6) (ring_mul r h (ring_pow r x 2))))
           (ring_mul r (ring_of_num r 8) (ring_mul r t x)))
         (ring_mul r (ring_of_num r 3) (ring_pow r h 2)) = ring_0 r /\
        ring_sub r
         (ring_add r
           (ring_sub r (ring_pow r y 4)
             (ring_mul r (ring_of_num r 6) (ring_mul r h (ring_pow r y 2))))
           (ring_mul r (ring_of_num r 8) (ring_mul r t y)))
         (ring_mul r (ring_of_num r 3) (ring_pow r h 2)) = ring_0 r
        ==> ring_add r
             (ring_sub r
               (ring_add r
                 (ring_add r (ring_pow r x 3) (ring_mul r (ring_pow r x 2) y))
                 (ring_add r (ring_mul r x (ring_pow r y 2)) (ring_pow r y 3)))
               (ring_mul r (ring_of_num r 6) (ring_mul r h (ring_add r x y))))
             (ring_mul r (ring_of_num r 8) t) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN MATCH_MP_TAC KPS_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let KPS_DD2_ZERO = prove
 (`!(r:A ring) h t x y z.
        integral_domain r /\ h IN ring_carrier r /\ t IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        ~(y = z) /\
        ring_add r
         (ring_sub r
           (ring_add r
             (ring_add r (ring_pow r x 3) (ring_mul r (ring_pow r x 2) y))
             (ring_add r (ring_mul r x (ring_pow r y 2)) (ring_pow r y 3)))
           (ring_mul r (ring_of_num r 6) (ring_mul r h (ring_add r x y))))
         (ring_mul r (ring_of_num r 8) t) = ring_0 r /\
        ring_add r
         (ring_sub r
           (ring_add r
             (ring_add r (ring_pow r x 3) (ring_mul r (ring_pow r x 2) z))
             (ring_add r (ring_mul r x (ring_pow r z 2)) (ring_pow r z 3)))
           (ring_mul r (ring_of_num r 6) (ring_mul r h (ring_add r x z))))
         (ring_mul r (ring_of_num r 8) t) = ring_0 r
        ==> ring_sub r
             (ring_add r
               (ring_add r (ring_pow r x 2)
                 (ring_add r (ring_pow r y 2) (ring_pow r z 2)))
               (ring_add r (ring_mul r x y)
                 (ring_add r (ring_mul r x z) (ring_mul r y z))))
             (ring_mul r (ring_of_num r 6) h) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN MATCH_MP_TAC KPS_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`y:A`; `z:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let KPS_DD3_ZERO = prove
 (`!(r:A ring) h x y z w.
        integral_domain r /\ h IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        w IN ring_carrier r /\ ~(z = w) /\
        ring_sub r
         (ring_add r
           (ring_add r (ring_pow r x 2)
             (ring_add r (ring_pow r y 2) (ring_pow r z 2)))
           (ring_add r (ring_mul r x y)
             (ring_add r (ring_mul r x z) (ring_mul r y z))))
         (ring_mul r (ring_of_num r 6) h) = ring_0 r /\
        ring_sub r
         (ring_add r
           (ring_add r (ring_pow r x 2)
             (ring_add r (ring_pow r y 2) (ring_pow r w 2)))
           (ring_add r (ring_mul r x y)
             (ring_add r (ring_mul r x w) (ring_mul r y w))))
         (ring_mul r (ring_of_num r 6) h) = ring_0 r
        ==> ring_add r (ring_add r x y) (ring_add r z w) = ring_0 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN MATCH_MP_TAC KPS_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`z:A`; `w:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let KPS_DD4 = prove
 (`!(r:A ring) x y z w v.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        w IN ring_carrier r /\ v IN ring_carrier r /\
        ring_add r (ring_add r x y) (ring_add r z w) = ring_0 r /\
        ring_add r (ring_add r x y) (ring_add r z v) = ring_0 r
        ==> w = v`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let KPS_QUARTIC_CORE = prove
 (`!(r:A ring) h t y0 y1 y2 y3 y4.
        integral_domain r /\ h IN ring_carrier r /\ t IN ring_carrier r /\
        y0 IN ring_carrier r /\ y1 IN ring_carrier r /\ y2 IN ring_carrier r /\
        y3 IN ring_carrier r /\ y4 IN ring_carrier r /\
        ~(y0 = y1) /\ ~(y0 = y2) /\ ~(y0 = y3) /\ ~(y0 = y4) /\
        ~(y1 = y2) /\ ~(y1 = y3) /\ ~(y1 = y4) /\ ~(y2 = y3) /\ ~(y2 = y4) /\
        (!y. y = y0 \/ y = y1 \/ y = y2 \/ y = y3 \/ y = y4
             ==> ring_sub r
                  (ring_add r
                    (ring_sub r (ring_pow r y 4)
                      (ring_mul r (ring_of_num r 6)
                        (ring_mul r h (ring_pow r y 2))))
                    (ring_mul r (ring_of_num r 8) (ring_mul r t y)))
                  (ring_mul r (ring_of_num r 3) (ring_pow r h 2)) = ring_0 r)
        ==> y3 = y4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MAP_EVERY (fun v -> ASSUME_TAC(REWRITE_RULE[] (SPEC v th)))
     [`y0:A`; `y1:A`; `y2:A`; `y3:A`; `y4:A`]) THEN
  MAP_EVERY (fun v -> MP_TAC(ISPECL [`r:A ring`; `h:A`; `t:A`; `y0:A`; v]
                               KPS_DD1_ZERO) THEN
                      ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`y1:A`; `y2:A`; `y3:A`; `y4:A`] THEN
  MAP_EVERY (fun v -> MP_TAC(ISPECL [`r:A ring`; `h:A`; `t:A`; `y0:A`;
                                     `y1:A`; v] KPS_DD2_ZERO) THEN
                      ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`y2:A`; `y3:A`; `y4:A`] THEN
  MAP_EVERY (fun v -> MP_TAC(ISPECL [`r:A ring`; `h:A`; `y0:A`;
                                     `y1:A`; `y2:A`; v] KPS_DD3_ZERO) THEN
                      ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`y3:A`; `y4:A`] THEN
  MP_TAC(ISPECL [`r:A ring`; `y0:A`; `y1:A`; `y2:A`; `y3:A`; `y4:A`]
    KPS_DD4) THEN
  ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Five roots y 0, ..., y 4 of the quartic: two of them coincide.            *)
(* ------------------------------------------------------------------------- *)

let KPS_QUARTIC_FIVE = prove
 (`!(r:A ring) h t y.
        integral_domain r /\ h IN ring_carrier r /\ t IN ring_carrier r /\
        (!i. i <= 4
             ==> y i IN ring_carrier r /\
                 ring_sub r
                  (ring_add r
                    (ring_sub r (ring_pow r (y i) 4)
                      (ring_mul r (ring_of_num r 6)
                        (ring_mul r h (ring_pow r (y i) 2))))
                    (ring_mul r (ring_of_num r 8) (ring_mul r t (y i))))
                  (ring_mul r (ring_of_num r 3) (ring_pow r h 2)) = ring_0 r)
        ==> ?j k. j < k /\ k <= 4 /\ y j = y k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY
   (fun (a,b) -> ASSUME_TAC(REWRITE_RULE[ARITH] (SPECL [a;b] th)))
   [`0`,`1`; `0`,`2`; `0`,`3`; `0`,`4`; `1`,`2`; `1`,`3`; `1`,`4`;
    `2`,`3`; `2`,`4`; `3`,`4`]) THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY
   (fun a -> STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC a th)))
   [`0`; `1`; `2`; `3`; `4`]) THEN
  MP_TAC(ISPECL [`r:A ring`; `h:A`; `t:A`; `(y:num->A) 0`; `(y:num->A) 1`;
                 `(y:num->A) 2`; `(y:num->A) 3`; `(y:num->A) 4`]
    KPS_QUARTIC_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:A` THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fifth roots of unity: z^5 = 1, z <> 1 and z^m = 1 imply 5 divides m.      *)
(* ------------------------------------------------------------------------- *)

let KPS_POW_FIVE_ONE = prove
 (`!(r:A ring) z.
        z IN ring_carrier r /\ ring_pow r z 5 = ring_1 r /\
        (ring_pow r z 1 = ring_1 r \/ ring_pow r z 2 = ring_1 r \/
         ring_pow r z 3 = ring_1 r \/ ring_pow r z 4 = ring_1 r)
        ==> z = ring_1 r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  DISCH_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let KPS_ROOT_UNITY = prove
 (`!(r:A ring) z m.
        z IN ring_carrier r /\ ring_pow r z 5 = ring_1 r /\
        ~(z = ring_1 r) /\ ring_pow r z m = ring_1 r
        ==> 5 divides m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIVIDES_MOD] THEN
  MP_TAC(SPECL [`m:num`; `5`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`m DIV 5`,`q:num`) THEN SPEC_TAC(`m MOD 5`,`s:num`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_pow r (z:A) (q * 5) = ring_1 r` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow r (z:A) s = ring_1 r` MP_TAC THENL
   [UNDISCH_TAC `ring_pow r (z:A) (q * 5 + s) = ring_1 r` THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  UNDISCH_TAC `s < 5` THEN
  SPEC_TAC(`s:num`,`s:num`) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  REWRITE_TAC[ARITH_EQ] THEN REPEAT CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~(z:A = ring_1 r)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC KPS_POW_FIVE_ONE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Comparing coefficients under rotations: c (z^j)^i = c (z^l)^i with        *)
(* j < l <= 4 and 5 not dividing i forces c = 0.                             *)
(* ------------------------------------------------------------------------- *)

let KPS_CANCEL2 = prove
 (`!(r:A ring) c e w.
        integral_domain r /\ c IN ring_carrier r /\ e IN ring_carrier r /\
        w IN ring_carrier r /\ ~(e = ring_0 r) /\ ~(w = ring_1 r) /\
        ring_mul r c e = ring_mul r c (ring_mul r e w)
        ==> c = ring_0 r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r c e) (ring_sub r w (ring_1 r)) = ring_0 r:A`
  MP_TAC THENL
   [UNDISCH_TAC `ring_mul r c e = ring_mul r c (ring_mul r e w):A` THEN
    RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_SUB; RING_1;
                 RING_SUB_EQ_0]]);;

let KPS_SHIFT_ZERO = prove
 (`!(r:A ring) z c j l i.
        integral_domain r /\ z IN ring_carrier r /\ c IN ring_carrier r /\
        ring_pow r z 5 = ring_1 r /\ ~(z = ring_1 r) /\
        j < l /\ l <= 4 /\ ~(5 divides i) /\
        ring_mul r c (ring_pow r (ring_pow r z j) i) =
        ring_mul r c (ring_pow r (ring_pow r z l) i)
        ==> c = ring_0 r`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [LT_EXISTS]) THEN
  MATCH_MP_TAC KPS_CANCEL2 THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow r (z:A) (j * i)`; `ring_pow r (z:A) (SUC d * i)`] THEN
  ASM_SIMP_TAC[RING_POW] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0] THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_pow r (z:A) 5 = ring_1 r` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    ASM_MESON_TAC[INTEGRAL_DOMAIN_NONTRIVIAL];
    DISCH_TAC THEN
    SUBGOAL_THEN `5 divides (SUC d * i)` MP_TAC THENL
     [MATCH_MP_TAC KPS_ROOT_UNITY THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `z:A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
     (MATCH_MP (REWRITE_RULE[IMP_CONJ] PRIME_DIVPROD) KLT_PRIME_5)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `(j:num) + SUC d <= 4` THEN ARITH_TAC;
    UNDISCH_TAC
     `ring_mul r c (ring_pow r (ring_pow r z j) i) =
      ring_mul r c (ring_pow r (ring_pow r (z:A) (j + SUC d)) i)` THEN
    ASM_SIMP_TAC[RING_POW_POW; RIGHT_ADD_DISTRIB; RING_POW_ADD;
                 RING_MUL_POW; RING_POW]]);;
(* ------------------------------------------------------------------------- *)
(* The coefficient equations have no solution: r8 = (c - 1)^3 (c + 3) gives  *)
(* c = 1 or c = -3; c = 1 makes r7 = 6912; c = -3 gives b = 18 (r7), then    *)
(* a = -39 (r6), and then r0 = 2304000.                                      *)
(* ------------------------------------------------------------------------- *)

let KPS_ADD_EQ_0 = prove
 (`!(r:A ring) x y.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r x y = ring_0 r
        ==> x = ring_neg r y`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let KPS_FIN_A = prove
 (`!(k:A ring) c.
        integral_domain k /\ c IN ring_carrier k /\
        (ring_sub k
         (ring_add k
          (ring_sub k (ring_pow k c 4)
           (ring_mul k (ring_of_num k 6) (ring_pow k c 2)))
          (ring_mul k (ring_of_num k 8) c))
         (ring_of_num k 3)) = ring_0 k
        ==> c = ring_1 k \/ c = ring_neg k (ring_of_num k 3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k (ring_sub k c (ring_1 k)) 3)
     (ring_add k c (ring_of_num k 3)) = ring_0 (k:A ring)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0; RING_POW;
                 RING_SUB; RING_ADD; RING_1; RING_OF_NUM; RING_SUB_EQ_0;
                 ARITH_EQ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    MATCH_MP_TAC KPS_ADD_EQ_0 THEN ASM_REWRITE_TAC[RING_OF_NUM]]);;

let KPS_FIN_B = prove
 (`!(k:A ring) a b c.
        ring_char k = 0 /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        c IN ring_carrier k /\ c = ring_1 k /\
        (ring_add k
         (ring_add k
          (ring_add k
           (ring_add k
            (ring_sub k
             (ring_mul k (ring_of_num k 4)
              (ring_mul k b (ring_pow k c 3)))
             (ring_mul k (ring_of_num k 12) (ring_mul k b c)))
            (ring_mul k (ring_of_num k 8) b))
           (ring_mul k (ring_of_num k 1368) (ring_pow k c 2)))
          (ring_mul k (ring_of_num k 4176) c))
         (ring_of_num k 1368)) = ring_0 k
        ==> F`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `ring_of_num k 6912 = ring_0 (k:A ring)` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_0 (k:A ring)`)) THEN
    RING_TAC;
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]]);;

let KPS_FIN_C1 = prove
 (`!(k:A ring) a b c.
        integral_domain k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ c IN ring_carrier k /\
        c = ring_neg k (ring_of_num k 3) /\
        (ring_add k
         (ring_add k
          (ring_add k
           (ring_add k
            (ring_sub k
             (ring_mul k (ring_of_num k 4)
              (ring_mul k b (ring_pow k c 3)))
             (ring_mul k (ring_of_num k 12) (ring_mul k b c)))
            (ring_mul k (ring_of_num k 8) b))
           (ring_mul k (ring_of_num k 1368) (ring_pow k c 2)))
          (ring_mul k (ring_of_num k 4176) c))
         (ring_of_num k 1368)) = ring_0 k
        ==> b = ring_of_num k 18`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 64) (ring_sub k b (ring_of_num k 18)) =
    ring_0 (k:A ring)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_0 (k:A ring)`)) THEN
    RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_SUB;
                 RING_SUB_EQ_0; RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]]);;

let KPS_FIN_C2 = prove
 (`!(k:A ring) a b c.
        integral_domain k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ c IN ring_carrier k /\
        c = ring_neg k (ring_of_num k 3) /\ b = ring_of_num k 18 /\
        (ring_sub k
         (ring_sub k
          (ring_sub k
           (ring_add k
            (ring_add k
             (ring_sub k
              (ring_add k
               (ring_add k
                (ring_sub k
                 (ring_mul k (ring_of_num k 4)
                  (ring_mul k a (ring_pow k c 3)))
                 (ring_mul k (ring_of_num k 12) (ring_mul k a c)))
                (ring_mul k (ring_of_num k 8) a))
               (ring_mul k (ring_of_num k 6)
                (ring_mul k (ring_pow k b 2) (ring_pow k c 2))))
              (ring_mul k (ring_of_num k 6) (ring_pow k b 2)))
             (ring_mul k (ring_of_num k 2736) (ring_mul k b c)))
            (ring_mul k (ring_of_num k 4176) b))
           (ring_mul k (ring_of_num k 2964) (ring_pow k c 2)))
          (ring_mul k (ring_of_num k 80040) c))
         (ring_of_num k 158916)) = ring_0 k
        ==> a = ring_neg k (ring_of_num k 39)`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 64) (ring_add k a (ring_of_num k 39)) =
    ring_0 (k:A ring)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_0 (k:A ring)`)) THEN
    RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM; RING_ADD;
                 RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ] THEN
    DISCH_TAC THEN MATCH_MP_TAC KPS_ADD_EQ_0 THEN
    ASM_REWRITE_TAC[RING_OF_NUM]]);;

let KPS_FIN_C3 = prove
 (`!(k:A ring) a.
        ring_char k = 0 /\ a IN ring_carrier k /\
        a = ring_neg k (ring_of_num k 39) /\
        (ring_sub k
         (ring_add k
          (ring_sub k (ring_pow k a 4)
           (ring_mul k (ring_of_num k 6) (ring_pow k a 2)))
          (ring_mul k (ring_of_num k 8) a))
         (ring_of_num k 3)) = ring_0 k
        ==> F`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `ring_of_num k 2304000 = ring_0 (k:A ring)` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_0 (k:A ring)`)) THEN
    RING_TAC;
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]]);;

let KPS_FINAL = prove
 (`!(k:A ring) a b c.
        integral_domain k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ c IN ring_carrier k /\
        (ring_sub k
         (ring_add k
          (ring_sub k (ring_pow k a 4)
           (ring_mul k (ring_of_num k 6) (ring_pow k a 2)))
          (ring_mul k (ring_of_num k 8) a))
         (ring_of_num k 3)) = ring_0 k /\
        (ring_sub k
         (ring_sub k
          (ring_sub k
           (ring_add k
            (ring_add k
             (ring_sub k
              (ring_add k
               (ring_add k
                (ring_sub k
                 (ring_mul k (ring_of_num k 4)
                  (ring_mul k a (ring_pow k c 3)))
                 (ring_mul k (ring_of_num k 12) (ring_mul k a c)))
                (ring_mul k (ring_of_num k 8) a))
               (ring_mul k (ring_of_num k 6)
                (ring_mul k (ring_pow k b 2) (ring_pow k c 2))))
              (ring_mul k (ring_of_num k 6) (ring_pow k b 2)))
             (ring_mul k (ring_of_num k 2736) (ring_mul k b c)))
            (ring_mul k (ring_of_num k 4176) b))
           (ring_mul k (ring_of_num k 2964) (ring_pow k c 2)))
          (ring_mul k (ring_of_num k 80040) c))
         (ring_of_num k 158916)) = ring_0 k /\
        (ring_add k
         (ring_add k
          (ring_add k
           (ring_add k
            (ring_sub k
             (ring_mul k (ring_of_num k 4)
              (ring_mul k b (ring_pow k c 3)))
             (ring_mul k (ring_of_num k 12) (ring_mul k b c)))
            (ring_mul k (ring_of_num k 8) b))
           (ring_mul k (ring_of_num k 1368) (ring_pow k c 2)))
          (ring_mul k (ring_of_num k 4176) c))
         (ring_of_num k 1368)) = ring_0 k /\
        (ring_sub k
         (ring_add k
          (ring_sub k (ring_pow k c 4)
           (ring_mul k (ring_of_num k 6) (ring_pow k c 2)))
          (ring_mul k (ring_of_num k 8) c))
         (ring_of_num k 3)) = ring_0 k
        ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`] KPS_FIN_A) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] KPS_FIN_B) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] KPS_FIN_C1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`] KPS_FIN_C2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] KPS_FIN_C3) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The quartic at y = a + b u^5 + c u^10 as a polynomial in u^5 (the         *)
(* coefficients r0, ..., r8 are pushed through a homomorphism h).            *)
(* ------------------------------------------------------------------------- *)

let KPS_COEFF_IDENTITY = prove
 (`!(K:A ring) (L:B ring) h u a b c.
        ring_homomorphism(K,L) h /\ u IN ring_carrier L /\
        a IN ring_carrier K /\ b IN ring_carrier K /\ c IN ring_carrier K
        ==> ring_sub L
             (ring_add L
               (ring_sub L
                 (ring_pow L
                   (ring_add L (h a)
                     (ring_add L (ring_mul L (h b) (ring_pow L u 5))
                       (ring_mul L (h c) (ring_pow L u 10)))) 4)
                 (ring_mul L (ring_of_num L 6)
                   (ring_mul L (rs_klein_h L u)
                     (ring_pow L
                       (ring_add L (h a)
                         (ring_add L (ring_mul L (h b) (ring_pow L u 5))
                           (ring_mul L (h c) (ring_pow L u 10)))) 2))))
               (ring_mul L (ring_of_num L 8)
                 (ring_mul L (rs_klein_t L u)
                   (ring_add L (h a)
                     (ring_add L (ring_mul L (h b) (ring_pow L u 5))
                       (ring_mul L (h c) (ring_pow L u 10)))))))
             (ring_mul L (ring_of_num L 3) (ring_pow L (rs_klein_h L u) 2)) =
            (ring_add L
             (h
              (ring_sub K
               (ring_add K
                (ring_sub K (ring_pow K a 4)
                 (ring_mul K (ring_of_num K 6) (ring_pow K a 2)))
                (ring_mul K (ring_of_num K 8) a))
               (ring_of_num K 3)))
             (ring_add L
              (ring_mul L
               (h
                (ring_sub K
                 (ring_add K
                  (ring_sub K
                   (ring_sub K
                    (ring_sub K
                     (ring_mul K (ring_of_num K 4)
                      (ring_mul K (ring_pow K a 3) b))
                     (ring_mul K (ring_of_num K 1368) (ring_pow K a 2)))
                    (ring_mul K (ring_of_num K 12) (ring_mul K a b)))
                   (ring_mul K (ring_of_num K 4176) a))
                  (ring_mul K (ring_of_num K 8) b))
                 (ring_of_num K 1368)))
               (ring_pow L u 5))
              (ring_add L
               (ring_mul L
                (h
                 (ring_sub K
                  (ring_add K
                   (ring_sub K
                    (ring_sub K
                     (ring_sub K
                      (ring_sub K
                       (ring_sub K
                        (ring_sub K
                         (ring_add K
                          (ring_mul K (ring_of_num K 4)
                           (ring_mul K (ring_pow K a 3) c))
                          (ring_mul K (ring_of_num K 6)
                           (ring_mul K (ring_pow K a 2) (ring_pow K b 2))))
                         (ring_mul K (ring_of_num K 2964) (ring_pow K a 2)))
                        (ring_mul K (ring_of_num K 2736) (ring_mul K a b)))
                       (ring_mul K (ring_of_num K 12) (ring_mul K a c)))
                      (ring_mul K (ring_of_num K 80040) a))
                     (ring_mul K (ring_of_num K 6) (ring_pow K b 2)))
                    (ring_mul K (ring_of_num K 4176) b))
                   (ring_mul K (ring_of_num K 8) c))
                  (ring_of_num K 158916)))
                (ring_pow L u 10))
               (ring_add L
                (ring_mul L
                 (h
                  (ring_sub K
                   (ring_sub K
                    (ring_sub K
                     (ring_sub K
                      (ring_sub K
                       (ring_sub K
                        (ring_sub K
                         (ring_add K
                          (ring_add K
                           (ring_mul K (ring_of_num K 12)
                            (ring_mul K (ring_pow K a 2) (ring_mul K b c)))
                           (ring_mul K (ring_of_num K 1368) (ring_pow K a 2)))
                          (ring_mul K (ring_of_num K 4)
                           (ring_mul K a (ring_pow K b 3))))
                         (ring_mul K (ring_of_num K 5928) (ring_mul K a b)))
                        (ring_mul K (ring_of_num K 2736) (ring_mul K a c)))
                       (ring_mul K (ring_of_num K 1368) (ring_pow K b 2)))
                      (ring_mul K (ring_of_num K 12) (ring_mul K b c)))
                     (ring_mul K (ring_of_num K 80040) b))
                    (ring_mul K (ring_of_num K 4176) c))
                   (ring_of_num K 674424)))
                 (ring_pow L u 15))
                (ring_add L
                 (ring_mul L
                  (h
                   (ring_sub K
                    (ring_sub K
                     (ring_sub K
                      (ring_sub K
                       (ring_sub K
                        (ring_add K
                         (ring_sub K
                          (ring_sub K
                           (ring_add K
                            (ring_add K
                             (ring_sub K
                              (ring_mul K (ring_of_num K 6)
                               (ring_mul K (ring_pow K a 2) (ring_pow K c 2)))
                              (ring_mul K (ring_of_num K 6) (ring_pow K a 2)))
                             (ring_mul K (ring_of_num K 12)
                              (ring_mul K a (ring_mul K (ring_pow K b 2) c))))
                            (ring_mul K (ring_of_num K 2736)
                             (ring_mul K a b)))
                           (ring_mul K (ring_of_num K 5928) (ring_mul K a c)))
                          (ring_mul K (ring_of_num K 80040) a))
                         (ring_pow K b 4))
                        (ring_mul K (ring_of_num K 2964) (ring_pow K b 2)))
                       (ring_mul K (ring_of_num K 2736) (ring_mul K b c)))
                      (ring_mul K (ring_of_num K 6) (ring_pow K c 2)))
                     (ring_mul K (ring_of_num K 80040) c))
                    (ring_of_num K 420210)))
                  (ring_pow L u 20))
                 (ring_add L
                  (ring_mul L
                   (h
                    (ring_add K
                     (ring_sub K
                      (ring_sub K
                       (ring_sub K
                        (ring_add K
                         (ring_add K
                          (ring_add K
                           (ring_add K
                            (ring_sub K
                             (ring_mul K (ring_of_num K 12)
                              (ring_mul K a (ring_mul K b (ring_pow K c 2))))
                             (ring_mul K (ring_of_num K 12) (ring_mul K a b)))
                            (ring_mul K (ring_of_num K 2736)
                             (ring_mul K a c)))
                           (ring_mul K (ring_of_num K 4176) a))
                          (ring_mul K (ring_of_num K 4)
                           (ring_mul K (ring_pow K b 3) c)))
                         (ring_mul K (ring_of_num K 1368) (ring_pow K b 2)))
                        (ring_mul K (ring_of_num K 5928) (ring_mul K b c)))
                       (ring_mul K (ring_of_num K 80040) b))
                      (ring_mul K (ring_of_num K 1368) (ring_pow K c 2)))
                     (ring_of_num K 674424)))
                   (ring_pow L u 25))
                  (ring_add L
                   (ring_mul L
                    (h
                     (ring_sub K
                      (ring_sub K
                       (ring_sub K
                        (ring_add K
                         (ring_add K
                          (ring_sub K
                           (ring_add K
                            (ring_add K
                             (ring_sub K
                              (ring_mul K (ring_of_num K 4)
                               (ring_mul K a (ring_pow K c 3)))
                              (ring_mul K (ring_of_num K 12)
                               (ring_mul K a c)))
                             (ring_mul K (ring_of_num K 8) a))
                            (ring_mul K (ring_of_num K 6)
                             (ring_mul K (ring_pow K b 2) (ring_pow K c 2))))
                           (ring_mul K (ring_of_num K 6) (ring_pow K b 2)))
                          (ring_mul K (ring_of_num K 2736) (ring_mul K b c)))
                         (ring_mul K (ring_of_num K 4176) b))
                        (ring_mul K (ring_of_num K 2964) (ring_pow K c 2)))
                       (ring_mul K (ring_of_num K 80040) c))
                      (ring_of_num K 158916)))
                    (ring_pow L u 30))
                   (ring_add L
                    (ring_mul L
                     (h
                      (ring_add K
                       (ring_add K
                        (ring_add K
                         (ring_add K
                          (ring_sub K
                           (ring_mul K (ring_of_num K 4)
                            (ring_mul K b (ring_pow K c 3)))
                           (ring_mul K (ring_of_num K 12) (ring_mul K b c)))
                          (ring_mul K (ring_of_num K 8) b))
                         (ring_mul K (ring_of_num K 1368) (ring_pow K c 2)))
                        (ring_mul K (ring_of_num K 4176) c))
                       (ring_of_num K 1368)))
                     (ring_pow L u 35))
                    (ring_mul L
                     (h
                      (ring_sub K
                       (ring_add K
                        (ring_sub K (ring_pow K c 4)
                         (ring_mul K (ring_of_num K 6) (ring_pow K c 2)))
                        (ring_mul K (ring_of_num K 8) c))
                       (ring_of_num K 3)))
                     (ring_pow L u 40))))))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier L /\ h b IN ring_carrier L /\
    h c IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIND_ASSUM (fun hth -> CONV_TAC(RAND_CONV(ONCE_DEPTH_CONV
    (RING_HOMOMORPHISM_IMAGE_CONV hth))))
   `ring_homomorphism(K:A ring,L:B ring) h` THEN
  REWRITE_TAC[rs_klein_h; rs_klein_t] THEN RING_TAC);;
(* ------------------------------------------------------------------------- *)
(* Basic facts about K(tt) and polynomial coefficients.                      *)
(* ------------------------------------------------------------------------- *)

let KPS_RATFUNC_FACTS = prove
 (`!(K:A ring) (L:C ring) iota tt.
        ec_ratfunc_field (K,L) iota tt
        ==> field K /\ field L /\ ring_monomorphism(K,L) iota /\
            ring_homomorphism(K,L) iota /\ tt IN ring_carrier L /\
            ring_char L = ring_char K /\
            (!u. u IN ring_carrier L
                 ==> ring_homomorphism(poly_ring K (:1),L)
                      (poly_extend (K,L) iota (\v. u))) /\
            (!p. p IN ring_carrier(poly_ring K (:1)) /\
                 poly_extend (K,L) iota (\v. tt) p = ring_0 L
                 ==> p = ring_0 (poly_ring K (:1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_ratfunc_field] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `iota:A->C` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let KPS_COEFF_RING_ADD = prove
 (`!(r:A ring) p q d.
        coeff d (ring_add (poly_ring r (:1)) p q) =
        ring_add r (coeff d p) (coeff d q)`,
  REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_ADD]);;

let KPS_COEFF_RING_0 = prove
 (`!(r:A ring) d. coeff d (ring_0 (poly_ring r (:1))) = ring_0 r`,
  REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0]);;

let KPS_KLEIN_HT_CARRIER = prove
 (`!(r:A ring) u.
        u IN ring_carrier r
        ==> rs_klein_h r u IN ring_carrier r /\
            rs_klein_t r u IN ring_carrier r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_h; rs_klein_t] THEN
  RING_CARRIER_TAC);;

let KPS_RING_SUM_0_3 = prove
 (`!(r:A ring) f.
        (!i. f i IN ring_carrier r)
        ==> ring_sum r (0..3) f =
            ring_add r (ring_add r (ring_add r (f 0) (f 1)) (f 2)) (f 3)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; ARITH_RULE `2 = SUC 1`;
              ARITH_RULE `1 = SUC 0`] THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; LE_0]);;

(* ------------------------------------------------------------------------- *)
(* Transcendence of tt: the coefficients of a vanishing polynomial in tt.    *)
(* ------------------------------------------------------------------------- *)

let KPS_TRANSC_COEFF = prove
 (`!(K:A ring) (L:C ring) iota tt n d.
        ec_ratfunc_field (K,L) iota tt /\ (!i. d i IN ring_carrier K) /\
        ring_sum L (0..n) (\i. ring_mul L (iota (d i)) (ring_pow L tt i)) =
        ring_0 L
        ==> !i. i <= n ==> d i = ring_0 K`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP KPS_RATFUNC_FACTS)
                             STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `0..n = {t:num | t < n + 1}` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (poly_ring K (:1)) {t:num | t < n + 1}
     (\t. ring_mul (poly_ring K (:1)) (poly_const K ((d:num->A) t))
           (ring_pow (poly_ring K (:1)) (poly_var K one) t)) =
    ring_0 (poly_ring K (:1))`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_SUM] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_RING_SUM o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL; RING_POW; POLY_CONST;
                 POLY_VAR_UNIV; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_RING_CLAUSES; POLY_EXTEND_CONST_VARPOW];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(AP_TERM `coeff i:((1->num)->A)->A` th)) THEN
  ASM_SIMP_TAC[COEFF_RING_SUM_MONOMIALS; KPS_COEFF_RING_0] THEN
  ASM_REWRITE_TAC[ARITH_RULE `i < n + 1 <=> i <= n`]);;

(* ------------------------------------------------------------------------- *)
(* Comparing p(a tt) and p(b tt) coefficientwise.                            *)
(* ------------------------------------------------------------------------- *)

let KPS_EV_SCALE_EQ = prove
 (`!(K:A ring) (L:C ring) iota tt p a b.
        ec_ratfunc_field (K,L) iota tt /\
        p IN ring_carrier(poly_ring K (:1)) /\
        a IN ring_carrier K /\ b IN ring_carrier K /\
        poly_extend (K,L) iota (\v. ring_mul L (iota a) tt) p =
        poly_extend (K,L) iota (\v. ring_mul L (iota b) tt) p
        ==> !i. ring_mul K (coeff i p) (ring_pow K a i) =
                ring_mul K (coeff i p) (ring_pow K b i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "eq") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP KPS_RATFUNC_FACTS) THEN
  SUBGOAL_THEN `!i. coeff i (p:(1->num)->A) IN ring_carrier K`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:A->C) a IN ring_carrier L /\ iota b IN ring_carrier L /\
    (!i. iota(coeff i (p:(1->num)->A)) IN ring_carrier L)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (L:C ring) (0..poly_deg (K:A ring) (p:(1->num)->A))
     (\i. ring_mul L
           (iota (ring_sub K (ring_mul K (coeff i p) (ring_pow K a i))
                    (ring_mul K (coeff i p) (ring_pow K b i))))
           (ring_pow L tt i)) =
    ring_sub L
     (poly_extend (K,L) iota (\v. ring_mul L (iota a) tt) (p:(1->num)->A))
     (poly_extend (K,L) iota (\v. ring_mul L (iota b) tt) p)`
  (LABEL_TAC "id") THENL
   [REMOVE_THEN "eq" (K ALL_TAC) THEN
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`;
                   `\v:1. ring_mul (L:C ring) ((iota:A->C) a) tt`;
                   `p:(1->num)->A`]
      POLY_EXTEND_UNIVARIATE) THEN
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`;
                   `\v:1. ring_mul (L:C ring) ((iota:A->C) b) tt`;
                   `p:(1->num)->A`]
      POLY_EXTEND_UNIVARIATE) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_POW] THEN
    FIND_ASSUM (fun hth ->
      W(MP_TAC o DISCH_ALL o RING_HOMOMORPHISM_IMAGE_RULE hth o
        rand o lhand o lhs o snd))
     `ring_homomorphism(K:A ring,L:C ring) iota` THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:A ring`; `L:C ring`; `iota:A->C`; `tt:C`;
    `poly_deg K (p:(1->num)->A)`;
    `\i. ring_sub K (ring_mul K (coeff i (p:(1->num)->A)) (ring_pow K a i))
                    (ring_mul K (coeff i p) (ring_pow K b i))`]
   KPS_TRANSC_COEFF) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW; RING_SUB_REFL; POLY_EXTEND];
    DISCH_TAC] THEN
  X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `i <= poly_deg K (p:(1->num)->A)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_POW];
    SUBGOAL_THEN `coeff i (p:(1->num)->A) = ring_0 K` SUBST1_TAC THENL
     [MATCH_MP_TAC COEFF_ABOVE_DEG THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]]]);;
(* ------------------------------------------------------------------------- *)
(* A polynomial root p of Q over K[X] gives the roots p(a tt), a^5 = 1, of   *)
(* the quartic Q of the Klein curve of tt.                                   *)
(* ------------------------------------------------------------------------- *)

let KPS_HOM_POW5 = prove
 (`!(K:A ring) (L:C ring) iota a.
        ring_homomorphism(K,L) iota /\ a IN ring_carrier K /\
        ring_pow K a 5 = ring_1 K
        ==> ring_pow L (iota a) 5 = ring_1 L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                 MATCH_MP RING_HOMOMORPHISM_1 th]));;

let KPS_ROOT_ROTATE = prove
 (`!(K:A ring) (L:C ring) iota tt p a.
        ring_homomorphism(K,L) iota /\ tt IN ring_carrier L /\
        p IN ring_carrier(poly_ring K (:1)) /\
        ring_sub (poly_ring K (:1))
         (ring_add (poly_ring K (:1))
           (ring_sub (poly_ring K (:1)) (ring_pow (poly_ring K (:1)) p 4)
             (ring_mul (poly_ring K (:1)) (ring_of_num (poly_ring K (:1)) 6)
               (ring_mul (poly_ring K (:1))
                 (rs_klein_h (poly_ring K (:1)) (poly_var K one))
                 (ring_pow (poly_ring K (:1)) p 2))))
           (ring_mul (poly_ring K (:1)) (ring_of_num (poly_ring K (:1)) 8)
             (ring_mul (poly_ring K (:1))
               (rs_klein_t (poly_ring K (:1)) (poly_var K one)) p)))
         (ring_mul (poly_ring K (:1)) (ring_of_num (poly_ring K (:1)) 3)
           (ring_pow (poly_ring K (:1))
             (rs_klein_h (poly_ring K (:1)) (poly_var K one)) 2)) =
        ring_0 (poly_ring K (:1)) /\
        a IN ring_carrier K /\ ring_pow K a 5 = ring_1 K
        ==> ring_sub L
             (ring_add L
               (ring_sub L
                 (ring_pow L
                   (poly_extend (K,L) iota (\v. ring_mul L (iota a) tt) p) 4)
                 (ring_mul L (ring_of_num L 6)
                   (ring_mul L (rs_klein_h L tt)
                     (ring_pow L
                       (poly_extend (K,L) iota (\v. ring_mul L (iota a) tt) p)
                       2))))
               (ring_mul L (ring_of_num L 8)
                 (ring_mul L (rs_klein_t L tt)
                   (poly_extend (K,L) iota (\v. ring_mul L (iota a) tt) p))))
             (ring_mul L (ring_of_num L 3)
               (ring_pow L (rs_klein_h L tt) 2)) =
            ring_0 L`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w = ring_mul L ((iota:A->C) a) tt` THEN
  SUBGOAL_THEN `(w:C) IN ring_carrier L` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_klein_h L (w:C) = rs_klein_h L tt /\
    rs_klein_t L (w:C) = rs_klein_t L tt`
  (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
   [MP_TAC(ISPECL [`L:C ring`; `tt:C`; `w:C`] RS_KLEIN_FIFTH_POWER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `a:A`]
      KPS_HOM_POW5) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `(iota:A->C) a IN ring_carrier L` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_mul L ((iota:A->C) a) tt = w` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_LID; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring K (:1),L)
     (poly_extend (K,L) (iota:A->C) (\v. w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (K:A ring) (:1)`; `L:C ring`;
                 `poly_extend (K,L) (iota:A->C) (\v:1. (w:C))`;
                 `poly_var (K:A ring) one`] KPS_KLEIN_HT_HOM) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `\v:1. (w:C)`;
                 `one`] POLY_EXTEND_VAR) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`poly_ring (K:A ring) (:1)`; `L:C ring`;
                 `poly_extend (K,L) (iota:A->C) (\v:1. (w:C))`;
                 `rs_klein_h (poly_ring K (:1)) (poly_var (K:A ring) one)`;
                 `rs_klein_t (poly_ring K (:1)) (poly_var (K:A ring) one)`;
                 `p:(1->num)->A`] KPS_QFORM_HOM) THEN
  ASM_SIMP_TAC[KPS_KLEIN_HT_CARRIER; POLY_VAR_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0));;

(* ------------------------------------------------------------------------- *)
(* A polynomial root of Q over K[X] has degree at most 10.                   *)
(* ------------------------------------------------------------------------- *)

let KPS_DEG_BOUND = prove
 (`!(K:A ring) p.
        field K /\ p IN ring_carrier(poly_ring K (:1)) /\
        ring_sub (poly_ring K (:1))
         (ring_add (poly_ring K (:1))
           (ring_sub (poly_ring K (:1)) (ring_pow (poly_ring K (:1)) p 4)
             (ring_mul (poly_ring K (:1)) (ring_of_num (poly_ring K (:1)) 6)
               (ring_mul (poly_ring K (:1))
                 (rs_klein_h (poly_ring K (:1)) (poly_var K one))
                 (ring_pow (poly_ring K (:1)) p 2))))
           (ring_mul (poly_ring K (:1)) (ring_of_num (poly_ring K (:1)) 8)
             (ring_mul (poly_ring K (:1))
               (rs_klein_t (poly_ring K (:1)) (poly_var K one)) p)))
         (ring_mul (poly_ring K (:1)) (ring_of_num (poly_ring K (:1)) 3)
           (ring_pow (poly_ring K (:1))
             (rs_klein_h (poly_ring K (:1)) (poly_var K one)) 2)) =
        ring_0 (poly_ring K (:1))
        ==> poly_deg K p <= 10`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  ABBREV_TAC `e = poly_deg K (p:(1->num)->A)` THEN
  SUBGOAL_THEN `poly_lead K e (p:(1->num)->A) (coeff e p)` ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_LEAD_EXISTS THEN ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(coeff e (p:(1->num)->A) = ring_0 K)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `p:(1->num)->A`; `e:num`]
      POLY_DEG_EQ_COEFF_EQ) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[ARITH_RULE `10 < (e:num) ==> ~(e = 0)`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    rhs(concl th) = `ring_0 (poly_ring (K:A ring) (:1))`)) THEN
  REWRITE_TAC[rs_klein_h; rs_klein_t] THEN DISCH_TAC THEN
  (fun (asl,w as g) ->
     let eqth = snd(find (fun (_,th) -> is_eq(concl th) &&
       rhs(concl th) = `ring_0 (poly_ring (K:A ring) (:1))`) asl)
     and lth = snd(find (fun (_,th) -> can (term_match []
       `poly_lead (K:A ring) e (p:(1->num)->A) c`) (concl th)) asl) in
     let th = POLY_LEAD_LIFT_RULE `10 < (e:num)` [lth] (lhs(concl eqth)) in
     MP_TAC(DISCH_ALL th) g) THEN
  ASM_REWRITE_TAC[poly_lead; KPS_COEFF_RING_0] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `coeff e (p:(1->num)->A) IN ring_carrier K` MP_TAC THENL
   [MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  UNDISCH_TAC `~(coeff e (p:(1->num)->A) = ring_0 K)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SPEC_TAC(`coeff e (p:(1->num)->A)`,`c:A`) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_pow K (c:A) 4 = ring_0 K` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Polynomials with coefficients only at 0, 5, 10; coefficients of a sum of  *)
(* monomials at 0, 5, ..., 40.                                               *)
(* ------------------------------------------------------------------------- *)

let KPS_SPARSE = prove
 (`!(K:A ring) p.
        p IN ring_carrier(poly_ring K (:1)) /\
        (!i. ~(i = 0) /\ ~(i = 5) /\ ~(i = 10) ==> coeff i p = ring_0 K)
        ==> p = ring_add (poly_ring K (:1)) (poly_const K (coeff 0 p))
                 (ring_add (poly_ring K (:1))
                   (ring_mul (poly_ring K (:1)) (poly_const K (coeff 5 p))
                     (ring_pow (poly_ring K (:1)) (poly_var K one) 5))
                   (ring_mul (poly_ring K (:1)) (poly_const K (coeff 10 p))
                     (ring_pow (poly_ring K (:1)) (poly_var K one) 10)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. coeff i (p:(1->num)->A) IN ring_carrier K` ASSUME_TAC
  THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `d:num` THEN
  ASM_SIMP_TAC[KPS_COEFF_RING_ADD; COEFF_POLY_CONST;
               COEFF_POLY_CONST_MUL_VAR_POW] THEN
  ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[ARITH_EQ] THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO; RING_0]; ALL_TAC] THEN
  ASM_CASES_TAC `d = 5` THEN ASM_REWRITE_TAC[ARITH_EQ] THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO; RING_ADD_LZERO; RING_0]; ALL_TAC] THEN
  ASM_CASES_TAC `d = 10` THEN ASM_REWRITE_TAC[ARITH_EQ] THENL
   [ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]);;

let KPS_COEFF9_ZERO = prove
 (`!(K:A ring) d0 d1 d2 d3 d4 d5 d6 d7 d8.
        ring_add (poly_ring K (:1)) (poly_const K d0)
         (ring_add (poly_ring K (:1))
          (ring_mul (poly_ring K (:1)) (poly_const K d1)
            (ring_pow (poly_ring K (:1)) (poly_var K one) 5))
          (ring_add (poly_ring K (:1))
           (ring_mul (poly_ring K (:1)) (poly_const K d2)
             (ring_pow (poly_ring K (:1)) (poly_var K one) 10))
           (ring_add (poly_ring K (:1))
            (ring_mul (poly_ring K (:1)) (poly_const K d3)
              (ring_pow (poly_ring K (:1)) (poly_var K one) 15))
            (ring_add (poly_ring K (:1))
             (ring_mul (poly_ring K (:1)) (poly_const K d4)
               (ring_pow (poly_ring K (:1)) (poly_var K one) 20))
             (ring_add (poly_ring K (:1))
              (ring_mul (poly_ring K (:1)) (poly_const K d5)
                (ring_pow (poly_ring K (:1)) (poly_var K one) 25))
              (ring_add (poly_ring K (:1))
               (ring_mul (poly_ring K (:1)) (poly_const K d6)
                 (ring_pow (poly_ring K (:1)) (poly_var K one) 30))
               (ring_add (poly_ring K (:1))
                (ring_mul (poly_ring K (:1)) (poly_const K d7)
                  (ring_pow (poly_ring K (:1)) (poly_var K one) 35))
                (ring_mul (poly_ring K (:1)) (poly_const K d8)
                  (ring_pow (poly_ring K (:1)) (poly_var K one) 40))))))))) =
        ring_0 (poly_ring K (:1))
        ==> d0 IN ring_carrier K /\ d1 IN ring_carrier K /\
            d2 IN ring_carrier K /\ d3 IN ring_carrier K /\
            d4 IN ring_carrier K /\ d5 IN ring_carrier K /\
            d6 IN ring_carrier K /\ d7 IN ring_carrier K /\
            d8 IN ring_carrier K
            ==> d0 = ring_0 K /\ d1 = ring_0 K /\ d2 = ring_0 K /\
                d3 = ring_0 K /\ d4 = ring_0 K /\ d5 = ring_0 K /\
                d6 = ring_0 K /\ d7 = ring_0 K /\ d8 = ring_0 K`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun n ->
    MP_TAC(AP_TERM (mk_comb(`coeff:num->((1->num)->A)->A`,n)) th))
    [`0`; `5`; `10`; `15`; `20`; `25`; `30`; `35`; `40`]) THEN
  ASM_SIMP_TAC[KPS_COEFF_RING_ADD; KPS_COEFF_RING_0; COEFF_POLY_CONST;
               COEFF_POLY_CONST_MUL_VAR_POW; ARITH_EQ] THEN
  REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* psi_3 = 0 at x gives Q = 0 at 12 x for the Klein curve.                   *)
(* ------------------------------------------------------------------------- *)

let KPS_PSI3_ROOT = prove
 (`!(L:C ring) u x.
        field L /\ ring_char L = 0 /\ u IN ring_carrier L /\
        x IN ring_carrier L /\ ec_psi3 (rs_klein_curve L u) x = ring_0 L
        ==> ring_sub L
             (ring_add L
               (ring_sub L (ring_pow L (ring_mul L (ring_of_num L 12) x) 4)
                 (ring_mul L (ring_of_num L 6)
                   (ring_mul L (rs_klein_h L u)
                     (ring_pow L (ring_mul L (ring_of_num L 12) x) 2))))
               (ring_mul L (ring_of_num L 8)
                 (ring_mul L (rs_klein_t L u)
                   (ring_mul L (ring_of_num L 12) x))))
             (ring_mul L (ring_of_num L 3)
               (ring_pow L (rs_klein_h L u) 2)) =
            ring_0 L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rs_klein_curve] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num L 48 = ring_0 (L:C ring)) /\
    ~(ring_of_num L 864 = ring_0 (L:C ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`; `u:C`] KPS_KLEIN_HT_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `A = ring_div L (ring_neg L (rs_klein_h L u)) (ring_of_num L 48):C` THEN
  ABBREV_TAC `B = ring_div L (rs_klein_t L u) (ring_of_num L 864):C` THEN
  SUBGOAL_THEN `(A:C) IN ring_carrier L /\ (B:C) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[RING_NEG; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rs_klein_h L (u:C) =
    ring_neg L (ring_mul L (ring_of_num L 48) A) /\
    rs_klein_t L (u:C) = ring_mul L (ring_of_num L 864) B`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN
    ASM_SIMP_TAC[FIELD_DIV_LMUL; RING_NEG; RING_OF_NUM; RING_NEG_NEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`; `A:C`; `B:C`; `x:C`] KPS_PSI3_SCALE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]);;
(* ------------------------------------------------------------------------- *)
(* Small lemmas: powers of a fifth root of unity, multiples of 5.            *)
(* ------------------------------------------------------------------------- *)

let KPS_FIVE_MULT = prove
 (`!i. 5 divides i /\ ~(i = 0) /\ ~(i = 5) /\ ~(i = 10) ==> 10 < i`,
  GEN_TAC THEN ONCE_REWRITE_TAC[TAUT `p ==> q <=> ~q ==> ~p`] THEN
  REWRITE_TAC[NOT_LT; ARITH_RULE `i <= 10 <=> i < 11`] THEN
  SPEC_TAC(`i:num`,`i:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* A root of Q for the Klein curve of tt is a polynomial in tt, and the      *)
(* identity Q(p) = 0 holds in K[X].                                          *)
(* ------------------------------------------------------------------------- *)

let KPS_ROOT_POLY = prove
 (`!(K:A ring) (L:C ring) iota tt y.
        ec_ratfunc_field (K,L) iota tt /\ y IN ring_carrier L /\
        ring_sub L
         (ring_add L
           (ring_sub L (ring_pow L y 4)
             (ring_mul L (ring_of_num L 6)
               (ring_mul L (rs_klein_h L tt) (ring_pow L y 2))))
           (ring_mul L (ring_of_num L 8) (ring_mul L (rs_klein_t L tt) y)))
         (ring_mul L (ring_of_num L 3) (ring_pow L (rs_klein_h L tt) 2)) =
        ring_0 L
        ==> ?p. p IN ring_carrier(poly_ring K (:1)) /\
                y = poly_extend (K,L) iota (\v. tt) p /\
                ring_sub (poly_ring K (:1))
                 (ring_add (poly_ring K (:1))
                   (ring_sub (poly_ring K (:1))
                     (ring_pow (poly_ring K (:1)) p 4)
                     (ring_mul (poly_ring K (:1))
                       (ring_of_num (poly_ring K (:1)) 6)
                       (ring_mul (poly_ring K (:1))
                         (rs_klein_h (poly_ring K (:1)) (poly_var K one))
                         (ring_pow (poly_ring K (:1)) p 2))))
                   (ring_mul (poly_ring K (:1))
                     (ring_of_num (poly_ring K (:1)) 8)
                     (ring_mul (poly_ring K (:1))
                       (rs_klein_t (poly_ring K (:1)) (poly_var K one)) p)))
                 (ring_mul (poly_ring K (:1))
                   (ring_of_num (poly_ring K (:1)) 3)
                   (ring_pow (poly_ring K (:1))
                     (rs_klein_h (poly_ring K (:1)) (poly_var K one)) 2)) =
                ring_0 (poly_ring K (:1))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KPS_RATFUNC_FACTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (MP_TAC o SPEC `tt:C`) (LABEL_TAC "tr")))))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (K:A ring) (:1)`; `poly_var (K:A ring) one`]
    KPS_KLEIN_HT_CARRIER) THEN
  REWRITE_TAC[POLY_VAR_UNIV] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`poly_ring (K:A ring) (:1)`; `L:C ring`;
                 `poly_extend (K,L) (iota:A->C) (\v:1. tt)`;
                 `poly_var (K:A ring) one`] KPS_KLEIN_HT_HOM) THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `\v:1. (tt:C)`;
                 `one`] POLY_EXTEND_VAR) THEN
  ASM_REWRITE_TAC[POLY_VAR_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`K:A ring`; `L:C ring`; `iota:A->C`; `tt:C`; `4`;
    `\i:num. if i = 0
             then ring_neg (poly_ring K (:1))
                   (ring_mul (poly_ring K (:1))
                     (ring_of_num (poly_ring K (:1)) 3)
                     (ring_pow (poly_ring K (:1))
                       (rs_klein_h (poly_ring K (:1))
                         (poly_var (K:A ring) one)) 2))
             else if i = 1
             then ring_mul (poly_ring K (:1))
                   (ring_of_num (poly_ring K (:1)) 8)
                   (rs_klein_t (poly_ring K (:1)) (poly_var K one))
             else if i = 2
             then ring_neg (poly_ring K (:1))
                   (ring_mul (poly_ring K (:1))
                     (ring_of_num (poly_ring K (:1)) 6)
                     (rs_klein_h (poly_ring K (:1)) (poly_var K one)))
             else ring_0 (poly_ring K (:1))`;
    `y:C`] RS_RATFUNC_INTEGRAL_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
     [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_POW; RING_OF_NUM; RING_0];
      ALL_TAC] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) KPS_RING_SUM_0_3 o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[POLY_EXTEND; RING_POW];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ARITH_EQ] THEN
    FIND_ASSUM (fun hth -> CONV_TAC(ONCE_DEPTH_CONV
      (RING_HOMOMORPHISM_IMAGE_CONV hth)))
     `ring_homomorphism(poly_ring K (:1),L)
        (poly_extend (K,L) (iota:A->C) (\v:1. tt))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_0 (L:C ring)`)) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    MP_TAC(ISPECL [`L:C ring`; `tt:C`] KPS_KLEIN_HT_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:(1->num)->A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "tr" MATCH_MP_TAC THEN CONJ_TAC THENL
   [RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (K:A ring) (:1)`; `L:C ring`;
                 `poly_extend (K,L) (iota:A->C) (\v:1. tt)`;
                 `rs_klein_h (poly_ring K (:1)) (poly_var (K:A ring) one)`;
                 `rs_klein_t (poly_ring K (:1)) (poly_var (K:A ring) one)`;
                 `p:(1->num)->A`] KPS_QFORM_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    lhs(concl th) = `y:C`)) THEN
  ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Over K(tt) (characteristic 0, with a primitive fifth root of unity)       *)
(* psi_3 of the Klein curve of tt has no root.                               *)
(* ------------------------------------------------------------------------- *)

let RS_KLEIN_PSI3_NO_ROOT = prove
 (`!(K:A ring) (L:C ring) iota tt z x.
        ec_ratfunc_field (K,L) iota tt /\ ring_char K = 0 /\
        z IN ring_carrier K /\ ring_pow K z 5 = ring_1 K /\ ~(z = ring_1 K) /\
        x IN ring_carrier L
        ==> ~(ec_psi3 (rs_klein_curve L tt) x = ring_0 L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MAP_EVERY ASSUME_TAC
    (butlast(butlast(CONJUNCTS(MATCH_MP KPS_RATFUNC_FACTS th))))) THEN
  SUBGOAL_THEN `ring_char (L:C ring) = 0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`; `tt:C`; `x:C`] KPS_PSI3_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `tt:C`;
                 `ring_mul L (ring_of_num L 12) (x:C)`] KPS_ROOT_POLY) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`K:A ring`; `p:(1->num)->A`] KPS_DEG_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`L:C ring`; `rs_klein_h L (tt:C)`; `rs_klein_t L (tt:C)`;
    `\k. poly_extend (K,L) (iota:A->C)
          (\v:1. ring_mul L (iota(ring_pow K (z:A) k)) tt)
          (p:(1->num)->A)`] KPS_QUARTIC_FIVE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`L:C ring`; `tt:C`] KPS_KLEIN_HT_CARRIER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; POLY_EXTEND] THEN
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC KPS_ROOT_ROTATE THEN
    ASM_SIMP_TAC[RING_POW; KDO_ZPOW_FIVE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `l:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. ~(5 divides i) ==> coeff i (p:(1->num)->A) = ring_0 K`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `tt:C`;
                   `p:(1->num)->A`; `ring_pow K (z:A) j`;
                   `ring_pow K (z:A) l`] KPS_EV_SCALE_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC KPS_SHIFT_ZERO THEN
    MAP_EVERY EXISTS_TAC [`z:A`; `j:num`; `l:num`; `i:num`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; COEFF_IN_CARRIER_ALT;
                 RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ~(i = 0) /\ ~(i = 5) /\ ~(i = 10)
        ==> coeff i (p:(1->num)->A) = ring_0 K`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `5 divides i` THENL
     [MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN
      MP_TAC(SPEC `i:num` KPS_FIVE_MULT) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `poly_deg K (p:(1->num)->A) <= 10` THEN ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `coeff 0 (p:(1->num)->A) IN ring_carrier K /\
    coeff 5 (p:(1->num)->A) IN ring_carrier K /\
    coeff 10 (p:(1->num)->A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `p:(1->num)->A`] KPS_SPARSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c0 = coeff 0 (p:(1->num)->A)` THEN
  ABBREV_TAC `c5 = coeff 5 (p:(1->num)->A)` THEN
  ABBREV_TAC `c10 = coeff 10 (p:(1->num)->A)` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `poly_ring (K:A ring) (:1)`;
                 `poly_const (K:A ring):A->(1->num)->A`;
                 `poly_var (K:A ring) one`;
                 `c0:A`; `c5:A`; `c10:A`] KPS_COEFF_IDENTITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST; POLY_VAR_UNIV];
    DISCH_THEN SUBST_ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP KPS_COEFF9_ZERO) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC KPS_FINAL THEN
  MAP_EVERY EXISTS_TAC [`K:A ring`; `c0:A`; `c5:A`; `c10:A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* psi_3 of the generic member and of the rational family.                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* psi_3 of a short curve under the scaling (A,B) -> (c^2 A, c^3 B).         *)
(* ------------------------------------------------------------------------- *)

let MPS_PSI3_SCALE_RING = prove
 (`!(r:A ring) a b c y.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        y IN ring_carrier r
        ==> ec_psi3 (r,ring_0 r,ring_0 r,ring_0 r,
                     ring_mul r (ring_pow r c 2) a,
                     ring_mul r (ring_pow r c 3) b) (ring_mul r c y) =
            ring_mul r (ring_pow r c 4)
             (ec_psi3 (r,ring_0 r,ring_0 r,ring_0 r,a,b) y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

let MPS_PSI3_SCALE = prove
 (`!(r:A ring) a b c x.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ x IN ring_carrier r /\ ~(c = ring_0 r)
        ==> ec_psi3 (r,ring_0 r,ring_0 r,ring_0 r,
                     ring_mul r (ring_pow r c 2) a,
                     ring_mul r (ring_pow r c 3) b) x =
            ring_mul r (ring_pow r c 4)
             (ec_psi3 (r,ring_0 r,ring_0 r,ring_0 r,a,b) (ring_div r x c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul r c (ring_div r x c) = (x:A)` MP_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `c:A`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN RING_TAC;
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])] THEN
  MATCH_MP_TAC MPS_PSI3_SCALE_RING THEN ASM_SIMP_TAC[RING_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The Klein forms commute with ring homomorphisms; rs_beta, rs_gamma and    *)
(* the family coefficients with homomorphisms out of a field.                *)
(* ------------------------------------------------------------------------- *)

let MPS_FORMS_MAP = prove
 (`!(r:A ring) (r':B ring) j u.
        ring_homomorphism(r,r') j /\ u IN ring_carrier r
        ==> rs_klein_v r' (j u) = j(rs_klein_v r u) /\
            rs_klein_h r' (j u) = j(rs_klein_h r u) /\
            rs_klein_t r' (j u) = j(rs_klein_t r u)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[rs_klein_v; rs_klein_h; rs_klein_t] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let MPS_HOMS_MAP = prove
 (`!(r:A ring) (r':B ring) j n d.
        ring_homomorphism(r,r') j /\ n IN ring_carrier r /\
        d IN ring_carrier r
        ==> rs_klein_hhom r' (j n) (j d) = j(rs_klein_hhom r n d) /\
            rs_klein_thom r' (j n) (j d) = j(rs_klein_thom r n d)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[rs_klein_hhom; rs_klein_thom] THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

let MPS_HOMS_CARRIER = prove
 (`!(r:A ring) n d.
        n IN ring_carrier r /\ d IN ring_carrier r
        ==> rs_klein_hhom r n d IN ring_carrier r /\
            rs_klein_thom r n d IN ring_carrier r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_klein_hhom; rs_klein_thom] THEN
  RING_CARRIER_TAC);;

let MPS_BETA_GAMMA_MAP = prove
 (`!(r:A ring) (r':B ring) j u.
        field r /\ ring_homomorphism(r,r') j /\ u IN ring_carrier r
        ==> rs_beta r' (j u) = j(rs_beta r u) /\
            rs_gamma r' (j u) = j(rs_gamma r u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rs_beta; rs_gamma; rs_klein_t] THEN
  CONV_TAC(RAND_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(r:A ring)`)
    (ASSUME `ring_homomorphism(r,r') (j:A->B)`))) THEN
  REFL_TAC);;

let MPS_FAMILY_MAP = prove
 (`!(r:A ring) (r':B ring) j a b u0 l x.
        field r /\ ring_homomorphism(r,r') j /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ u0 IN ring_carrier r /\ l IN ring_carrier r /\
        x IN ring_carrier r'
        ==> rs_family_a r' (j a) (j u0) (j l) x =
            ring_mul r' (j(ring_div r a (rs_klein_h r u0)))
             (rs_klein_hhom r'
               (ring_add r'
                 (ring_mul r' (j(ring_add r (rs_beta r u0) (ring_mul r l u0)))
                   x)
                 (j u0))
               (ring_add r' (ring_mul r' (j(ring_add r (rs_gamma r u0) l)) x)
                 (ring_1 r'))) /\
            rs_family_b r' (j b) (j u0) (j l) x =
            ring_mul r' (j(ring_div r b (rs_klein_t r u0)))
             (rs_klein_thom r'
               (ring_add r'
                 (ring_mul r' (j(ring_add r (rs_beta r u0) (ring_mul r l u0)))
                   x)
                 (j u0))
               (ring_add r' (ring_mul r' (j(ring_add r (rs_gamma r u0) l)) x)
                 (ring_1 r')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rs_beta (r:A ring) u0 IN ring_carrier r /\
    rs_gamma r u0 IN ring_carrier r /\
    rs_klein_h r u0 IN ring_carrier r /\
    rs_klein_t r u0 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_beta; rs_gamma; rs_klein_h; rs_klein_t] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:A->B`; `u0:A`]
    MPS_BETA_GAMMA_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:A->B`; `u0:A`]
    MPS_FORMS_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[rs_family_a; rs_family_b; rs_num; rs_den] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `j:A->B`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[RING_HOMOMORPHISM_IMAGE_RULE th
     `ring_add r (rs_beta r u0) (ring_mul r l (u0:A))`;
                RING_HOMOMORPHISM_IMAGE_RULE th
     `ring_add r (rs_gamma r u0) (l:A)`]) THEN
  SUBGOAL_THEN `(j:A->B) a IN ring_carrier r' /\ j b IN ring_carrier r' /\
                j u0 IN ring_carrier r' /\ j l IN ring_carrier r' /\
                j(rs_klein_h r u0) IN ring_carrier r' /\
                j(rs_klein_t r u0) IN ring_carrier r' /\
                j(rs_beta r u0) IN ring_carrier r' /\
                j(rs_gamma r u0) IN ring_carrier r'`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC FPD_DIV_MUL THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[rs_klein_hhom; rs_klein_thom] THEN
  RING_CARRIER_TAC);;

let MPS_PSI3_CARRIER = prove
 (`!(r:A ring) a1 a2 a3 a4 a6 x.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\ x IN ring_carrier r
        ==> ec_psi3(r,a1,a2,a3,a4,a6) x IN ring_carrier r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The scale c2 = -18 (b/a) H(u0)/T(u0) of a Klein datum (RS_KLEIN_CURVE_COV *)
(* with c^2 replaced by c2): a/H(u0) = -c2^2/48, b/T(u0) = c2^3/864.         *)
(* ------------------------------------------------------------------------- *)

let MPS_C2_POWERS_RING = prove
 (`!(r:A ring) a b c2 h0 t0 v0 ia it0.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c2 IN ring_carrier r /\
        h0 IN ring_carrier r /\ t0 IN ring_carrier r /\ v0 IN ring_carrier r /\
        ia IN ring_carrier r /\ it0 IN ring_carrier r /\
        ring_mul r a ia = ring_1 r /\ ring_mul r t0 it0 = ring_1 r /\
        ring_sub r (ring_pow r t0 2) (ring_pow r h0 3) =
        ring_mul r (ring_of_num r 1728) (ring_pow r v0 5) /\
        ring_add r
         (ring_mul r (ring_pow r h0 3)
           (ring_add r (ring_mul r (ring_of_num r 4) (ring_pow r a 3))
             (ring_mul r (ring_of_num r 27) (ring_pow r b 2))))
         (ring_mul r (ring_mul r (ring_of_num r 6912) (ring_pow r a 3))
           (ring_pow r v0 5)) = ring_0 r /\
        c2 = ring_mul r (ring_mul r (ring_mul r
                          (ring_neg r (ring_of_num r 18))
                          (ring_mul r b ia)) h0) it0
        ==> ring_mul r (ring_pow r c2 2) h0 =
            ring_neg r (ring_mul r (ring_of_num r 48) a) /\
            ring_mul r (ring_pow r c2 3) t0 =
            ring_mul r (ring_of_num r 864) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN CONJ_TAC THEN RING_TAC);;

let MPS_C2_DIV_RING = prove
 (`!(r:A ring) a b c2 h0 t0 ih0 it0 i48 i864.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c2 IN ring_carrier r /\
        h0 IN ring_carrier r /\ t0 IN ring_carrier r /\
        ih0 IN ring_carrier r /\ it0 IN ring_carrier r /\
        i48 IN ring_carrier r /\ i864 IN ring_carrier r /\
        ring_mul r h0 ih0 = ring_1 r /\ ring_mul r t0 it0 = ring_1 r /\
        ring_mul r (ring_of_num r 48) i48 = ring_1 r /\
        ring_mul r (ring_of_num r 864) i864 = ring_1 r /\
        ring_mul r (ring_pow r c2 2) h0 =
        ring_neg r (ring_mul r (ring_of_num r 48) a) /\
        ring_mul r (ring_pow r c2 3) t0 = ring_mul r (ring_of_num r 864) b
        ==> ring_mul r a ih0 = ring_neg r (ring_mul r (ring_pow r c2 2) i48) /\
            ring_mul r b it0 = ring_mul r (ring_pow r c2 3) i864`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC);;

let MPS_NUMERALS_NZ = prove
 (`!(k:A ring).
        ring_char k = 0
        ==> ~(ring_of_num k 2 = ring_0 k) /\ ~(ring_of_num k 3 = ring_0 k) /\
            ~(ring_of_num k 18 = ring_0 k) /\
            ~(ring_of_num k 48 = ring_0 k) /\
            ~(ring_of_num k 144 = ring_0 k) /\
            ~(ring_of_num k 864 = ring_0 k)`,
  GEN_TAC THEN REWRITE_TAC[RING_CHAR_EQ_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONV_TAC NUM_REDUCE_CONV);;

let MPS_C2_NZ_RING = prove
 (`!(r:A ring) a c2 h0.
        a IN ring_carrier r /\ c2 IN ring_carrier r /\ h0 IN ring_carrier r /\
        integral_domain r /\ ~(a = ring_0 r) /\
        ~(ring_of_num r 48 = ring_0 r) /\
        ring_mul r (ring_pow r c2 2) h0 =
        ring_neg r (ring_mul r (ring_of_num r 48) a)
        ==> ~(c2 = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul r (ring_of_num r 48) a = ring_0 (r:A ring)`
  MP_TAC THENL
   [UNDISCH_TAC `c2 = ring_0 (r:A ring)` THEN
    UNDISCH_TAC `ring_mul r (ring_pow r c2 2) h0 =
                 ring_neg r (ring_mul r (ring_of_num r 48) (a:A))` THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (fun th -> not(is_eq(concl th)) && not(is_neg(concl th)))) THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN RING_TAC;
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_OF_NUM]]);;

let MPS_C2_EXISTS = prove
 (`!(k:A ring) a b u0.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ rs_klein_datum k a b u0
        ==> ?c2. c2 IN ring_carrier k /\ ~(c2 = ring_0 k) /\
                 ring_div k a (rs_klein_h k u0) =
                 ring_neg k (ring_div k (ring_pow k c2 2)
                              (ring_of_num k 48)) /\
                 ring_div k b (rs_klein_t k u0) =
                 ring_div k (ring_pow k c2 3) (ring_of_num k 864)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` MPS_NUMERALS_NZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_H_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_T_NZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `rs_klein_h k u0 IN ring_carrier k /\ rs_klein_t k u0 IN ring_carrier k /\
    rs_klein_v (k:A ring) u0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_klein_h; rs_klein_t; rs_klein_v] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] RS_KLEIN_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rs_klein_datum]) THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] FIELD_MUL_RINV) THEN
                      MP_TAC(ISPECL [`k:A ring`; t] RING_INV))
   [`a:A`; `rs_klein_h k (u0:A)`; `rs_klein_t k (u0:A)`;
    `ring_of_num k 48:A`; `ring_of_num k 864:A`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `c2 = ring_mul k (ring_mul k (ring_mul k (ring_neg k (ring_of_num k 18))
                                  (ring_mul k b (ring_inv k a)))
                      (rs_klein_h k u0))
          (ring_inv k (rs_klein_t k (u0:A)))` THEN
  SUBGOAL_THEN `(c2:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c2" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c2:A`;
    `rs_klein_h k (u0:A)`; `rs_klein_t k (u0:A)`; `rs_klein_v k (u0:A)`;
    `ring_inv k (a:A)`; `ring_inv k (rs_klein_t k (u0:A))`]
    MPS_C2_POWERS_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c2:A`;
    `rs_klein_h k (u0:A)`; `rs_klein_t k (u0:A)`;
    `ring_inv k (rs_klein_h k (u0:A))`; `ring_inv k (rs_klein_t k (u0:A))`;
    `ring_inv k (ring_of_num k 48:A)`; `ring_inv k (ring_of_num k 864:A)`]
    MPS_C2_DIV_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC `c2:A` THEN ASM_REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC MPS_C2_NZ_RING THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `rs_klein_h k (u0:A)`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* The Moebius determinant of rs_num/rs_den: rs_beta(u0) - u0 rs_gamma(u0)   *)
(* <> 0.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MPS_DET_NZ = prove
 (`!(k:A ring) a b u0 l.
        field k /\ ring_char k = 0 /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ l IN ring_carrier k /\
        ~(a = ring_0 k) /\ ~(b = ring_0 k) /\ rs_klein_datum k a b u0
        ==> ~(ring_sub k
               (ring_mul k (ring_add k (rs_beta k u0) (ring_mul k l u0))
                 (ring_1 k))
               (ring_mul k u0 (ring_add k (rs_gamma k u0) l)) = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` MPS_NUMERALS_NZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_H_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `u0:A`] RS_KLEIN_DATUM_T_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `rs_beta k u0 IN ring_carrier k /\ rs_gamma k u0 IN ring_carrier k /\
    rs_klein_h k u0 IN ring_carrier k /\
    rs_klein_t (k:A ring) u0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_beta; rs_gamma; rs_klein_h; rs_klein_t] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k (ring_add k (rs_beta k u0) (ring_mul k l u0))
                 (ring_1 k))
               (ring_mul k u0 (ring_add k (rs_gamma k u0) l)) =
    ring_sub k (rs_beta k u0) (ring_mul k u0 (rs_gamma k (u0:A)))`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [rs_klein_datum]) THEN
  REWRITE_TAC[rs_klein_v] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_pow k u0 10)
                 (ring_mul k (ring_of_num k 11) (ring_pow k u0 5)))
     (ring_1 k) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u0:A`] RS_BETA_SUB_GAMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (rs_klein_t k u0) (rs_klein_h k u0) IN ring_carrier k /\
    ring_mul k (ring_mul k (ring_of_num k 144) (ring_pow k u0 4))
     (ring_pow k
       (ring_sub k (ring_add k (ring_pow k u0 10)
                     (ring_mul k (ring_of_num k 11) (ring_pow k u0 5)))
         (ring_1 k)) 4) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL; RING_POW;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_OF_NUM; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The member over L is the Klein curve at n/d scaled by lam = c2 d^10:      *)
(* (A, B) = (lam^2 (-H(n/d)/48), lam^3 T(n/d)/864).                          *)
(* ------------------------------------------------------------------------- *)

let MPS_SCALE_ID = prove
 (`!(r:A ring) c d hw tw e f.
        c IN ring_carrier r /\ d IN ring_carrier r /\ hw IN ring_carrier r /\
        tw IN ring_carrier r /\ e IN ring_carrier r /\ f IN ring_carrier r
        ==> ring_mul r (ring_neg r (ring_div r (ring_pow r c 2) e))
             (ring_mul r (ring_pow r d 20) hw) =
            ring_mul r (ring_pow r (ring_mul r c (ring_pow r d 10)) 2)
             (ring_div r (ring_neg r hw) e) /\
            ring_mul r (ring_div r (ring_pow r c 3) f)
             (ring_mul r (ring_pow r d 30) tw) =
            ring_mul r (ring_pow r (ring_mul r c (ring_pow r d 10)) 3)
             (ring_div r tw f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`r:A ring`; `e:A`] RING_INV) THEN
  MP_TAC(ISPECL [`r:A ring`; `f:A`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN RING_TAC);;

let MPS_RATFUNC_BASIC = prove
 (`!(K:A ring) (L:C ring) iota tt.
        ec_ratfunc_field (K,L) iota tt
        ==> field K /\ field L /\ ring_monomorphism(K,L) iota /\
            ring_homomorphism(K,L) iota /\ tt IN ring_carrier L /\
            ring_char L = ring_char K`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_ratfunc_field] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
  EXISTS_TAC `iota:A->C` THEN ASM_REWRITE_TAC[]);;

let MPS_MEMBER_SCALED = prove
 (`!(K:A ring) (L:C ring) iota a b u0 l c2 x n d.
        field K /\ field L /\ ring_homomorphism(K,L) iota /\
        a IN ring_carrier K /\ b IN ring_carrier K /\ u0 IN ring_carrier K /\
        l IN ring_carrier K /\ c2 IN ring_carrier K /\ x IN ring_carrier L /\
        ring_div K a (rs_klein_h K u0) =
        ring_neg K (ring_div K (ring_pow K c2 2) (ring_of_num K 48)) /\
        ring_div K b (rs_klein_t K u0) =
        ring_div K (ring_pow K c2 3) (ring_of_num K 864) /\
        n = ring_add L
             (ring_mul L (iota(ring_add K (rs_beta K u0) (ring_mul K l u0)))
               x)
             (iota u0) /\
        d = ring_add L (ring_mul L (iota(ring_add K (rs_gamma K u0) l)) x)
             (ring_1 L) /\
        ~(d = ring_0 L)
        ==> rs_member L (iota a) (iota b) (iota u0) (iota l) x =
            (L,ring_0 L,ring_0 L,ring_0 L,
             ring_mul L
              (ring_pow L (ring_mul L (iota c2) (ring_pow L d 10)) 2)
              (ring_div L (ring_neg L (rs_klein_h L (ring_div L n d)))
                (ring_of_num L 48)),
             ring_mul L
              (ring_pow L (ring_mul L (iota c2) (ring_pow L d 10)) 3)
              (ring_div L (rs_klein_t L (ring_div L n d))
                (ring_of_num L 864)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add K (rs_beta K u0) (ring_mul K l u0) IN ring_carrier K /\
    ring_add K (rs_gamma K u0) (l:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_beta; rs_gamma; rs_klein_t] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:A->C) c2 IN ring_carrier L /\ iota u0 IN ring_carrier L /\
    iota(ring_add K (rs_beta K u0) (ring_mul K l u0)) IN ring_carrier L /\
    iota(ring_add K (rs_gamma K u0) l) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:C) IN ring_carrier L /\ d IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[rs_member; PAIR_EQ] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `a:A`; `b:A`;
                 `u0:A`; `l:A`; `x:C`] MPS_FAMILY_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check ((=) `d:C` o lhs o concl)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check ((=) `n:C` o lhs o concl)) THEN
  MP_TAC(ISPECL [`L:C ring`; `n:C`; `d:C`] RS_KLEIN_FORMS_DIV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(K:A ring)`)
    (ASSUME `ring_homomorphism(K,L) (iota:A->C)`))) THEN
  MATCH_MP_TAC MPS_SCALE_ID THEN
  ASM_SIMP_TAC[RING_OF_NUM] THEN
  REWRITE_TAC[rs_klein_h; rs_klein_t] THEN
  CONJ_TAC THEN RING_CARRIER_TAC THEN
  ASM_SIMP_TAC[RING_DIV]);;

(* ------------------------------------------------------------------------- *)
(* psi_3 of the generic member has no root in K(tt). rs_num/rs_den is a      *)
(* Moebius image w of tt (determinant rs_beta(u0) - u0 rs_gamma(u0) <> 0),   *)
(* so a generator; the member is the Klein curve at w scaled by lam = c2     *)
(* rs_den^10, and psi_3 scales by lam^4.                                     *)
(* ------------------------------------------------------------------------- *)

let RS_MEMBER_PSI3_NO_ROOT = prove
 (`!(K:A ring) (L:C ring) iota tt z a b u0 l x.
        ec_ratfunc_field (K,L) iota tt /\ ring_char K = 0 /\
        z IN ring_carrier K /\ ring_pow K z 5 = ring_1 K /\ ~(z = ring_1 K) /\
        a IN ring_carrier K /\ b IN ring_carrier K /\ u0 IN ring_carrier K /\
        l IN ring_carrier K /\ ~(a = ring_0 K) /\ ~(b = ring_0 K) /\
        rs_klein_datum K a b u0 /\ x IN ring_carrier L
        ==> ~(ec_psi3 (rs_member L (iota a) (iota b) (iota u0) (iota l) tt)
               x = ring_0 L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MPS_RATFUNC_BASIC) THEN
  MP_TAC(ISPECL [`K:A ring`; `a:A`; `b:A`; `u0:A`] MPS_C2_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`K:A ring`; `a:A`; `b:A`; `u0:A`; `l:A`] MPS_DET_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_add K (rs_beta K u0) (ring_mul K l u0) IN ring_carrier K /\
    ring_add K (rs_gamma K u0) (l:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_beta; rs_gamma; rs_klein_t] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:A->C) c2 IN ring_carrier L /\ iota u0 IN ring_carrier L /\
    iota(ring_add K (rs_beta K u0) (ring_mul K l u0)) IN ring_carrier L /\
    iota(ring_add K (rs_gamma K u0) l) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `tt:C`;
                 `ring_add K (rs_beta K u0) (ring_mul K l u0):A`; `u0:A`;
                 `ring_add K (rs_gamma K u0) l:A`; `ring_1 K:A`]
    RS_RATFUNC_MOEBIUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ABBREV_TAC
   `n = ring_add L (ring_mul L (iota(ring_add K (rs_beta K u0)
                                     (ring_mul K l u0))) tt)
         ((iota:A->C) u0)` THEN
  ABBREV_TAC
   `d = ring_add L (ring_mul L ((iota:A->C)(ring_add K (rs_gamma K u0) l))
                    tt) (ring_1 L)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(n:C) IN ring_carrier L /\ d IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN EXPAND_TAC "d" THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `a:A`; `b:A`; `u0:A`;
                 `l:A`; `c2:A`; `tt:C`; `n:C`; `d:C`] MPS_MEMBER_SCALED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `rs_klein_h L (ring_div L n d) IN ring_carrier L /\
    rs_klein_t L (ring_div L n d) IN ring_carrier (L:C ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[rs_klein_h; rs_klein_t] THEN CONJ_TAC THEN
    RING_CARRIER_TAC THEN ASM_SIMP_TAC[RING_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((iota:A->C) c2 = ring_0 L)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `c2:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `lam = ring_mul L ((iota:A->C) c2) (ring_pow L d 10)` THEN
  SUBGOAL_THEN `(lam:C) IN ring_carrier L /\ ~(lam = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "lam" THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`;
    `ring_div L (ring_neg L (rs_klein_h L (ring_div L n d)))
      (ring_of_num L 48):C`;
    `ring_div L (rs_klein_t L (ring_div L n d)) (ring_of_num L 864):C`;
    `lam:C`; `x:C`] MPS_PSI3_SCALE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_NEG; RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `L:C ring`; `iota:A->C`; `ring_div L n d:C`;
                 `z:A`; `ring_div L x lam:C`] RS_KLEIN_PSI3_NO_ROOT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; REWRITE_TAC[rs_klein_curve]] THEN
  DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_DOMAIN_MUL_EQ_0 o
    rand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC MPS_PSI3_CARRIER THEN REPEAT CONJ_TAC THEN
      RING_CARRIER_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* psi_3 of the member at a polynomial point as an element of K[X]: its      *)
(* image under poly_extend at any point x of any field hom image is psi_3 of *)
(* the member over the target at x.                                          *)
(* ------------------------------------------------------------------------- *)

let MPS_PSI3_POLY_IMAGE = prove
 (`!(k:A ring) (r:B ring) j a b u0 l c n x.
        field k /\ ring_homomorphism(k,r) j /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ u0 IN ring_carrier k /\ l IN ring_carrier k /\
        (!i. c i IN ring_carrier k) /\ x IN ring_carrier r
        ==> poly_extend (k,r) j (\v. x)
             (ec_psi3
               (poly_ring k (:1),ring_0 (poly_ring k (:1)),
                ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
                ring_mul (poly_ring k (:1))
                 (poly_const k (ring_div k a (rs_klein_h k u0)))
                 (rs_klein_hhom (poly_ring k (:1))
                   (ring_add (poly_ring k (:1))
                     (ring_mul (poly_ring k (:1))
                       (poly_const k (ring_add k (rs_beta k u0)
                                       (ring_mul k l u0)))
                       (poly_var k one))
                     (poly_const k u0))
                   (ring_add (poly_ring k (:1))
                     (ring_mul (poly_ring k (:1))
                       (poly_const k (ring_add k (rs_gamma k u0) l))
                       (poly_var k one))
                     (ring_1 (poly_ring k (:1))))),
                ring_mul (poly_ring k (:1))
                 (poly_const k (ring_div k b (rs_klein_t k u0)))
                 (rs_klein_thom (poly_ring k (:1))
                   (ring_add (poly_ring k (:1))
                     (ring_mul (poly_ring k (:1))
                       (poly_const k (ring_add k (rs_beta k u0)
                                       (ring_mul k l u0)))
                       (poly_var k one))
                     (poly_const k u0))
                   (ring_add (poly_ring k (:1))
                     (ring_mul (poly_ring k (:1))
                       (poly_const k (ring_add k (rs_gamma k u0) l))
                       (poly_var k one))
                     (ring_1 (poly_ring k (:1))))))
               (ring_sum (poly_ring k (:1)) (0..n)
                 (\i. ring_mul (poly_ring k (:1)) (poly_const k (c i))
                       (ring_pow (poly_ring k (:1)) (poly_var k one) i)))) =
            ec_psi3 (rs_member r (j a) (j b) (j u0) (j l) x)
             (ring_sum r (0..n) (\i. ring_mul r (j(c i)) (ring_pow r x i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rs_member] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:B ring`; `j:A->B`; `a:A`; `b:A`; `u0:A`;
                 `l:A`; `x:B`] MPS_FAMILY_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ABBREV_TAC `al = ring_add k (rs_beta k u0) (ring_mul k l (u0:A))` THEN
  ABBREV_TAC `ga = ring_add k (rs_gamma k u0) (l:A)` THEN
  ABBREV_TAC `ca = ring_div k a (rs_klein_h k (u0:A))` THEN
  ABBREV_TAC `cb = ring_div k b (rs_klein_t k (u0:A))` THEN
  SUBGOAL_THEN
   `al IN ring_carrier k /\ ga IN ring_carrier k /\ ca IN ring_carrier k /\
    cb IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "ga"; "ca"; "cb"] THEN
    REWRITE_TAC[rs_beta; rs_gamma; rs_klein_h; rs_klein_t] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `xv = poly_var (k:A ring) one` THEN
  ABBREV_TAC `pe = poly_extend (k,r) (j:A->B) (\v:1. x)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),r) (pe:((1->num)->A)->B)`
  (LABEL_TAC "hom") THENL
   [EXPAND_TAC "pe" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c'. c' IN ring_carrier k
         ==> poly_const k c' IN ring_carrier(poly_ring k (:1)) /\
             (pe:((1->num)->A)->B)(poly_const k c') = j c'`
  (LABEL_TAC "const") THENL
   [REPEAT STRIP_TAC THENL
     [ASM_REWRITE_TAC[POLY_CONST];
      EXPAND_TAC "pe" THEN MATCH_MP_TAC POLY_EXTEND_CONST THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `xv IN ring_carrier(poly_ring (k:A ring) (:1)) /\
    (pe:((1->num)->A)->B) xv = x`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "xv" THEN EXPAND_TAC "pe" THEN REWRITE_TAC[POLY_VAR_UNIV] THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `r:B ring`; `j:A->B`;
                             `(\v:1. x):1->B`; `one`] POLY_EXTEND_VAR)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
      (poly_const k al) xv) (poly_const k (u0:A))
    IN ring_carrier (poly_ring k (:1)) /\
    (pe:((1->num)->A)->B)
     (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
       (poly_const k al) xv) (poly_const k u0)) =
    ring_add r (ring_mul r (j al) x) (j u0) /\
    ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
      (poly_const k ga) xv) (ring_1 (poly_ring k (:1)))
    IN ring_carrier (poly_ring k (:1)) /\
    pe (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
          (poly_const k ga) xv) (ring_1 (poly_ring k (:1)))) =
    ring_add r (ring_mul r (j ga) x) (ring_1 r)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hom" (fun hth -> USE_THEN "const" (fun cth ->
     ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; cth;
                  MATCH_MP RING_HOMOMORPHISM_ADD hth;
                  MATCH_MP RING_HOMOMORPHISM_MUL hth;
                  MATCH_MP RING_HOMOMORPHISM_1 hth]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (poly_ring k (:1)) (0..n)
     (\i. ring_mul (poly_ring k (:1)) (poly_const k (c i))
           (ring_pow (poly_ring k (:1)) xv i))
    IN ring_carrier (poly_ring (k:A ring) (:1)) /\
    (pe:((1->num)->A)->B)
     (ring_sum (poly_ring k (:1)) (0..n)
       (\i. ring_mul (poly_ring k (:1)) (poly_const k (c i))
             (ring_pow (poly_ring k (:1)) xv i))) =
    ring_sum r (0..n) (\i. ring_mul r (j(c i)) (ring_pow r x i))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_SUM] THEN
    USE_THEN "hom" (fun hth -> USE_THEN "const" (fun cth ->
      W(MP_TAC o PART_MATCH (lhand o rand)
          (MATCH_MP RING_HOMOMORPHISM_SUM hth) o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW; cth];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[o_THM; RING_POW; cth;
                   MATCH_MP RING_HOMOMORPHISM_MUL hth;
                   MATCH_MP RING_HOMOMORPHISM_POW hth]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring k (:1)) (poly_const k ca)
     (rs_klein_hhom (poly_ring k (:1))
       (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
          (poly_const k al) xv) (poly_const k u0))
       (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
          (poly_const k ga) xv) (ring_1 (poly_ring k (:1)))))
    IN ring_carrier (poly_ring (k:A ring) (:1)) /\
    (pe:((1->num)->A)->B)
     (ring_mul (poly_ring k (:1)) (poly_const k ca)
       (rs_klein_hhom (poly_ring k (:1))
         (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
            (poly_const k al) xv) (poly_const k u0))
         (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
            (poly_const k ga) xv) (ring_1 (poly_ring k (:1)))))) =
    ring_mul r (j ca)
     (rs_klein_hhom r (ring_add r (ring_mul r (j al) x) (j u0))
       (ring_add r (ring_mul r (j ga) x) (ring_1 r))) /\
    ring_mul (poly_ring k (:1)) (poly_const k cb)
     (rs_klein_thom (poly_ring k (:1))
       (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
          (poly_const k al) xv) (poly_const k u0))
       (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
          (poly_const k ga) xv) (ring_1 (poly_ring k (:1)))))
    IN ring_carrier (poly_ring (k:A ring) (:1)) /\
    pe
     (ring_mul (poly_ring k (:1)) (poly_const k cb)
       (rs_klein_thom (poly_ring k (:1))
         (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
            (poly_const k al) xv) (poly_const k u0))
         (ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
            (poly_const k ga) xv) (ring_1 (poly_ring k (:1)))))) =
    ring_mul r (j cb)
     (rs_klein_thom r (ring_add r (ring_mul r (j al) x) (j u0))
       (ring_add r (ring_mul r (j ga) x) (ring_1 r)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`;
     `ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
        (poly_const k al) xv) (poly_const k (u0:A))`;
     `ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
        (poly_const k ga) xv) (ring_1 (poly_ring (k:A ring) (:1)))`]
     MPS_HOMS_CARRIER) THEN
    MP_TAC(GSYM(ISPECL [`poly_ring (k:A ring) (:1)`; `r:B ring`;
     `pe:((1->num)->A)->B`;
     `ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
        (poly_const k al) xv) (poly_const k (u0:A))`;
     `ring_add (poly_ring k (:1)) (ring_mul (poly_ring k (:1))
        (poly_const k ga) xv) (ring_1 (poly_ring (k:A ring) (:1)))`]
     MPS_HOMS_MAP)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "hom" (fun hth -> USE_THEN "const" (fun cth ->
      ASM_SIMP_TAC[RING_MUL; cth; MATCH_MP RING_HOMOMORPHISM_MUL hth]));
    ALL_TAC] THEN
  USE_THEN "hom" (fun hth ->
    W(MP_TAC o PART_MATCH (rand o rand)
       (ISPECL [`poly_ring (k:A ring) (:1)`; `r:B ring`;
                `pe:((1->num)->A)->B`] HTR_PSI3_MAP) o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 hth]) THEN
  ASM_REWRITE_TAC[]);;

let MPS_PSI3_POLY = prove
 (`!(k:A ring) a b u0 l c n.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        u0 IN ring_carrier k /\ l IN ring_carrier k /\
        (!i. c i IN ring_carrier k)
        ==> ?p. p IN ring_carrier(poly_ring k (:1)) /\
                (!x. x IN ring_carrier k
                     ==> poly_eval k p x =
                         ec_psi3 (rs_member k a b u0 l x)
                          (ring_sum k (0..n)
                            (\i. ring_mul k (c i) (ring_pow k x i)))) /\
                (!(r:B ring) j x.
                     ring_homomorphism(k,r) j /\ x IN ring_carrier r
                     ==> poly_extend (k,r) j (\v. x) p =
                         ec_psi3 (rs_member r (j a) (j b) (j u0) (j l) x)
                          (ring_sum r (0..n)
                            (\i. ring_mul r (j(c i)) (ring_pow r x i))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `ec_psi3
     (poly_ring k (:1),ring_0 (poly_ring k (:1)),
      ring_0 (poly_ring k (:1)),ring_0 (poly_ring k (:1)),
      ring_mul (poly_ring k (:1))
       (poly_const k (ring_div k a (rs_klein_h k u0)))
       (rs_klein_hhom (poly_ring k (:1))
         (ring_add (poly_ring k (:1))
           (ring_mul (poly_ring k (:1))
             (poly_const k (ring_add k (rs_beta k u0)
                             (ring_mul k l u0)))
             (poly_var k one))
           (poly_const k u0))
         (ring_add (poly_ring k (:1))
           (ring_mul (poly_ring k (:1))
             (poly_const k (ring_add k (rs_gamma k u0) l))
             (poly_var k one))
           (ring_1 (poly_ring k (:1))))),
      ring_mul (poly_ring k (:1))
       (poly_const k (ring_div k b (rs_klein_t k u0)))
       (rs_klein_thom (poly_ring k (:1))
         (ring_add (poly_ring k (:1))
           (ring_mul (poly_ring k (:1))
             (poly_const k (ring_add k (rs_beta k u0)
                             (ring_mul k l u0)))
             (poly_var k one))
           (poly_const k u0))
         (ring_add (poly_ring k (:1))
           (ring_mul (poly_ring k (:1))
             (poly_const k (ring_add k (rs_gamma k u0) l))
             (poly_var k one))
           (ring_1 (poly_ring k (:1))))))
     (ring_sum (poly_ring k (:1)) (0..n)
       (\i. ring_mul (poly_ring k (:1)) (poly_const k (c i))
             (ring_pow (poly_ring (k:A ring) (:1)) (poly_var k one) i)))` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_add k (rs_beta k u0) (ring_mul k l u0) IN ring_carrier k /\
      ring_add k (rs_gamma k u0) l IN ring_carrier k /\
      ring_div k a (rs_klein_h k u0) IN ring_carrier k /\
      ring_div k b (rs_klein_t k (u0:A)) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[rs_beta; rs_gamma; rs_klein_h; rs_klein_t] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ec_psi3; ec_b2; ec_b4; ec_b6; ec_b8; rs_klein_hhom;
                rs_klein_thom] THEN
    RING_CARRIER_TAC THEN ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; RING_SUM];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[poly_eval; poly_evaluate] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `I:A->A`; `a:A`; `b:A`; `u0:A`;
                   `l:A`; `c:num->A`; `n:num`; `x:A`] MPS_PSI3_POLY_IMAGE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MPS_PSI3_POLY_IMAGE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* psi_3 of the rational family at a rational polynomial g(t) is nonzero at  *)
(* some rational t. The polynomial psi_3(E_X)(g(X)) in k[X] is nonzero, its  *)
(* image at the generator tt of k(tt) being psi_3 of the generic member at   *)
(* g(tt); so it has finitely many roots, and a rational t outside them       *)
(* works.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MPS_RAT_POLY_MAP = prove
 (`!(k:A ring) h c t n.
        ring_homomorphism(rational_field,k) h /\ (!i. rational(c i)) /\
        rational t
        ==> h(sum(0..n) (\i. c i * t pow i)) =
            ring_sum k (0..n) (\i. ring_mul k (h(c i)) (ring_pow k (h t) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. rational x ==> (h:real->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                  RATIONAL_FIELD_OPS] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. (h:real->A)(c i * t pow i) =
        ring_mul k (h(c i)) (ring_pow k (h t) i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. rational(sum(0..n) (\i. c i * t pow i))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RATIONAL_SUM THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES_NUMSEG; RING_SUM_CLAUSES_NUMSEG; LE_0; RING_MUL;
               RING_POW; RATIONAL_CLOSED]);;

let MPS_FIFTH_ROOT = prove
 (`!(k:A ring).
        algebraically_closed_field k /\ ring_char k = 0
        ==> ?z. z IN ring_carrier k /\ ring_pow k z 5 = ring_1 k /\
                ~(z = ring_1 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `5:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_POW_RING_ORDER THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN UNDISCH_TAC `ring_order k (z:A) = 5` THEN
    ASM_REWRITE_TAC[RING_ORDER_1] THEN CONV_TAC NUM_REDUCE_CONV]);;

let MPS_FAMILY_CORE = prove
 (`!(k:A ring) (L:C ring) iota tt h a b l u0 ca cb N g.
        ec_ratfunc_field (k,L) iota tt /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_monomorphism(rational_field,k) h /\ rational a /\ rational b /\
        rational l /\ ~(a = &0) /\ ~(b = &0) /\ u0 IN ring_carrier k /\
        rs_klein_datum k (h a) (h b) u0 /\ (!i. rational(ca i)) /\
        (!i. rational(cb i)) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k (h a) u0 (h l) t =
         ring_sum k (0..20) (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
         rs_family_b k (h b) u0 (h l) t =
         ring_sum k (0..30) (\i. ring_mul k (h(cb i)) (ring_pow k t i))) /\
        (!i. rational(g i))
        ==> ?t. rational t /\
            ~(ec_psi3 (rational_field,&0,&0,&0,sum(0..20) (\i. ca i * t pow i),
                       sum(0..30) (\i. cb i * t pow i))
               (sum(0..N) (\i. g i * t pow i)) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MPS_RATFUNC_BASIC) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. rational x ==> (h:real->A) x IN ring_carrier k`
  (LABEL_TAC "hc") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:real->A)(&0) = ring_0 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a:real`]
    RING_MONOMORPHISM_EQ_0) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `b:real`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` MPS_FIFTH_ROOT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `(h:real->A) a`; `(h:real->A) b`;
                           `u0:A`; `(h:real->A) l`;
                           `\i:num. (h:real->A)(g i)`; `N:num`]
    (INST_TYPE [`:C`,`:B`] MPS_PSI3_POLY))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY GEN_TAC THEN
    USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "eval") (LABEL_TAC "ext"))))] THEN
  SUBGOAL_THEN `~(p = ring_0 (poly_ring (k:A ring) (:1)))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `iota:A->C`; `tt:C`; `z:A`;
                   `(h:real->A) a`; `(h:real->A) b`; `u0:A`; `(h:real->A) l`;
                   `ring_sum L (0..N)
                     (\i. ring_mul L ((iota:A->C)((h:real->A)(g i)))
                           (ring_pow L tt i))`]
      RS_MEMBER_PSI3_NO_ROOT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM] THEN REPEAT CONJ_TAC THEN
      USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ext" (MP_TAC o SPECL [`L:C ring`; `iota:A->C`; `tt:C`]) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[POLY_EXTEND_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`] POLY_ROOT_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `?t. rational t /\ ~(poly_eval k p ((h:real->A) t) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `!P Q. ~(!t:real. P t ==> Q t) ==> ?t. P t /\ ~Q t`) THEN
    DISCH_THEN(LABEL_TAC "allroot") THEN
    MP_TAC(ISPEC `rational_field` RING_CHAR_INFINITE) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ; INFINITE] THEN
    MP_TAC(ISPECL [`h:real->A`; `{t:real | rational t}`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      UNDISCH_TAC `ring_monomorphism(rational_field,k) (h:real->A)` THEN
      REWRITE_TAC[ring_monomorphism; IN_RATIONAL_FIELD] THEN MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x | x IN ring_carrier k /\ poly_eval k p x = ring_0 (k:A ring)}` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "allroot" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:real->A) t IN ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "hc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(poly_eval k p ((h:real->A) t) = ring_0 k)` THEN
  REWRITE_TAC[] THEN
  REMOVE_THEN "eval" (MP_TAC o SPEC `(h:real->A) t`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rs_member] THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `ca:num->real`; `t:real`;
                 `20:num`] MPS_RAT_POLY_MAP) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `cb:num->real`; `t:real`;
                 `30:num`] MPS_RAT_POLY_MAP) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `g:num->real`; `t:real`;
                 `N:num`] MPS_RAT_POLY_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o
    check ((=) `(h:real->A)(&0)` o lhs o concl)) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                 `&0`; `&0`; `&0`;
                 `sum(0..20) (\i. ca i * t pow i)`;
                 `sum(0..30) (\i. cb i * t pow i)`;
                 `sum(0..N) (\i. g i * t pow i)`] HTR_PSI3_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_CLOSED] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC RATIONAL_SUM THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

let RS_FAMILY_PSI3_NOT_ZERO = prove
 (`!(k:A ring) h a b l u0 ca cb N g.
        algebraically_closed_field k /\ ring_char k = 0 /\
        ring_monomorphism(rational_field,k) h /\ rational a /\ rational b /\
        rational l /\ ~(a = &0) /\ ~(b = &0) /\ u0 IN ring_carrier k /\
        rs_klein_datum k (h a) (h b) u0 /\ (!i. rational(ca i)) /\
        (!i. rational(cb i)) /\
        (!t. t IN ring_carrier k ==>
         rs_family_a k (h a) u0 (h l) t =
         ring_sum k (0..20) (\i. ring_mul k (h(ca i)) (ring_pow k t i)) /\
         rs_family_b k (h b) u0 (h l) t =
         ring_sum k (0..30) (\i. ring_mul k (h(cb i)) (ring_pow k t i))) /\
        (!i. rational(g i))
        ==> ?t. rational t /\
            ~(ec_psi3 (rational_field,&0,&0,&0,sum(0..20) (\i. ca i * t pow i),
                       sum(0..30) (\i. cb i * t pow i))
               (sum(0..N) (\i. g i * t pow i)) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RS_GENERIC_FIELD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `L:((((1->num)->A)#((1->num)->A))->bool) ring`
    (X_CHOOSE_THEN `iota:A->(((1->num)->A)#((1->num)->A))->bool`
      (X_CHOOSE_THEN `tt:(((1->num)->A)#((1->num)->A))->bool`
        STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `L:((((1->num)->A)#((1->num)->A))->bool) ring`;
    `iota:A->(((1->num)->A)#((1->num)->A))->bool`;
    `tt:(((1->num)->A)#((1->num)->A))->bool`; `h:real->A`; `a:real`;
    `b:real`; `l:real`; `u0:A`; `ca:num->real`; `cb:num->real`; `N:num`;
    `g:num->real`] MPS_FAMILY_CORE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ec_ratfunc_field; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_rspsi3_iface;;
type_invention_error := ellport_rspsi3_tie;;
