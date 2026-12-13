(* ========================================================================= *)
(* The Frey curve at 2 and its rational p-torsion, with the facts at a       *)
(* multiplicative prime behind them.                                         *)
(*                                                                           *)
(*   inertia-fixed elements have the valuation of a power of q               *)
(*   (EC_INERTIA_FIXED_VALUATION); if the odd prime l does not divide        *)
(*   v_q(Delta), inertia-fixed l-torsion lies in E_0                         *)
(*   (EC_INERTIA_FIXED_TORSION_ZERO_COMPONENT) and inertia moves some        *)
(*   l-torsion point (EC_GALOIS_RAMIFIED_MULTIPLICATIVE)                     *)
(*   inertia acts trivially on a stable line of E[l] and on the quotient     *)
(*   (EC_INERTIA_LINE_TRIVIAL_MULTIPLICATIVE); wild inertia fixes E[l]       *)
(*   (EC_WILD_INERTIA_TRIVIAL_MULTIPLICATIVE)                                *)
(*   the critical centre is unique (EC_CRITICAL_CENTRE_UNIQUE) and fixed     *)
(*   by the decomposition group (EC_CRITICAL_CENTRE_DECOMPOSITION)           *)
(*   the Frey curve has no rational point of order p, by a 2-adic argument   *)
(*   and without Mazur (FREY_TORSION_RATIONAL_ZERO); inertia at 2 moves      *)
(*   E[p], acts trivially on a Galois-stable line and its quotient, and      *)
(*   its wild part fixes E[p] (FREY_INERTIA_TWO_NONTRIVIAL, _TWO_STABLE,     *)
(*   FREY_WILD_INERTIA_TWO); for a = 3 mod 8 a decomposition element         *)
(*   swaps the branches at 2 (FREY_BRANCH_SWAP)                              *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmultred.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecfrey2_iface = !the_interface;;
let ellport_ecfrey2_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Inertia-fixed elements, and ramification when l does not divide           *)
(* v_q(Delta).                                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Units of the valuation ring and two field identities.                     *)
(* ------------------------------------------------------------------------- *)

(* A unit of the valuation ring is in v and outside m, and so is its         *)
(* inverse.                                                                  *)

let FRA_SUBRING_UNIT = prove
 (`!(k:A ring) v m u.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_unit (subring_generated k v) u
        ==> u IN v /\ ~(u IN m) /\ ~(u = ring_0 k) /\
            ring_inv k u IN v /\ ~(ring_inv k u IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_unit (subring_generated k v) (u:A)` THEN
  ASM_REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (w:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k u = (w:A)` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul k (ring_0 k) w = ring_1 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]);;

let FRA_FIELD_DIV_EQ = prove
 (`!(f:A ring) a b c.
        field f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        ~(b = ring_0 f) /\ a = ring_mul f b c
        ==> ring_div f a b = c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 4 DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN FIELD_TAC);;

let FRA_FIELD_INV_EQ = prove
 (`!(f:A ring) z b c.
        field f /\ z IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(z = ring_0 f) /\
        ring_inv f z = ring_mul f b c
        ==> ring_mul f z b = ring_inv f c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(c = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_inv f z = ring_mul f b (ring_0 f:A)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_inv f z = ring_mul f b (c:A)` THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* An element fixed by the inertia group at a place over q has the valuation *)
(* of a power of q (the inertia field is unramified over q).                 *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_FIXED_VALUATION = prove
 (`!(k:A ring) q v m z.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q /\
        z IN ring_carrier k /\ ~(z = ring_0 k) /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v)
                     m) ==> g z = z)
        ==> ?n. (ring_div k z (ring_pow k (ring_of_num k q) n) IN v /\
                 ~(ring_div k z (ring_pow k (ring_of_num k q) n) IN m)) \/
                (ring_mul k z (ring_pow k (ring_of_num k q) n) IN v /\
                 ~(ring_mul k z (ring_pow k (ring_of_num k q) n) IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!n. ring_pow k (ring_of_num k q) n IN ring_carrier k /\
        ~(ring_pow k (ring_of_num k q) n = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_POW_EQ_0] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN v /\ ~(c = ring_0 k) /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v) m) ==> g c = c)
        ==> ?s u. ring_unit (subring_generated k v) u /\
                  c = ring_mul k (ring_pow k (ring_of_num k q) s) (u:A)`
  (LABEL_TAC "fix") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QBAR_INERTIA_GROUP_FIXED_UNIT THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(z:A) IN v` THENL
   [REMOVE_THEN "fix" (MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `u:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u:A`]
      FRA_SUBRING_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `s:num` THEN DISJ1_TAC THEN
    SUBGOAL_THEN `ring_div k z (ring_pow k (ring_of_num k q) s) = (u:A)`
     (fun th -> REWRITE_TAC[th] THEN ASM_REWRITE_TAC[]) THEN
    MATCH_MP_TAC FRA_FIELD_DIV_EQ THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k z IN (v:A->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `z:A` o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "fix" (MP_TAC o SPEC `ring_inv k z:A`) THEN
  ASM_SIMP_TAC[FIELD_INV_EQ_0] THEN ANTS_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (g:A->A)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
        ZCA_INERTIA_GROUP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
        ZCA_DECOMPOSITION_V) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u:A`]
    FRA_SUBRING_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `s:num` THEN DISJ2_TAC THEN
  SUBGOAL_THEN
   `ring_mul k z (ring_pow k (ring_of_num k q) s) = ring_inv k (u:A)`
   (fun th -> REWRITE_TAC[th] THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC FRA_FIELD_INV_EQ THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Units of v and the t-adic decomposition t^a u (t a nonzero element of m). *)
(* ------------------------------------------------------------------------- *)

let FRA_UNIT_MUL = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ ~(x IN m) /\ y IN v /\ ~(y IN m)
        ==> ring_mul k x y IN v /\ ~(ring_mul k x y IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  ASM_MESON_TAC[ZCC_VAL_PRIME]);;

let FRA_UNIT_POW = prove
 (`!(k:A ring) v m x n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ ~(x IN m)
        ==> ring_pow k x n IN v /\ ~(ring_pow k x n IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; IN_SUBRING_1] THEN
  MATCH_MP_TAC FRA_UNIT_MUL THEN ASM_REWRITE_TAC[]);;

let FRA_QPOW_CANCEL = prove
 (`!(k:A ring) v m t a b u1 u2.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        t IN m /\ ~(t = ring_0 k) /\
        u1 IN v /\ ~(u1 IN m) /\ u2 IN v /\ ~(u2 IN m) /\
        ring_mul k (ring_pow k t a) u1 = ring_mul k (ring_pow k t b) u2
        ==> a = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A) IN v /\ t IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c u w:A. u IN v /\ ~(u IN m) /\ w IN v /\
              u = ring_mul k (ring_pow k t c) w
              ==> c = 0`
  (LABEL_TAC "claim") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `c:num` num_CASES) THEN
    ASM_CASES_TAC `c = 0` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `~((u:A) IN m)` THEN ASM_REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `ring_pow k t d IN (v:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u1:A) IN ring_carrier k /\ (u2:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!e. ~(ring_pow k t e = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_POW_EQ_0]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  DISJ_CASES_TAC(ARITH_RULE `a <= b \/ b <= (a:num)`) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC o
    REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ARITH_RULE `(a:num) = a + c <=> c = 0`;
              ARITH_RULE `(b:num) + c = b <=> c = 0`] THENL
   [REMOVE_THEN "claim" (MP_TAC o SPECL [`c:num`; `u1:A`; `u2:A`]);
    REMOVE_THEN "claim" (MP_TAC o SPECL [`c:num`; `u2:A`; `u1:A`])] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_pow k t a:A`; `u1:A`;
                   `ring_mul k (ring_pow k t c) u2:A`]
      INTEGRAL_DOMAIN_MUL_LCANCEL);
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k t b:A`; `u2:A`;
                   `ring_mul k (ring_pow k t c) u1:A`]
      INTEGRAL_DOMAIN_MUL_LCANCEL)] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; GSYM RING_POW_ADD]);;

(* ------------------------------------------------------------------------- *)
(* If X is t^n or t^(-n) times a unit and X^l / (t^N D)^j is a unit (D a     *)
(* unit), then l divides N j.                                                *)
(* ------------------------------------------------------------------------- *)

let FRA_VAL_DIVIDES = prove
 (`!(k:A ring) v m t X D l n N j.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        t IN m /\ ~(t = ring_0 k) /\
        X IN ring_carrier k /\ ~(X = ring_0 k) /\
        D IN v /\ ~(D IN m) /\
        ring_div k (ring_pow k X l)
                   (ring_pow k (ring_mul k (ring_pow k t N) D) j) IN v /\
        ~(ring_div k (ring_pow k X l)
                     (ring_pow k (ring_mul k (ring_pow k t N) D) j) IN m) /\
        ((ring_div k X (ring_pow k t n) IN v /\
          ~(ring_div k X (ring_pow k t n) IN m)) \/
         (ring_mul k X (ring_pow k t n) IN v /\
          ~(ring_mul k X (ring_pow k t n) IN m)))
        ==> l divides N * j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 10 DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:A) IN ring_carrier k /\ (D:A) IN ring_carrier k /\
    ~(D = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM SET_TAC[]; ASM SET_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `r = ring_div k (ring_pow k X l)
                   (ring_pow k (ring_mul k (ring_pow k t N) D) j):A` THEN
  SUBGOAL_THEN `(r:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k X l =
    ring_mul k (ring_pow k t (N * j)) (ring_mul k (ring_pow k D j) r):A`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_pow k X l:A`;
                   `ring_pow k (ring_mul k (ring_pow k t N) D) j:A`]
      FIELD_DIV_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_MUL; FIELD_POW_EQ_0; FIELD_MUL_EQ_0];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW; RING_DIV; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k D j) r IN v /\
    ~(ring_mul k (ring_pow k D j) r IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC FRA_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FRA_UNIT_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [ABBREV_TAC `w = ring_div k X (ring_pow k t n):A` THEN
    SUBGOAL_THEN `(n:num) * l = N * j` (fun th -> REWRITE_TAC[GSYM th]) THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A`;
                     `(n:num) * l`; `(N:num) * j`;
                     `ring_pow k w l:A`; `ring_mul k (ring_pow k D j) r:A`]
        FRA_QPOW_CANCEL) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FRA_UNIT_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> is_eq(concl th) && is_comb(lhand(concl th)) &&
                  rand(lhand(concl th)) = `l:num`)) THEN
      SUBGOAL_THEN `X = ring_mul k (ring_pow k t n) (w:A)` SUBST1_TAC THENL
       [EXPAND_TAC "w" THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC FIELD_DIV_LMUL THEN
        ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW];
      SIMP_TAC[DIVIDES_LMUL; DIVIDES_REFL]];
    ABBREV_TAC `w = ring_mul k X (ring_pow k t n):A` THEN
    SUBGOAL_THEN `0 = (N:num) * j + n * l` MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A`;
                     `0:num`; `(N:num) * j + n * l`;
                     `ring_pow k w l:A`; `ring_mul k (ring_pow k D j) r:A`]
        FRA_QPOW_CANCEL) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FRA_UNIT_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "w" THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW; ring_pow;
                   RING_MUL_LID; RING_MUL] THEN
      ASM_SIMP_TAC[RING_POW_ADD] THEN
      SUBGOAL_THEN
       `ring_pow k t (N * j) IN ring_carrier k /\
        ring_pow k t (n * l) IN ring_carrier k /\
        ring_pow k D j IN ring_carrier k /\ (r:A) IN ring_carrier k`
      MP_TAC THENL
       [EXPAND_TAC "r" THEN ASM_SIMP_TAC[RING_POW; RING_DIV; RING_MUL];
        ALL_TAC] THEN
      SPEC_TAC(`ring_pow k t (N * j):A`,`a:A`) THEN
      SPEC_TAC(`ring_pow k t (n * l):A`,`b:A`) THEN
      SPEC_TAC(`ring_pow k D j:A`,`c:A`) THEN
      SPEC_TAC(`r:A`,`d:A`) THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN RING_TAC;
      DISCH_THEN(MP_TAC o SYM) THEN
      REWRITE_TAC[ADD_EQ_0] THEN SIMP_TAC[DIVIDES_0]]]);;

(* ------------------------------------------------------------------------- *)
(* Delta = q^N d with q not dividing d, N = index q |Delta|: so Delta is     *)
(* q^N times a unit of v.                                                    *)
(* ------------------------------------------------------------------------- *)

let FRA_INT_INDEX_DECOMP = prove
 (`!q (D:int).
        prime q /\ ~(D = &0)
        ==> ?e. D = &q pow (index q (num_of_int(abs D))) * e /\
                ~(&q divides e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`num_of_int(abs D)`; `q:num`] INDEX_DECOMPOSITION) THEN
  ABBREV_TAC `N = index q (num_of_int(abs D))` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THENL
   [UNDISCH_TAC `num_of_int(abs D) = 0` THEN
    DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    ASM_REWRITE_TAC[INT_ABS_ZERO];
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs D = &q pow N * &d:int` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `int_of_num` o check
     (fun th -> is_eq(concl th) && is_var(rand(lhand(concl th))))) THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= D:int` THENL
   [EXISTS_TAC `&d:int` THEN
    ASM_REWRITE_TAC[GSYM num_divides] THEN
    UNDISCH_TAC `abs D = &q pow N * &d:int` THEN
    ASM_REWRITE_TAC[INT_ABS];
    EXISTS_TAC `--(&d):int` THEN
    ASM_REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN
    UNDISCH_TAC `abs D = &q pow N * &d:int` THEN
    ASM_REWRITE_TAC[INT_ABS] THEN INT_ARITH_TAC]);;

let FRA_DISC_UNIT = prove
 (`!(k:A ring) v m q (D:int).
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        prime q /\ ~(D = &0)
        ==> ?u. u IN v /\ ~(u IN m) /\
                ring_of_int k D =
                ring_mul k (ring_pow k (ring_of_num k q)
                                       (index q (num_of_int(abs D))))
                           u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `D:int`] FRA_INT_INDEX_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = index q (num_of_int(abs D))` THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_of_int k e:A` THEN
  ASM_REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_POW; RING_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC IN_SUBRING_INT THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime q, if the odd prime l does not divide           *)
(* v_q(Delta), every inertia-fixed l-torsion point lies in E_0.              *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_FIXED_TORSION_ZERO_COMPONENT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime l /\
        ~(l = 2) /\
        ~(l divides index q
           (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6))))) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
              l /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                     (subring_generated k v)
                     m) ==> ec_map g R = R)
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num k q IN (m:A->bool) /\ ~(ring_of_num k q = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    ASM_REWRITE_TAC[INT_DIVIDES_REFL] THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_EQ_0] THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?x y. R = SOME(x:A,y:A)`
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC)) THENL
   [MP_TAC(ISPEC `R:(A#A)option` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_TAC `p:A#A`)) THENL
     [UNDISCH_TAC
       `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (NONE:(A#A)option)` THEN
      REWRITE_TAC[ec_zero_component];
      MAP_EVERY EXISTS_TAC [`FST(p:A#A)`; `SND(p:A#A)`] THEN
      ASM_REWRITE_TAC[PAIR]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_map; option_INJ; PAIR_EQ]) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) l` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value]; ALL_TAC] THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(x0:A) IN v` THEN
    UNDISCH_TAC `v SUBSET ring_carrier (k:A ring)` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `x:A`; `y:A`]
    EC_ZERO_COMPONENT_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `l:num`; `x:A`; `y:A`]
    EC_MULT_TORSION_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
             (inertia_group(subfield_generated k {},k) I
               (subring_generated k v) m)
        ==> g (ring_sub k x x0) = ring_sub k x (x0:A)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:A->A) x = x /\ g x0 = x0` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (g:A->A)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
        ZCA_INERTIA_GROUP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
        ZCA_DECOMPOSITION_V) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:A`; `x0:A`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`; `x0:A`] RING_SUB_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`; `x0:A`] RING_SUB) THEN
    UNDISCH_TAC `~(x:A = x0)` THEN UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(x0:A) IN ring_carrier k` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `ring_sub k x x0:A`]
    EC_INERTIA_FIXED_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`;
                 `ec_disc(integer_ring,A1,A2,A3,A4,A6)`]
    FRA_DISC_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) &&
              lhand(concl th) =
              `ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)):A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_num k q:A`; `ring_sub k x x0:A`; `D:A`;
                 `l:num`; `n:num`;
                 `index q (num_of_int(abs
                    (ec_disc(integer_ring,A1,A2,A3,A4,A6))))`;
                 `j:num`]
    FRA_VAL_DIVIDES) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`l:num`;
                `index q (num_of_int(abs
                   (ec_disc(integer_ring,A1,A2,A3,A4,A6))))`;
                `j:num`] PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  UNDISCH_TAC `1 <= j` THEN UNDISCH_TAC `2 * j < l` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The converse of EC_GALOIS_UNRAMIFIED_MULTIPLICATIVE: if the odd prime     *)
(* l <> q does not divide v_q(Delta), inertia at every place over the        *)
(* multiplicative prime q moves some l-torsion point.                        *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_RAMIFIED_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime l /\
        ~(l = 2) /\
        ~(l = q) /\
        ~(l divides index q
           (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))))
        ==> ?g R. g IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v)
                          m) /\
                  R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                        l /\ ~(ec_map g R = R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`]
    EC_TORSION_NOT_ZERO_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                 `R:(A#A)option`]
    EC_INERTIA_FIXED_TORSION_ZERO_COMPONENT) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:A->A`) THEN
  MAP_EVERY EXISTS_TAC [`g:A->A`; `R:(A#A)option`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Stable lines and wild inertia at a multiplicative prime.                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A group of order l^2 (l prime) with an endomorphism w such that w o w is  *)
(* trivial: w kills every w-stable subgroup N of order l, and maps the       *)
(* whole group into N.                                                       *)
(* ------------------------------------------------------------------------- *)

let FRB_LINE_LEMMA = prove
 (`!G (w:A->A) N l.
        FINITE(group_carrier G) /\ CARD(group_carrier G) = l EXP 2 /\
        prime l /\ group_homomorphism(G,G) w /\
        (!x. x IN group_carrier G ==> w(w x) = group_id G) /\
        N subgroup_of G /\ ~(N = {group_id G}) /\ ~(N = group_carrier G) /\
        (!x. x IN N ==> w x IN N)
        ==> (!x. x IN N ==> w x = group_id G) /\
            (!x. x IN group_carrier G ==> w x IN N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `l < l EXP 2` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_2] THEN
    MP_TAC(SPECL [`1`; `l:num`; `l:num`] LT_MULT_RCANCEL) THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:A->bool.
        h subgroup_of G
        ==> h SUBSET group_carrier G /\ FINITE h /\ group_id G IN h /\
            (CARD h = 1 \/ CARD h = l \/ CARD h = l EXP 2)`
  (LABEL_TAC "sub") THENL
   [X_GEN_TAC `h:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `h:A->bool`] LAGRANGE_THEOREM) THEN
    ASM_SIMP_TAC[DIVIDES_PRIMEPOW; SUBGROUP_OF_IMP_SUBSET; IN_SUBGROUP_ID] THEN
    REWRITE_TAC[ARITH_RULE `i <= 2 <=> i = 0 \/ i = 1 \/ i = 2`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[EXP; EXP_1] THEN
    ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> (w:A->A) x IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  USE_THEN "sub" (MP_TAC o SPEC `N:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
   [UNDISCH_TAC `~(N = {group_id G:A})` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[SING_SUBSET; CARD_SING];
    ALL_TAC;
    UNDISCH_TAC `~(N = group_carrier G:A->bool)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `ker = group_kernel (G,G) (w:A->A)` THEN
  SUBGOAL_THEN `(ker:A->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "ker" THEN MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ker <=> x IN group_carrier G /\ (w:A->A) x = group_id G`
  ASSUME_TAC THENL
   [EXPAND_TAC "ker" THEN REWRITE_TAC[group_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> (w:A->A) x IN ker`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(N:A->bool) SUBSET ker` ASSUME_TAC THENL
   [USE_THEN "sub" (MP_TAC o SPEC `N INTER ker:A->bool`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_INTER]; ALL_TAC] THEN
    STRIP_TAC THENL
     [SUBGOAL_THEN `N INTER ker = {group_id G:A}` ASSUME_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
        ASM_REWRITE_TAC[SING_SUBSET; CARD_SING];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(w:A->A) x IN N INTER ker` MP_TAC THENL
       [REWRITE_TAC[IN_INTER] THEN ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_SING] THEN DISCH_TAC THEN ASM SET_TAC[];
      SUBGOAL_THEN `N INTER ker:A->bool = N` MP_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[INTER_SUBSET];
        SET_TAC[]];
      MP_TAC(ISPECL [`N INTER ker:A->bool`; `N:A->bool`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[INTER_SUBSET] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  USE_THEN "sub" (MP_TAC o SPEC `ker:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`N:A->bool`; `ker:A->bool`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `N:A->bool = ker` SUBST1_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    SUBGOAL_THEN `ker = group_carrier G:A->bool` ASSUME_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:A->A) x = group_id G` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The same for E[l] (l^2 points) and an endomorphism s of E with            *)
(* s(s R - R) = s R - R on E[l].                                             *)
(* ------------------------------------------------------------------------- *)

let FRB_LINE_EC = prove
 (`!f a1 a2 a3 a4 a6 (s:(A#A)option->(A#A)option) l N.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime l /\ ~(ring_char f divides l) /\
        group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                           ec_group(f,a1,a2,a3,a4,a6)) s /\
        (!R. R IN ec_tors(f,a1,a2,a3,a4,a6) l
             ==> s R IN ec_tors(f,a1,a2,a3,a4,a6) l) /\
        (!R. R IN ec_tors(f,a1,a2,a3,a4,a6) l
             ==> s(ec_add(f,a1,a2,a3,a4,a6) (s R)
                    (ec_neg(f,a1,a2,a3,a4,a6) R)) =
                 ec_add(f,a1,a2,a3,a4,a6) (s R)
                  (ec_neg(f,a1,a2,a3,a4,a6) R)) /\
        N subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        N SUBSET ec_tors(f,a1,a2,a3,a4,a6) l /\
        ~(N = {NONE}) /\ ~(N = ec_tors(f,a1,a2,a3,a4,a6) l) /\
        (!R. R IN N ==> s R IN N)
        ==> (!R. R IN N ==> s R = R) /\
            (!R. R IN ec_tors(f,a1,a2,a3,a4,a6) l
                 ==> ec_add(f,a1,a2,a3,a4,a6) (s R)
                      (ec_neg(f,a1,a2,a3,a4,a6) R) IN N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `l:num`]
    EC_TORS_SUBGROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `l:num`]
    EC_TORSION_CARD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[GSYM ec_tors] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors(f:A ring,a1,a2,a3,a4,a6) l
        ==> ec_curve(f,a1,a2,a3,a4,a6) R`
  ASSUME_TAC THENL [SIMP_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!R S. R IN ec_tors(f:A ring,a1,a2,a3,a4,a6) l /\
           S IN ec_tors(f,a1,a2,a3,a4,a6) l
           ==> ec_add(f,a1,a2,a3,a4,a6) R S IN
               ec_tors(f,a1,a2,a3,a4,a6) l) /\
    (!R. R IN ec_tors(f:A ring,a1,a2,a3,a4,a6) l
         ==> ec_neg(f,a1,a2,a3,a4,a6) R IN ec_tors(f,a1,a2,a3,a4,a6) l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_tors(f:A ring,a1,a2,a3,a4,a6) l`; `R:(A#A)option`;
                   `S:(A#A)option`] IN_SUBGROUP_MUL) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_tors(f:A ring,a1,a2,a3,a4,a6) l`; `R:(A#A)option`]
      IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
                         (ec_tors(f,a1,a2,a3,a4,a6) l),
      subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
                         (ec_tors(f,a1,a2,a3,a4,a6) l))
     (s:(A#A)option->(A#A)option)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ;
                 GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
                         (ec_tors(f,a1,a2,a3,a4,a6) l),
      subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
                         (ec_tors(f,a1,a2,a3,a4,a6) l))
     (\R:(A#A)option. ec_add(f,a1,a2,a3,a4,a6) (s R)
                       (ec_neg(f,a1,a2,a3,a4,a6) R))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`s:(A#A)option->(A#A)option`;
      `group_inv(subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
                  (ec_tors(f,a1,a2,a3,a4,a6) l))`;
      `subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
        (ec_tors(f,a1,a2,a3,a4,a6) l)`;
      `subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
        (ec_tors(f,a1,a2,a3,a4,a6) l)`]
     ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL) THEN
    REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION] THEN
    ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
      (ec_tors(f,a1,a2,a3,a4,a6) l)`;
    `\R:(A#A)option. ec_add(f,a1,a2,a3,a4,a6) (s R)
                      (ec_neg(f,a1,a2,a3,a4,a6) R)`;
    `N:(A#A)option->bool`; `l:num`] FRB_LINE_LEMMA) THEN
  FIRST_ASSUM((fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th;
                MATCH_MP SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ th;
                CONJUNCT2 SUBGROUP_GENERATED]) o
    check (fun th -> concl th =
      `ec_tors(f:A ring,a1,a2,a3,a4,a6) l subgroup_of
       ec_group(f,a1,a2,a3,a4,a6)`)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ec_add(f:A ring,a1,a2,a3,a4,a6) (s R)
         (ec_neg(f,a1,a2,a3,a4,a6) R) IN ec_tors(f,a1,a2,a3,a4,a6) l`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `ec_add(f:A ring,a1,a2,a3,a4,a6) ((s:(A#A)option->(A#A)option) R)
          (ec_neg(f,a1,a2,a3,a4,a6) R)`;
        `ec_add(f:A ring,a1,a2,a3,a4,a6) ((s:(A#A)option->(A#A)option) R)
          (ec_neg(f,a1,a2,a3,a4,a6) R)`] EC_ADD_NEG_EQ_NONE) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `N:(A#A)option->bool`;
                     `(s:(A#A)option->(A#A)option) R`;
                     `group_inv(ec_group(f:A ring,a1,a2,a3,a4,a6)) R`]
        IN_SUBGROUP_MUL) THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `N:(A#A)option->bool`; `R:(A#A)option`]
        IN_SUBGROUP_INV) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(s:(A#A)option->(A#A)option) R`; `R:(A#A)option`]
    EC_ADD_NEG_EQ_NONE) THEN
  SUBGOAL_THEN `(R:(A#A)option) IN ec_tors(f:A ring,a1,a2,a3,a4,a6) l`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime q <> l, an inertia element acts trivially on    *)
(* any line N of E[l] it preserves, and on E[l] / N.                         *)
(* ------------------------------------------------------------------------- *)

let EC_INERTIA_LINE_TRIVIAL_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m g N.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime l /\ ~(l = q) /\
        g IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v)
                             m) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6)
         l /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6)
               l) /\
        (!R. R IN N ==> ec_map g R IN N)
        ==> (!R. R IN N ==> ec_map g R = R) /\
            (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                       l
                 ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                  (ec_map g R)
                  (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                    R) IN N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
   (ASSUME_TAC o SPEC `l:num`)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~((q:num) divides l)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  MATCH_MP_TAC FRB_LINE_EC THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO; PRIME_IMP_NZ;
               ETA_AX] THEN
  X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
  MATCH_MP_TAC EC_INERTIA_UNIPOTENT_MULTIPLICATIVE THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `l:num`; `v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Field identities for the wild inertia argument.                           *)
(* ------------------------------------------------------------------------- *)

let FRB_DIV_SQ_RATIO = prove
 (`!(k:A ring) c a b.
        field k /\ c IN ring_carrier k /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ ~(a = ring_0 k) /\ ~(b = ring_0 k)
        ==> ring_div k c (ring_pow k a 2) =
            ring_mul k (ring_div k c (ring_pow k b 2))
                       (ring_pow k (ring_inv k (ring_div k a b)) 2)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FRB_DIV_UNIT = prove
 (`!(k:A ring) c u b.
        field k /\ c IN ring_carrier k /\ u IN ring_carrier k /\
        b IN ring_carrier k /\ ~(u = ring_0 k) /\ ~(b = ring_0 k)
        ==> ring_div k c b =
            ring_mul k (ring_div k (ring_mul k c u) b) (ring_inv k u)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FRB_DIV_SUB_RATIO = prove
 (`!(k:A ring) a x x0.
        field k /\ a IN ring_carrier k /\ x IN ring_carrier k /\
        x0 IN ring_carrier k /\
        ~(ring_sub k a x0 = ring_0 k) /\ ~(ring_sub k x x0 = ring_0 k)
        ==> ring_div k (ring_sub k a x) (ring_sub k a x0) =
            ring_mul k
             (ring_sub k (ring_div k (ring_sub k a x0) (ring_sub k x x0))
                         (ring_1 k))
             (ring_inv k (ring_div k (ring_sub k a x0) (ring_sub k x x0)))`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Wild inertia near the node: R = (x,y) in E[l] with x - x0 in m. R is      *)
(* shallow, g keeps its level and branch, and g X / X = 1 mod m forces       *)
(* (g x - x) / (g x - x0) into m, so g R - R is O or not integral; being     *)
(* l-torsion it is integral, so g R = R.                                     *)
(* ------------------------------------------------------------------------- *)

let FRB_WILD_NODE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m x0 y0 g x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        prime l /\ ~(l = 2) /\ ~(l = q) /\
        g IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v)
                             m) /\
        g x0 = x0 /\ g y0 = y0 /\
        (!z. z IN ring_carrier k /\ ~(z = ring_0 k)
             ==> ring_sub k (ring_div k (g z) z) (ring_1 k) IN m) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                      l /\
        ring_sub k x x0 IN m
        ==> ec_map g (SOME(x,y)) = SOME(x,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_sub k x x0:A` o
    check (is_forall o concl)) THEN
  DISCH_THEN(LABEL_TAC "wild") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((q:num) divides l)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num`; `SOME(x:A,y:A)`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ec_map] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!P. P IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) l
        ==> ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) P`
  ASSUME_TAC THENL [SIMP_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x:A,y:A))`
    MP_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[ec_curve]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x0:A) IN v /\ (y0:A) IN v /\
    ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)` THEN
    SIMP_TAC[ec_critical_centre];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier k /\ (y0:A) IN ring_carrier k /\
    ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `l:num`; `x:A`; `y:A`] EC_MULT_TORSION_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN `~(ring_sub k x x0 = ring_0 (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value (k:A ring) (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x x0) 2) IN m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
                   `u:A`; `ring_pow k (ring_sub k x x0) 2:A`]
      FRB_DIV_UNIT) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB; FIELD_POW_EQ_0] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
      ring_mul k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) (u:A)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `g:A->A`; `x:A`; `y:A`] EC_INERTIA_LEVEL_BRANCH) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_div k (ring_sub k ((g:A->A) x) x0) (ring_sub k x x0)`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:A->A) x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k ((g:A->A) x) x0 = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(ring_div k (ring_sub k ((g:A->A) x) x0) (ring_sub k x x0) =
        ring_0 k)` THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) x) x0 IN m /\
    ring_sub k (ring_div k (ring_sub k (g x) x0) (ring_sub k x x0))
               (ring_1 k) IN m`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub k ((g:A->A) x) x0 = g(ring_sub k x x0)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN REMOVE_THEN "wild" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k ((g:A->A) x) x0) 2) IN m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
                   `ring_sub k ((g:A->A) x) x0`; `ring_sub k x x0:A`]
      FRB_DIV_SQ_RATIO) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k ((g:A->A) x) x) (ring_sub k (g x) x0) IN m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(g:A->A) x`; `x:A`; `x0:A`]
      FRB_DIV_SUB_RATIO) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `(g:A->A) x`; `(g:A->A) y`; `x:A`; `y:A`]
    EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "sb" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `l:num`] EC_TORS_SUBGROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
     (SOME((g:A->A) x,g y))
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x,y))) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6) l`;
                   `SOME((g:A->A) x,g y)`;
                   `group_inv(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int (k:A ring) A6))
                     (SOME(x,y))`] IN_SUBGROUP_MUL) THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `ec_tors(k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6) l`;
                   `SOME(x:A,y:A)`] IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
     (SOME((g:A->A) x,g y))
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x,y))) = NONE` THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME((g:A->A) x,g y)`;
                   `SOME(x:A,y:A)`] EC_ADD_NEG_EQ_NONE) THEN
    ASM_SIMP_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x3 y3:A.
      ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
       (SOME((g:A->A) x,g y))
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x,y))) =
      SOME(x3,y3)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
         (SOME((g:A->A) x,g y))
         (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y))) = NONE)` THEN
    SPEC_TAC
     (`ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6)
        (SOME((g:A->A) x,g y))
        (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (SOME(x,y)))`,
      `S:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                 `x3:A`; `y3:A`] EC_TORSION_INTEGRAL_COPRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
       (SOME((g:A->A) x,g y))
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x,y))) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) l` THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  REMOVE_THEN "sb" (MP_TAC o SPECL [`x3:A`; `y3:A`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General form: at a multiplicative prime q <> l, l odd, an                 *)
(* inertia element with                                                      *)
(* g z / z - 1 in m for all z <> 0 (wild inertia) fixes E[l].                *)
(* ------------------------------------------------------------------------- *)

let EC_WILD_INERTIA_TRIVIAL_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime l /\ ~(l = 2) /\ ~(l = q) /\
        g IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v)
                             m) /\
        (!z. z IN ring_carrier k /\ ~(z = ring_0 k)
             ==> ring_sub k (ring_div k (g z) z) (ring_1 k) IN m) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
              l
        ==> ec_map g R = R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((q:num) divides l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                   `g:A->A`; `R:(A#A)option`]
      EC_ZERO_COMPONENT_TORSION_INERTIA) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. (R:(A#A)option) = SOME(x,y)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THEN
    SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_zero_component] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) l` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` (fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN
    MP_TAC(SPEC `g:A->A` (last ths))))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] EC_ZERO_COMPONENT_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_critical_centre; ec_centre_value] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                 `x0:A`; `y0:A`; `g:A->A`; `x:A`; `y:A`] FRB_WILD_NODE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The critical centre under the decomposition group; the branch             *)
(* swap.                                                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1. Two critical points over a valuation subring with a unit b2       *)
(* + 12 x0 and F in m at both coincide: if x1 <> x0, then                    *)
(* 6 (x1 + x0) + b2 = 0, so beta0 = b2 + 12 x0 = 6 (x0 - x1) and             *)
(* 864 (F0 - F1) = 2 beta0^3; then 2 is in m, so beta0 is in m.              *)
(* ------------------------------------------------------------------------- *)

let FRC_CENTRE_UNIQUE_CORE = prove
 (`!k v m a1 a2 a3 a4 a6 x0 y0 x1 y1:A.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        x0 IN v /\ y0 IN v /\ x1 IN v /\ y1 IN v /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k a1 x0)) a3 = ring_0 k /\
        ring_mul k a1 y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2) (ring_mul k a2 x0))) a4 /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y1)
                               (ring_mul k a1 x1)) a3 = ring_0 k /\
        ring_mul k a1 y1 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
                     (ring_mul k (ring_of_num k 2) (ring_mul k a2 x1))) a4 /\
        ~(ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                     (ring_mul k (ring_of_num k 12) x0) IN m) /\
        ring_sub k
         (ring_add k
           (ring_add k (ring_pow k y0 2) (ring_mul k a1 (ring_mul k x0 y0)))
           (ring_mul k a3 y0))
         (ring_add k
           (ring_add k
             (ring_add k (ring_pow k x0 3) (ring_mul k a2 (ring_pow k x0 2)))
             (ring_mul k a4 x0))
           a6) IN m /\
        ring_sub k
         (ring_add k
           (ring_add k (ring_pow k y1 2) (ring_mul k a1 (ring_mul k x1 y1)))
           (ring_mul k a3 y1))
         (ring_add k
           (ring_add k
             (ring_add k (ring_pow k x1 3) (ring_mul k a2 (ring_pow k x1 2)))
             (ring_mul k a4 x1))
           a6) IN m
        ==> x1 = x0 /\ y1 = y0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
    x0 IN ring_carrier k /\ y0 IN ring_carrier k /\
    x1 IN ring_carrier k /\ y1 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_b2(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_b4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_c6(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; ec_c4; ec_c6] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] ZCC_CRIT_ALG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`] ZCC_CRIT_ALG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k
     (ring_add k
       (ring_add k (ring_pow k y0 2) (ring_mul k a1 (ring_mul k x0 y0)))
       (ring_mul k a3 y0))
     (ring_add k
       (ring_add k
         (ring_add k (ring_pow k x0 3) (ring_mul k a2 (ring_pow k x0 2)))
         (ring_mul k a4 x0))
       a6) IN ring_carrier k /\
    ring_sub k
     (ring_add k
       (ring_add k (ring_pow k y1 2) (ring_mul k a1 (ring_mul k x1 y1)))
       (ring_mul k a3 y1))
     (ring_add k
       (ring_add k
         (ring_add k (ring_pow k x1 3) (ring_mul k a2 (ring_pow k x1 2)))
         (ring_mul k a4 x1))
       a6) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `f0 = ring_sub k
          (ring_add k
            (ring_add k (ring_pow k y0 2) (ring_mul k a1 (ring_mul k x0 y0)))
            (ring_mul k a3 y0))
          (ring_add k
            (ring_add k
              (ring_add k (ring_pow k x0 3) (ring_mul k a2 (ring_pow k x0 2)))
              (ring_mul k a4 x0))
            (a6:A))` THEN
  ABBREV_TAC
   `f1 = ring_sub k
          (ring_add k
            (ring_add k (ring_pow k y1 2) (ring_mul k a1 (ring_mul k x1 y1)))
            (ring_mul k a3 y1))
          (ring_add k
            (ring_add k
              (ring_add k (ring_pow k x1 3) (ring_mul k a2 (ring_pow k x1 2)))
              (ring_mul k a4 x1))
            (a6:A))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q1") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "f1") (K ALL_TAC)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q0") (CONJUNCTS_THEN2 (LABEL_TAC "c0")
    (CONJUNCTS_THEN2 (LABEL_TAC "f0") (K ALL_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `x1:A = x0` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_add k (ring_mul k (ring_of_num k 6) (ring_add k x1 x0))
                 (ec_b2(k,a1,a2,a3,a4,a6)) = ring_0 k:A`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_sub k x1 x0:A`;
                     `ring_add k (ring_mul k (ring_of_num k 6)
                                    (ring_add k x1 x0))
                                 (ec_b2(k,a1,a2,a3,a4,a6)):A`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ZCC_SIDE_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `p /\ ~q ==> (p <=> q \/ r) ==> r`) THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
      REMOVE_THEN "q1" MP_TAC THEN REMOVE_THEN "q0" MP_TAC THEN
      ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_num k 2)
       (ring_mul k
         (ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                     (ring_mul k (ring_of_num k 12) x0))
         (ring_mul k
           (ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                       (ring_mul k (ring_of_num k 12) x0))
           (ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                       (ring_mul k (ring_of_num k 12) x0)))) IN (m:A->bool)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k (ring_of_num k 2)
         (ring_mul k
           (ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                       (ring_mul k (ring_of_num k 12) x0))
           (ring_mul k
             (ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                         (ring_mul k (ring_of_num k 12) x0))
             (ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                         (ring_mul k (ring_of_num k 12) x0)))) =
        ring_sub k (ring_mul k (ring_of_num k 864) f0)
                   (ring_mul k (ring_of_num k 864) f1):A`
      SUBST1_TAC THENL
       [REMOVE_THEN "f0" MP_TAC THEN REMOVE_THEN "f1" MP_TAC THEN
        REMOVE_THEN "c0" MP_TAC THEN
        UNDISCH_TAC
         `ring_add k (ring_mul k (ring_of_num k 6) (ring_add k x1 x0))
                     (ec_b2(k,a1,a2,a3,a4,a6)) = ring_0 k:A` THEN
        ZCC_PURE_RING_TAC;
        USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
        CONJ_TAC THEN USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
        ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                 (ring_mul k (ring_of_num k 12) x0) IN (v:A->bool)`
    ASSUME_TAC THENL [REWRITE_TAC[ec_b2] THEN ZCC_VIN_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num k 2 IN (m:A->bool)` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_of_num k 2:A`;
        `ring_mul k
          (ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                      (ring_mul k (ring_of_num k 12) x0))
          (ring_mul k
            (ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                        (ring_mul k (ring_of_num k 12) x0))
            (ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                        (ring_mul k (ring_of_num k 12) x0))):A`]
       ZCC_VAL_PRIME) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ZCC_SIDE_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN
      MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TRY ZCC_VIN_TAC THEN
      MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `~(ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                   (ring_mul k (ring_of_num k 12) x0) IN (m:A->bool))` THEN
    SUBGOAL_THEN
     `ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                 (ring_mul k (ring_of_num k 12) x0) =
      ring_mul k (ring_of_num k 6) (ring_sub k x0 x1):A`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_add k (ring_mul k (ring_of_num k 6) (ring_add k x1 x0))
                   (ec_b2(k,a1,a2,a3,a4,a6)) = ring_0 k:A` THEN
      ZCC_PURE_RING_TAC;
      REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `ring_of_num k 6 = ring_mul k (ring_of_num k 3) (ring_of_num k 2):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    CONJ_TAC THENL [ALL_TAC; ZCC_VIN_TAC] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ZCC_CANCEL_NUM_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `2`] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  UNDISCH_TAC
   `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                           (ring_mul k a1 x0)) a3 = ring_0 k:A` THEN
  UNDISCH_TAC
   `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y1)
                           (ring_mul k a1 x1)) a3 = ring_0 k:A` THEN
  ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_CRITICAL_CENTRE_UNIQUE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x1 y1.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x1,y1)
        ==> x1 = x0 /\ y1 = y0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_critical_centre; ec_centre_value] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x1:A`; `y1:A`]
    FRC_CENTRE_UNIQUE_CORE) THEN
  ASM_SIMP_TAC[IN_SUBRING_INT; ZCC_INT_INVARIANTS]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. A ring endomorphism g of k with g z in v iff z in v and           *)
(* g z in m iff z in m carries a critical centre to a critical centre (it    *)
(* fixes the integers); for g in the decomposition group, uniqueness then    *)
(* gives g x0 = x0 and g y0 = y0.                                            *)
(* ------------------------------------------------------------------------- *)

let FRC_CENTRE_VALUE_HOM = prove
 (`!(k:A ring) (g:A->A) A1 A2 A3 A4 A6 x0 y0.
        ring_homomorphism(k,k) g /\
        x0 IN ring_carrier k /\ y0 IN ring_carrier k
        ==> g(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
            ec_centre_value k (A1,A2,A3,A4,A6) (g x0,g y0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_centre_value] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x0:A`; `y0:A`] ZCC_HOM_F) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]));;

let FRC_CRITICAL_CENTRE_HOM = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 (g:A->A) x0 y0.
        ring_homomorphism(k,k) g /\ v SUBSET ring_carrier k /\
        (!z. g z IN v <=> z IN v) /\ (!z. g z IN m <=> z IN m) /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0)
        ==> ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (g x0,g y0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_critical_centre] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `ring_of_int k A1:A`;
                 `ring_of_int k A2:A`; `ring_of_int k A3:A`;
                 `ring_of_int k A4:A`; `x0:A`; `y0:A`] ZCC_HOM_CRIT) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `g:A->A`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `x0:A`; `y0:A`] FRC_CENTRE_VALUE_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
               (ring_mul k (ring_of_num k 12) ((g:A->A) x0)) =
    g(ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                 (ring_mul k (ring_of_num k 12) x0))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_ADD) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM; RING_MUL];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let EC_CRITICAL_CENTRE_DECOMPOSITION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 g.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m)
        ==> g x0 = x0 /\ g y0 = y0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `(g:A->A) x0`; `(g:A->A) y0`] EC_CRITICAL_CENTRE_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC FRC_CRITICAL_CENTRE_HOM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Part 3. The Frey curve at 2 when a = 3 mod 8: A1 = 1, A3 = 0 and A2 is    *)
(* odd (4 A2 = b^p - 1 - a^p with 32 | b^p and a^p = 3 mod 8), and the       *)
(* curve is multiplicative at 2.                                             *)
(* ------------------------------------------------------------------------- *)

let FRC_FREY_TWO = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        (a == &3) (mod &8)
        ==> A1 = &1 /\ A3 = &0 /\ (&2:int) divides (A2 + &1) /\
            ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
            (&2:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
            ~((&2:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
            prime p /\ ~(p = 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FPA_PACKAGE_ODD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package]) THEN
  SUBGOAL_THEN `(&2:int) divides a * b * c` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_LMUL THEN MATCH_MP_TAC INT_DIVIDES_RMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FPA_FREY_INT_COEFFS) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_DISC) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT_DISC_EVEN) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `2`] FREY_CURVE_INT_C4) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FREY_CURVE_INT) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; UNDISCH_TAC `5 <= p` THEN ARITH_TAC] THEN
  SUBGOAL_THEN `((a:int) pow p == &3) (mod &8)` MP_TAC THENL
   [UNDISCH_TAC `ODD p` THEN REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
    REWRITE_TAC[INT_POW; GSYM INT_POW_POW] THEN
    SUBGOAL_THEN `((a:int) pow 2 == &1) (mod &8)` ASSUME_TAC THENL
     [UNDISCH_TAC `(a:int == &3) (mod &8)` THEN
      REWRITE_TAC[int_congruent] THEN
      DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
      EXISTS_TAC `&8 * d pow 2 + &6 * d + &1:int` THEN
      UNDISCH_TAC `a - &3:int = &8 * d` THEN CONV_TAC INT_RING;
      ALL_TAC] THEN
    SUBST1_TAC(SYM(INT_REDUCE_CONV `&3 * &1:int`)) THEN
    MATCH_MP_TAC INT_CONG_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&8:int`; `n:num`; `(a:int) pow 2`; `&1:int`]
      INT_CONG_POW) THEN
    ASM_REWRITE_TAC[INT_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`b:int`; `p:num`] INT_EVEN_POW_32) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[int_congruent; int_divides] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  EXISTS_TAC `&4 * e - d:int` THEN
  UNDISCH_TAC `&4 * (A2:int) = b pow p - &1 - a pow p` THEN
  UNDISCH_TAC `(b:int) pow p = &32 * e` THEN
  UNDISCH_TAC `(a:int) pow p - &3 = &8 * d` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two facts in a valuation ring: a / b in m if (a u) / b is, u a unit; and  *)
(* the slope congruence of the branch swap. For a1 = 1, a3 = 0, 2 in m and   *)
(* a2 = 1 mod m, the slope -s - 1 of -P (s that of P) satisfies              *)
(* t - (-s - 1) in m whenever t - s^2 is in m and s is near a root of        *)
(* T^2 + T + 1 (s^2 + a1 s - (a2 + 3 x0) in m, x0 = -2 y0 in m).             *)
(* ------------------------------------------------------------------------- *)

let FRC_VAL_DIV_UNIT = prove
 (`!(k:A ring) v m a b u.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ u IN v /\ ~(u IN m) /\
        ring_div k (ring_mul k a u) b IN m
        ==> ring_div k a b IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k a b =
    ring_mul k (ring_div k (ring_mul k a u) b) (ring_inv k u):A`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`k:A ring`; `u:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_inv k b IN ring_carrier k /\
      ring_inv k u IN ring_carrier (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    ZCC_PURE_RING_TAC;
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[]]);;

let FRC_SWAP_SLOPE = prove
 (`!(k:A ring) v m a1 a2 a3 x0 y0 x y t.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_of_num k 2 IN m /\
        a1 = ring_1 k /\ a3 = ring_0 k /\
        a2 IN v /\ ring_add k a2 (ring_1 k) IN m /\
        x0 IN v /\ y0 IN v /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        ~(x = x0) /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k a1 x0)) a3 = ring_0 k /\
        ring_div k (ring_sub k y y0) (ring_sub k x x0) IN v /\
        ring_sub k
         (ring_add k
           (ring_pow k (ring_div k (ring_sub k y y0) (ring_sub k x x0)) 2)
           (ring_mul k a1 (ring_div k (ring_sub k y y0) (ring_sub k x x0))))
         (ring_add k a2 (ring_mul k (ring_of_num k 3) x0)) IN m /\
        t IN ring_carrier k /\
        ring_sub k t
         (ring_pow k (ring_div k (ring_sub k y y0) (ring_sub k x x0)) 2) IN m
        ==> ring_sub k t
             (ring_div k
               (ring_sub k
                 (ring_neg k (ring_add k y (ring_add k (ring_mul k a1 x) a3)))
                 y0)
               (ring_sub k x x0)) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `a1 = ring_1 k:A` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `a3 = ring_0 k:A` THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k /\
    a2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x0:A) IN m` ASSUME_TAC THENL
   [SUBGOAL_THEN `x0 = ring_neg k (ring_mul k (ring_of_num k 2) y0):A`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_1 k) x0)) (ring_0 k) =
        ring_0 k:A` THEN
      ZCC_PURE_RING_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
      USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub k x x0 = ring_0 k:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sub k x x0:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k (ring_sub k x x0) IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN RULE_ASSUM_TAC(REWRITE_RULE[ring_div]) THEN
  ABBREV_TAC `w = ring_inv k (ring_sub k x x0):A` THEN
  ABBREV_TAC `s = ring_mul k (ring_sub k y y0) w:A` THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k
     (ring_sub k
       (ring_neg k
         (ring_add k y (ring_add k (ring_mul k (ring_1 k) x) (ring_0 k))))
       y0) w =
    ring_sub k (ring_neg k s) (ring_1 k):A`
  SUBST1_TAC THENL
   [EXPAND_TAC "s" THEN
    UNDISCH_TAC `ring_mul k (ring_sub k x x0) w = ring_1 k:A` THEN
    UNDISCH_TAC
     `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                             (ring_mul k (ring_1 k) x0)) (ring_0 k) =
      ring_0 k:A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k t (ring_sub k (ring_neg k s) (ring_1 k)) =
    ring_add k
     (ring_add k (ring_sub k t (ring_pow k s 2))
       (ring_sub k (ring_add k (ring_pow k s 2) (ring_mul k (ring_1 k) s))
                   (ring_add k a2 (ring_mul k (ring_of_num k 3) x0))))
     (ring_add k (ring_add k a2 (ring_1 k))
                 (ring_mul k (ring_of_num k 3) x0)):A`
  SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
  USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN CONJ_TAC THEN
  USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 4. The branch swap for y^2 + x y = x^3 + A2 x^2 + A4 x + A6,         *)
(* multiplicative at 2 with A2 odd (the node is non-split): a Frobenius      *)
(* element g at the place maps the slope s of a point R near the node to     *)
(* s^2 mod m, so g R and -R (slope -s - 1) have the same branch, and the     *)
(* same level (g X / X a unit); hence g R + R is in E_0.                     *)
(* ------------------------------------------------------------------------- *)

let FRC_BRANCH_SWAP_GEN = prove
 (`!(k:A ring) A2 A4 A6 l v m g.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,&1,A2,&0,A4,A6) = &0) /\
        (&2:int) divides ec_disc(integer_ring,&1,A2,&0,A4,A6) /\
        ~((&2:int) divides ec_c4(integer_ring,&1,A2,&0,A4,A6)) /\
        (&2:int) divides (A2 + &1) /\
        valuation_lies_over k (v,m) 2 /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) 2 g /\
        prime l /\ ~(l = 2)
        ==> !R. R IN ec_tors (k,ring_of_int k (&1),ring_of_int k A2,
                              ring_of_int k (&0),ring_of_int k A4,
                              ring_of_int k A6)
                      l /\
                ~ec_zero_component k (v,m) (&1,A2,&0,A4,A6) R
                ==> ec_zero_component k (v,m) (&1,A2,&0,A4,A6)
                     (ec_add (k,ring_of_int k (&1),ring_of_int k A2,
                              ring_of_int k (&0),ring_of_int k A4,
                              ring_of_int k A6)
                       (ec_map g R) R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `2`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "m2"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob") o
    GEN_REWRITE_RULE I [is_frobenius_at]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `&1:int`; `A2:int`; `&0:int`; `A4:int`;
                 `A6:int`; `2`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))))))) THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (&1,A2,&0,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_centre_value k (&1,A2,&0,A4,A6) (x0:A,y0:A) IN m`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ec_centre_value]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `&1:int`; `A2:int`; `&0:int`; `A4:int`;
                 `A6:int`; `2`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `g:A->A`] EC_CRITICAL_CENTRE_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier k /\ y0 IN ring_carrier k /\
    ec_centre_value k (&1,A2,&0,A4,A6) (x0:A,y0:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    FIELD_HOMOMORPHISM_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
    RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "hint") THEN DISCH_THEN(LABEL_TAC "hpow") THEN
  DISCH_THEN(LABEL_TAC "hsub") THEN DISCH_THEN(LABEL_TAC "hdiv") THEN
  SUBGOAL_THEN
   `(g:A->A)(ec_centre_value k (&1,A2,&0,A4,A6) (x0,y0)) =
    ec_centre_value k (&1,A2,&0,A4,A6) (x0,y0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:A->A`; `&1:int`; `A2:int`; `&0:int`;
                   `A4:int`; `A6:int`; `x0:A`; `y0:A`]
      FRC_CENTRE_VALUE_HOM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k 2 IN (m:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    USE_THEN "m2" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add k (ring_of_int k A2) (ring_1 k) IN (m:A->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_1; GSYM RING_OF_INT_ADD] THEN
    USE_THEN "m2" (fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_map] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k (&1),ring_of_int k A2,ring_of_int k (&0),
              ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k (&1),ring_of_int k A2,ring_of_int k (&0),
               ring_of_int k A4,ring_of_int k A6) l` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve (k,ring_of_int k (&1),ring_of_int k A2,ring_of_int k (&0),
                ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `&1:int`; `A2:int`; `&0:int`; `A4:int`;
                 `A6:int`; `2`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] EC_ZERO_COMPONENT_NODE) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `&1:int`; `A2:int`; `&0:int`; `A4:int`;
                 `A6:int`; `2`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `l:num`; `x:A`; `y:A`] EC_MULT_TORSION_LEVEL) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `&1:int`; `A2:int`; `&0:int`; `A4:int`;
                 `A6:int`; `2`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (&1,A2,&0,A4,A6) (x0,y0))
               (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FRC_VAL_DIV_UNIT THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `u:A`] THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB] THEN
    UNDISCH_TAC
     `ring_div k (ring_of_int k (ec_disc(integer_ring,&1,A2,&0,A4,A6)))
                 (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `&1:int`; `A2:int`; `&0:int`; `A4:int`;
                 `A6:int`; `2`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub k ((g:A->A) x) x0 IN m` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub k ((g:A->A) x) x0 = g(ring_sub k x x0)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `2`; `v:A->bool`; `m:A->bool`; `g:A->A`;
                 `ring_sub k x x0:A`] EC_DECOMPOSITION_RATIO_UNIT) THEN
  ASM_SIMP_TAC[PRIME_2; RING_SUB; RING_SUB_EQ_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (&1,A2,&0,A4,A6) (x0,y0))
               (ring_pow k (ring_sub k ((g:A->A) x) x0) 2) IN m`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ec_centre_value k (&1,A2,&0,A4,A6) (x0,y0))
                 (ring_pow k (ring_sub k ((g:A->A) x) x0) 2) =
      g(ring_div k (ec_centre_value k (&1,A2,&0,A4,A6) (x0,y0))
                   (ring_pow k (ring_sub k x x0) 2))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k
     (ring_div k (ring_sub k ((g:A->A) y) y0) (ring_sub k (g x) x0))
     (ring_div k
       (ring_sub k
         (ring_neg k
           (ring_add k y (ring_add k (ring_mul k (ring_of_int k (&1)) x)
                                     (ring_of_int k (&0)))))
         y0)
       (ring_sub k x x0)) IN m`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ring_sub k ((g:A->A) y) y0) (ring_sub k (g x) x0) =
      g(ring_div k (ring_sub k y y0) (ring_sub k x x0))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    MATCH_MP_TAC FRC_SWAP_SLOPE THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `ring_of_int k A2:A`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_OF_INT_1; RING_OF_INT_0; IN_SUBRING_INT; RING_DIV;
                 RING_SUB] THEN
    USE_THEN "frob" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k (&1),ring_of_int k A2,ring_of_int k (&0),
              ring_of_int k A4,ring_of_int k A6) (SOME((g:A->A) x,g y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`;
                   `ring_of_int k (&1):A`; `ring_of_int k A2:A`;
                   `ring_of_int k (&0):A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[RING_OF_INT; ec_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k (&1),ring_of_int k A2,ring_of_int k (&0),
              ring_of_int k A4,ring_of_int k A6)
     (SOME(x:A,ring_neg k
                (ring_add k y (ring_add k (ring_mul k (ring_of_int k (&1)) x)
                                          (ring_of_int k (&0))))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k (&1):A`; `ring_of_int k A2:A`;
                   `ring_of_int k (&0):A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[RING_OF_INT; ec_neg];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `&1:int`; `A2:int`; `&0:int`; `A4:int`; `A6:int`; `2`;
    `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`; `(g:A->A) x`; `(g:A->A) y`;
    `x:A`;
    `ring_neg k (ring_add k y (ring_add k (ring_mul k (ring_of_int k (&1)) x)
                                          (ring_of_int k (&0)))):A`]
   EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN
   `ring_of_int k (&1) IN ring_carrier k /\
    ring_of_int k (&0) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The target.                                                               *)
(* ------------------------------------------------------------------------- *)

let FREY_BRANCH_SWAP = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        (a == &3) (mod &8) /\
        valuation_lies_over k (v,m) 2
        ==> ?g. g IN group_carrier
                      (decomposition_group(subfield_generated k {},k) I
                        m) /\
                !R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                          p /\
                    ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
                    ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                         (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                           (ec_map g R)
                           R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRC_FREY_TWO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `A1:int = &1` THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `A3:int = &0` THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `2`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:A->A`) THEN
  EXISTS_TAC `g:A->A` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[is_frobenius_at];
    MATCH_MP_TAC FRC_BRANCH_SWAP_GEN THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve at 2, and E(Q)[p] = 0.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The Frey curve at 2: multiplicative, and p does not divide v_2(Delta).    *)
(* ------------------------------------------------------------------------- *)

let FRD_FREY_FACTS = prove
 (`!a b c p A1 A2 A3 A4 A6.
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6)
        ==> ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
            (&2:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
            ~((&2:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
            prime p /\ 5 <= p /\ ~(p = 2) /\
            ~(p divides
              index 2
               (num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FREY_CURVE_INT_DISC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREY_CURVE_INT_DISC_EVEN) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    MATCH_MP FREY_CURVE_INT_DISC_INDEX_P) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [frey_package] o
    CONJUNCT1) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`; `2`] FREY_CURVE_INT_C4) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN ANTS_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_LMUL THEN MATCH_MP_TAC INT_DIVIDES_RMUL THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN UNDISCH_TAC `5 <= p` THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Residues at a place over 2: a 2-integral element of the prime field is    *)
(* 0 or 1 modulo m; on y^2 + a1 x y + a3 y = x^3 + a2 x^2 + a4 x + a6 with   *)
(* a3, a6 in m no integral point has x = 0 and y = 1 modulo m.               *)
(* ------------------------------------------------------------------------- *)

let FRD_PRIME_SUBFIELD_MOD2 = prove
 (`!(k:A ring) v m z.
        ring_char k = 0 /\ valuation_lies_over k (v,m) 2 /\
        z IN v /\ z IN ring_carrier(subfield_generated k {})
        ==> z IN m \/ ring_sub k z (ring_1 k) IN m`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VALUATION_LIES_OVER_PRIME; PRIME_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `2`; `v:A->bool`; `m:A->bool`]
    QBAR_VALUATION_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k b:A`] ZCC_VAL_UNIT) THEN
  ASM_SIMP_TAC[IN_SUBRING_INT] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(&2:int) divides a` THENL
   [DISJ1_TAC THEN REWRITE_TAC[ring_div] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_div k (ring_of_int k a) (ring_of_int k b)) (ring_1 k) =
    ring_mul k (ring_of_int k (a - b)) (ring_inv k (ring_of_int k b)):A`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k b:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN
    SUBGOAL_THEN `ring_inv k (ring_of_int k b) IN ring_carrier k:A->bool`
    MP_TAC THENL [SIMP_TAC[RING_INV; RING_OF_INT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `b:int`] RING_OF_INT) THEN
    REWRITE_TAC[ring_div; RING_OF_INT_SUB] THEN
    SPEC_TAC(`ring_inv k (ring_of_int k b):A`,`w:A`) THEN
    SPEC_TAC(`ring_of_int k b:A`,`y:A`) THEN
    SPEC_TAC(`ring_of_int k a:A`,`x:A`) THEN
    REPEAT GEN_TAC THEN REPLICATE_TAC 3 DISCH_TAC THEN ZCC_PURE_RING_TAC;
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[INT_2_DIVIDES_SUB]]);;

let FRD_CURVE_NOT_ZERO_ONE = prove
 (`!(k:A ring) v m a1 a2 a3 a4 a6 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN m /\ a4 IN v /\ a6 IN m /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ x IN v /\ y IN v /\
        x IN m
        ==> ~(ring_sub k y (ring_1 k) IN m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
    a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN m` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p \/ p ==> p`) THEN MATCH_MP_TAC ZCC_VAL_PRIME THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul k y y =
      ring_sub k
       (ring_add k
         (ring_mul k x
           (ring_sub k
             (ring_add k (ring_pow k x 2) (ring_add k (ring_mul k a2 x) a4))
             (ring_mul k a1 y)))
         a6)
       (ring_mul k a3 y):A`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_add k (ring_pow k y 2)
         (ring_add k (ring_mul k a1 (ring_mul k x y)) (ring_mul k a3 y)) =
        ring_add k (ring_pow k x 3)
         (ring_add k (ring_mul k a2 (ring_pow k x 2))
           (ring_add k (ring_mul k a4 x) (a6:A)))` THEN
      ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN CONJ_TAC THENL
     [USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k = ring_sub k y (ring_sub k y (ring_1 k)):A`
    SUBST1_TAC THENL
     [ZCC_PURE_RING_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Counting: a set of at most four elements, and the pigeonhole principle.   *)
(* ------------------------------------------------------------------------- *)

let FRD_CARD_LE_4 = prove
 (`!a b c d:B. FINITE {a,b,c,d} /\ CARD {a,b,c,d} <= 4`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN ARITH_TAC);;

let FRD_PIGEONHOLE = prove
 (`!(f:num->B) s n.
        FINITE s /\ (!t. t < n ==> f t IN s) /\
        (!i j. i < n /\ j < n /\ f i = f j ==> i = j)
        ==> n <= CARD s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:num->B`; `{t:num | t < n}`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC CARD_SUBSET THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Multiples of a Galois-fixed n-torsion point are Galois-fixed n-torsion    *)
(* points; the reduction is injective on the n-torsion of E_0 for q not      *)
(* dividing n (EC_VREDUCE_TORSION_INJECTIVE without good reduction).         *)
(* ------------------------------------------------------------------------- *)

let FRD_GALOIS_FIXED_POW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n R t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ec_map g R = R)
        ==> group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) R t IN
            ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) n /\
            !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ec_map g
                     (group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                           ring_of_int k A3,ring_of_int k A4,
                                           ring_of_int k A6)) R t) =
                    group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6)) R t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) = ring_0 k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GXA_EC_DISC_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `R IN group_carrier(ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_POW]; ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM o CONJUNCT1) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[]);;

let FRD_ZERO_TORSION_INJECTIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q n v m R1 R2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ ~(q divides n) /\ valuation_lies_over k (v,m) q /\
        R1 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n /\
        R2 IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R1 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R2 /\
        ec_vreduce k v m R1 = ec_vreduce k v m R2
        ==> R1 = R2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(ec_disc(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GXA_EC_DISC_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `n:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) n
        ==> ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6) R`
  ASSUME_TAC THENL [SIMP_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_neg (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6) R2 IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)`;
      `ec_tors(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) n`;
      `R2:(A#A)option`] IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6) R1
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R2) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)`;
      `ec_tors(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) n`;
      `R1:(A#A)option`;
      `ec_neg (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) R2`] IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6) R2
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R2) = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `R2:(A#A)option`; `R2:(A#A)option`]
      EC_ADD_NEG_EQ_NONE) THEN
    ASM_SIMP_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
     (ec_neg (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `NONE:(A#A)option`; `R2:(A#A)option`]
      EC_ZERO_COMPONENT_SUB) THEN
    REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1 ec_curve] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ec_zero_component];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_vreduce k v m
     (ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) R2)) = NONE`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `q:num`; `v:A->bool`; `m:A->bool`; `R1:(A#A)option`;
      `ec_neg (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) R2`]
     EC_ZERO_COMPONENT_REDUCTION) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `q:num`; `v:A->bool`; `m:A->bool`; `R2:(A#A)option`;
      `ec_neg (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) R2`]
     EC_ZERO_COMPONENT_REDUCTION) THEN
    ASM_SIMP_TAC[ec_vreduce] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6) R1
     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R2) = NONE`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `q:num`; `n:num`; `v:A->bool`; `m:A->bool`]
     EC_TORSION_INTEGRAL_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ec_vreduce k v m
       (ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) R1
         (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R2)) = NONE` THEN
    UNDISCH_TAC
     `ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) R2) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) n` THEN
    SPEC_TAC
     (`ec_add (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) R1
        (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) R2)`,
      `D:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_vreduce] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ASM_SIMP_TAC[option_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `R1:(A#A)option`; `R2:(A#A)option`]
    EC_ADD_NEG_EQ_NONE) THEN
  ASM_SIMP_TAC[RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* At a place over 2, on a model with a3, a6 even, a Galois-fixed point of   *)
(* odd order reduces to O or to a point with coordinates 0 or 1 other than   *)
(* (0,1).                                                                    *)
(* ------------------------------------------------------------------------- *)

let FRD_RATIONAL_VREDUCE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 n v m P.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (&2:int) divides A3 /\ (&2:int) divides A6 /\ ~(2 divides n) /\
        valuation_lies_over k (v,m) 2 /\
        P IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ec_map g P = P)
        ==> ec_vreduce k v m P IN
            {NONE,
             SOME(ring_coset (subring_generated k v) m (ring_0 k),
                  ring_coset (subring_generated k v) m (ring_0 k)),
             SOME(ring_coset (subring_generated k v) m (ring_1 k),
                  ring_coset (subring_generated k v) m (ring_0 k)),
             SOME(ring_coset (subring_generated k v) m (ring_1 k),
                  ring_coset (subring_generated k v) m (ring_1 k))}`,
  REPEAT GEN_TAC THEN SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_vreduce; IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `2`; `n:num`; `v:A->bool`; `m:A->bool`;
                 `x:A`; `y:A`] EC_TORSION_INTEGRAL_COPRIME) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_curve (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x,y))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) n` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier(subfield_generated k {}) /\
    y IN ring_carrier(subfield_generated k {})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_FIXED_FIELD] THEN
    UNDISCH_TAC
     `!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
          ==> ec_map g (SOME(x:A,y)) = SOME(x,y)` THEN
    REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `2`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ring_coset (subring_generated k v) m x =
     ring_coset (subring_generated k v) m (ring_0 k) <=> x IN m) /\
    (ring_coset (subring_generated k v) m x =
     ring_coset (subring_generated k v) m (ring_1 k) <=>
     ring_sub k x (ring_1 k) IN m) /\
    (ring_coset (subring_generated k v) m y =
     ring_coset (subring_generated k v) m (ring_0 k) <=> y IN m) /\
    (ring_coset (subring_generated k v) m y =
     ring_coset (subring_generated k v) m (ring_1 k) <=>
     ring_sub k y (ring_1 k) IN (m:A->bool))`
  (fun th -> REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ;
                         NOT_IN_EMPTY; th]) THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[last(CONJUNCTS th); IN_SUBRING_0;
                                      IN_SUBRING_1; RING_SUB_RZERO]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`]
    FRD_PRIME_SUBFIELD_MOD2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `y:A`]
    FRD_PRIME_SUBFIELD_MOD2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_of_int k A1:A`;
                 `ring_of_int k A2:A`; `ring_of_int k A3:A`;
                 `ring_of_int k A4:A`; `ring_of_int k A6:A`; `x:A`; `y:A`]
    FRD_CURVE_NOT_ZERO_ONE) THEN
  ASM_SIMP_TAC[IN_SUBRING_INT] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve has no rational point of order p.                          *)
(* ------------------------------------------------------------------------- *)

let FREY_TORSION_RATIONAL_ZERO = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
              p /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ec_map g R = R)
        ==> R = NONE`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) divides A3 /\ (&2:int) divides A6`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                  `A3:int`; `A4:int`; `A6:int`] FPA_FREY_INT_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 divides p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `2`]
    ALGEBRAICALLY_CLOSED_VALUATION_OVER_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME; PRIME_2]; ALL_TAC] THEN
  ASM_CASES_TAC `R:(A#A)option = NONE` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `R IN group_carrier(ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)) /\
    group_element_order (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) R = p`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(ec_disc(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) = ring_0 k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GXA_EC_DISC_INT]; ALL_TAC] THEN
    UNDISCH_TAC
     `R IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p` THEN
    ASM_SIMP_TAC[EC_TORS_GROUP_POW; RING_OF_INT; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME] THEN
    ASM_SIMP_TAC[EC_GROUP; RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) R t IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ec_map g
                  (group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6)) R t) =
                 group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) R t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FRD_GALOIS_FIXED_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) R t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `2`;
      `p:num`; `v:A->bool`; `m:A->bool`;
      `group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) R t`]
     EC_INERTIA_FIXED_TORSION_ZERO_COMPONENT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[PRIME_2] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o SPEC `t:num`) THEN
    MATCH_MP_TAC QGD_INERTIA_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`subring_generated k (v:A->bool)`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ec_vreduce k v m
         (group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) R t) IN
        {NONE,
         SOME(ring_coset (subring_generated k v) m (ring_0 k),
              ring_coset (subring_generated k v) m (ring_0 k)),
         SOME(ring_coset (subring_generated k v) m (ring_1 k),
              ring_coset (subring_generated k v) m (ring_0 k)),
         SOME(ring_coset (subring_generated k v) m (ring_1 k),
              ring_coset (subring_generated k v) m (ring_1 k))}`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `p:num`; `v:A->bool`; `m:A->bool`;
      `group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) R t`]
     FRD_RATIONAL_VREDUCE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s < p /\ t < p /\
          ec_vreduce k v m
           (group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) R s) =
          ec_vreduce k v m
           (group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) R t)
          ==> s = t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_element_order (ec_group(k:A ring,ring_of_int k A1,
                                    ring_of_int k A2,ring_of_int k A3,
                                    ring_of_int k A4,ring_of_int k A6)) R =
      p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)`;
      `R:(A#A)option`; `s:num`; `t:num`] GROUP_POW_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `2`;
      `p:num`; `v:A->bool`; `m:A->bool`;
      `group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) R s`;
      `group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) R t`]
     FRD_ZERO_TORSION_INJECTIVE) THEN
    ASM_REWRITE_TAC[PRIME_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`NONE:((A->bool)#(A->bool))option`;
    `SOME(ring_coset (subring_generated k v) m (ring_0 k),
          ring_coset (subring_generated k v) m (ring_0 (k:A ring)))`;
    `SOME(ring_coset (subring_generated k v) m (ring_1 k),
          ring_coset (subring_generated k v) m (ring_0 (k:A ring)))`;
    `SOME(ring_coset (subring_generated k v) m (ring_1 k),
          ring_coset (subring_generated k v) m (ring_1 (k:A ring)))`]
   FRD_CARD_LE_4) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(ARITH_RULE `5 <= p /\ p <= c ==> c <= 4 ==> F`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FRD_PIGEONHOLE THEN
  EXISTS_TAC
   `\t. ec_vreduce k v m
         (group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) R t)` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inertia at 2.                                                             *)
(* ------------------------------------------------------------------------- *)

let FREY_INERTIA_TWO_NONTRIVIAL = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        valuation_lies_over k (v,m) 2
        ==> ?g R. g IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v)
                          m) /\
                  R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                        p /\ ~(ec_map g R = R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `2`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_GALOIS_RAMIFIED_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[PRIME_2]);;

let FREY_INERTIA_TWO_STABLE = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N v m g.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        N subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) /\
        N SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6)
         p /\
        ~(N = {NONE}) /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6)
               p) /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN N
               ==> ec_map g R IN N) /\
        valuation_lies_over k (v,m) 2 /\
        g IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v)
                             m)
        ==> (!R. R IN N ==> ec_map g R = R) /\
            (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                       p
                 ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                  (ec_map g R)
                  (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                    R) IN N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `g IN group_carrier(galois_group(subfield_generated k {},k)
                         (I:A->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QGD_INERTIA_GALOIS THEN
    MAP_EVERY EXISTS_TAC [`subring_generated k (v:A->bool)`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `2`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `g:A->A`; `N:(A#A)option->bool`]
    EC_INERTIA_LINE_TRIVIAL_MULTIPLICATIVE) THEN
  ASM_SIMP_TAC[PRIME_2]);;

let FREY_WILD_INERTIA_TWO = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\
        valuation_lies_over k (v,m) 2 /\
        g IN group_carrier (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v)
                             m) /\
        (!z. z IN ring_carrier k /\ ~(z = ring_0 k)
             ==> ring_sub k (ring_div k (g z) z) (ring_1 k) IN m) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
              p
        ==> ec_map g R = R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `2`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `g:A->A`; `R:(A#A)option`]
    EC_WILD_INERTIA_TRIVIAL_MULTIPLICATIVE) THEN
  ASM_SIMP_TAC[PRIME_2]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecfrey2_iface;;
type_invention_error := ellport_ecfrey2_tie;;
