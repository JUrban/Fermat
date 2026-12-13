(* ========================================================================= *)
(* Rational torsion points in the zero component, and the prime 3 for a      *)
(* Frey curve with a cofixed line.                                           *)
(*                                                                           *)
(* EC_ZERO_COMPONENT_RATIONAL_TORSION_BOUND: for an integral Weierstrass     *)
(* model over an algebraic closure k of Q, a Galois-fixed point of prime     *)
(* order p that lies in the zero component at a place over a prime l not p   *)
(* has p <= l^2 + 1: its p multiples are Galois-fixed points of the zero     *)
(* component (FRD_GALOIS_FIXED_POW, MRE_ZERO_COMPONENT_POW), the reduction   *)
(* is injective on them (FRD_ZERO_TORSION_INJECTIVE), and a Galois-fixed     *)
(* integral point reduces to a point with coordinates among the residues of  *)
(* 0, .., l - 1 (QBAR_PRIME_SUBFIELD_RESIDUE, EC_RATIONAL_TORSION_VREDUCE).  *)
(* No hypothesis on the reduction type is made. At l = 2 and l = 3 it shows  *)
(* that a rational point of prime order p >= 11 is outside the zero          *)
(* component.                                                                *)
(*                                                                           *)
(* FREY_COFIXED_THREE_DIVIDES: for a solution (a,b,c,p) as in frey_package   *)
(* with p >= 11 and a proper subgroup N of E[p] with trivial Galois action   *)
(* on E[p]/N, 3 divides abc: at a good prime 3 a Frobenius element gives p   *)
(* dividing the number of points over F_3 (EC_COFIXED_PRIME_DIVIDES_CARD),   *)
(* which is at most 10 (EC_CURVE_FINITE_CARD_LE).                            *)
(*                                                                           *)
(* General lemmas: EC_CURVE_FINITE_CARD_LE, QBAR_PRIME_SUBFIELD_RESIDUE,     *)
(* CARD_INSERT_IMAGE_LE.                                                     *)
(*                                                                           *)
(* No new constant.                                                          *)
(* ========================================================================= *)

let mg_frey_cofixed_zc_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/tatecuspvelu.ml";;

let mg_frey_cofixed_zc_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The points of a Weierstrass equation over a finite ring.                  *)
(* ------------------------------------------------------------------------- *)

(* Over a finite ring with n elements the equation has finitely many         *)
(* points, at least one (the point at infinity) and at most n^2 + 1.         *)
let EC_CURVE_FINITE_CARD_LE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6.
        FINITE(ring_carrier f)
        ==> FINITE(ec_curve(f,a1,a2,a3,a4,a6)) /\
            ~(CARD(ec_curve(f,a1,a2,a3,a4,a6)) = 0) /\
            CARD(ec_curve(f,a1,a2,a3,a4,a6)) <=
            CARD(ring_carrier f) * CARD(ring_carrier f) + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_curve(f:A ring,a1,a2,a3,a4,a6) SUBSET
    NONE INSERT IMAGE SOME (ring_carrier f CROSS ring_carrier f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_OPTION_THM; FORALL_PAIR_THM; IN_INSERT;
                IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; option_INJ;
                option_DISTINCT; PAIR_EQ] THEN
    REWRITE_TAC[IN; ec_curve] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(NONE INSERT IMAGE SOME
            (ring_carrier (f:A ring) CROSS ring_carrier f))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_CROSS]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ec_curve(f:A ring,a1,a2,a3,a4,a6))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `NONE:(A#A)option` THEN REWRITE_TAC[IN; ec_curve];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD(NONE INSERT IMAGE SOME
          (ring_carrier (f:A ring) CROSS ring_carrier f))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`SOME:A#A->(A#A)option`;
                 `ring_carrier (f:A ring) CROSS ring_carrier f`]
    CARD_IMAGE_LE) THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_IMAGE; FINITE_CROSS; CARD_CROSS] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Frey triple with a cofixed line in E[p], p >= 11: 3 divides abc.        *)
(* Otherwise 3 is a good prime, a Frobenius element at 3 gives p dividing    *)
(* the number of points over F_3 (EC_COFIXED_PRIME_DIVIDES_CARD), and that   *)
(* number is at most 10.                                                     *)
(* ------------------------------------------------------------------------- *)

let FREY_COFIXED_THREE_DIVIDES = prove
 (`!(k:A ring) a b c p A1 A2 A3 A4 A6 N.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        frey_package (a,b,c,p) /\
        frey_curve_int (a,b,c,p) = (A1,A2,A3,A4,A6) /\ 11 <= p /\
        N subgroup_of
        ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) /\
        N SUBSET
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,
                       ring_of_int k A6) p) /\
        (!f R. f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
               R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) p
               ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                     (ec_map f R)
                     (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) R) IN N)
        ==> (&3:int) divides a * b * c`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                `A3:int`; `A4:int`; `A6:int`] FRD_FREY_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~((&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `p:num`; `A1:int`; `A2:int`;
                  `A3:int`; `A4:int`; `A6:int`; `3`]
      FREY_CURVE_INT_DISC_DIVIDES) THEN
    ASM_REWRITE_TAC[PRIME_3];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `3`]
    ALGEBRAICALLY_CLOSED_VALUATION_OVER_PRIME) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) 3` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME; PRIME_3]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `3`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN DISCH_THEN(X_CHOOSE_TAC `fr:A->A`) THEN
  SUBGOAL_THEN
   `(fr:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) 3 (fr:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e:(A#A)option.
        e IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p /\
        ~(e IN N)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(N = ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,
                     ring_of_int k A6) p)` THEN
    UNDISCH_TAC
     `N SUBSET ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) p` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `3`; `N:(A#A)option->bool`;
                 `e:(A#A)option`; `v:A->bool`; `m:A->bool`; `fr:A->A`]
    EC_COFIXED_PRIME_DIVIDES_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PRIME_3] THEN
    CONJ_TAC THENL [UNDISCH_TAC `11 <= p` THEN ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `n = CARD(ec_curve(integer_mod_ring 3,(A1:int) rem &3,A2 rem &3,
                      A3 rem &3,A4 rem &3,A6 rem &3))` THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `(A1:int) rem &3`; `(A2:int) rem &3`;
                 `(A3:int) rem &3`; `(A4:int) rem &3`; `(A6:int) rem &3`]
    EC_CURVE_FINITE_CARD_LE) THEN
  ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN
  SIMP_TAC[CARD_INTEGER_MOD_RING; ARITH_EQ] THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  UNDISCH_TAC `~(n = 0)` THEN UNDISCH_TAC `n <= 3 * 3 + 1` THEN
  UNDISCH_TAC `11 <= p` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* At a place over l, an integral element of the prime field is              *)
(* congruent to one of 0, .., l - 1 modulo the maximal ideal.                *)
(* ------------------------------------------------------------------------- *)

let QBAR_PRIME_SUBFIELD_RESIDUE = prove
 (`!(k:A ring) l v m z.
        ring_char k = 0 /\ prime l /\ valuation_lies_over k (v,m) l /\
        z IN v /\ z IN ring_carrier(subfield_generated k {})
        ==> ?i. i < l /\ ring_sub k z (ring_of_num k i) IN m`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `prime l` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`]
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
  MP_TAC(SPECL [`b:int`; `a:int`; `&l:int`] INT_CONG_SOLVE) THEN
  ANTS_TAC THENL
   [ONCE_REWRITE_TAC[INT_COPRIME_SYM] THEN
    ASM_SIMP_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME];
    DISCH_THEN(X_CHOOSE_TAC `c:int`)] THEN
  EXISTS_TAC `num_of_int(c rem &l)` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT_REM; INT_LT_REM_EQ] THEN
    ASM_SIMP_TAC[INT_OF_NUM_LT; LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_div k (ring_of_int k a) (ring_of_int k b))
               (ring_of_num k (num_of_int(c rem &l))) =
    ring_mul k (ring_of_int k (a - (c rem &l) * b))
               (ring_inv k (ring_of_int k b)):A`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_OF_INT_OF_NUM; INT_OF_NUM_OF_INT_REM] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k b:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN
    SUBGOAL_THEN `ring_inv k (ring_of_int k b) IN ring_carrier k:A->bool`
    MP_TAC THENL [SIMP_TAC[RING_INV; RING_OF_INT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `c rem &l:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `a:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `b:int`] RING_OF_INT) THEN
    REWRITE_TAC[ring_div; RING_OF_INT_SUB; RING_OF_INT_MUL] THEN
    SPEC_TAC(`ring_inv k (ring_of_int k b):A`,`w:A`) THEN
    SPEC_TAC(`ring_of_int k (c rem &l):A`,`t:A`) THEN
    SPEC_TAC(`ring_of_int k b:A`,`y:A`) THEN
    SPEC_TAC(`ring_of_int k a:A`,`x:A`) THEN
    REPEAT GEN_TAC THEN REPLICATE_TAC 4 DISCH_TAC THEN ZCC_PURE_RING_TAC;
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(b * c == a) (mod (&l:int))` THEN
    MP_TAC(SPECL [`c:int`; `c:int`; `&l:int`] INT_CONG_LREM) THEN
    REWRITE_TAC[INTEGER_RULE `(c:int == c) (mod n)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* The size of a finite image with one more element. *)
let CARD_INSERT_IMAGE_LE = prove
 (`!(f:A->B) s a.
        FINITE s
        ==> FINITE(a INSERT IMAGE f s) /\
            CARD(a INSERT IMAGE f s) <= CARD s + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `s:A->bool`] CARD_IMAGE_LE) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; CARD_CLAUSES] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Galois-fixed point of order prime to l reduces, at a place over l, to   *)
(* O or to a point with coordinates among the residues of 0, .., l - 1.      *)
(* ------------------------------------------------------------------------- *)

let EC_RATIONAL_TORSION_VREDUCE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 l n v m P.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime l /\ ~(l divides n) /\ valuation_lies_over k (v,m) l /\
        P IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n /\
        (!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ec_map f P = P)
        ==> ec_vreduce k v m P IN
            NONE INSERT
            IMAGE (\q. SOME(ring_coset (subring_generated k v) m
                              (ring_of_num k (FST q)),
                            ring_coset (subring_generated k v) m
                              (ring_of_num k (SND q))))
                  ({i | i < l} CROSS {j | j < l})`,
  REPEAT GEN_TAC THEN SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_vreduce; IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `l:num`; `n:num`; `v:A->bool`; `m:A->bool`;
                 `x:A`; `y:A`] EC_TORSION_INTEGRAL_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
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
     `!f. f IN group_carrier
                (galois_group(subfield_generated k {},k) I)
          ==> ec_map f (SOME(x:A,y)) = SOME(x,y)` THEN
    REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`; `x:A`]
    QBAR_PRIME_SUBFIELD_RESIDUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m:A->bool`; `y:A`]
    QBAR_PRIME_SUBFIELD_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `j:num`] THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[last(CONJUNCTS th); IN_SUBRING_NUM]));;

(* ------------------------------------------------------------------------- *)
(* A Galois-fixed point of prime order p in the zero component at a place    *)
(* over l, l not p: p <= l^2 + 1. Its multiples lie in the zero component    *)
(* (MRE_ZERO_COMPONENT_POW), are Galois-fixed (FRD_GALOIS_FIXED_POW), and    *)
(* reduce injectively (FRD_ZERO_TORSION_INJECTIVE) into a set of at most     *)
(* l^2 + 1 elements.                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_RATIONAL_TORSION_BOUND = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 l p v m P.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime l /\ prime p /\ ~(l = p) /\ valuation_lies_over k (v,m) l /\
        P IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p /\
        ~(P = NONE) /\
        (!f. f IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ec_map f P = P) /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) P
        ==> p <= l * l + 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l divides p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) P /\
    group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6)) P p = NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `P IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `P IN group_carrier
          (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)) /\
    group_element_order
     (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6)) P = p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)`;
      `P:(A#A)option`; `p:num`] GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) P t IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ec_map f
                  (group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6)) P t) =
                 group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) P t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FRD_GALOIS_FIXED_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
         (group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) P t)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MRE_ZERO_COMPONENT_POW THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `rs = NONE INSERT
         IMAGE (\q. SOME(ring_coset (subring_generated k v) m
                           (ring_of_num (k:A ring) (FST q)),
                         ring_coset (subring_generated k v) m
                           (ring_of_num k (SND q))))
               ({i | i < l} CROSS {j | j < l})` THEN
  SUBGOAL_THEN
   `!t. ec_vreduce k v m
         (group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) P t) IN
        (rs:((A->bool)#(A->bool))option->bool)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "rs" THEN
    MATCH_MP_TAC EC_RATIONAL_TORSION_VREDUCE THEN
    MAP_EVERY EXISTS_TAC
     [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(rs:((A->bool)#(A->bool))option->bool) /\
    CARD rs <= CARD({i:num | i < l} CROSS {j:num | j < l}) + 1`
  MP_TAC THENL
   [EXPAND_TAC "rs" THEN MATCH_MP_TAC CARD_INSERT_IMAGE_LE THEN
    SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
    SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!s t. s < p /\ t < p /\
          ec_vreduce k v m
           (group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) P s) =
          ec_vreduce k v m
           (group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)) P t)
          ==> s = t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_element_order (ec_group(k:A ring,ring_of_int k A1,
                                    ring_of_int k A2,ring_of_int k A3,
                                    ring_of_int k A4,ring_of_int k A6)) P =
      p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)`;
      `P:(A#A)option`; `s:num`; `t:num`] GROUP_POW_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `l:num`; `p:num`; `v:A->bool`; `m:A->bool`;
      `group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) P s`;
      `group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)) P t`]
     FRD_ZERO_TORSION_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD(rs:((A->bool)#(A->bool))option->bool)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FRD_PIGEONHOLE THEN
  EXISTS_TAC
   `\t. ec_vreduce k v m
         (group_pow (ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)) P t)` THEN
  BETA_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := mg_frey_cofixed_zc_saved_interface;;
type_invention_error := mg_frey_cofixed_zc_saved_tie;;
