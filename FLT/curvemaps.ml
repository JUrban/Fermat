(* ========================================================================= *)
(* Differentials at the new places of a constant field extension over        *)
(* algebraically closed fields and the genus with canonical divisors, and    *)
(* theorems on ramification and restriction along maps.                      *)
(*                                                                           *)
(* Differentials: dz = c dt_w with c integral for z integral at w            *)
(* (CURVE_KAHLER_D_INTEGRAL_MULTIPLE), so d(j x) is regular at a new place,  *)
(* and the Kahler map sends f dt to j(f) d(j t), regular wherever j f and j  *)
(* t are integral (CURVE_BASE_CHANGE_KAHLER_MAP_SMUL_D_REGULAR): at a place  *)
(* over v not in s use om = f dt_v, at a new place om = g dt for a           *)
(* separating t. The genus theorem is the equality                           *)
(* CURVE_BASE_CHANGE_GENUS_EQ.                                               *)
(*                                                                           *)
(* A simple root: for z integral over O_v with g(z) = 0 and g'(z) a unit at  *)
(* w, the f over O_v with f(z) in the maximal ideal of w form an ideal J; a  *)
(* monic p in J of least degree and g = q p + b t0 make q(z) a unit, so f(z) *)
(* q(z) lies in b O_v[z] for f in J (POLY_SIMPLE_ROOT_IDEAL); by induction e *)
(* divides ord_w(f(z)) (CURVE_ORD_POLY_EVAL_MULTIPLE), and a uniformizer of  *)
(* w times a power of b gives e = 1. Over an algebraically closed k residue  *)
(* degrees are 1, so the pushforward of frag_of w is frag_of its             *)
(* restriction, and at a place over x = a the order of j(X) - a is e.        *)
(*                                                                           *)
(* Restrictions: along an inclusion of equal subfields everything is the     *)
(* identity with e = 1 (CURVE_RAMIFICATION_INDEX_I); along a ring            *)
(* isomorphism places move by IMAGE (CURVE_PLACE_ISOMORPHIC_IMAGE); and a    *)
(* proper subfield containing a transcendental element of a function field   *)
(* over an algebraically closed k of characteristic 0 has two places outside *)
(* any finite set that agree on it (CURVE_PROPER_SUBFIELD_TWO_PLACES), so    *)
(* two maps whose restrictions separate places generate the field.           *)
(*                                                                           *)
(* The Kahler map is kahler_lift of z |-> d(j z); om is regular at w when om *)
(* = f d(curve_uniformizer l' w) with f in w. Some hypotheses are kept where *)
(* the proofs do not need them.                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 19 theorems of this file are kept.   *)

needs "FLT/curvebcgenus.ml";;
needs "FLT/curvedegree.ml";;

(* ------------------------------------------------------------------------- *)
(* The genus with canonical divisors                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_GENUS_EQ_CANONICAL = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field k' /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        curve_over (k,l) h /\ curve_has_canonical_divisor (k,l) h /\
        curve_over (k',l') h' /\ curve_has_canonical_divisor (k',l') h'
        ==> curve_genus (k',l') h' = curve_genus (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
    CURVE_BASE_CHANGE_GENUS_EQ) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Ramification and pushforward along maps                                   *)
(* ------------------------------------------------------------------------- *)

(* In an ideal J of a[x] whose monic elements have degree >= d, an element   *)
(* of degree <= n with a unit coefficient at n gives d <= n                  *)
let POLY_MONIC_UNIT_LEADING = prove
 (`!(a:A ring) J d n f.
        integral_domain a /\ ring_ideal (poly_ring a (:1)) J /\
        (!q. q IN J /\ monic a q ==> d <= poly_deg a q) /\
        f IN J /\ poly_deg a f <= n /\ ring_unit a (coeff n f)
        ==> d <= n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:(1->num)->A) IN ring_carrier(poly_ring a (:1))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial (a:A ring) (f:(1->num)->A)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(coeff n (f:(1->num)->A) = ring_0 a)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_unit a (coeff n (f:(1->num)->A))` THEN
    ASM_SIMP_TAC[RING_UNIT_0; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_deg a (f:(1->num)->A) = n` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `(m:num) <= n /\ n <= m ==> m = n`) THEN
    ASM_MESON_TAC[COEFF_NONZERO_LE_DEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `f:(1->num)->A`] MONIC_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `c = ring_inv a (coeff n (f:(1->num)->A))` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier a /\ ~(c = ring_0 a)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SMT_TAC[RING_INV; RING_UNIT_INV; RING_UNIT_0; RING_UNIT_IN_CARRIER;
                  INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `poly_mul a (poly_const a c) (f:(1->num)->A)` o
   check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `poly_mul a (poly_const a c) (f:(1->num)->A) =
      ring_mul (poly_ring a (:1)) (poly_const a c) f`
    SUBST1_TAC THENL [REWRITE_TAC[POLY_RING_CLAUSES]; ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[POLY_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `poly_const a c:(1->num)->A`; `f:(1->num)->A`]
    POLY_DEG_MUL) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL; POLY_CONST; POLY_CONST_EQ_0;
                  POLY_DEG_CONST] THEN
  ANTS_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(coeff n (f:(1->num)->A) = ring_0 a)` THEN
    ASM_REWRITE_TAC[COEFF_POLY_0];
    ARITH_TAC]);;

(* Elements of J of degree below d (the least degree of a monic element of   *)
(* J) are multiples of the constant b when every element of a is a unit or   *)
(* a multiple of b                                                           *)
let POLY_IDEAL_REDUCE_BELOW_MIN = prove
 (`!(a:A ring) b J d.
        integral_domain a /\ b IN ring_carrier a /\
        (!c. c IN ring_carrier a
             ==> ring_unit a c \/
                 ?c'. c' IN ring_carrier a /\ c = ring_mul a b c') /\
        ring_ideal (poly_ring a (:1)) J /\ poly_const a b IN J /\
        (!q. q IN J /\ monic a q ==> d <= poly_deg a q)
        ==> !n f. f IN J /\ poly_deg a f <= n /\ n < d
                  ==> ?t. t IN ring_carrier(poly_ring a (:1)) /\
                          f = ring_mul (poly_ring a (:1)) (poly_const a b) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  X_GEN_TAC `f:(1->num)->A` THEN STRIP_TAC THEN
  (SUBGOAL_THEN `(f:(1->num)->A) IN ring_carrier(poly_ring a (:1))`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC]) THENL
   [SUBGOAL_THEN `poly_deg a (f:(1->num)->A) = 0` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `coeff 0 (f:(1->num)->A) IN ring_carrier a` ASSUME_TAC THENL
     [ASM_MESON_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]; ALL_TAC] THEN
    FIRST_ASSUM(DISJ_CASES_THEN MP_TAC o C MATCH_MP
     (ASSUME `coeff 0 (f:(1->num)->A) IN ring_carrier a`) o
     check (fun th -> is_forall(concl th) &&
                      can (find_term ((=) `ring_unit:A ring->A->bool`))
                          (concl th))) THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`a:A ring`; `J:((1->num)->A)->bool`; `d:num`; `0`;
                     `f:(1->num)->A`] POLY_MONIC_UNIT_LEADING) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `poly_const a c':(1->num)->A` THEN
      ASM_REWRITE_TAC[POLY_CONST] THEN
      MP_TAC(ISPECL [`a:A ring`; `f:(1->num)->A`] POLY_DEG_EQ_0_ALT) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(f:(1->num)->A) monomial_1 = coeff 0 f` SUBST1_TAC THENL
       [REWRITE_TAC[COEFF; monomial_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[POLY_CONST_MUL; POLY_RING_CLAUSES]];
    ALL_TAC] THEN
  ABBREV_TAC `c = coeff (SUC n) (f:(1->num)->A)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier a` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_MESON_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL];
    ALL_TAC] THEN
  FIRST_ASSUM(DISJ_CASES_THEN MP_TAC o C MATCH_MP
   (ASSUME `(c:A) IN ring_carrier a`) o
   check (fun th -> is_forall(concl th) &&
                    can (find_term ((=) `ring_unit:A ring->A->bool`))
                        (concl th))) THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `J:((1->num)->A)->bool`; `d:num`; `SUC n`;
                   `f:(1->num)->A`] POLY_MONIC_UNIT_LEADING) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c':A`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))] THEN
  ABBREV_TAC
   `f1 = ring_sub (poly_ring a (:1)) f
     (ring_mul (poly_ring a (:1)) (poly_const a c)
       (ring_pow (poly_ring a (:1)) (poly_var a one) (SUC n))):(1->num)->A`
  THEN
  SUBGOAL_THEN `poly_deg a (f1:(1->num)->A) <= n` ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_DEG_LE_COEFF THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
      REWRITE_TAC[RING_POLYNOMIAL] THEN EXPAND_TAC "f1" THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_POW; POLY_CONST; POLY_VAR_UNIV];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN
     `coeff i (f1:(1->num)->A) =
      ring_sub a (coeff i f)
       (coeff i (ring_mul (poly_ring a (:1)) (poly_const a c)
         (ring_pow (poly_ring a (:1)) (poly_var a one) (SUC n))))`
    SUBST1_TAC THENL
     [EXPAND_TAC "f1" THEN REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_SUB];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COEFF_POLY_CONST_MUL_VAR_POW] THEN
    ASM_CASES_TAC `i = SUC n` THEN ASM_SIMP_TAC[RING_SUB_REFL] THEN
    SUBGOAL_THEN `coeff i (f:(1->num)->A) IN ring_carrier a` ASSUME_TAC THENL
     [ASM_SMT_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `f:(1->num)->A`; `SUC n`; `i:num`]
      COEFF_NONZERO_LE) THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `t2 = ring_mul (poly_ring a (:1)) (poly_const a c')
          (ring_pow (poly_ring a (:1)) (poly_var a one) (SUC n)):(1->num)->A`
  THEN
  SUBGOAL_THEN `(t2:(1->num)->A) IN ring_carrier(poly_ring a (:1))`
  ASSUME_TAC THENL
   [EXPAND_TAC "t2" THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; POLY_CONST; POLY_VAR_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring a (:1)) (poly_const a c)
     (ring_pow (poly_ring a (:1)) (poly_var a one) (SUC n)) =
    ring_mul (poly_ring a (:1)) (poly_const a b) (t2:(1->num)->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "t2" THEN
    SUBGOAL_THEN
     `poly_const a c =
      ring_mul (poly_ring a (:1)) (poly_const a b)
               (poly_const a c'):(1->num)->A`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM POLY_CONST_MUL; POLY_RING_CLAUSES]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[RING_POW; POLY_CONST; POLY_VAR_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f1:(1->num)->A) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "f1" THEN MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f1:(1->num)->A` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `f1:(1->num)->A`)) (concl th) = false
                     && can (find_term ((=) `n:num`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:(1->num)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add (poly_ring a (:1)) t1 (t2:(1->num)->A)` THEN
  ASM_SIMP_TAC[RING_ADD; RING_ADD_LDISTRIB; POLY_CONST] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `f1:(1->num)->A`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `f1:(1->num)->A`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    is_comb(rhs(concl th)) &&
    rand(rhs(concl th)) = `t2:(1->num)->A`)) THEN
  MATCH_MP_TAC(RING_RULE
   `(x:(1->num)->A) = ring_add r (ring_sub r x y) y`) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; POLY_CONST; POLY_VAR_UNIV]);;

(* The algebra of a simple root modulo b: for an ideal J of a[x] containing  *)
(* b and the monic g but not g', where every element of a is a unit or a     *)
(* multiple of b, some q outside J has f q in (g,b) for every f in J         *)
let POLY_SIMPLE_ROOT_IDEAL = prove
 (`!(a:A ring) b J g.
        integral_domain a /\ b IN ring_carrier a /\
        (!c. c IN ring_carrier a
             ==> ring_unit a c \/
                 ?c'. c' IN ring_carrier a /\ c = ring_mul a b c') /\
        ring_ideal (poly_ring a (:1)) J /\ poly_const a b IN J /\
        g IN J /\ monic a g /\ ~(poly_deriv a g IN J)
        ==> ?q. q IN ring_carrier(poly_ring a (:1)) /\ ~(q IN J) /\
                !f. f IN J
                    ==> ?s t. s IN ring_carrier(poly_ring a (:1)) /\
                              t IN ring_carrier(poly_ring a (:1)) /\
                              ring_mul (poly_ring a (:1)) f q =
                              ring_add (poly_ring a (:1))
                               (ring_mul (poly_ring a (:1)) s g)
                               (ring_mul (poly_ring a (:1))
                                 (poly_const a b) t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN J ==> x IN ring_carrier(poly_ring (a:A ring) (:1))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `\d. ?p. p IN J /\ monic (a:A ring) p /\ poly_deg a p = d`
    num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  SUBGOAL_THEN `!q. q IN J /\ monic (a:A ring) q ==> d <= poly_deg a q`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `poly_deg a (q:(1->num)->A)`) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    is_neg(rand(snd(dest_forall(concl th)))))) THEN
  SUBGOAL_THEN `(p:(1->num)->A) IN ring_carrier(poly_ring a (:1))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(poly_deriv a (g:(1->num)->A) IN J)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `J = ring_carrier(poly_ring (a:A ring) (:1))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`poly_ring (a:A ring) (:1)`; `J:((1->num)->A)->bool`]
        RING_IDEAL_EQ_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`a:A ring`; `p:(1->num)->A`] MONIC_DEG_0) THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL] THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC POLY_DERIV_IN_CARRIER THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `b:A`; `J:((1->num)->A)->bool`; `d:num`]
    POLY_IDEAL_REDUCE_BELOW_MIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. f IN J /\ poly_deg a f < d
        ==> ?t. t IN ring_carrier(poly_ring a (:1)) /\
                f = ring_mul (poly_ring a (:1)) (poly_const (a:A ring) b) t`
  (LABEL_TAC "red") THENL [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    is_forall(snd(dest_forall(concl th))))) THEN
  SUBGOAL_THEN
   `!f. f IN J
        ==> ?s t. s IN ring_carrier(poly_ring a (:1)) /\
                  t IN ring_carrier(poly_ring a (:1)) /\
                  f = ring_add (poly_ring a (:1))
                       (ring_mul (poly_ring a (:1)) s p)
                       (ring_mul (poly_ring a (:1)) (poly_const (a:A ring) b)
                         t)`
  (LABEL_TAC "div") THENL
   [X_GEN_TAC `f:(1->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `f:(1->num)->A`; `p:(1->num)->A`]
      POLY_DIVISION_GEN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `monic (a:A ring) p` THEN ASM_REWRITE_TAC[monic] THEN
      SIMP_TAC[RING_UNIT_1];
      DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->A`
       (X_CHOOSE_THEN `r:(1->num)->A`
         (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))] THEN
    SUBGOAL_THEN `(r:(1->num)->A) IN J` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(r:(1->num)->A) =
        ring_sub (poly_ring a (:1)) f (ring_mul (poly_ring a (:1)) s p)`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
          rhs(concl th) = `f:(1->num)->A`)) THEN
        MATCH_MP_TAC(RING_RULE
         `(r:(1->num)->A) = ring_sub rr (ring_add rr x r) x`) THEN
        ASM_SIMP_TAC[RING_MUL];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_deg a (r:(1->num)->A) < d` ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "red" (MP_TAC o SPEC `r:(1->num)->A`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(1->num)->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`s:(1->num)->A`; `t:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `r:(1->num)->A` && is_comb(rhs(concl th)) &&
      rator(rator(rhs(concl th))) =
       `ring_mul (poly_ring (a:A ring) (:1))`)) THEN
    FIRST_X_ASSUM(ACCEPT_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `f:(1->num)->A`));
    ALL_TAC] THEN
  USE_THEN "div" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(g:(1->num)->A) IN J`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->A`
    (X_CHOOSE_THEN `t0:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `q:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier(poly_ring a (:1)) /\
          y IN ring_carrier(poly_ring a (:1))
          ==> poly_deriv a (ring_mul (poly_ring a (:1)) x y) =
              ring_add (poly_ring a (:1))
               (ring_mul (poly_ring a (:1)) (poly_deriv a x) y)
               (ring_mul (poly_ring a (:1)) x (poly_deriv (a:A ring) y)) /\
              poly_deriv a (ring_add (poly_ring a (:1)) x y) =
              ring_add (poly_ring a (:1)) (poly_deriv a x) (poly_deriv a y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_DERIV_MUL; POLY_DERIV_ADD;
                 RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "div" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(q:(1->num)->A) IN J`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:(1->num)->A`
      (X_CHOOSE_THEN `t1:(1->num)->A` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `~(poly_deriv a (g:(1->num)->A) IN J)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `g = ring_add (poly_ring a (:1))
           (ring_mul (poly_ring a (:1)) (ring_mul (poly_ring a (:1)) s1 p) p)
           (ring_mul (poly_ring a (:1)) (poly_const (a:A ring) b)
             (ring_add (poly_ring a (:1)) (ring_mul (poly_ring a (:1)) t1 p)
               t0))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `g:(1->num)->A`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `q:(1->num)->A`)) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r (ring_mul r (ring_add r (ring_mul r s1 p)
                    (ring_mul r pp t1)) p) (ring_mul r pp t0) =
        ring_add r (ring_mul r (ring_mul r s1 p) p)
          (ring_mul r pp (ring_add r (ring_mul r t1 p)
            (t0:(1->num)->A)))`) THEN
      ASM_SIMP_TAC[POLY_CONST];
      ALL_TAC] THEN
    ABBREV_TAC `X1 = ring_mul (poly_ring a (:1)) s1 (p:(1->num)->A)` THEN
    ABBREV_TAC `u = ring_add (poly_ring a (:1))
                     (ring_mul (poly_ring a (:1)) t1 p) (t0:(1->num)->A)` THEN
    SUBGOAL_THEN
     `(X1:(1->num)->A) IN ring_carrier(poly_ring a (:1)) /\ X1 IN J /\
      (u:(1->num)->A) IN ring_carrier(poly_ring a (:1))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "X1" THEN EXPAND_TAC "u" THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN
      EXPAND_TAC "X1" THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`ring_mul (poly_ring a (:1)) X1 (p:(1->num)->A)`;
      `ring_mul (poly_ring a (:1)) (poly_const (a:A ring) b)
        (u:(1->num)->A)`] o
     check (fun th -> is_forall(concl th) &&
       can (find_term
         ((=) `poly_deriv:A ring->((1->num)->A)->((1->num)->A)`))
           (concl th))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; POLY_CONST];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`X1:(1->num)->A`; `p:(1->num)->A`] o
       check (fun th -> is_forall(concl th) &&
        can (find_term
          ((=) `poly_deriv:A ring->((1->num)->A)->((1->num)->A)`))
            (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)]
      THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]];
      FIRST_ASSUM(MP_TAC o SPECL
       [`poly_const (a:A ring) b:(1->num)->A`; `u:(1->num)->A`] o
       check (fun th -> is_forall(concl th) &&
        can (find_term
          ((=) `poly_deriv:A ring->((1->num)->A)->((1->num)->A)`))
            (concl th))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[POLY_CONST]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
      SUBGOAL_THEN `poly_deriv a (poly_const a b) =
                    ring_0 (poly_ring (a:A ring) (:1))` SUBST1_TAC THENL
       [REWRITE_TAC[POLY_DERIV_CONST; POLY_RING_CLAUSES]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL; POLY_CONST;
                   POLY_DERIV_IN_CARRIER] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]];
    X_GEN_TAC `f:(1->num)->A` THEN DISCH_TAC THEN
    USE_THEN "div" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(f:(1->num)->A) IN J`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->A`
      (X_CHOOSE_THEN `tr:(1->num)->A` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`s:(1->num)->A`;
      `ring_sub (poly_ring a (:1)) (ring_mul (poly_ring a (:1)) tr q)
         (ring_mul (poly_ring a (:1)) s (t0:(1->num)->A))`] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `f:(1->num)->A`)) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_add r (ring_mul r s p) (ring_mul r pp tr)) q =
      ring_add r
       (ring_mul r s (ring_add r (ring_mul r q p) (ring_mul r pp t0)))
       (ring_mul r pp (ring_sub r (ring_mul r tr q)
         (ring_mul r s (t0:(1->num)->A))))`) THEN
    ASM_SIMP_TAC[POLY_CONST]]);;

(* If E(f) E(q) = pc E(t) with t in S whenever E(f) has positive order,      *)
(* E(q) is a unit at w and pc has order e > 0, then e divides the order of   *)
(* every nonzero E(f)                                                        *)
let CURVE_ORD_POLY_EVAL_MULTIPLE = prove
 (`!k l (h:A->B) w (S:X->bool) (E:X->B) q pc e.
        curve_place (k,l) h w /\ (!x. x IN S ==> E x IN w) /\
        q IN S /\ ~(E q = ring_0 l) /\ curve_ord l w (E q) = &0 /\
        pc IN ring_carrier l /\ ~(pc = ring_0 l) /\
        curve_ord l w pc = &e /\ 0 < e /\
        (!f. f IN S /\ ~(E f = ring_0 l) /\ &0 < curve_ord l w (E f)
             ==> ?t. t IN S /\ ring_mul l (E f) (E q) = ring_mul l pc (E t))
        ==> !n f. f IN S /\ ~(E f = ring_0 l) /\ curve_ord l w (E f) = &n
                  ==> e divides n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `!x. x IN S ==> (E:X->B) x IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `f:X` THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[NUMBER_RULE `(e:num) divides 0`]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:X` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `pc:B`)) (concl th))) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN ANTS_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `t:X` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `~((E:X->B) t = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_mul l ((E:X->B) f) (E q) = ring_mul l pc (E t)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= curve_ord l w ((E:X->B) t)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l w ((E:X->B) t) = &n - &e` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `(E:X->B) f`; `(E:X->B) q`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `pc:B`; `(E:X->B) t`] CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num) <= n` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - e:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:X`) THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB] THEN
  DISCH_TAC THEN SUBGOAL_THEN `n = (n - e) + (e:num)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(e:num) divides n - e` THEN
  SPEC_TAC(`n - e:num`,`m:num`) THEN CONV_TAC NUMBER_RULE);;

let CURVE_RAMIFICATION_INDEX_SIMPLE_DERIVATIVE = prove
 (`!k l l' (h:A->B) (j:B->C) w z g.
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        algebraic_extension (l,l') j /\
        curve_place (k,l') (j o h) w /\ z IN ring_carrier l' /\
        (!x. x IN ring_carrier l'
             ==> ?p. p IN ring_carrier(poly_ring l (:1)) /\
                     poly_extend (l,l') j (\u. z) p = x) /\
        g IN ring_carrier(poly_ring l (:1)) /\ monic l g /\
        (!n. &0 <= curve_ord l {y | y IN ring_carrier l /\ j y IN w}
         (coeff n g)) /\
        poly_extend (l,l') j (\u. z) g = ring_0 l' /\
        ~(poly_extend (l,l') j (\u. z) (poly_deriv l g) = ring_0 l') /\
        curve_ord l' w (poly_extend (l,l') j (\u. z) (poly_deriv l g)) = &0
        ==> ramification_index
             (subring_generated l {y | y IN ring_carrier l /\ j y IN w},
              subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} = 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gen")
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l,l') (j:B->C)`)) THEN
  SUBGOAL_THEN `ring_homomorphism (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_ORD_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vp:C` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "gen" (MP_TAC o SPEC `vp:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:(1->num)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B)
                  {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `l':C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN v ==> (j:B->C) y IN w` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th =
      `curve_place (k,l') ((j:B->C) o (h:A->B)) w`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> curve_ord l' w ((j:B->C) x) =
            &(ramification_index
               (subring_generated l v,subring_generated l' w) j
               {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
            curve_ord l v x`
  (LABEL_TAC "ordres") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`; `x:B`] CURVE_ORD_RESTRICT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = ramification_index (subring_generated l v,subring_generated l' w)
         (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_ORD_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(b:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l v (b:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:B) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:B->C) b IN w /\ ~(j b = ring_0 l') /\ curve_ord l' w (j b) = &e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_MUL_RID] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:B. c IN ring_carrier(subring_generated l v)
          ==> ring_unit (subring_generated l v) c \/
              ?c'. c' IN ring_carrier(subring_generated l v) /\
                   c = ring_mul (subring_generated l v) b c'`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_UNIT_SUBRING_OF_FIELD] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
      SUBRING_GENERATED))))] THEN
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `c:B = ring_0 l` THENL
     [DISJ2_TAC THEN EXISTS_TAC `ring_0 l:B` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `c:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `c:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `curve_ord l v (c:B) = &0` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_mul l (c:B) (ring_inv l b)` THEN
    SUBGOAL_THEN `ring_inv l (b:B) IN ring_carrier l /\
                  ~(ring_inv l b = ring_0 l)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                     `c:B`; `ring_inv l b:B`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `b:B`]
        CURVE_ORD_INV) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      UNDISCH_TAC `&0 <= curve_ord l v (c:B)` THEN
      UNDISCH_TAC `~(curve_ord l v (c:B) = &0)` THEN INT_ARITH_TAC;
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (r:B ring) b ib = ring_1 r
        ==> c = ring_mul r b (ring_mul r c ib)`)) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(subring_generated l (v:B->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated l (v:B->bool),
                      subring_generated l' (w:C->bool)) (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                 RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:(1->num)->B) IN ring_carrier(poly_ring (subring_generated l v) (:1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_CARRIER_POLY_SUBRING_GENERATED; IN_INTER;
                 IN_ELIM_THM] THEN
    X_GEN_TAC `m:1->num` THEN
    SUBST1_TAC(SPEC `m:1->num` FUN_ONE_EQ_ONE) THEN
    REWRITE_TAC[GSYM COEFF] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `v:B->bool`;
                   `w:C->bool`; `g:(1->num)->B`; `z:C`]
      CURVE_ROOT_IN_PLACE) THEN
    ASM_REWRITE_TAC[MONIC_SUBRING_GENERATED;
                    POLY_EXTEND_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (subring_generated l v) (:1),
                       subring_generated l' w)
     (poly_extend (subring_generated l v,subring_generated l' w) (j:B->C)
        (\u:1. z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (subring_generated l v) (:1))
        ==> poly_extend (subring_generated l v,subring_generated l' w)
              (j:B->C) (\u:1. z) p =
            poly_extend (l,l') j (\u. z) p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(1->num)->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `l':C ring`;
                   `w:C->bool`; `j:B->C`; `(:1)`; `\u:1. (z:C)`;
                   `p:(1->num)->B`] POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. poly_extend (subring_generated l v,subring_generated l' w)
          (j:B->C) (\u:1. z) p IN w`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
                   `subring_generated l' (w:C->bool)`; `j:B->C`;
                   `p:(1->num)->B`; `\u:1. (z:C)`] POLY_EXTEND) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (subring_generated l v,subring_generated l' w) (j:B->C)
      (\u:1. z) (poly_const (subring_generated l v) b) = j b`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_EXTEND_CONST THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  ABBREV_TAC
   `E = poly_extend (subring_generated l v,subring_generated l' w) (j:B->C)
          (\u:1. z)` THEN
  ABBREV_TAC
   `J = {p | p IN ring_carrier(poly_ring (subring_generated l v) (:1)) /\
             (E:((1->num)->B)->C) p IN
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}}` THEN
  SUBGOAL_THEN
   `ring_ideal (poly_ring (subring_generated l v) (:1))
      (J:((1->num)->B)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `subring_generated l' (w:C->bool)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
      CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL o
      check (fun th -> concl th =
        `curve_place (k,l') ((j:B->C) o (h:A->B)) w`));
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. y IN w ==> y IN ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN v ==> y IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_const (subring_generated l v) (b:B) IN (J:((1->num)->B)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[POLY_CONST; CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(j:B->C) b`] CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:(1->num)->B) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deriv l (g:(1->num)->B) IN
    ring_carrier(poly_ring (subring_generated l v) (:1))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `poly_deriv l (g:(1->num)->B) =
                  poly_deriv (subring_generated l v) g` SUBST1_TAC THENL
     [REWRITE_TAC[POLY_DERIV_SUBRING_GENERATED]; ALL_TAC] THEN
    MATCH_MP_TAC POLY_DERIV_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(poly_deriv (subring_generated l v) (g:(1->num)->B) IN J)`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_DERIV_SUBRING_GENERATED] THEN
    EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`;
                   `poly_extend (l,l') (j:B->C) (\u:1. z)
                      (poly_deriv l (g:(1->num)->B))`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_REWRITE_TAC[POLY_EXTEND] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `b:B`;
                 `J:((1->num)->B)->bool`; `g:(1->num)->B`]
    POLY_SIMPLE_ROOT_IDEAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MONIC_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->B` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "key")))) THEN
  SUBGOAL_THEN
   `~((E:((1->num)->B)->C) q = ring_0 l') /\ curve_ord l' w (E q) = &0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((q:(1->num)->B) IN J)` THEN EXPAND_TAC "J" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(E:((1->num)->B)->C) q`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(E:((1->num)->B)->C) g = ring_0 l'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "agree" o ONCE_REWRITE_RULE[GSYM I_THM] o
    check (fun th -> is_forall(concl th) &&
     can (find_term ((=) `poly_extend (l,l') (j:B->C) (\u:1. z)`))
         (concl th))) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier(poly_ring (subring_generated l v) (:1)) /\
          y IN ring_carrier(poly_ring (subring_generated l v) (:1))
          ==> (E:((1->num)->B)->C)
                (ring_mul (poly_ring (subring_generated l v) (:1)) x y) =
              ring_mul l' (E x) (E y) /\
              E (ring_add (poly_ring (subring_generated l v) (:1)) x y) =
              ring_add l' (E x) (E y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`poly_ring (subring_generated l (v:B->bool)) (:1)`;
                   `subring_generated l' (w:C->bool)`;
                   `E:((1->num)->B)->C`] RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`poly_ring (subring_generated l (v:B->bool)) (:1)`;
                   `subring_generated l' (w:C->bool)`;
                   `E:((1->num)->B)->C`] RING_HOMOMORPHISM_ADD) THEN
    ASM_SIMP_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
                   SUBRING_GENERATED))));
                 CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
                   SUBRING_GENERATED))))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier(poly_ring (subring_generated l v) (:1)) /\
        ~((E:((1->num)->B)->C) f = ring_0 l') /\ &0 < curve_ord l' w (E f)
        ==> ?t. t IN ring_carrier(poly_ring (subring_generated l v) (:1)) /\
                ring_mul l' (E f) (E q) = ring_mul l' ((j:B->C) b) (E t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:(1->num)->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:(1->num)->B) IN J` ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`; `(E:((1->num)->B)->C) f`]
        CURVE_PLACE_UNIT_ORD) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "key" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(f:(1->num)->B) IN J`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `s:(1->num)->B`
      (X_CHOOSE_THEN `t:(1->num)->B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `t:(1->num)->B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `E:((1->num)->B)->C` o
      check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
        is_comb(rator(lhs(concl th))) &&
        rator(rator(lhs(concl th))) =
        `ring_mul (poly_ring (subring_generated l (v:B->bool)) (:1))`)) THEN
    ASM_SIMP_TAC[RING_MUL; POLY_CONST; CARRIER_SUBRING_GENERATED_SUBRING;
                 RING_MUL_RZERO; RING_ADD_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`;
                 `ring_carrier
                   (poly_ring (subring_generated l (v:B->bool)) (:1))`;
                 `E:((1->num)->B)->C`; `q:(1->num)->B`; `(j:B->C) b`;
                 `e:num`] CURVE_ORD_POLY_EVAL_MULTIPLE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `?N. !m. ~((p0:(1->num)->B) m = ring_0 l)
            ==> num_of_int(abs(curve_ord l v (p0 m))) <= N`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `IMAGE (\m. num_of_int(abs(curve_ord l v ((p0:(1->num)->B) m))))
            {m | ~(p0 m = ring_0 l)}` num_FINITE) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN
    UNDISCH_TAC `(p0:(1->num)->B) IN ring_carrier(poly_ring l (:1))` THEN
    REWRITE_TAC[GSYM RING_POLYNOMIAL; ring_polynomial] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (b:B) N IN ring_carrier l /\ ~(ring_pow l b N = ring_0 l) /\
    curve_ord l v (ring_pow l b N) = &N`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `b:B`;
                   `N:num`] CURVE_ORD_POW) THEN
    ASM_SIMP_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. (p0:(1->num)->B) m IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(p0:(1->num)->B) IN ring_carrier(poly_ring l (:1))` THEN
    SIMP_TAC[GSYM RING_POLYNOMIAL; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  ABBREV_TAC
   `p6 = ring_mul (poly_ring l (:1)) (poly_const l (ring_pow l (b:B) N))
           (p0:(1->num)->B)` THEN
  SUBGOAL_THEN
   `(p6:(1->num)->B) IN ring_carrier(poly_ring (subring_generated l v) (:1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_CARRIER_POLY_SUBRING_GENERATED; IN_INTER;
                 IN_ELIM_THM] THEN
    EXPAND_TAC "p6" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; POLY_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (poly_ring l (:1)) (poly_const l (ring_pow l (b:B) N)) p0 =
      \m. ring_mul l (ring_pow l b N) ((p0:(1->num)->B) m)`
    SUBST1_TAC THENL
     [REWRITE_TAC[POLY_RING_CLAUSES] THEN MATCH_MP_TAC POLY_MUL_CONST THEN
      ASM_REWRITE_TAC[RING_POLYNOMIAL];
      ALL_TAC] THEN
    X_GEN_TAC `m:1->num` THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `(p0:(1->num)->B) m = ring_0 l` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `ring_pow l (b:B) N`; `(p0:(1->num)->B) m`]
      CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:1->num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `num_of_int`)) (concl th))) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(E:((1->num)->B)->C) p6 = ring_mul l' ((j:B->C) (ring_pow l b N)) vp`
  ASSUME_TAC THENL
   [REMOVE_THEN "agree" (MP_TAC o SPEC `p6:(1->num)->B` o
      REWRITE_RULE[I_THM]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `p6:(1->num)->B`)) THEN
    MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `(:1)`; `j:B->C`;
                   `\u:1. (z:C)`] RING_HOMOMORPHISM_POLY_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`poly_ring (l:B ring) (:1)`; `l':C ring`;
                   `poly_extend (l,l') (j:B->C) (\u:1. z)`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`poly_const l (ring_pow l (b:B) N):(1->num)->B`;
      `p0:(1->num)->B`]) THEN
    ASM_REWRITE_TAC[POLY_CONST] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:B->C) (ring_pow l b N) IN ring_carrier l' /\
    ~(j (ring_pow l b N) = ring_0 l') /\ ~(vp = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`;
                     `ring_pow l (b:B) N`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `curve_ord l' w (vp:C) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`e * N + 1`; `p6:(1->num)->B`] o
    check (fun th -> is_forall(concl th) &&
     can (find_term ((=) `(divides):num->num->bool`)) (concl th))) THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `(j:B->C) (ring_pow l b N)`; `vp:C`]
      CURVE_ORD_MUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL];
    REWRITE_TAC[NUMBER_RULE `(e:num) divides e * N + 1 <=> e divides 1`;
                DIVIDES_ONE]]);;

let CURVE_DIVISOR_PUSHFORWARD_SINGLE_ALGCLOSED = prove
 (`!k l l' (h:A->B) (j:B->C) w.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ field_extension (k,l') (j o h) /\
        curve_over (k,l) h /\
        algebraic_extension (l,l') j /\ finite_extension (l,l') j /\
        curve_place (k,l') (j o h) w
        ==> curve_divisor_pushforward (l,l') j (frag_of w) =
            frag_of {y | y IN ring_carrier l /\ j y IN w}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[curve_divisor_pushforward; FRAG_EXTEND_OF] THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B)
                  {y | y IN ring_carrier l /\ (j:B->C) y IN w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `l':C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l,l') (j:B->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->C) y IN w}` THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_DEGREE_RESTRICT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_POS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = residue_degree (subring_generated l v,subring_generated l' w)
         (j:B->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  THEN
  SUBGOAL_THEN `curve_place_degree (k,l) (h:A->B) v = 1` SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[curve_over];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `f = 1` SUBST1_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `f:num`)) THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[FRAG_MODULE `frag_cmul (&1) (x:A frag) = x`]]);;
