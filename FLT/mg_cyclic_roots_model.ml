(* ========================================================================= *)
(* THE CYCLIC SUBGROUPS OF AN ELLIPTIC CURVE WITH TRANSCENDENTAL INVARIANT   *)
(* AND THE ROOTS OF THE MODULAR POLYNOMIAL: THE MODEL.                       *)
(*                                                                           *)
(* Let k0 be a field, N not 0 in k0, and (c,m) modular polynomial data of    *)
(* level N: integers c a b, zero beyond m, with Phi(X,Y) = sum c a b X^b Y^a *)
(* monic of degree dedekind_psi N in Y and Phi(j(q),j(q^N)) = 0. Write Fr    *)
(* for the field of rational functions fraction_ring (poly_ring k0 (:1)).    *)
(*                                                                           *)
(*  - ring_zpoly2 r c m x y: the value Phi(x,y) in a ring r (the constant    *)
(*    laurent_zpoly2 is its instance at a field of Laurent                   *)
(*    series).                                                               *)
(*  - CYCLIC_ROOTS_HAS_SIZE: in an algebraically closed field r over k0 the  *)
(*    polynomial Phi(x,Y), x transcendental over k0, has dedekind_psi N      *)
(*    roots (the theorem that Phi is separable over Fr).                     *)
(*  - CYCLIC_ROOTS_OF_ONE_ROOT: let l be algebraically closed and algebraic  *)
(*    over Fr by G, t the image of X, E a Weierstrass curve over l whose     *)
(*    coefficients the automorphisms of l over Fr fix, and let Phi be        *)
(*    irreducible over Fr. If the invariant of the quotient of E by ONE      *)
(*    cyclic subgroup of N elements is a root of Phi(t,Y), then the          *)
(*    invariant of the quotient is a root for EVERY cyclic subgroup of N     *)
(*    elements, and it is one to one on them. (The automorphisms carry       *)
(*    subgroups and invariants along; the orbit of a root of an irreducible  *)
(*    polynomial is the set of all roots; there are dedekind_psi N roots     *)
(*    and dedekind_psi N subgroups.)                                         *)
(*  - CYCLIC_ROOTS_MODEL: such l, G and E = ec_ofj l t exist for every k0:   *)
(*    the model of the function field of X_0(N) over an algebraic closure    *)
(*    of k0 (FLT/mg_x0moduli_model.ml) gives the one subgroup, with          *)
(*    the image of j(q^N) as the invariant of its quotient.                  *)
(*                                                                           *)
(*    CYCLIC_ROOTS_OF_MODEL is the same with the model as an antecedent.     *)
(*                                                                           *)
(* The irreducibility of Phi over Fr is an antecedent wherever it is used.   *)
(*                                                                           *)
(* General lemmas: ring_zpoly2 with RING_ZPOLY2_HOMOMORPHISM,                *)
(* RATFUNC_FIELD_EMBEDDING (the field of rational functions in a field       *)
(* with a transcendental element), IMAGE_EQ_INJECTIVE_OF_CARD_EQ (a          *)
(* count) and EC_MAP_AUTOMORPHISM_FIXING_CURVE (an automorphism of an        *)
(* algebraically closed field that fixes the coefficients acts on the        *)
(* curve and on the invariants of Velu's quotients by sets of its            *)
(* points).                                                                  *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface is restored at the end.                        *)
(* ========================================================================= *)

let mg_cyclic_roots_model_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_model.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_conj.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/polyrange.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_cosetslice.ml";;
type_invention_error := false;;
needs "FLT/curveprincipal.ml";;

let mg_cyclic_roots_model_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* (Library/ringtheory.ml) The value in a ring r, at (x,y), of the           *)
(* polynomial in two variables with the integer coefficients c a b, a and b  *)
(* up to m: the sum of c a b x^b y^a. It commutes with homomorphisms.        *)
(* ------------------------------------------------------------------------- *)

let ring_zpoly2 = new_definition
 `ring_zpoly2 (r:A ring) (c:num->num->int) m x y =
    ring_sum r (0..m)
     (\a. ring_mul r
           (ring_sum r (0..m)
             (\b. ring_mul r (ring_of_int r (c a b)) (ring_pow r x b)))
           (ring_pow r y a))`;;

let RING_ZPOLY2 = prove
 (`!(r:A ring) c m x y. ring_zpoly2 r c m x y IN ring_carrier r`,
  REWRITE_TAC[ring_zpoly2; RING_SUM]);;

let RING_ZPOLY2_HOMOMORPHISM = prove
 (`!(r:A ring) (r':B ring) f c m x y.
        ring_homomorphism (r,r') f /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> f (ring_zpoly2 r c m x y) = ring_zpoly2 r' c m (f x) (f y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_zpoly2] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `f:A->B`; `0..m`;
    `\a:num. ring_sum r (0..m)
              (\b. ring_mul r (ring_of_int (r:A ring) (c a b))
                              (ring_pow r x b))`;
    `\a:num. ring_pow (r:A ring) y a`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_SUM; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `f:A->B`; `0..m`;
    `\b:num. ring_of_int (r:A ring) (c (a:num) b)`;
    `\b:num. ring_pow (r:A ring) x b`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_OF_INT; RING_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC
   [MATCH_MP RING_HOMOMORPHISM_POW
     (ASSUME `ring_homomorphism (r:A ring,r':B ring) f`);
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ASSUME `ring_homomorphism (r:A ring,r':B ring) f`)]);;

let RING_ZPOLY2_SUBFIELD_GENERATED = prove
 (`!(k:A ring) s c m x y.
        x IN ring_carrier (subfield_generated k s) /\
        y IN ring_carrier (subfield_generated k s)
        ==> ring_zpoly2 (subfield_generated k s) c m x y =
            ring_zpoly2 k c m x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) s`; `k:A ring`; `I:A->A`;
    `c:num->num->int`; `m:num`; `x:A`; `y:A`]
   RING_ZPOLY2_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_I; I_THM]);;

let LAURENT_ZPOLY2_EQ_RING_ZPOLY2 = prove
 (`!(k:A ring) c m x y.
        field k
        ==> laurent_zpoly2 k c m x y = ring_zpoly2 (laurent_field k) c m x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LAURENT_ZPOLY2; ring_zpoly2] THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
   (CONJUNCT1(MATCH_MP LAURENT_CONST (ASSUME `field (k:A ring)`)))]);;

(* ------------------------------------------------------------------------- *)
(* (FLT/curveprincipal.ml) The field of rational functions over k0 in        *)
(* a field r over k0, with X going to a transcendental element x: a form of  *)
(* RATFUNC_SUBFIELD_ISOMORPHISM with a homomorphism into r itself.           *)
(* ------------------------------------------------------------------------- *)

let RATFUNC_FIELD_EMBEDDING = prove
 (`!(k0:A ring) (r:B ring) hh x.
        field k0 /\ field r /\ ring_homomorphism (k0,r) hh /\
        transcendental_over (k0,r) hh x
        ==> ?G. field_extension (fraction_ring (poly_ring k0 (:1)),r) G /\
                (!a. a IN ring_carrier k0
                     ==> G (ring_fractionate (poly_ring k0 (:1))
                             {y | ring_regular (poly_ring k0 (:1)) y}
                             (poly_const k0 a)) = hh a) /\
                G (ring_fractionate (poly_ring k0 (:1))
                    {y | ring_regular (poly_ring k0 (:1)) y}
                    (poly_var k0 one)) = x /\
                IMAGE G (ring_carrier (fraction_ring (poly_ring k0 (:1))))
                SUBSET
                ring_carrier
                 (subfield_generated r
                   (x INSERT IMAGE hh (ring_carrier k0)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (k0:A ring,r:B ring) hh` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `r:B ring`; `hh:A->B`; `x:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `G:(((1->num)->A)#((1->num)->A)->bool)->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
  STRIP_TAC THEN
  EXISTS_TAC `G:(((1->num)->A)#((1->num)->A)->bool)->B` THEN
  ASM_REWRITE_TAC[field_extension] THEN
  ASM_SIMP_TAC[RATFUNC_BASICS] THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[RATFUNC_BASICS; FIELD_IMP_NONTRIVIAL_RING]);;

(* ========================================================================= *)
(* THE MODULAR POLYNOMIAL OVER THE FIELD OF RATIONAL FUNCTIONS.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The polynomial of the data (c,m) over Fr = fraction_ring (poly_ring k0    *)
(* (:1)), in the form of MODULAR_POLYNOMIAL_DATA_RATFUNC_SEPARABLE_OF_       *)
(* NATCAST_NONZERO: it is a polynomial, not 0, of degree dedekind_psi N.     *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_POLY = prove
 (`!(k0:A ring) N (c:num->num->int) m.
        field k0 /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0)
        ==> (\v:1->num.
                ring_fractionate (poly_ring k0 (:1))
                  {y | ring_regular (poly_ring k0 (:1)) y}
                  (\u:1->num. ring_of_int k0 (c (v one) (u one)))) IN
            ring_carrier
             (poly_ring (fraction_ring (poly_ring k0 (:1))) (:1)) /\
            ~((\v:1->num.
                ring_fractionate (poly_ring k0 (:1))
                  {y | ring_regular (poly_ring k0 (:1)) y}
                  (\u:1->num. ring_of_int k0 (c (v one) (u one)))) =
              poly_0 (fraction_ring (poly_ring k0 (:1)))) /\
            poly_deg (fraction_ring (poly_ring k0 (:1)))
             (\v:1->num.
                ring_fractionate (poly_ring k0 (:1))
                  {y | ring_regular (poly_ring k0 (:1)) y}
                  (\u:1->num. ring_of_int k0 (c (v one) (u one)))) =
            dedekind_psi N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `frc = ring_fractionate (poly_ring (k0:A ring) (:1))
           {y | ring_regular (poly_ring k0 (:1)) y}` THEN
  ABBREV_TAC `Fr = fraction_ring (poly_ring (k0:A ring) (:1))` THEN
  SUBGOAL_THEN
   `field (Fr:(((1->num)->A)#((1->num)->A)->bool)ring) /\
    ring_homomorphism (poly_ring (k0:A ring) (:1),Fr) frc`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Fr"; "frc"] THEN ASM_SIMP_TAC[RATFUNC_BASICS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one))) IN
        ring_carrier (poly_ring k0 (:1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `\b:num. ring_of_int (k0:A ring) (c (a:num) b)`;
      `m:num`] POLY_RING_OF_COEFFS) THEN
    ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
         (\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one))) IN
        ring_carrier Fr`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k0:A ring) (:1)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. dedekind_psi N < a
        ==> (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
             (\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one))) =
            ring_0 Fr`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one))) =
      ring_0 (poly_ring k0 (:1))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_OF_INT_0; POLY_RING; poly_0; poly_const; COND_ID];
      ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
     (\u:1->num. ring_of_int (k0:A ring) (c (dedekind_psi N) (u one))) =
    ring_1 Fr`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\u:1->num. ring_of_int (k0:A ring) (c (dedekind_psi N) (u one))) =
      ring_1 (poly_ring k0 (:1))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[POLY_RING; poly_1; poly_const; monomial_1;
                      FUN_EQ_THM; FORALL_ONE_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_OF_INT_0; RING_OF_INT_1];
      ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Fr:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `\a:num. (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
              (\u:1->num. ring_of_int (k0:A ring) (c a (u one)))`;
    `dedekind_psi N`] POLY_RING_OF_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM
     `coeff (dedekind_psi N):
      ((1->num)->((1->num)->A)#((1->num)->A)->bool)
      ->((1->num)->A)#((1->num)->A)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COEFF; poly_0; poly_const; COND_ID] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Fr:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `\v:1->num. (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
                 (\u:1->num. ring_of_int (k0:A ring) (c (v one) (u one)))`;
    `dedekind_psi N`] POLY_DEG_EQ_COEFF_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `d:num` THEN REWRITE_TAC[GSYM NOT_LT] THEN
    ONCE_REWRITE_TAC[TAUT `(~p ==> ~q) <=> (q ==> p)`] THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* The value of the image polynomial: for a homomorphism G of Fr into a      *)
(* ring r that takes X to x and is hh on the constants, the image of the     *)
(* polynomial of the data under G has at z the value ring_zpoly2 r c m x z.  *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_POLY_EVAL =
  let lemma = prove
   (`!(r:A ring) (r':B ring) (h:A->B) x (f:num->A) n.
          ring_homomorphism (r,r') h /\ x IN ring_carrier r' /\
          (!d. f d IN ring_carrier r) /\ (!d. n < d ==> f d = ring_0 r)
          ==> poly_extend (r,r') h (\v:1. x) (\u:1->num. f (u one)) =
              ring_sum r' (0..n)
               (\i. ring_mul r' (h (f i)) (ring_pow r' x i))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `f:num->A`; `n:num`] POLY_RING_OF_COEFFS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `r':B ring`; `h:A->B`; `\v:1. (x:B)`;
      `\u:1->num. (f:num->A) (u one)`; `n:num`]
     POLY_EXTEND_UNIVARIATE_LE) THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(k0:A ring) (r:B ring) G hh x (c:num->num->int) m z.
        field k0 /\
        ring_homomorphism (fraction_ring (poly_ring k0 (:1)),r) G /\
        ring_homomorphism (k0,r) hh /\
        (!a. a IN ring_carrier k0
             ==> G (ring_fractionate (poly_ring k0 (:1))
                     {y | ring_regular (poly_ring k0 (:1)) y}
                     (poly_const k0 a)) = hh a) /\
        G (ring_fractionate (poly_ring k0 (:1))
            {y | ring_regular (poly_ring k0 (:1)) y}
            (poly_var k0 one)) = x /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        x IN ring_carrier r /\ z IN ring_carrier r
        ==> poly_eval r
             (G o (\v:1->num.
                     ring_fractionate (poly_ring k0 (:1))
                       {y | ring_regular (poly_ring k0 (:1)) y}
                       (\u:1->num. ring_of_int k0 (c (v one) (u one)))))
             z =
            ring_zpoly2 r c m x z`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `frc = ring_fractionate (poly_ring (k0:A ring) (:1))
             {y | ring_regular (poly_ring k0 (:1)) y}` THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (poly_ring (k0:A ring) (:1),fraction_ring (poly_ring k0 (:1))) frc`
    ASSUME_TAC THENL
     [EXPAND_TAC "frc" THEN ASM_SIMP_TAC[RATFUNC_BASICS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism (poly_ring (k0:A ring) (:1),r:B ring)
       ((G:(((1->num)->A)#((1->num)->A)->bool)->B) o frc)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring (poly_ring (k0:A ring) (:1))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i:1. (G:(((1->num)->A)#((1->num)->A)->bool)->B)
            (frc (poly_var (k0:A ring) i)) = x`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:1` THEN SUBST1_TAC(ISPEC `i:1` one) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. (\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one))) IN
          ring_carrier (poly_ring k0 (:1))`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:num` THEN
      MP_TAC(ISPECL
       [`k0:A ring`; `\b:num. ring_of_int (k0:A ring) (c (a:num) b)`;
        `m:num`] POLY_RING_OF_COEFFS) THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. (G:(((1->num)->A)#((1->num)->A)->bool)->B)
          (frc (\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one)))) =
          ring_sum r (0..m)
           (\b. ring_mul r (ring_of_int (r:B ring) (c a b))
                           (ring_pow r x b))`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:num` THEN
      MP_TAC(ISPECL
       [`k0:A ring`; `r:B ring`; `(:1)`; `hh:A->B`; `\w:1. (x:B)`;
        `(G:(((1->num)->A)#((1->num)->A)->bool)->B) o
         (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)`;
        `\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one))`]
       POLY_EXTEND_UNIQUE) THEN
      ASM_REWRITE_TAC[o_THM; IN_UNIV] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`k0:A ring`; `r:B ring`; `hh:A->B`; `x:B`;
        `\b:num. ring_of_int (k0:A ring) (c (a:num) b)`; `m:num`]
       lemma) THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_0] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism (k0:A ring,r:B ring) hh`)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
           (\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one))) IN
          ring_carrier (fraction_ring (poly_ring k0 (:1)))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `poly_ring (k0:A ring) (:1)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. m < a
          ==> (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
               (\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one))) =
              ring_0 (fraction_ring (poly_ring k0 (:1)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(\u:1->num. ring_of_int (k0:A ring) (c (a:num) (u one))) =
        ring_0 (poly_ring k0 (:1))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_OF_INT_0; POLY_RING; poly_0; poly_const; COND_ID];
        ASM_SMT_TAC[RING_HOMOMORPHISM_0]];
      ALL_TAC] THEN
    REWRITE_TAC[poly_eval; poly_evaluate] THEN
    MP_TAC(ISPECL
     [`fraction_ring (poly_ring (k0:A ring) (:1))`; `r:B ring`; `r:B ring`;
      `G:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`; `\v:1. (z:B)`;
      `\v:1->num.
          (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
          (\u:1->num. ring_of_int (k0:A ring) (c (v one) (u one)))`]
     POLY_EXTEND_COMPOSE_COEFFS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_O_ID] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`fraction_ring (poly_ring (k0:A ring) (:1))`; `r:B ring`;
      `G:(((1->num)->A)#((1->num)->A)->bool)->B`; `z:B`;
      `\a:num. (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
                (\u:1->num. ring_of_int (k0:A ring) (c a (u one)))`;
      `m:num`] lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_zpoly2]);;

(* ------------------------------------------------------------------------- *)
(* The roots number dedekind_psi N: in an algebraically closed field r over  *)
(* Fr by G, the roots z of ring_zpoly2 r c m x z, x the image of X, are      *)
(* dedekind_psi N (the polynomial is separable over Fr:                      *)
(* MODULAR_POLYNOMIAL_DATA_RATFUNC_SEPARABLE_OF_NATCAST_NONZERO; a separable *)
(* polynomial has as many roots as its degree).                              *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_COUNT = prove
 (`!(k0:A ring) N (c:num->num->int) m (r:B ring) G hh x.
        field k0 /\ ~(ring_of_num k0 N = ring_0 k0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        algebraically_closed_field r /\
        field_extension (fraction_ring (poly_ring k0 (:1)),r) G /\
        ring_homomorphism (k0,r) hh /\
        (!a. a IN ring_carrier k0
             ==> G (ring_fractionate (poly_ring k0 (:1))
                     {y | ring_regular (poly_ring k0 (:1)) y}
                     (poly_const k0 a)) = hh a) /\
        G (ring_fractionate (poly_ring k0 (:1))
            {y | ring_regular (poly_ring k0 (:1)) y}
            (poly_var k0 one)) = x /\
        x IN ring_carrier r
        ==> {z | z IN ring_carrier r /\ ring_zpoly2 r c m x z = ring_0 r}
            HAS_SIZE dedekind_psi N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`]
    CYCLIC_ROOTS_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_RATFUNC_SEPARABLE_OF_NATCAST_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier r
        ==> poly_eval r
             ((G:(((1->num)->A)#((1->num)->A)->bool)->B) o
              (\v:1->num.
                  ring_fractionate (poly_ring (k0:A ring) (:1))
                    {y | ring_regular (poly_ring k0 (:1)) y}
                    (\u:1->num. ring_of_int k0 (c (v one) (u one)))))
             z =
            ring_zpoly2 (r:B ring) c m x z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC CYCLIC_ROOTS_POLY_EVAL THEN EXISTS_TAC `hh:A->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = \v:1->num.
           ring_fractionate (poly_ring (k0:A ring) (:1))
             {y | ring_regular (poly_ring k0 (:1)) y}
             (\u:1->num. ring_of_int k0 (c (v one) (u one)))` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier r /\ ring_zpoly2 (r:B ring) c m x z = ring_0 r} =
    {z | z IN ring_carrier r /\
         poly_eval r
          ((G:(((1->num)->A)#((1->num)->A)->bool)->B) o
           (P:(1->num)->((1->num)->A)#((1->num)->A)->bool)) z = ring_0 r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:B` THEN
    ASM_CASES_TAC `(z:B) IN ring_carrier r` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE] THEN
  MP_TAC(ISPECL
   [`G:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `fraction_ring (poly_ring (k0:A ring) (:1))`; `r:B ring`;
    `P:(1->num)->((1->num)->A)#((1->num)->A)->bool`]
   POLY_ROOT_BOUND_EXTENSION) THEN
  MP_TAC(ISPECL
   [`G:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `fraction_ring (poly_ring (k0:A ring) (:1))`; `r:B ring`;
    `P:(1->num)->((1->num)->A)#((1->num)->A)->bool`]
   POLY_SEPARABLE_ROOT_COUNT_EQ) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for an algebraically closed field r over k0 and an element x of  *)
(* r that is transcendental over k0.                                         *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_HAS_SIZE = prove
 (`!(k0:A ring) N (c:num->num->int) m (r:B ring) hh x.
        field k0 /\ ~(ring_of_num k0 N = ring_0 k0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        algebraically_closed_field r /\ ring_homomorphism (k0,r) hh /\
        transcendental_over (k0,r) hh x
        ==> {z | z IN ring_carrier r /\ ring_zpoly2 r c m x z = ring_0 r}
            HAS_SIZE dedekind_psi N`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k0:A ring`; `r:B ring`; `hh:A->B`; `x:B`]
    RATFUNC_FIELD_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `G:(((1->num)->A)#((1->num)->A)->bool)->B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC CYCLIC_ROOTS_COUNT THEN
  MAP_EVERY EXISTS_TAC
   [`k0:A ring`; `G:(((1->num)->A)#((1->num)->A)->bool)->B`; `hh:A->B`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `transcendental_over (k0:A ring,r:B ring) hh x` THEN
  SIMP_TAC[transcendental_over]);;

(* ========================================================================= *)
(* THE GALOIS STEP.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A finite set t inside the image of a finite set s with as many elements   *)
(* as s is the whole image, and the map is one to one on s.                  *)
(* ------------------------------------------------------------------------- *)

let IMAGE_EQ_INJECTIVE_OF_CARD_EQ = prove
 (`!(f:A->B) s t.
        FINITE s /\ FINITE t /\ CARD t = CARD s /\ t SUBSET IMAGE f s
        ==> IMAGE f s = t /\
            (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->B) s = t` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_LE THEN
    ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->B`; `s:A->bool`] CARD_IMAGE_EQ_INJ) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism of an algebraically closed field that fixes the           *)
(* coefficients of a Weierstrass curve acts on its points by a               *)
(* homomorphism that is one to one, and the invariant of Velu's quotient     *)
(* by the image of a set of points is the image of the invariant             *)
(* (VELU_JINV_MONOMORPHISM at the field itself).                             *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_AUTOMORPHISM_FIXING_CURVE = prove
 (`!(l:A ring) sg a1 a2 a3 a4 a6.
        algebraically_closed_field l /\ ring_automorphism l sg /\
        a1 IN ring_carrier l /\ a2 IN ring_carrier l /\
        a3 IN ring_carrier l /\ a4 IN ring_carrier l /\
        a6 IN ring_carrier l /\
        sg a1 = a1 /\ sg a2 = a2 /\ sg a3 = a3 /\ sg a4 = a4 /\ sg a6 = a6
        ==> group_homomorphism
             (ec_group (l,a1,a2,a3,a4,a6),ec_group (l,a1,a2,a3,a4,a6))
             (ec_map sg) /\
            (!p q. p IN group_carrier (ec_group (l,a1,a2,a3,a4,a6)) /\
                   q IN group_carrier (ec_group (l,a1,a2,a3,a4,a6)) /\
                   ec_map sg p = ec_map sg q
                   ==> p = q) /\
            (!H. H SUBSET group_carrier (ec_group (l,a1,a2,a3,a4,a6))
                 ==> ec_jinv
                      (ec_velu (l,a1,a2,a3,a4,a6) (IMAGE (ec_map sg) H)) =
                     sg (ec_jinv (ec_velu (l,a1,a2,a3,a4,a6) H)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_monomorphism (l:A ring,l) sg /\ ring_homomorphism (l,l) sg`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (l:A ring) sg` THEN
    REWRITE_TAC[ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:A ring`; `l:A ring`; `sg:A->A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
      `a6:A`] EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN ASM_SIMP_TAC[EC_GROUP] THEN REWRITE_TAC[IN] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:A ring`; `l:A ring`; `sg:A->A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
      `a6:A`; `p:(A#A)option`; `q:(A#A)option`]
     EC_MAP_MONOMORPHISM_INJECTIVE) THEN
    ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:A ring`; `l:A ring`; `sg:A->A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
      `a6:A`; `H:(A#A)option->bool`]
     VELU_JINV_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* From one root to all: l algebraically closed and algebraic over Fr by G,  *)
(* a Weierstrass curve over l whose coefficients the automorphisms of l      *)
(* over Fr fix, and the polynomial of the data irreducible over Fr. If the   *)
(* invariant of the quotient by one cyclic subgroup C0 of N elements is a    *)
(* root of the polynomial at t = G X, then so is the invariant of the        *)
(* quotient by every cyclic subgroup of N elements, and the invariant is     *)
(* one to one on these subgroups.                                            *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_OF_ONE_ROOT = prove
 (`!(k0:A ring) N (c:num->num->int) m (l:B ring) G a1 a2 a3 a4 a6 C0.
        field k0 /\ ~(ring_of_num k0 N = ring_0 k0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        ring_irreducible
         (poly_ring (fraction_ring (poly_ring k0 (:1))) (:1))
         (\v:1->num.
             ring_fractionate (poly_ring k0 (:1))
               {y | ring_regular (poly_ring k0 (:1)) y}
               (\u:1->num. ring_of_int k0 (c (v one) (u one)))) /\
        algebraically_closed_field l /\
        algebraic_extension (fraction_ring (poly_ring k0 (:1)),l) G /\
        a1 IN ring_carrier l /\ a2 IN ring_carrier l /\
        a3 IN ring_carrier l /\ a4 IN ring_carrier l /\
        a6 IN ring_carrier l /\
        ~(ec_disc (l,a1,a2,a3,a4,a6) = ring_0 l) /\
        (!sg. sg IN group_carrier
                     (galois_group (fraction_ring (poly_ring k0 (:1)),l) G)
              ==> sg a1 = a1 /\ sg a2 = a2 /\ sg a3 = a3 /\ sg a4 = a4 /\
                  sg a6 = a6) /\
        C0 subgroup_of ec_group (l,a1,a2,a3,a4,a6) /\
        cyclic_group (subgroup_generated (ec_group (l,a1,a2,a3,a4,a6)) C0) /\
        C0 HAS_SIZE N /\
        ec_jinv (ec_velu (l,a1,a2,a3,a4,a6) C0) IN ring_carrier l /\
        ring_zpoly2 l c m
         (G (ring_fractionate (poly_ring k0 (:1))
              {y | ring_regular (poly_ring k0 (:1)) y} (poly_var k0 one)))
         (ec_jinv (ec_velu (l,a1,a2,a3,a4,a6) C0)) = ring_0 l
        ==> (!H. H subgroup_of ec_group (l,a1,a2,a3,a4,a6) /\
                 cyclic_group
                  (subgroup_generated (ec_group (l,a1,a2,a3,a4,a6)) H) /\
                 H HAS_SIZE N
                 ==> ec_jinv (ec_velu (l,a1,a2,a3,a4,a6) H) IN
                     ring_carrier l /\
                     ring_zpoly2 l c m
                      (G (ring_fractionate (poly_ring k0 (:1))
                           {y | ring_regular (poly_ring k0 (:1)) y}
                           (poly_var k0 one)))
                      (ec_jinv (ec_velu (l,a1,a2,a3,a4,a6) H)) =
                     ring_0 l) /\
            (!H H'. H subgroup_of ec_group (l,a1,a2,a3,a4,a6) /\
                    cyclic_group
                     (subgroup_generated (ec_group (l,a1,a2,a3,a4,a6)) H) /\
                    H HAS_SIZE N /\
                    H' subgroup_of ec_group (l,a1,a2,a3,a4,a6) /\
                    cyclic_group
                     (subgroup_generated (ec_group (l,a1,a2,a3,a4,a6)) H') /\
                    H' HAS_SIZE N /\
                    ec_jinv (ec_velu (l,a1,a2,a3,a4,a6) H) =
                    ec_jinv (ec_velu (l,a1,a2,a3,a4,a6) H')
                    ==> H = H')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC
   `frc = ring_fractionate (poly_ring (k0:A ring) (:1))
            {y | ring_regular (poly_ring k0 (:1)) y}` THEN
  ABBREV_TAC
   `t = (G:(((1->num)->A)#((1->num)->A)->bool)->B)
        (frc (poly_var (k0:A ring) one))` THEN
  SUBGOAL_THEN
   `ring_homomorphism (k0:A ring,l:B ring)
     ((G:(((1->num)->A)#((1->num)->A)->bool)->B) o
      (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) o
      poly_const k0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring (poly_ring (k0:A ring) (:1))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    EXPAND_TAC "frc" THEN ASM_SIMP_TAC[RATFUNC_BASICS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fraction_ring (poly_ring (k0:A ring) (:1))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k0:A ring) (:1)` THEN
    REWRITE_TAC[POLY_VAR_UNIV] THEN
    EXPAND_TAC "frc" THEN ASM_SIMP_TAC[RATFUNC_BASICS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (l:B ring) divides N)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `l:B ring`;
      `(G:(((1->num)->A)#((1->num)->A)->bool)->B) o
       (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) o
       poly_const (k0:A ring)`] RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`; `l:B ring`;
    `G:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `(G:(((1->num)->A)#((1->num)->A)->bool)->B) o
     (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) o
     poly_const (k0:A ring)`; `t:B`] CYCLIC_ROOTS_COUNT) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier l
        ==> poly_eval l
             ((G:(((1->num)->A)#((1->num)->A)->bool)->B) o
              (\v:1->num.
                  frc (\u:1->num. ring_of_int (k0:A ring)
                                    (c (v one) (u one))))) z =
            ring_zpoly2 (l:B ring) c m t z`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `l:B ring`;
      `G:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `(G:(((1->num)->A)#((1->num)->A)->bool)->B) o
       (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) o
       poly_const (k0:A ring)`; `t:B`; `c:num->num->int`; `m:num`; `z:B`]
     CYCLIC_ROOTS_POLY_EVAL) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `normal_extension
     (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`; `N:num`]
   EC_FINITE_CYCLIC_SUBGROUPS) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`; `N:num`]
   EC_CARD_CYCLIC_SUBGROUPS_DEDEKIND_PSI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier l /\ ring_zpoly2 (l:B ring) c m t z = ring_0 l}
    SUBSET
    IMAGE (\H. ec_jinv (ec_velu (l,a1,a2,a3,a4,a6) H))
          {H | H subgroup_of ec_group (l,a1,a2,a3,a4,a6) /\
               cyclic_group
                (subgroup_generated (ec_group (l,a1,a2,a3,a4,a6)) H) /\
               H HAS_SIZE N}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`G:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `fraction_ring (poly_ring (k0:A ring) (:1))`; `l:B ring`;
      `\v:1->num.
          (frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
          (\u:1->num. ring_of_int (k0:A ring) (c (v one) (u one)))`;
      `ec_jinv (ec_velu (l:B ring,a1,a2,a3,a4,a6) C0)`; `z:B`]
     GALOIS_GROUP_TRANSITIVE_ON_ROOTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    SUBGOAL_THEN
     `(sg:B->B) a1 = a1 /\ sg a2 = a2 /\ sg a3 = a3 /\ sg a4 = a4 /\
      sg a6 = a6`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `sg:B->B`; `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]
     EC_MAP_AUTOMORPHISM_FIXING_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `IMAGE (ec_map (sg:B->B)) C0` THEN
    MP_TAC(ISPECL
     [`ec_group (l:B ring,a1,a2,a3,a4,a6)`;
      `ec_group (l:B ring,a1,a2,a3,a4,a6)`; `ec_map (sg:B->B)`;
      `C0:(B#B)option->bool`; `N:num`]
     CYCLIC_SUBGROUP_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `C0:(B#B)option->bool`) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\H. ec_jinv (ec_velu (l:B ring,a1,a2,a3,a4,a6) H)`;
    `{H | H subgroup_of ec_group (l:B ring,a1,a2,a3,a4,a6) /\
          cyclic_group
           (subgroup_generated (ec_group (l,a1,a2,a3,a4,a6)) H) /\
          H HAS_SIZE N}`;
    `{z | z IN ring_carrier l /\ ring_zpoly2 (l:B ring) c m t z = ring_0 l}`]
   IMAGE_EQ_INJECTIVE_OF_CARD_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "img") (LABEL_TAC "inj")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `H:(B#B)option->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\H. ec_jinv (ec_velu (l:B ring,a1,a2,a3,a4,a6) H)) H IN
      {z | z IN ring_carrier l /\ ring_zpoly2 (l:B ring) c m t z = ring_0 l}`
    MP_TAC THENL
     [USE_THEN "img" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      REWRITE_TAC[IN_ELIM_THM]];
    MAP_EVERY X_GEN_TAC [`H:(B#B)option->bool`; `H':(B#B)option->bool`] THEN
    STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ========================================================================= *)
(* THE MODEL.                                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* From a model of the function field of X_0(N) over a field kb that is      *)
(* algebraic over k0 (the conclusion of X0_FUNCTION_FIELD_TORSION_MODEL at   *)
(* kb): the field l of the model is algebraic over Fr by a homomorphism G    *)
(* that takes X to t and is h o ib on the constants, and the invariant of    *)
(* the quotient of ec_ofj l t is one to one from the cyclic subgroups of N   *)
(* elements into the roots of the polynomial of the data at t.               *)
(* ------------------------------------------------------------------------- *)

let CYCLIC_ROOTS_OF_MODEL = prove
 (`!(k0:A ring) (kb:C ring) ib N (c:num->num->int) m (l:B ring) h t ps C0.
        field k0 /\ ~(N = 0) /\ ~(ring_of_num k0 N = ring_0 k0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        ring_irreducible
         (poly_ring (fraction_ring (poly_ring k0 (:1))) (:1))
         (\v:1->num.
             ring_fractionate (poly_ring k0 (:1))
               {y | ring_regular (poly_ring k0 (:1)) y}
               (\u:1->num. ring_of_int k0 (c (v one) (u one)))) /\
        algebraic_extension (k0,kb) ib /\
        algebraically_closed_field l /\ field_extension (kb,l) h /\
        transcendental_over (kb,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier kb)),l) I /\
        ring_homomorphism (x0_function_field kb N,l) ps /\
        ps (modular_jq kb) = t /\
        C0 subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) C0) /\
        C0 HAS_SIZE N /\
        ps (laurent_qexpand kb N (modular_jq kb)) =
        ec_jinv (ec_velu (ec_ofj l t) C0)
        ==> ?G. algebraic_extension (fraction_ring (poly_ring k0 (:1)),l) G /\
                G (ring_fractionate (poly_ring k0 (:1))
                    {y | ring_regular (poly_ring k0 (:1)) y}
                    (poly_var k0 one)) = t /\
                (!a. a IN ring_carrier k0
                     ==> G (ring_fractionate (poly_ring k0 (:1))
                             {y | ring_regular (poly_ring k0 (:1)) y}
                             (poly_const k0 a)) = h (ib a)) /\
                (!H. H subgroup_of ec_group (ec_ofj l t) /\
                     cyclic_group
                      (subgroup_generated (ec_group (ec_ofj l t)) H) /\
                     H HAS_SIZE N
                     ==> ec_jinv (ec_velu (ec_ofj l t) H) IN
                         ring_carrier l /\
                         ring_zpoly2 l c m t
                          (ec_jinv (ec_velu (ec_ofj l t) H)) =
                         ring_0 l) /\
                (!H H'. H subgroup_of ec_group (ec_ofj l t) /\
                        cyclic_group
                         (subgroup_generated (ec_group (ec_ofj l t)) H) /\
                        H HAS_SIZE N /\
                        H' subgroup_of ec_group (ec_ofj l t) /\
                        cyclic_group
                         (subgroup_generated (ec_group (ec_ofj l t)) H') /\
                        H' HAS_SIZE N /\
                        ec_jinv (ec_velu (ec_ofj l t) H) =
                        ec_jinv (ec_velu (ec_ofj l t) H')
                        ==> H = H')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field_extension (k0:A ring,kb:C ring) ib` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (kb:C ring) /\ ring_homomorphism (k0:A ring,kb) ib /\
    ring_homomorphism (kb,l:B ring) h /\ ring_monomorphism (kb,l) h`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k0:A ring,kb:C ring) ib` THEN
    UNDISCH_TAC `field_extension (kb:C ring,l:B ring) h` THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k0:A ring,l:B ring) ((h:C->B) o (ib:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `kb:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k0:A ring,l:B ring) ((h:C->B) o (ib:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (kb:C ring,l:B ring) h t` THEN
    SIMP_TAC[transcendental_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (k0:A ring,l:B ring) ((h:C->B) o (ib:A->C)) t`
  ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (kb:C ring,l:B ring) h t` THEN
    REWRITE_TAC[transcendental_over] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC ALGEBRAIC_OVER_FIELD_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`ib:A->C`; `k0:A ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((t:B) = ring_0 l) /\ ~(t = ring_of_num l 1728)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kb:C ring`; `l:B ring`; `h:C->B`; `t:B`]
      TRANSCENDENTAL_OVER_NOT_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1728` th)) THEN
    REWRITE_TAC[ring_of_num] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `l:B ring`; `(h:C->B) o (ib:A->C)`; `t:B`]
   RATFUNC_FIELD_EMBEDDING) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `G:(((1->num)->A)#((1->num)->A)->bool)->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `G:(((1->num)->A)#((1->num)->A)->bool)->B` THEN
  SUBGOAL_THEN
   `ring_homomorphism (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `frc = ring_fractionate (poly_ring (k0:A ring) (:1))
            {y | ring_regular (poly_ring k0 (:1)) y}` THEN
  SUBGOAL_THEN
   `(frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
     (poly_var (k0:A ring) one) IN
    ring_carrier (fraction_ring (poly_ring k0 (:1)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (k0:A ring) (:1)` THEN
    REWRITE_TAC[POLY_VAR_UNIV] THEN
    EXPAND_TAC "frc" THEN ASM_SIMP_TAC[RATFUNC_BASICS];
    ALL_TAC] THEN
  ABBREV_TAC
   `Kb = subfield_generated (l:B ring)
          (t INSERT IMAGE (h:C->B) (ring_carrier kb))` THEN
  SUBGOAL_THEN `field_extension (Kb:B ring,l:B ring) I` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (Kb:B ring) /\ ring_monomorphism (Kb,l:B ring) I`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (Kb:B ring,l:B ring) I` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier kb
        ==> algebraic_over
             (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G
             ((h:C->B) a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_FIELD_EXTENSION THEN
    MAP_EVERY EXISTS_TAC
     [`(frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool) o
       poly_const (k0:A ring)`; `k0:A ring`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "frc" THEN ASM_SIMP_TAC[RATFUNC_BASICS]; ALL_TAC] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_EQ THEN
    EXISTS_TAC `(h:C->B) o (ib:A->C)` THEN ASM_SIMP_TAC[o_THM] THEN
    MP_TAC(ISPECL
     [`ib:A->C`; `h:C->B`; `k0:A ring`; `kb:C ring`; `l:B ring`; `a:C`]
     ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `algebraic_extension (k0:A ring,kb:C ring) ib` THEN
    REWRITE_TAC[algebraic_extension] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over
     (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G t`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(t:B) = G ((frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
                 (poly_var (k0:A ring) one))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (Kb:B ring) SUBSET
    {x | algebraic_over
          (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G x}`
  (LABEL_TAC "kbalg") THENL
   [EXPAND_TAC "Kb" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_OF_ALGEBRAIC_OVER] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (fraction_ring (poly_ring (k0:A ring) (:1)),Kb:B ring) G`
  ASSUME_TAC THENL
   [EXPAND_TAC "Kb" THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `ring_carrier
       (subfield_generated (l:B ring)
         (t INSERT IMAGE ((h:C->B) o (ib:A->C)) (ring_carrier k0)))` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_INSERT;
                o_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN DISJ2_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k0:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension
     (fraction_ring (poly_ring (k0:A ring) (:1)),Kb:B ring) G`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_extension; field_extension] THEN
    ASM_SIMP_TAC[RATFUNC_BASICS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[RATFUNC_BASICS; FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`;
      `fraction_ring (poly_ring (k0:A ring) (:1))`; `Kb:B ring`;
      `l:B ring`; `x:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[I_O_ID; I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "kbalg" (MP_TAC o SPEC `x:B` o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension
     (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`G:(((1->num)->A)#((1->num)->A)->bool)->B`; `I:B->B`;
      `fraction_ring (poly_ring (k0:A ring) (:1))`; `Kb:B ring`;
      `l:B ring`] ALGEBRAIC_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring (poly_ring (k0:A ring) (:1))`; `l:B ring`;
    `G:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `(frc:((1->num)->A)->((1->num)->A)#((1->num)->A)->bool)
     (poly_var (k0:A ring) one)`] EC_OFJ_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RATFUNC_BASICS] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `field_extension
         (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G` THEN
      SIMP_TAC[field_extension];
      DISCH_THEN(MP_TAC o AP_TERM
       `G:(((1->num)->A)#((1->num)->A)->bool)->B`) THEN
      ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism
         (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G`)];
      DISCH_THEN(MP_TAC o AP_TERM
       `G:(((1->num)->A)#((1->num)->A)->bool)->B`) THEN
      ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
       `ring_homomorphism
         (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G`)]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b1:((1->num)->A)#((1->num)->A)->bool`;
    `b2:((1->num)->A)#((1->num)->A)->bool`;
    `b3:((1->num)->A)#((1->num)->A)->bool`;
    `b4:((1->num)->A)#((1->num)->A)->bool`;
    `b6:((1->num)->A)#((1->num)->A)->bool`] THEN
  STRIP_TAC THEN
  UNDISCH_THEN
   `ec_ofj (l:B ring) t =
    (l,(G:(((1->num)->A)#((1->num)->A)->bool)->B) b1,G b2,G b3,G b4,G b6)`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `(G:(((1->num)->A)#((1->num)->A)->bool)->B) b1 IN ring_carrier l /\
    G b2 IN ring_carrier l /\ G b3 IN ring_carrier l /\
    G b4 IN ring_carrier l /\ G b6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fraction_ring (poly_ring (k0:A ring) (:1))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc
       (l:B ring,(G:(((1->num)->A)#((1->num)->A)->bool)->B) b1,G b2,G b3,
        G b4,G b6) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `t:B`] EC_OFJ_DISC_UNIT) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (galois_group
                  (fraction_ring (poly_ring (k0:A ring) (:1)),l:B ring) G)
         ==> sg ((G:(((1->num)->A)#((1->num)->A)->bool)->B) b1) = G b1 /\
             sg (G b2) = G b2 /\ sg (G b3) = G b3 /\ sg (G b4) = G b4 /\
             sg (G b6) = G b6`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_zpoly2 (x0_function_field (kb:C ring) N) c m (modular_jq kb)
     (laurent_qexpand kb N (modular_jq kb)) =
    ring_0 (x0_function_field kb N)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (kb:C ring)`;
      `IMAGE (laurent_const (kb:C ring)) (ring_carrier kb) UNION
       {modular_jq kb, laurent_qexpand kb N (modular_jq kb)}`;
      `c:num->num->int`; `m:num`; `modular_jq (kb:C ring)`;
      `laurent_qexpand (kb:C ring) N (modular_jq kb)`]
     RING_ZPOLY2_SUBFIELD_GENERATED) THEN
    REWRITE_TAC[GSYM x0_function_field] THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 MODULAR_JQN_IN_X0_FUNCTION_FIELD] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM LAURENT_ZPOLY2_EQ_RING_ZPOLY2] THEN
    REWRITE_TAC[x0_function_field; SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL
     [`kb:C ring`; `c:num->num->int`; `m:num`; `N:num`; `1`]
     MODULAR_JQ_PHI_QEXPAND) THEN
    ASM_SIMP_TAC[MULT_CLAUSES; ARITH_EQ; LAURENT_QEXPAND_1; MODULAR_JQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_jinv
     (ec_velu
       (l:B ring,(G:(((1->num)->A)#((1->num)->A)->bool)->B) b1,G b2,G b3,
        G b4,G b6) C0) IN ring_carrier l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`x0_function_field (kb:C ring) N`; `l:B ring`;
      `ps:(((1->num)->C)#((1->num)->C)->bool)->B`;
      `laurent_qexpand (kb:C ring) N (modular_jq kb)`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[MODULAR_JQN_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_zpoly2 (l:B ring) c m t
     (ec_jinv
       (ec_velu
         (l,(G:(((1->num)->A)#((1->num)->A)->bool)->B) b1,G b2,G b3,G b4,
          G b6) C0)) = ring_0 l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`x0_function_field (kb:C ring) N`; `l:B ring`;
      `ps:(((1->num)->C)#((1->num)->C)->bool)->B`; `c:num->num->int`;
      `m:num`; `modular_jq (kb:C ring)`;
      `laurent_qexpand (kb:C ring) N (modular_jq kb)`]
     RING_ZPOLY2_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[MODULAR_JQ_IN_X0_FUNCTION_FIELD;
                 MODULAR_JQN_IN_X0_FUNCTION_FIELD] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`; `l:B ring`;
    `G:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `(G:(((1->num)->A)#((1->num)->A)->bool)->B) b1`;
    `(G:(((1->num)->A)#((1->num)->A)->bool)->B) b2`;
    `(G:(((1->num)->A)#((1->num)->A)->bool)->B) b3`;
    `(G:(((1->num)->A)#((1->num)->A)->bool)->B) b4`;
    `(G:(((1->num)->A)#((1->num)->A)->bool)->B) b6`;
    `C0:(B#B)option->bool`] CYCLIC_ROOTS_OF_ONE_ROOT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The model exists: for every field k0 with N not 0 in k0 (and the          *)
(* polynomial of the data irreducible over Fr) there are an algebraically    *)
(* closed field l, algebraic over Fr by G, such that on the curve ec_ofj l t *)
(* of the invariant t = G X the invariant of the quotient is one to one      *)
(* from the cyclic subgroups of N elements into the roots of the polynomial  *)
(* at t. (An algebraic closure kb of k0, the model of the function field of  *)
(* X_0(N) over kb, and CYCLIC_ROOTS_OF_MODEL.)                               *)
(* ------------------------------------------------------------------------- *)

let cyclic_roots_goal_var s ((asl,w):goal) =
  find (fun v -> fst(dest_var v) = s) (freesl (w :: map (concl o snd) asl));;

let CYCLIC_ROOTS_MODEL = prove
 (`!(k0:A ring) N (c:num->num->int) m.
        field k0 /\ ~(ring_of_num k0 N = ring_0 k0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        ring_irreducible
         (poly_ring (fraction_ring (poly_ring k0 (:1))) (:1))
         (\v:1->num.
             ring_fractionate (poly_ring k0 (:1))
               {y | ring_regular (poly_ring k0 (:1)) y}
               (\u:1->num. ring_of_int k0 (c (v one) (u one))))
        ==> ?(l:((((1->num)->A#num)#((1->num)->A#num)->bool)#num)ring) G.
                algebraically_closed_field l /\
                algebraic_extension
                 (fraction_ring (poly_ring k0 (:1)),l) G /\
                (!H. H subgroup_of
                       ec_group
                        (ec_ofj l
                          (G (ring_fractionate (poly_ring k0 (:1))
                               {y | ring_regular (poly_ring k0 (:1)) y}
                               (poly_var k0 one)))) /\
                     cyclic_group
                      (subgroup_generated
                        (ec_group
                          (ec_ofj l
                            (G (ring_fractionate (poly_ring k0 (:1))
                                 {y | ring_regular (poly_ring k0 (:1)) y}
                                 (poly_var k0 one))))) H) /\
                     H HAS_SIZE N
                     ==> ec_jinv
                          (ec_velu
                            (ec_ofj l
                              (G (ring_fractionate (poly_ring k0 (:1))
                                   {y | ring_regular (poly_ring k0 (:1)) y}
                                   (poly_var k0 one)))) H) IN
                         ring_carrier l /\
                         ring_zpoly2 l c m
                          (G (ring_fractionate (poly_ring k0 (:1))
                               {y | ring_regular (poly_ring k0 (:1)) y}
                               (poly_var k0 one)))
                          (ec_jinv
                            (ec_velu
                              (ec_ofj l
                                (G (ring_fractionate (poly_ring k0 (:1))
                                     {y | ring_regular (poly_ring k0 (:1)) y}
                                     (poly_var k0 one)))) H)) =
                         ring_0 l) /\
                (!H H'.
                     H subgroup_of
                       ec_group
                        (ec_ofj l
                          (G (ring_fractionate (poly_ring k0 (:1))
                               {y | ring_regular (poly_ring k0 (:1)) y}
                               (poly_var k0 one)))) /\
                     cyclic_group
                      (subgroup_generated
                        (ec_group
                          (ec_ofj l
                            (G (ring_fractionate (poly_ring k0 (:1))
                                 {y | ring_regular (poly_ring k0 (:1)) y}
                                 (poly_var k0 one))))) H) /\
                     H HAS_SIZE N /\
                     H' subgroup_of
                       ec_group
                        (ec_ofj l
                          (G (ring_fractionate (poly_ring k0 (:1))
                               {y | ring_regular (poly_ring k0 (:1)) y}
                               (poly_var k0 one)))) /\
                     cyclic_group
                      (subgroup_generated
                        (ec_group
                          (ec_ofj l
                            (G (ring_fractionate (poly_ring k0 (:1))
                                 {y | ring_regular (poly_ring k0 (:1)) y}
                                 (poly_var k0 one))))) H') /\
                     H' HAS_SIZE N /\
                     ec_jinv
                      (ec_velu
                        (ec_ofj l
                          (G (ring_fractionate (poly_ring k0 (:1))
                               {y | ring_regular (poly_ring k0 (:1)) y}
                               (poly_var k0 one)))) H) =
                     ec_jinv
                      (ec_velu
                        (ec_ofj l
                          (G (ring_fractionate (poly_ring k0 (:1))
                               {y | ring_regular (poly_ring k0 (:1)) y}
                               (poly_var k0 one)))) H')
                     ==> H = H')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_of_num (k0:A ring) 0 = ring_0 k0)` THEN
    REWRITE_TAC[ring_of_num];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`kb:(A#num)ring`; `ib:A->A#num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism (k0:A ring,kb:(A#num)ring) ib /\
    ring_homomorphism (k0,kb) ib /\ field kb`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (kb:(A#num)ring) N = ring_0 kb)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `kb:(A#num)ring`; `ib:A->A#num`;
      `ring_of_num (k0:A ring) N`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_NUM; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (k0:A ring,kb:(A#num)ring) ib`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kb:(A#num)ring`; `N:num`]
    X0_FUNCTION_FIELD_TORSION_MODEL) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> MP_TAC(ISPECL
   [`k0:A ring`; `kb:(A#num)ring`; `ib:A->A#num`; `N:num`;
    `c:num->num->int`; `m:num`;
    cyclic_roots_goal_var "l" gl; cyclic_roots_goal_var "h" gl;
    cyclic_roots_goal_var "t" gl; cyclic_roots_goal_var "ps" gl;
    cyclic_roots_goal_var "C" gl] CYCLIC_ROOTS_OF_MODEL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[DIVIDES_REFL; SUBSET_REFL;
                 MODULAR_JQN_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN GEN_TAC THEN STRIP_TAC THEN
  W(fun gl -> EXISTS_TAC (cyclic_roots_goal_var "l" gl)) THEN
  W(fun gl -> EXISTS_TAC (cyclic_roots_goal_var "G" gl)) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_cyclic_roots_model_saved_interface;;
type_invention_error := mg_cyclic_roots_model_saved_tie;;
