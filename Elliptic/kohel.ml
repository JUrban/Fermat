(* ========================================================================= *)
(* Kernel polynomials, Kohel's formulas and rational isogenies.              *)
(*                                                                           *)
(* For a finite subgroup G of E over an algebraically closed field, the      *)
(* kernel polynomial psi_G is the product of X - c over the x-coordinates    *)
(* c of G - {O} (ec_kerpoly). For G of odd order (Kohel):                    *)
(* - Velu's sums t, w are the sums of 6c^2 + b2 c + b4 and                   *)
(*   10c^3 + 2b2 c^2 + 3b4 c + b6 over the roots of psi_G (VELU_T_KERSET,    *)
(*   VELU_W_KERSET). By Newton's identities, E/G is defined over every       *)
(*   subfield containing the coefficients of E and of psi_G                  *)
(*   (VELU_RATIONAL).                                                        *)
(* - X_G psi^2 = N for Kohel's numerator N, which is monic of degree #G      *)
(*   and coprime to psi (KOHEL_X, KOHEL_NUM).                                *)
(* - 2 Y_G + a1 X_G + a3 is (2y + a1 x + a3) times the derivative of X_G     *)
(*   in x (KOHEL_Y). So in characteristic not 2, phi_G maps points over      *)
(*   such a subfield to points over it (VELU_MAP_RATIONAL).                  *)
(* For every finite G the degree of phi_G, the height of X_G as a rational   *)
(* function of x, is #G (VELU_DEGREE). Explicit 2-isogenies: VELU_TWO, and   *)
(* VELU_ISOG2, which matches the classical                                   *)
(* y^2 = x^3 - 2a x^2 + (a^2 - 4b) x.                                        *)
(*                                                                           *)
(* A rational isogeny of degree n over a subfield k (ec_rational_isogeny)    *)
(* is a subgroup of order n whose kernel polynomial has coefficients in k.   *)
(* For odd n it gives a nonsingular curve over k and an epimorphism of       *)
(* degree n with kernel of order n (EC_RATIONAL_ISOGENY_VELU). A point over  *)
(* k of finite order n gives a rational isogeny of degree n                  *)
(* (EC_TORSION_RATIONAL_ISOGENY).                                            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/veluiso.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_kohel_iface = !the_interface;;
let ellport_kohel_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Kernel polynomials, Kohel's numerator and rational isogenies.             *)
(* ------------------------------------------------------------------------- *)

(* Type abbreviation for elements of the function field, removed at the end *)
(* of the file.                                                              *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* The x-coordinates of G - {O} and the kernel polynomial, the product of   *)
(* X - c over them (each pair {Q, -Q} gives one factor).                    *)

let ec_kerset = define
 `ec_kerset(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        IMAGE (\q. FST(ec_coords q)) (g DELETE NONE)`;;

let ec_kerpoly = define
 `ec_kerpoly(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        ring_product (poly_ring f (:1)) (ec_kerset(f,a1,a2,a3,a4,a6) g)
          (\c. poly_sub f (poly_var f one) (poly_const f c))`;;

(* Velu's t_Q = 6 x^2 + b2 x + b4 and u_Q = 4 x^3 + b2 x^2 + 2 b4 x + b6 at  *)
(* Q = (x,y), as polynomials in x.                                           *)

let ec_vtpoly = define
 `ec_vtpoly(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_add (poly_ring f (:1))
         (ring_mul (poly_ring f (:1)) (poly_const f (ring_of_num f 6))
                   (ring_pow (poly_ring f (:1)) (poly_var f one) 2))
         (ring_add (poly_ring f (:1))
           (ring_mul (poly_ring f (:1))
              (poly_const f (ec_b2(f,a1,a2,a3,a4,a6))) (poly_var f one))
           (poly_const f (ec_b4(f,a1,a2,a3,a4,a6))))`;;

let ec_vupoly = define
 `ec_vupoly(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        ring_add (poly_ring f (:1))
         (ring_mul (poly_ring f (:1)) (poly_const f (ring_of_num f 4))
                   (ring_pow (poly_ring f (:1)) (poly_var f one) 3))
         (ring_add (poly_ring f (:1))
           (ring_mul (poly_ring f (:1))
              (poly_const f (ec_b2(f,a1,a2,a3,a4,a6)))
              (ring_pow (poly_ring f (:1)) (poly_var f one) 2))
           (ring_add (poly_ring f (:1))
             (ring_mul (poly_ring f (:1))
                (poly_const f
                  (ring_mul f (ring_of_num f 2) (ec_b4(f,a1,a2,a3,a4,a6))))
                (poly_var f one))
             (poly_const f (ec_b6(f,a1,a2,a3,a4,a6)))))`;;

(* Kohel's numerator: for G of odd order, X_G psi^2 = N with                *)
(* N = ((2m+1) X - 2 s1) psi^2 - t(X) psi psi' + u(X) (psi'^2 - psi psi''), *)
(* psi the kernel polynomial, m its degree and s1 the sum of its roots.     *)

let ec_kohel_num = define
 `ec_kohel_num(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:(A#A)option->bool) =
        ring_add (poly_ring f (:1))
         (ring_sub (poly_ring f (:1))
           (ring_mul (poly_ring f (:1))
             (ring_sub (poly_ring f (:1))
               (ring_mul (poly_ring f (:1))
                 (poly_const f
                   (ring_of_num f
                      (2 * CARD(ec_kerset(f,a1,a2,a3,a4,a6) g) + 1)))
                 (poly_var f one))
               (poly_const f
                 (ring_mul f (ring_of_num f 2)
                   (ring_sum f (ec_kerset(f,a1,a2,a3,a4,a6) g) (\c. c)))))
             (ring_pow (poly_ring f (:1)) (ec_kerpoly(f,a1,a2,a3,a4,a6) g) 2))
           (ring_mul (poly_ring f (:1)) (ec_vtpoly(f,a1,a2,a3,a4,a6))
             (ring_mul (poly_ring f (:1)) (ec_kerpoly(f,a1,a2,a3,a4,a6) g)
                (poly_deriv f (ec_kerpoly(f,a1,a2,a3,a4,a6) g)))))
         (ring_mul (poly_ring f (:1)) (ec_vupoly(f,a1,a2,a3,a4,a6))
           (ring_sub (poly_ring f (:1))
             (ring_pow (poly_ring f (:1))
                (poly_deriv f (ec_kerpoly(f,a1,a2,a3,a4,a6) g)) 2)
             (ring_mul (poly_ring f (:1)) (ec_kerpoly(f,a1,a2,a3,a4,a6) g)
                (poly_deriv f
                   (poly_deriv f (ec_kerpoly(f,a1,a2,a3,a4,a6) g))))))`;;

(* E has an isogeny of degree n defined over the subfield k: a subgroup G   *)
(* of order n whose kernel polynomial has coefficients in k.               *)

let ec_rational_isogeny = define
 `ec_rational_isogeny(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (k:A->bool) n <=>
        ?g. g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
            CARD g = n /\
            !i. coeff i (ec_kerpoly(f,a1,a2,a3,a4,a6) g) IN k`;;

(* ------------------------------------------------------------------------- *)
(* Kernel polynomials and symmetric sums of their roots.                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Products of X - c: coefficients, degree, leading coefficient, roots.      *)
(* ------------------------------------------------------------------------- *)

let KPA_COEFF_X_MINUS_MUL = prove
 (`!(f:A ring) a p n.
        a IN ring_carrier f /\ p IN ring_carrier(poly_ring f (:1))
        ==> coeff n (ring_mul (poly_ring f (:1))
                      (poly_sub f (poly_var f one) (poly_const f a)) p) =
            ring_sub f (if n = 0 then ring_0 f else coeff (n - 1) p)
                       (ring_mul f a (coeff n p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1))
      (poly_sub f (poly_var f one) (poly_const f a)) p =
    poly_sub f (poly_mul f (poly_var f one) p)
               (poly_mul f (poly_const f (a:A)) p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[POLY_CLAUSES] THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN
    ASM_REWRITE_TAC[POLY_VAR_UNIV; POLY_CONST];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_POLY_RING_UNIV]) THEN
  ASM_SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_VAR_MUL; COEFF_POLY_LMUL;
               RING_POLYNOMIAL_IMP_POWERSERIES]);;

let KPA_PRODUCT_X_MINUS = prove
 (`!(f:A ring) s.
        field f /\ FINITE s /\ s SUBSET ring_carrier f
        ==> ring_product (poly_ring f (:1)) s
              (\c. poly_sub f (poly_var f one) (poly_const f c))
            IN ring_carrier(poly_ring f (:1)) /\
            poly_deg f (ring_product (poly_ring f (:1)) s
              (\c. poly_sub f (poly_var f one) (poly_const f c))) =
            CARD s /\
            coeff (CARD s) (ring_product (poly_ring f (:1)) s
              (\c. poly_sub f (poly_var f one) (poly_const f c))) =
            ring_1 f /\
            !c. c IN ring_carrier f
                ==> (poly_eval f (ring_product (poly_ring f (:1)) s
                       (\c. poly_sub f (poly_var f one) (poly_const f c))) c =
                     ring_0 f <=> c IN s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A->bool`] RING_PRODUCT_X_MINUS_A) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; monic] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel polynomial.                                                    *)
(* ------------------------------------------------------------------------- *)

let KPA_KERSET = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> FINITE(ec_kerset(f,a1,a2,a3,a4,a6) g) /\
            ec_kerset(f,a1,a2,a3,a4,a6) g SUBSET ring_carrier f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[ec_kerset] THEN ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN
  ASM_MESON_TAC[VIN_COORDS]);;

let EC_KERPOLY = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> FINITE(ec_kerset(f,a1,a2,a3,a4,a6) g) /\
            ec_kerset(f,a1,a2,a3,a4,a6) g SUBSET ring_carrier f /\
            ec_kerpoly(f,a1,a2,a3,a4,a6) g IN ring_carrier(poly_ring f (:1)) /\
            poly_deg f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) =
            CARD(ec_kerset(f,a1,a2,a3,a4,a6) g) /\
            coeff (CARD(ec_kerset(f,a1,a2,a3,a4,a6) g))
                  (ec_kerpoly(f,a1,a2,a3,a4,a6) g) = ring_1 f /\
            !c. c IN ring_carrier f
                ==> (poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) c =
                     ring_0 f <=>
                     c IN ec_kerset(f,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KPA_KERSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ec_kerpoly] THEN
  MATCH_MP_TAC KPA_PRODUCT_X_MINUS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Subgroups of odd order: the pairs {Q, -Q}.                                *)
(* ------------------------------------------------------------------------- *)

let KPA_NO_2TORSION = prove
 (`!f a1 a2 a3 a4 a6:A g q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        q IN g /\ ~(q = NONE)
        ==> ~(ec_neg(f,a1,a2,a3,a4,a6) q = q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `G = ec_group(f:A ring,a1,a2,a3,a4,a6)` THEN
  SUBGOAL_THEN
   `group_id G = NONE /\ group_inv G = ec_neg(f:A ring,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:(A#A)option) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_element_order G (q:(A#A)option) = 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_2_ALT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (g:(A#A)option->bool)`;
                 `q:(A#A)option`] GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
  ASM_REWRITE_TAC[DIVIDES_2; NOT_EVEN]);;

let KPA_FIBER = prove
 (`!f a1 a2 a3 a4 a6:A g q0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        q0 IN g /\ ~(q0 = NONE)
        ==> {q | q IN g DELETE NONE /\ FST(ec_coords q) = FST(ec_coords q0)} =
            {q0, ec_neg(f,a1,a2,a3,a4,a6) q0}`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_DELETE; IN_INSERT; NOT_IN_EMPTY;
              option_DISTINCT; option_INJ; PAIR_EQ; ec_coords; ec_neg] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`] THEN
  ASM_CASES_TAC `x1:A = x0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `y1:A`] EC_CURVE_SAME_X) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
    SUBGOAL_THEN
     `(x0:A) IN ring_carrier f /\ y0 IN ring_carrier f /\
      y1 IN ring_carrier f /\ a1 IN ring_carrier f /\ a3 IN ring_carrier f`
    MP_TAC THENL
     [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN STRIP_TAC THEN RING_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x0:A,y0:A)`) THEN
    ASM_REWRITE_TAC[ec_neg]]);;

let EC_KERSET_ODD = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g)
        ==> CARD g = 2 * CARD(ec_kerset(f,a1,a2,a3,a4,a6) g) + 1 /\
            !q. q IN g /\ ~(q = NONE) ==> ~(ec_neg(f,a1,a2,a3,a4,a6) q = q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!q. q IN g /\ ~(q = NONE)
        ==> ~(ec_neg(f:A ring,a1,a2,a3,a4,a6) q = q)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `q:(A#A)option`]
                  KPA_NO_2TORSION) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `CARD(g:(A#A)option->bool) = CARD(g DELETE NONE) + 1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CARD_DELETE] THEN
    MATCH_MP_TAC(ARITH_RULE `!n:num. ~(n = 0) ==> n = (n - 1) + 1`) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EQ_ADD_RCANCEL; ec_kerset] THEN
  SUBGOAL_THEN `FINITE((g:(A#A)option->bool) DELETE NONE)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `2 * CARD(IMAGE (\q. FST(ec_coords q))
                   ((g:(A#A)option->bool) DELETE NONE)) =
    nsum (IMAGE (\q. FST(ec_coords q)) (g DELETE NONE)) (\y. 2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[NSUM_CONST; FINITE_IMAGE] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
   [MATCH_MP CARD_EQ_NSUM th]) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
   [MATCH_MP (ISPEC `\q. FST(ec_coords (q:(A#A)option))` NSUM_IMAGE_GEN)
             th]) THEN
  MATCH_MP_TAC NSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `q0:(A#A)option` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_DELETE]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `q0:(A#A)option`] KPA_FIBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~((q0:(A#A)option) = ec_neg(f,a1,a2,a3,a4,a6) q0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_INSERT; FINITE_EMPTY] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Coefficients in a subring.                                                *)
(* ------------------------------------------------------------------------- *)

let KPA_PRODUCT_X_MINUS_SUBRING = prove
 (`!(f:A ring) k s.
        k subring_of f /\ FINITE s /\ s SUBSET k
        ==> !i. coeff i (ring_product (poly_ring f (:1)) s
                          (\c. poly_sub f (poly_var f one) (poly_const f c)))
                IN k`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; POLY_RING_CLAUSES; COEFF_POLY_1;
                EMPTY_SUBSET] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; POLY_X_MINUS_A_IN_CARRIER] THEN
  ASM_SIMP_TAC[KPA_COEFF_X_MINUS_MUL; RING_PRODUCT] THEN
  X_GEN_TAC `i:num` THEN
  MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

let EC_KERPOLY_SUBFIELD = prove
 (`!f a1 a2 a3 a4 a6:A g k.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        k subfield_of f /\
        (!q. q IN g /\ ~(q = NONE) ==> FST(ec_coords q) IN k)
        ==> !i. coeff i (ec_kerpoly(f,a1,a2,a3,a4,a6) g) IN k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KPA_KERSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_kerpoly] THEN MATCH_MP_TAC KPA_PRODUCT_X_MINUS_SUBRING THEN
  ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF] THEN
  REWRITE_TAC[ec_kerset; SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Newton's identities for the first three power sums.                       *)
(* ------------------------------------------------------------------------- *)

let KPA_COEFF_X_MINUS_MUL_SUC = prove
 (`!(f:A ring) a p n.
        a IN ring_carrier f /\ p IN ring_carrier(poly_ring f (:1))
        ==> coeff (SUC n) (ring_mul (poly_ring f (:1))
                            (poly_sub f (poly_var f one) (poly_const f a)) p) =
            ring_sub f (coeff n p) (ring_mul f a (coeff (SUC n) p))`,
  SIMP_TAC[KPA_COEFF_X_MINUS_MUL; NOT_SUC; SUC_SUB1]);;

let KPA_LEAD3 = prove
 (`!(f:A ring) s.
        FINITE s /\ s SUBSET ring_carrier f
        ==> coeff (SUC(SUC(SUC(CARD s))))
              (ring_mul (poly_ring f (:1))
                (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
                (ring_product (poly_ring f (:1)) s
                  (\c. poly_sub f (poly_var f one) (poly_const f c)))) =
            ring_1 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[POLY_RING_CLAUSES]
   (ISPECL [`f:A ring`; `s:A->bool`] POLY_LEAD_PRODUCT_X_MINUS)) THEN
  ASM_REWRITE_TAC[poly_lead; IN_POLY_RING_UNIV] THEN STRIP_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[COEFF_POLY_VARPOW_MUL; RING_POLYNOMIAL_IMP_POWERSERIES] THEN
  REWRITE_TAC[ARITH_RULE
   `~(SUC(SUC(SUC n)) < 3) /\ SUC(SUC(SUC n)) - 3 = n`] THEN
  ASM_REWRITE_TAC[]);;

let KPA_NEWTON_STEP = prove
 (`!r a c0 c1 c2 c3 s1 s2 s3:A.
        a IN ring_carrier r /\ c1 IN ring_carrier r /\
        c2 IN ring_carrier r /\ c3 IN ring_carrier r /\
        c0 = ring_1 r /\
        s1 = ring_neg r c1 /\
        s2 = ring_sub r (ring_pow r c1 2) (ring_mul r (ring_of_num r 2) c2) /\
        s3 = ring_sub r
              (ring_add r (ring_neg r (ring_pow r c1 3))
                (ring_mul r (ring_of_num r 3) (ring_mul r c1 c2)))
              (ring_mul r (ring_of_num r 3) c3)
        ==> ring_add r a s1 = ring_neg r (ring_sub r c1 (ring_mul r a c0)) /\
            ring_add r (ring_pow r a 2) s2 =
            ring_sub r (ring_pow r (ring_sub r c1 (ring_mul r a c0)) 2)
              (ring_mul r (ring_of_num r 2)
                (ring_sub r c2 (ring_mul r a c1))) /\
            ring_add r (ring_pow r a 3) s3 =
            ring_sub r
             (ring_add r
               (ring_neg r (ring_pow r (ring_sub r c1 (ring_mul r a c0)) 3))
               (ring_mul r (ring_of_num r 3)
                 (ring_mul r (ring_sub r c1 (ring_mul r a c0))
                             (ring_sub r c2 (ring_mul r a c1)))))
             (ring_mul r (ring_of_num r 3) (ring_sub r c3 (ring_mul r a c2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RING_TAC);;

let KPA_NEWTON = prove
 (`!(f:A ring) s q.
        FINITE s /\ s SUBSET ring_carrier f /\
        q = ring_mul (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
              (ring_product (poly_ring f (:1)) s
                 (\c. poly_sub f (poly_var f one) (poly_const f c)))
        ==> ring_sum f s (\c. c) = ring_neg f (coeff (SUC(SUC(CARD s))) q) /\
            ring_sum f s (\c. ring_pow f c 2) =
            ring_sub f (ring_pow f (coeff (SUC(SUC(CARD s))) q) 2)
              (ring_mul f (ring_of_num f 2) (coeff (SUC(CARD s)) q)) /\
            ring_sum f s (\c. ring_pow f c 3) =
            ring_sub f
             (ring_add f
               (ring_neg f (ring_pow f (coeff (SUC(SUC(CARD s))) q) 3))
               (ring_mul f (ring_of_num f 3)
                 (ring_mul f (coeff (SUC(SUC(CARD s))) q)
                             (coeff (SUC(CARD s)) q))))
             (ring_mul f (ring_of_num f 3) (coeff (CARD s) q))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[EMPTY_SUBSET] THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_SUM_CLAUSES; RING_PRODUCT_CLAUSES; CARD_CLAUSES] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    SIMP_TAC[COEFF_POLY_VARPOW_MUL; RING_POWERSERIES_1] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN REWRITE_TAC[INSERT_SUBSET] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_mul (poly_ring f (:1))
      (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
      (ring_product (poly_ring f (:1)) s
         (\c. poly_sub f (poly_var f one) (poly_const f (c:A))))`) THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `q:(1->num)->A` THEN
  DISCH_THEN SUBST1_TAC THEN POP_ASSUM MP_TAC THEN
  SUBGOAL_THEN `CARD((a:A) INSERT s) = SUC(CARD s)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[CARD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum f ((a:A) INSERT s) (\c. c) =
    ring_add f a (ring_sum f s (\c. c)) /\
    ring_sum f (a INSERT s) (\c. ring_pow f c 2) =
    ring_add f (ring_pow f a 2) (ring_sum f s (\c. ring_pow f c 2)) /\
    ring_sum f (a INSERT s) (\c. ring_pow f c 3) =
    ring_add f (ring_pow f a 3) (ring_sum f s (\c. ring_pow f c 3))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1))
      (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
      (ring_product (poly_ring f (:1)) ((a:A) INSERT s)
        (\c. poly_sub f (poly_var f one) (poly_const f c))) =
    ring_mul (poly_ring f (:1)) (poly_sub f (poly_var f one) (poly_const f a))
      (ring_mul (poly_ring f (:1))
        (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
        (ring_product (poly_ring f (:1)) s
          (\c. poly_sub f (poly_var f one) (poly_const f c))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; POLY_X_MINUS_A_IN_CARRIER] THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2
     (ISPEC `poly_ring (f:A ring) (:1)` RING_MUL_AC))) THEN
    ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; RING_POW; POLY_VAR_UNIV;
                 RING_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A->bool`] KPA_LEAD3) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1))
      (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
      (ring_product (poly_ring f (:1)) s
         (\c. poly_sub f (poly_var f one) (poly_const f (c:A)))) IN
    ring_carrier(poly_ring f (:1))`
  MP_TAC THENL
   [SIMP_TAC[RING_MUL; RING_POW; POLY_VAR_UNIV; RING_PRODUCT]; ALL_TAC] THEN
  SPEC_TAC
   (`ring_mul (poly_ring f (:1))
      (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
      (ring_product (poly_ring f (:1)) s
         (\c. poly_sub f (poly_var f one) (poly_const f (c:A))))`,
    `q:(1->num)->A`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. coeff (SUC n)
          (ring_mul (poly_ring f (:1))
            (poly_sub f (poly_var f one) (poly_const f a)) q) =
        ring_sub f (coeff n q) (ring_mul f (a:A) (coeff (SUC n) q))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC KPA_COEFF_X_MINUS_MUL_SUC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. coeff n (q:(1->num)->A) IN ring_carrier f` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC COEFF_IN_CARRIER THEN
    MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
    ASM_REWRITE_TAC[RING_POLYNOMIAL];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC KPA_NEWTON_STEP THEN
  ASM_REWRITE_TAC[]);;

let SYM_SUMS_SUBFIELD = prove
 (`!(f:A ring) k s.
        field f /\ k subfield_of f /\ FINITE s /\ s SUBSET ring_carrier f /\
        (!i. coeff i
               (ring_product (poly_ring f (:1)) s
                  (\c. poly_sub f (poly_var f one) (poly_const f c))) IN k)
        ==> ring_sum f s (\c. c) IN k /\
            ring_sum f s (\c. ring_pow f c 2) IN k /\
            ring_sum f s (\c. ring_pow f c 3) IN k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `s:A->bool`;
    `ring_mul (poly_ring f (:1))
       (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
       (ring_product (poly_ring f (:1)) s
          (\c. poly_sub f (poly_var f one) (poly_const f (c:A))))`]
   KPA_NEWTON) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!n. coeff n (ring_mul (poly_ring f (:1))
                  (ring_pow (poly_ring f (:1)) (poly_var f one) 3)
                  (ring_product (poly_ring f (:1)) s
                     (\c. poly_sub f (poly_var f one) (poly_const f (c:A)))))
        IN k`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
    SUBGOAL_THEN
     `ring_powerseries f
        (ring_product (poly_ring f (:1)) s
           (\c. poly_sub f (poly_var f one) (poly_const f (c:A))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
      REWRITE_TAC[RING_POLYNOMIAL; RING_PRODUCT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COEFF_POLY_VARPOW_MUL] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST
   [MATCH_MP_TAC IN_SUBRING_NEG; MATCH_MP_TAC IN_SUBRING_ADD;
    MATCH_MP_TAC IN_SUBRING_SUB; MATCH_MP_TAC IN_SUBRING_MUL;
    MATCH_MP_TAC IN_SUBRING_POW; MATCH_MP_TAC IN_SUBRING_NUM;
    CONJ_TAC]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Velu's sums through the kernel polynomial, rationality of E/G, and        *)
(* 2-isogenies.                                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Values of Velu's polynomials t(X) and u(X).                               *)
(* ------------------------------------------------------------------------- *)

let KPB_EVAL_VPOLYS = prove
 (`!f a1 a2 a3 a4 a6 x:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ x IN ring_carrier f
        ==> poly_eval f (ec_vtpoly(f,a1,a2,a3,a4,a6)) x =
            ring_add f (ring_mul f (ring_of_num f 6) (ring_pow f x 2))
             (ring_add f (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) x)
                         (ec_b4(f,a1,a2,a3,a4,a6))) /\
            poly_eval f (ec_vupoly(f,a1,a2,a3,a4,a6)) x =
            ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f x 3))
             (ring_add f
               (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_pow f x 2))
               (ring_add f
                 (ring_mul f
                   (ring_mul f (ring_of_num f 2) (ec_b4(f,a1,a2,a3,a4,a6))) x)
                 (ec_b6(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `x:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_b2(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b4(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b6(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ec_vtpoly; ec_vupoly] THEN
  SUBGOAL_THEN
   `poly_var (f:A ring) one IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (ring_of_num f 6) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (ring_of_num f 4) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (ec_b2(f:A ring,a1,a2,a3,a4,a6)) IN
    ring_carrier(poly_ring f (:1)) /\
    poly_const f (ec_b4(f:A ring,a1,a2,a3,a4,a6)) IN
    ring_carrier(poly_ring f (:1)) /\
    poly_const f (ec_b6(f:A ring,a1,a2,a3,a4,a6)) IN
    ring_carrier(poly_ring f (:1)) /\
    poly_const f (ring_mul f (ring_of_num f 2) (ec_b4(f,a1,a2,a3,a4,a6))) IN
    ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; RING_OF_NUM; RING_MUL];
    ALL_TAC] THEN
  RING_SUBTERMS_CARRIER_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
  ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_EVAL_VAR; RING_OF_NUM; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The sums over an orbit {Q, -Q} with Q <> -Q: t(x) and u(x) + x t(x).      *)
(* ------------------------------------------------------------------------- *)

let KPB_ORBIT_T = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = SOME(x,y))
        ==> ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
             (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) =
            poly_eval f (ec_vtpoly(f,a1,a2,a3,a4,a6)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `\q. ec_vgx(f:A ring,a1,a2,a3,a4,a6) (ec_coords q)`;
    `SOME(x:A,y:A)`; `ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))`]
   VTR_RING_SUM_PAIR)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ec_neg; ec_coords; ec_vgx] THEN CONJ_TAC THEN
    RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[KPB_EVAL_VPOLYS] THEN
  REWRITE_TAC[ec_neg; ec_coords; ec_vgx; ec_b2; ec_b4] THEN RING_TAC);;

let KPB_ORBIT_W = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = SOME(x,y))
        ==> ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
             (\q. ring_sub f
                   (ring_mul f (FST(ec_coords q))
                               (ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)))
                   (ring_mul f (SND(ec_coords q))
                               (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords q)))) =
            ring_add f (poly_eval f (ec_vupoly(f,a1,a2,a3,a4,a6)) x)
             (ring_mul f x (poly_eval f (ec_vtpoly(f,a1,a2,a3,a4,a6)) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] VELU_ORBIT_W) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] KPB_ORBIT_T) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[KPB_EVAL_VPOLYS] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
  ASM_REWRITE_TAC[ec_vgy; ec_b2; ec_b4; ec_b6] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_neg o concl))) THEN
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Sums over G - {O} as sums over the x-coordinates; the fibres of the       *)
(* x-coordinate are the orbits {Q, -Q} (KPA_FIBER).                          *)
(* ------------------------------------------------------------------------- *)

let KPB_SUM_KERSET = prove
 (`!f a1 a2 a3 a4 a6:A g (h:(A#A)option->A) (u:A->A).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        (!q. q IN g /\ ~(q = NONE)
             ==> ring_sum f {q, ec_neg(f,a1,a2,a3,a4,a6) q} h =
                 u(FST(ec_coords q)))
        ==> ring_sum f (g DELETE NONE) h =
            ring_sum f (ec_kerset(f,a1,a2,a3,a4,a6) g) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `\q:(A#A)option. FST(ec_coords q)`;
                 `h:(A#A)option->A`; `(g:(A#A)option->bool) DELETE NONE`]
    RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[FINITE_DELETE] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_kerset] THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:(A#A)option` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_DELETE]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `q:(A#A)option`] KPA_FIBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Velu's sums t and w as sums over the roots of the kernel polynomial.      *)
(* ------------------------------------------------------------------------- *)

let VELU_T_KERSET = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g)
        ==> ec_velu_t(f,a1,a2,a3,a4,a6) g =
            ring_sum f (ec_kerset(f,a1,a2,a3,a4,a6) g)
              (\c. poly_eval f (ec_vtpoly(f,a1,a2,a3,a4,a6)) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERSET_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  REWRITE_TAC[ec_velu_t] THEN MATCH_MP_TAC KPB_SUM_KERSET THEN
  ASM_REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                  ec_coords; FST] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  MATCH_MP_TAC KPB_ORBIT_T THEN ASM_SIMP_TAC[option_DISTINCT]);;

let VELU_W_KERSET = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g)
        ==> ec_velu_w(f,a1,a2,a3,a4,a6) g =
            ring_sum f (ec_kerset(f,a1,a2,a3,a4,a6) g)
              (\c. ring_add f (poly_eval f (ec_vupoly(f,a1,a2,a3,a4,a6)) c)
                     (ring_mul f c
                        (poly_eval f (ec_vtpoly(f,a1,a2,a3,a4,a6)) c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERSET_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  REWRITE_TAC[ec_velu_w] THEN MATCH_MP_TAC KPB_SUM_KERSET THEN
  ASM_REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                  ec_coords; FST] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  MATCH_MP_TAC KPB_ORBIT_W THEN ASM_SIMP_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* Sums of cubic polynomials over the roots, and the rationality of E/G.    *)
(* ------------------------------------------------------------------------- *)

let KPB_SUM_CUBIC = prove
 (`!(f:A ring) a b c d.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f
        ==> !s. FINITE s /\ s SUBSET ring_carrier f
                ==> ring_sum f s
                     (\x. ring_add f (ring_mul f a (ring_pow f x 3))
                           (ring_add f (ring_mul f b (ring_pow f x 2))
                             (ring_add f (ring_mul f c x) d))) =
                    ring_add f
                     (ring_mul f a (ring_sum f s (\x. ring_pow f x 3)))
                     (ring_add f
                       (ring_mul f b (ring_sum f s (\x. ring_pow f x 2)))
                       (ring_add f (ring_mul f c (ring_sum f s (\x. x)))
                          (ring_mul f (ring_of_num f (CARD s)) d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES; CARD_CLAUSES; RING_OF_NUM_0] THEN
    RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ith -> STRIP_TAC THEN MP_TAC ith) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow f x 3 IN ring_carrier f /\ ring_pow f x 2 IN ring_carrier f /\
    ring_add f (ring_mul f a (ring_pow f x 3))
     (ring_add f (ring_mul f b (ring_pow f x 2))
        (ring_add f (ring_mul f c x) (d:A))) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; CARD_CLAUSES; CONJUNCT2 ring_of_num] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(ISPECL [`f:A ring`; `s:A->bool`; t]
                                   RING_SUM))
   [`\x:A. ring_pow f x 3`; `\x:A. ring_pow f x 2`; `\x:A. x`] THEN
  ASSUME_TAC(ISPECL [`f:A ring`; `CARD(s:A->bool)`] RING_OF_NUM) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let KPB_SUM_CUBIC_IN = prove
 (`!(f:A ring) k s (h:A->A) a b c d.
        field f /\ k subfield_of f /\ FINITE s /\ s SUBSET ring_carrier f /\
        (!i. coeff i
               (ring_product (poly_ring f (:1)) s
                  (\c. poly_sub f (poly_var f one) (poly_const f c))) IN k) /\
        a IN k /\ b IN k /\ c IN k /\ d IN k /\
        (!x. x IN s
             ==> h x = ring_add f (ring_mul f a (ring_pow f x 3))
                        (ring_add f (ring_mul f b (ring_pow f x 2))
                          (ring_add f (ring_mul f c x) d)))
        ==> ring_sum f s h IN k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier f /\ (b:A) IN ring_carrier f /\
    (c:A) IN ring_carrier f /\ (d:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:A->bool`; `s:A->bool`] SYM_SUMS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum f s (h:A->A) =
    ring_sum f s
     (\x. ring_add f (ring_mul f a (ring_pow f x 3))
           (ring_add f (ring_mul f b (ring_pow f x 2))
             (ring_add f (ring_mul f c x) (d:A))))`
  SUBST1_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `b:A`; `c:A`; `d:A`] KPB_SUM_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SUBFIELDS_IN_TAC);;

let VELU_RATIONAL = prove
 (`!f a1 a2 a3 a4 a6:A g k.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        k subfield_of f /\
        a1 IN k /\ a2 IN k /\ a3 IN k /\ a4 IN k /\ a6 IN k /\
        (!i. coeff i (ec_kerpoly(f,a1,a2,a3,a4,a6) g) IN k)
        ==> ec_velu_a4(f,a1,a2,a3,a4,a6) g IN k /\
            ec_velu_a6(f,a1,a2,a3,a4,a6) g IN k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERPOLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `!i. coeff i
          (ring_product (poly_ring f (:1)) (ec_kerset(f,a1,a2,a3,a4,a6) g)
             (\c. poly_sub f (poly_var f one) (poly_const f c))) IN
        (k:A->bool)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM ec_kerpoly]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_b2(f:A ring,a1,a2,a3,a4,a6) IN k /\
    ec_b4(f:A ring,a1,a2,a3,a4,a6) IN k /\
    ec_b6(f:A ring,a1,a2,a3,a4,a6) IN k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN SUBFIELDS_IN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_t(f:A ring,a1,a2,a3,a4,a6) g IN k /\
    ec_velu_w(f:A ring,a1,a2,a3,a4,a6) g IN k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VELU_T_KERSET; VELU_W_KERSET] THEN CONJ_TAC THEN
    MATCH_MP_TAC KPB_SUM_CUBIC_IN THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_0 f:A`; `ring_of_num f 6:A`; `ec_b2(f:A ring,a1,a2,a3,a4,a6)`;
        `ec_b4(f:A ring,a1,a2,a3,a4,a6)`];
      MAP_EVERY EXISTS_TAC
       [`ring_of_num f 10:A`;
        `ring_mul f (ring_of_num f 2) (ec_b2(f:A ring,a1,a2,a3,a4,a6))`;
        `ring_mul f (ring_of_num f 3) (ec_b4(f:A ring,a1,a2,a3,a4,a6))`;
        `ec_b6(f:A ring,a1,a2,a3,a4,a6)`]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(SUBFIELDS_IN_TAC THEN NO_TAC) THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
      [UNDISCH_TAC `(x:A) IN ec_kerset(f,a1,a2,a3,a4,a6) g` THEN
       UNDISCH_TAC
        `ec_kerset(f:A ring,a1,a2,a3,a4,a6) g SUBSET ring_carrier f` THEN
       REWRITE_TAC[SUBSET] THEN MESON_TAC[];
       ALL_TAC]) THEN
    ASM_SIMP_TAC[KPB_EVAL_VPOLYS] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN RING_TAC;
    REWRITE_TAC[ec_velu_a4; ec_velu_a6] THEN SUBFIELDS_IN_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Quotients by a subgroup of order 2, and 2-isogenies of y^2 = x^3+ax^2+bx. *)
(* ------------------------------------------------------------------------- *)

let VELU_TWO = prove
 (`!f a1 a2 a3 a4 a6:A x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ec_neg(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) = SOME(x0,y0)
        ==> {NONE, SOME(x0,y0)} subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
            ec_velu(f,a1,a2,a3,a4,a6) {NONE, SOME(x0,y0)} =
            (f,a1,a2,a3,
             ring_sub f a4
               (ring_mul f (ring_of_num f 5)
                  (ec_vgx(f,a1,a2,a3,a4,a6) (x0,y0))),
             ring_sub f a6
               (ring_add f
                 (ring_mul f
                   (ring_add f (ring_pow f a1 2)
                               (ring_mul f (ring_of_num f 4) a2))
                   (ec_vgx(f,a1,a2,a3,a4,a6) (x0,y0)))
                 (ring_mul f (ring_of_num f 7)
                   (ring_mul f x0 (ec_vgx(f,a1,a2,a3,a4,a6) (x0,y0))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_GROUP) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `ec_add(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0)) (SOME(x0,y0)) = NONE`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `SOME(x0:A,y0:A)`] EC_ADD_NEG) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[subgroup_of] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN REWRITE_TAC[ec_curve];
      ASM_REWRITE_TAC[IN_INSERT];
      ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; IN_INSERT;
                      CONJUNCT1 ec_neg];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
      ASM_REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add);
                      IN_INSERT]];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu; ec_velu_a4; ec_velu_a6; ec_velu_t; ec_velu_w;
              PAIR_EQ] THEN
  SUBGOAL_THEN
   `{NONE, SOME(x0:A,y0:A)} DELETE NONE = {SOME(x0,y0)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DELETE; IN_INSERT; NOT_IN_EMPTY] THEN
    MESON_TAC[option_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] VTR_VG_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_SING; ec_coords; RING_SUB; RING_MUL] THEN
  UNDISCH_TAC
   `ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(x0,y0)) = SOME(x0,y0)` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_neg o concl))) THEN
  REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ; ec_vgx; ec_vgy] THEN
  RING_TAC);;

let VELU_ISOG2 = prove
 (`!f a b:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f
        ==> ec_velu(f,ring_0 f,a,ring_0 f,b,ring_0 f)
              {NONE, SOME(ring_0 f,ring_0 f)} =
            (f,ring_0 f,a,ring_0 f,
             ring_neg f (ring_mul f (ring_of_num f 4) b),
             ring_neg f (ring_mul f (ring_of_num f 4) (ring_mul f a b))) /\
            ec_cov(f,ring_0 f,a,ring_0 f,
                   ring_neg f (ring_mul f (ring_of_num f 4) b),
                   ring_neg f (ring_mul f (ring_of_num f 4) (ring_mul f a b)))
                  (ring_1 f,ring_neg f a,ring_0 f,ring_0 f) =
            (f,ring_0 f,ring_neg f (ring_mul f (ring_of_num f 2) a),ring_0 f,
             ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b),
             ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_velu; ec_velu_a4; ec_velu_a6; ec_velu_t; ec_velu_w;
                PAIR_EQ] THEN
    SUBGOAL_THEN
     `{NONE, SOME(ring_0 f:A,ring_0 f)} DELETE NONE =
      {SOME(ring_0 f,ring_0 f)}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_DELETE; IN_INSERT; NOT_IN_EMPTY] THEN
      MESON_TAC[option_DISTINCT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a:A`; `ring_0 f:A`; `b:A`;
                   `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`]
      VTR_VG_CARRIER) THEN
    ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUM_SING; ec_coords; RING_SUB; RING_MUL; RING_0] THEN
    REWRITE_TAC[ec_vgx; ec_vgy] THEN CONJ_TAC THEN RING_TAC;
    REWRITE_TAC[ec_cov; PAIR_EQ; RING_POW_ONE; ring_div; RING_INV_1] THEN
    REPEAT CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Kohel's formula for X_G, and the degree of phi_G.                         *)
(* ------------------------------------------------------------------------- *)

let KPC_LIN = prove
 (`!(f:A ring) c.
        c IN ring_carrier f
        ==> poly_sub f (poly_var f one) (poly_const f c) IN
            ring_carrier(poly_ring f (:1)) /\
            poly_deriv f (poly_sub f (poly_var f one) (poly_const f c)) =
            ring_1(poly_ring f (:1))`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER];
    ASM_SIMP_TAC[POLY_DERIV_SUB; RING_POWERSERIES_VAR; RING_POWERSERIES_CONST;
                 POLY_DERIV_VAR; POLY_DERIV_CONST; POLY_CONST_1] THEN
    REWRITE_TAC[POLY_CLAUSES] THEN
    SIMP_TAC[RING_SUB_RZERO; RING_1]]);;

let KPD_DERIV_RULES = prove
 (`!f p q:(1->num)->A.
        p IN ring_carrier(poly_ring f (:1)) /\
        q IN ring_carrier(poly_ring f (:1))
        ==> poly_deriv f (ring_add (poly_ring f (:1)) p q) =
            ring_add (poly_ring f (:1)) (poly_deriv f p) (poly_deriv f q) /\
            poly_deriv f (ring_sub (poly_ring f (:1)) p q) =
            ring_sub (poly_ring f (:1)) (poly_deriv f p) (poly_deriv f q) /\
            poly_deriv f (ring_mul (poly_ring f (:1)) p q) =
            ring_add (poly_ring f (:1))
              (ring_mul (poly_ring f (:1)) (poly_deriv f p) q)
              (ring_mul (poly_ring f (:1)) p (poly_deriv f q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN STRIP_TAC THEN
  REWRITE_TAC[POLY_RING_CLAUSES] THEN
  ASM_SIMP_TAC[POLY_DERIV_ADD; POLY_DERIV_SUB; POLY_DERIV_MUL;
               RING_POLYNOMIAL_IMP_POWERSERIES]);;

let KPC_LINPROD_INSERT = prove
 (`!(f:A ring) a s.
        FINITE s /\ ~(a IN s) /\ a IN ring_carrier f
        ==> ring_product (poly_ring f (:1)) (a INSERT s)
              (\c. poly_sub f (poly_var f one) (poly_const f c)) =
            ring_mul (poly_ring f (:1))
              (poly_sub f (poly_var f one) (poly_const f a))
              (ring_product (poly_ring f (:1)) s
                 (\c. poly_sub f (poly_var f one) (poly_const f c))) /\
            (!c. c IN s
                 ==> ring_product (poly_ring f (:1)) ((a INSERT s) DELETE c)
                       (\c. poly_sub f (poly_var f one) (poly_const f c)) =
                     ring_mul (poly_ring f (:1))
                       (poly_sub f (poly_var f one) (poly_const f a))
                       (ring_product (poly_ring f (:1)) (s DELETE c)
                          (\c. poly_sub f (poly_var f one)
                                      (poly_const f c)))) /\
            ring_product (poly_ring f (:1)) ((a INSERT s) DELETE a)
              (\c. poly_sub f (poly_var f one) (poly_const f c)) =
            ring_product (poly_ring f (:1)) s
              (\c. poly_sub f (poly_var f one) (poly_const f c))`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; KPC_LIN];
    SUBGOAL_THEN `(a INSERT s) DELETE c = (a:A) INSERT (s DELETE c)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; KPC_LIN; FINITE_DELETE; IN_DELETE];
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]]);;

let KPC_DERIV_LINPROD = prove
 (`!(f:A ring) s.
        FINITE s /\ s SUBSET ring_carrier f
        ==> poly_deriv f
              (ring_product (poly_ring f (:1)) s
                 (\c. poly_sub f (poly_var f one) (poly_const f c))) =
            ring_sum (poly_ring f (:1)) s
              (\c. ring_product (poly_ring f (:1)) (s DELETE c)
                     (\c. poly_sub f (poly_var f one) (poly_const f c))) /\
            ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1))
                 (poly_deriv f
                    (ring_product (poly_ring f (:1)) s
                       (\c. poly_sub f (poly_var f one) (poly_const f c))))
                 2)
              (ring_mul (poly_ring f (:1))
                 (ring_product (poly_ring f (:1)) s
                    (\c. poly_sub f (poly_var f one) (poly_const f c)))
                 (poly_deriv f (poly_deriv f
                    (ring_product (poly_ring f (:1)) s
                       (\c. poly_sub f (poly_var f one) (poly_const f c)))))) =
            ring_sum (poly_ring f (:1)) s
              (\c. ring_pow (poly_ring f (:1))
                     (ring_product (poly_ring f (:1)) (s DELETE c)
                        (\c. poly_sub f (poly_var f one) (poly_const f c)))
                     2)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES] THEN
    REWRITE_TAC[POLY_RING_CLAUSES; POLY_DERIV_1; POLY_DERIV_0] THEN
    DISCH_TAC THEN REWRITE_TAC[POLY_CLAUSES] THEN GEN_RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `s:A->bool`] KPC_LINPROD_INSERT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] KPC_LIN) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `L = poly_sub f (poly_var f one) (poly_const f (a:A))` THEN
  STRIP_TAC THEN
  ABBREV_TAC `p = ring_product (poly_ring f (:1)) s
                     (\c. poly_sub f (poly_var f one)
                                   (poly_const f (c:A)))` THEN
  SUBGOAL_THEN `p IN ring_carrier(poly_ring f (:1)) /\
                poly_deriv f p IN ring_carrier(poly_ring (f:A ring) (:1)) /\
                poly_deriv f (poly_deriv f p) IN
                ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN SIMP_TAC[POLY_DERIV_IN_CARRIER; RING_PRODUCT];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_PRODUCT; RING_POW; RING_MUL_POW;
               RING_SUM_LMUL; KPD_DERIV_RULES; RING_MUL;
               RING_ADD; RING_MUL_LID] THEN
  PURE_GEN_RING_TAC);;

let KPC_ORBIT_RING = prove
 (`!r X C B2 B4 B6 Q:A.
        X IN ring_carrier r /\ C IN ring_carrier r /\
        B2 IN ring_carrier r /\ B4 IN ring_carrier r /\
        B6 IN ring_carrier r /\ Q IN ring_carrier r
        ==> ring_mul r
             (ring_add r
               (ring_mul r
                 (ring_add r (ring_mul r (ring_of_num r 6) (ring_pow r C 2))
                   (ring_add r (ring_mul r B2 C) B4))
                 (ring_sub r X C))
               (ring_add r (ring_mul r (ring_of_num r 4) (ring_pow r C 3))
                 (ring_add r (ring_mul r B2 (ring_pow r C 2))
                   (ring_add r
                     (ring_mul r (ring_mul r (ring_of_num r 2) B4) C) B6))))
             (ring_pow r Q 2) =
            ring_add r
             (ring_sub r
               (ring_mul r
                 (ring_add r (ring_mul r (ring_of_num r 4) (ring_pow r X 3))
                   (ring_add r (ring_mul r B2 (ring_pow r X 2))
                     (ring_add r
                       (ring_mul r (ring_mul r (ring_of_num r 2) B4) X) B6)))
                 (ring_pow r Q 2))
               (ring_mul r
                 (ring_add r (ring_mul r (ring_of_num r 6) (ring_pow r X 2))
                   (ring_add r (ring_mul r B2 X) B4))
                 (ring_mul r (ring_mul r (ring_sub r X C) Q) Q)))
             (ring_mul r (ring_of_num r 2)
               (ring_mul r (ring_sub r X C)
                 (ring_pow r (ring_mul r (ring_sub r X C) Q) 2)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let KPC_ORBIT_POLY = prove
 (`!f a1 a2 a3 a4 a6 c:A Q.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ c IN ring_carrier f /\
        Q IN ring_carrier(poly_ring f (:1))
        ==> ring_mul (poly_ring f (:1))
             (ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1))
                 (poly_const f
                   (ring_add f (ring_mul f (ring_of_num f 6) (ring_pow f c 2))
                     (ring_add f (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) c)
                                 (ec_b4(f,a1,a2,a3,a4,a6)))))
                 (poly_sub f (poly_var f one) (poly_const f c)))
               (poly_const f
                 (ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f c 3))
                   (ring_add f
                     (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_pow f c 2))
                     (ring_add f
                       (ring_mul f
                         (ring_mul f (ring_of_num f 2)
                                     (ec_b4(f,a1,a2,a3,a4,a6))) c)
                       (ec_b6(f,a1,a2,a3,a4,a6)))))))
             (ring_pow (poly_ring f (:1)) Q 2) =
            ring_add (poly_ring f (:1))
             (ring_sub (poly_ring f (:1))
               (ring_mul (poly_ring f (:1)) (ec_vupoly(f,a1,a2,a3,a4,a6))
                 (ring_pow (poly_ring f (:1)) Q 2))
               (ring_mul (poly_ring f (:1)) (ec_vtpoly(f,a1,a2,a3,a4,a6))
                 (ring_mul (poly_ring f (:1))
                   (ring_mul (poly_ring f (:1))
                     (poly_sub f (poly_var f one) (poly_const f c)) Q) Q)))
             (ring_mul (poly_ring f (:1)) (ring_of_num (poly_ring f (:1)) 2)
               (ring_mul (poly_ring f (:1))
                 (poly_sub f (poly_var f one) (poly_const f c))
                 (ring_pow (poly_ring f (:1))
                   (ring_mul (poly_ring f (:1))
                     (poly_sub f (poly_var f one) (poly_const f c)) Q) 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_vtpoly; ec_vupoly] THEN
  MAP_EVERY (fun (t,v) -> UNDISCH_TAC (mk_comb(mk_comb
                   (`(IN):A->(A->bool)->bool`,t),
                 `ring_carrier(f:A ring)`)) THEN
                SPEC_TAC(t,v))
   [`ec_b2(f:A ring,a1,a2,a3,a4,a6)`,`b2:A`;
    `ec_b4(f:A ring,a1,a2,a3,a4,a6)`,`b4:A`;
    `ec_b6(f:A ring,a1,a2,a3,a4,a6)`,`b6:A`] THEN
  REPEAT STRIP_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV(RING_HOMOMORPHISM_IMAGE_CONV
    (ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST))) THEN
  REWRITE_TAC[POLY_CLAUSES] THEN
  MATCH_MP_TAC KPC_ORBIT_RING THEN
  ASM_REWRITE_TAC[POLY_CONST; POLY_VAR_UNIV]);;

let KPC_SUM_LIN3 = prove
 (`!r A B C D E (h1:K->A) h2 h3 s.
        FINITE s /\ A IN ring_carrier r /\ B IN ring_carrier r /\
        C IN ring_carrier r /\ D IN ring_carrier r /\ E IN ring_carrier r /\
        (!c. c IN s ==> h1 c IN ring_carrier r /\ h2 c IN ring_carrier r /\
                        h3 c IN ring_carrier r)
        ==> ring_sum r s
              (\c. ring_add r
                     (ring_sub r (ring_mul r A (h1 c))
                                 (ring_mul r B (ring_mul r D (h2 c))))
                     (ring_mul r C (ring_mul r (h3 c) E))) =
            ring_add r
              (ring_sub r (ring_mul r A (ring_sum r s h1))
                          (ring_mul r B (ring_mul r D (ring_sum r s h2))))
              (ring_mul r C (ring_mul r (ring_sum r s h3) E))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES] THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT DISCH_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_IN_INSERT]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum r s (h1:K->A) IN ring_carrier r /\
    ring_sum r s h2 IN ring_carrier r /\ ring_sum r s h3 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add r (ring_sub r (ring_mul r A ((h1:K->A) a))
                           (ring_mul r B (ring_mul r D (h2 a))))
               (ring_mul r C (ring_mul r (h3 a) E)) IN ring_carrier r`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let KPC_SUM_LIN = prove
 (`!(f:A ring) s.
        FINITE s /\ s SUBSET ring_carrier f
        ==> ring_sum (poly_ring f (:1)) s
              (\c. poly_sub f (poly_var f one) (poly_const f c)) =
            ring_sub (poly_ring f (:1))
              (ring_mul (poly_ring f (:1))
                 (ring_of_num (poly_ring f (:1)) (CARD s)) (poly_var f one))
              (poly_const f (ring_sum f s (\c. c)))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES; CARD_CLAUSES; POLY_CONST_0] THEN
    DISCH_TAC THEN REWRITE_TAC[POLY_CLAUSES] THEN
    MP_TAC(ISPECL [`f:A ring`; `one:1`] POLY_VAR_UNIV) THEN
    GEN_RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`] KPC_LIN) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; CARD_CLAUSES; RING_SUM] THEN
  SUBGOAL_THEN `ring_sum f s (\c:A. c) IN ring_carrier f` ASSUME_TAC THENL
   [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_CONST_ADD] THEN
  REWRITE_TAC[POLY_CLAUSES; ADD1; RING_OF_NUM_ADD] THEN
  MP_TAC(ISPECL [`f:A ring`; `one:1`] POLY_VAR_UNIV) THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `a:A`] POLY_CONST) THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `ring_sum f s (\c:A. c)`] POLY_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT DISCH_TAC THEN GEN_RING_TAC);;
let KPC_VTU_CARRIER = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_vtpoly(f,a1,a2,a3,a4,a6) IN ring_carrier(poly_ring f (:1)) /\
            ec_vupoly(f,a1,a2,a3,a4,a6) IN ring_carrier(poly_ring f (:1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_INVARIANTS_IN_CARRIER) THEN
  REWRITE_TAC[ec_vtpoly; ec_vupoly] THEN CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
          MATCH_MP_TAC RING_POW) THEN TRY CONJ_TAC) THEN
  ASM_SIMP_TAC[POLY_CONST; POLY_VAR_UNIV; RING_OF_NUM; RING_MUL]);;
let KPC_KOHEL_SUM = prove
 (`!f a1 a2 a3 a4 a6:A g.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        FINITE(ec_kerset(f,a1,a2,a3,a4,a6) g) /\
        ec_kerset(f,a1,a2,a3,a4,a6) g SUBSET ring_carrier f
        ==> ec_kohel_num(f,a1,a2,a3,a4,a6) g =
            ring_add (poly_ring f (:1))
             (ring_mul (poly_ring f (:1)) (poly_var f one)
               (ring_pow (poly_ring f (:1))
                  (ec_kerpoly(f,a1,a2,a3,a4,a6) g) 2))
             (ring_sum (poly_ring f (:1)) (ec_kerset(f,a1,a2,a3,a4,a6) g)
               (\c. ring_mul (poly_ring f (:1))
                     (ring_add (poly_ring f (:1))
                       (ring_mul (poly_ring f (:1))
                         (poly_const f
                           (ring_add f
                             (ring_mul f (ring_of_num f 6) (ring_pow f c 2))
                             (ring_add f
                               (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) c)
                               (ec_b4(f,a1,a2,a3,a4,a6)))))
                         (poly_sub f (poly_var f one) (poly_const f c)))
                       (poly_const f
                         (ring_add f
                           (ring_mul f (ring_of_num f 4) (ring_pow f c 3))
                           (ring_add f
                             (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
                                         (ring_pow f c 2))
                             (ring_add f
                               (ring_mul f
                                 (ring_mul f (ring_of_num f 2)
                                             (ec_b4(f,a1,a2,a3,a4,a6))) c)
                               (ec_b6(f,a1,a2,a3,a4,a6)))))))
                     (ring_pow (poly_ring f (:1))
                       (ring_product (poly_ring f (:1))
                          (ec_kerset(f,a1,a2,a3,a4,a6) g DELETE c)
                          (\c. poly_sub f (poly_var f one) (poly_const f c)))
                       2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_kohel_num; ec_kerpoly] THEN
  ABBREV_TAC `S = ec_kerset(f:A ring,a1,a2,a3,a4,a6) g` THEN
  SUBGOAL_THEN
   `!c. c IN S
        ==> ring_mul (poly_ring f (:1))
             (poly_sub f (poly_var f one) (poly_const f c))
             (ring_product (poly_ring f (:1)) (S DELETE c)
               (\c. poly_sub f (poly_var f one) (poly_const f c))) =
            ring_product (poly_ring f (:1)) S
               (\c. poly_sub f (poly_var f one) (poly_const (f:A ring) c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `c:A`; `S DELETE (c:A)`]
      KPC_LINPROD_INSERT) THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `S:A->bool`] KPC_DERIV_LINPROD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `psi = ring_product (poly_ring f (:1)) S
                     (\c. poly_sub f (poly_var f one)
                                   (poly_const (f:A ring) c))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") (LABEL_TAC "d2")) THEN
  SUBGOAL_THEN
   `!c:A. c IN S
        ==> ring_mul (poly_ring (f:A ring) (:1))
             (ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1))
                 (poly_const f
                   (ring_add f (ring_mul f (ring_of_num f 6) (ring_pow f c 2))
                     (ring_add f (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) c)
                                 (ec_b4(f,a1,a2,a3,a4,a6)))))
                 (poly_sub f (poly_var f one) (poly_const f c)))
               (poly_const f
                 (ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f c 3))
                   (ring_add f
                     (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_pow f c 2))
                     (ring_add f
                       (ring_mul f
                         (ring_mul f (ring_of_num f 2)
                                     (ec_b4(f,a1,a2,a3,a4,a6))) c)
                       (ec_b6(f,a1,a2,a3,a4,a6)))))))
             (ring_pow (poly_ring f (:1))
               (ring_product (poly_ring f (:1)) (S DELETE c)
                 (\c. poly_sub f (poly_var f one) (poly_const f c))) 2) =
            ring_add (poly_ring f (:1))
             (ring_sub (poly_ring f (:1))
               (ring_mul (poly_ring f (:1)) (ec_vupoly(f,a1,a2,a3,a4,a6))
                 (ring_pow (poly_ring f (:1))
                   (ring_product (poly_ring f (:1)) (S DELETE c)
                     (\c. poly_sub f (poly_var f one) (poly_const f c))) 2))
               (ring_mul (poly_ring f (:1)) (ec_vtpoly(f,a1,a2,a3,a4,a6))
                 (ring_mul (poly_ring f (:1)) psi
                   (ring_product (poly_ring f (:1)) (S DELETE c)
                     (\c. poly_sub f (poly_var f one) (poly_const f c))))))
             (ring_mul (poly_ring f (:1)) (ring_of_num (poly_ring f (:1)) 2)
               (ring_mul (poly_ring f (:1))
                 (poly_sub f (poly_var f one) (poly_const f c))
                 (ring_pow (poly_ring f (:1)) psi 2)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) KPC_ORBIT_POLY o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_PRODUCT] THEN ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    KPC_VTU_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `psi IN ring_carrier(poly_ring (f:A ring) (:1))` ASSUME_TAC
  THENL [EXPAND_TAC "psi" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) KPC_SUM_LIN3 o rand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; RING_POW; RING_MUL; RING_PRODUCT] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[RING_MUL; RING_POW; KPC_LIN]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `S:A->bool`] KPC_SUM_LIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REMOVE_THEN "d1" (fun th -> REWRITE_TAC[GSYM th]) THEN
  REMOVE_THEN "d2" (fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `ring_sum f S (\c:A. c) IN ring_carrier f` ASSUME_TAC THENL
   [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_CONST_MUL; RING_OF_NUM] THEN
  REWRITE_TAC[POLY_CLAUSES; POLY_CONST_OF_NUM] THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `ring_sum f S (\c:A. c)`]
    POLY_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`poly_const f (ring_sum f S (\c:A. c)):(1->num)->A`,
           `s1:(1->num)->A`) THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `CARD(S:A->bool)`]
    RING_OF_NUM) THEN
  SPEC_TAC(`ring_of_num (poly_ring (f:A ring) (:1)) (CARD(S:A->bool))`,
           `m:(1->num)->A`) THEN
  SUBGOAL_THEN
   `poly_deriv f psi IN ring_carrier(poly_ring (f:A ring) (:1)) /\
    poly_deriv f (poly_deriv f psi) IN ring_carrier(poly_ring (f:A ring) (:1))`
  MP_TAC THENL [ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `one:1`] POLY_VAR_UNIV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN PURE_GEN_RING_TAC);;
let KPC_LINPOW_LEAD = prove
 (`!(f:A ring) c k.
        c IN ring_carrier f
        ==> poly_lead f k
             (ring_pow (poly_ring f (:1))
                (poly_sub f (poly_var f one) (poly_const f c)) k)
             (ring_1 f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[POLY_CLAUSES] THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:num` o MATCH_MP POLY_LEAD_POW o
    MATCH_MP POLY_LEAD_X_MINUS) THEN
  REWRITE_TAC[MULT_CLAUSES; RING_POW_ONE]);;

let KPC_POLY_LEAD_PRODUCT = prove
 (`!(f:A ring) (L:K->(1->num)->A) n s.
        FINITE s /\ (!c. c IN s ==> poly_lead f (n c) (L c) (ring_1 f))
        ==> poly_lead f (nsum s n) (ring_product (poly_ring f (:1)) s L)
                      (ring_1 f)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES; POLY_LEAD_1] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun th' ->
    MP_TAC(MP th (CONJUNCT2 th')) THEN ASSUME_TAC(CONJUNCT1 th'))) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP POLY_LEAD_IN_CARRIER) THEN
  SUBGOAL_THEN `(L:K->(1->num)->A) a IN ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL [ASM_MESON_TAC[poly_lead]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; NSUM_CLAUSES] THEN
  SUBGOAL_THEN `ring_1 f:A = ring_mul f (ring_1 f) (ring_1 f)` SUBST1_TAC THENL
   [SIMP_TAC[RING_MUL_LID; RING_1]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_LEAD_MUL THEN ASM_REWRITE_TAC[]);;

let KPC_POLY_LEAD_SUM0 = prove
 (`!(f:A ring) (h:K->(1->num)->A) k s.
        FINITE s /\ (!c. c IN s ==> poly_lead f k (h c) (ring_0 f))
        ==> poly_lead f k (ring_sum (poly_ring f (:1)) s h) (ring_0 f)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; POLY_LEAD_0] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun th' ->
    MP_TAC(MP th (CONJUNCT2 th')) THEN ASSUME_TAC(CONJUNCT1 th'))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(h:K->(1->num)->A) a IN ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL [ASM_MESON_TAC[poly_lead]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES] THEN
  SUBGOAL_THEN `ring_0 f:A = ring_add f (ring_0 f) (ring_0 f)` SUBST1_TAC THENL
   [SIMP_TAC[RING_ADD_LZERO; RING_0]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_LEAD_ADD THEN ASM_REWRITE_TAC[]);;

let KPC_EVAL_LINPOW = prove
 (`!(f:A ring) c z k.
        c IN ring_carrier f /\ z IN ring_carrier f
        ==> poly_eval f
              (ring_pow (poly_ring f (:1))
                 (poly_sub f (poly_var f one) (poly_const f c)) k) z =
            ring_pow f (ring_sub f z c) k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `z:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`poly_sub f (poly_var f one) (poly_const f c):(1->num)->A`; `k:num`]) THEN
  ASM_SIMP_TAC[KPC_LIN] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
               POLY_EVAL_VAR; POLY_EVAL_CONST]);;
let KPC_COPRIME_ROOTS = prove
 (`!(f:A ring) a b.
        algebraically_closed_field f /\
        a IN ring_carrier(poly_ring f (:1)) /\
        b IN ring_carrier(poly_ring f (:1)) /\
        ~(b = ring_0(poly_ring f (:1))) /\
        (!z. z IN ring_carrier f /\ poly_eval f b z = ring_0 f
             ==> ~(poly_eval f a z = ring_0 f))
        ==> ring_coprime (poly_ring f (:1)) (a,b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_REWRITE_TAC[ring_coprime] THEN
  X_GEN_TAC `d:(1->num)->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL [ASM_MESON_TAC[ring_divides]; ALL_TAC] THEN
  ASM_CASES_TAC `poly_deg f (d:(1->num)->A) = 0` THENL
   [MP_TAC(ISPECL [`f:A ring`; `d:(1->num)->A`] FIELD_POLY_DEG_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_divides (poly_ring f (:1)) d (b:(1->num)->A)` THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 POLY_CLAUSES);
                    RING_DIVIDES_ZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:(1->num)->A` o CONJUNCT2 o
    GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `z:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `f:A ring`;
     `\p. poly_eval (f:A ring) p z`; `d:(1->num)->A`; `a:(1->num)->A`]
     RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `f:A ring`;
     `\p. poly_eval (f:A ring) p z`; `d:(1->num)->A`; `b:(1->num)->A`]
     RING_DIVIDES_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_DIVIDES_ZERO] THEN MESON_TAC[]);;
let KPC_RING_SUM_SINGLE = prove
 (`!r s (h:K->A) a.
        FINITE s /\ a IN s /\ h a IN ring_carrier r /\
        (!c. c IN s /\ ~(c = a) ==> h c = ring_0 r)
        ==> ring_sum r s h = h a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `h:K->A`; `s:K->bool`; `a:K`]
    RING_SUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_sum r (s DELETE a) (h:K->A) = ring_0 r` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[IN_DELETE];
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[RING_SUM; RING_SUB_EQ_0]]);;

let KPC_EVAL_XDS = prove
 (`!(f:A ring) z D (R:K->(1->num)->A) G s.
        z IN ring_carrier f /\ D IN ring_carrier(poly_ring f (:1)) /\
        FINITE s /\
        (!c. c IN s ==> R c IN ring_carrier(poly_ring f (:1)) /\
                        G c IN ring_carrier(poly_ring f (:1)))
        ==> poly_eval f
             (ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1)) (poly_var f one) D)
               (ring_sum (poly_ring f (:1)) s
                  (\c. ring_mul (poly_ring f (:1)) (R c) (G c)))) z =
            ring_add f (ring_mul f z (poly_eval f D z))
              (ring_sum f s
                 (\c. ring_mul f (poly_eval f (R c) z)
                                 (poly_eval f (G c) z)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `z:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_MUL o
    check (fun th -> is_comb(concl th) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                     "ring_homomorphism")) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUM; POLY_VAR_UNIV; POLY_EVAL_VAR;
               POLY_EVAL_RING_SUM]);;

let KPC_RING_SUM_SINGLE_NZ = prove
 (`!r s (h:K->A) a.
        FINITE s /\ a IN s /\ h a IN ring_carrier r /\ ~(h a = ring_0 r) /\
        (!c. c IN s /\ ~(c = a) ==> h c = ring_0 r)
        ==> ~(ring_sum r s h = ring_0 r)`,
  SMT_TAC[KPC_RING_SUM_SINGLE]);;

let KPC_FRAC_POLY = prove
 (`!(f:A ring) s n R.
        algebraically_closed_field f /\ FINITE s /\ s SUBSET ring_carrier f /\
        (!c. c IN s
             ==> R c IN ring_carrier(poly_ring f (:1)) /\
                 poly_deg f (R c) < n c /\
                 ~(poly_eval f (R c) c = ring_0 f))
        ==> poly_lead f (nsum s n)
              (ring_product (poly_ring f (:1)) s
                 (\c. ring_pow (poly_ring f (:1))
                        (poly_sub f (poly_var f one) (poly_const f c)) (n c)))
              (ring_1 f) /\
            poly_lead f (nsum s n + 1)
              (ring_add (poly_ring f (:1))
                (ring_mul (poly_ring f (:1)) (poly_var f one)
                  (ring_product (poly_ring f (:1)) s
                    (\c. ring_pow (poly_ring f (:1))
                           (poly_sub f (poly_var f one) (poly_const f c))
                           (n c))))
                (ring_sum (poly_ring f (:1)) s
                  (\c. ring_mul (poly_ring f (:1)) (R c)
                         (ring_product (poly_ring f (:1)) (s DELETE c)
                           (\c. ring_pow (poly_ring f (:1))
                                  (poly_sub f (poly_var f one)
                                              (poly_const f c))
                                  (n c))))))
              (ring_1 f) /\
            ring_coprime (poly_ring f (:1))
              (ring_add (poly_ring f (:1))
                (ring_mul (poly_ring f (:1)) (poly_var f one)
                  (ring_product (poly_ring f (:1)) s
                    (\c. ring_pow (poly_ring f (:1))
                           (poly_sub f (poly_var f one) (poly_const f c))
                           (n c))))
                (ring_sum (poly_ring f (:1)) s
                  (\c. ring_mul (poly_ring f (:1)) (R c)
                         (ring_product (poly_ring f (:1)) (s DELETE c)
                           (\c. ring_pow (poly_ring f (:1))
                                  (poly_sub f (poly_var f one)
                                              (poly_const f c))
                                  (n c))))),
               ring_product (poly_ring f (:1)) s
                 (\c. ring_pow (poly_ring f (:1))
                        (poly_sub f (poly_var f one) (poly_const f c))
                        (n c)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `L = \c. ring_pow (poly_ring f (:1))
              (poly_sub f (poly_var f one) (poly_const f c))
              ((n:A->num) c)` THEN
  SUBGOAL_THEN
   `!c. c IN s ==> poly_lead (f:A ring) ((n:A->num) c)
                                ((L:A->(1->num)->A) c) (ring_1 f)`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC KPC_LINPOW_LEAD THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\c. ring_pow (poly_ring f (:1))
          (poly_sub f (poly_var f one) (poly_const f c)) ((n:A->num) c)) =
    (L:A->(1->num)->A)`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_lead f (nsum s (n:A->num))
      (ring_product (poly_ring f (:1)) s (L:A->(1->num)->A)) (ring_1 f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC KPC_POLY_LEAD_PRODUCT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c. c IN s
        ==> poly_lead f (nsum s n + 1)
             (ring_mul (poly_ring f (:1)) ((R:A->(1->num)->A) c)
               (ring_product (poly_ring f (:1)) (s DELETE c)
                  (L:A->(1->num)->A)))
             (ring_0 f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    USE_THEN "R" (MP_TAC o SPEC `c:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC POLY_LEAD_LT THEN
    MAP_EVERY EXISTS_TAC
     [`((n:A->num) c - 1) + nsum (s DELETE c) n`;
      `ring_mul f (coeff ((n:A->num) c - 1) ((R:A->(1->num)->A) c))
                  (ring_1 f)`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY_LEAD_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC POLY_LEAD_EXISTS THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        MATCH_MP_TAC KPC_POLY_LEAD_PRODUCT THEN
        ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE]];
      MP_TAC(ISPECL [`n:A->num`; `s:A->bool`; `c:A`] NSUM_DELETE) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_lead f (nsum s n + 1)
      (ring_sum (poly_ring f (:1)) s
         (\c. ring_mul (poly_ring f (:1)) ((R:A->(1->num)->A) c)
                (ring_product (poly_ring f (:1)) (s DELETE c)
                   (L:A->(1->num)->A))))
      (ring_0 f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC KPC_POLY_LEAD_SUM0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [POLY_LEAD_TAC; DISCH_TAC] THEN
  MATCH_MP_TAC KPC_COPRIME_ROOTS THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[poly_lead];
    ASM_SMT_TAC[poly_lead];
    DISCH_TAC THEN UNDISCH_TAC
     `poly_lead f (nsum s n)
        (ring_product (poly_ring f (:1)) s (L:A->(1->num)->A)) (ring_1 f)` THEN
    ASM_REWRITE_TAC[poly_lead; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES);
                    COEFF_POLY_0] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t SUBSET s
        ==> poly_eval f (ring_product (poly_ring f (:1)) t L) z =
            ring_product f t
              (\c. ring_pow f (ring_sub f z c) ((n:A->num) c))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET; poly_lead; SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    EXPAND_TAC "L" THEN REWRITE_TAC[] THEN MATCH_MP_TAC KPC_EVAL_LINPOW THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN s` ASSUME_TAC THENL
   [UNDISCH_TAC
     `poly_eval f (ring_product (poly_ring f (:1)) s (L:A->(1->num)->A)) z =
      ring_0 (f:A ring)` THEN
    ASM_SIMP_TAC[SUBSET_REFL; INTEGRAL_DOMAIN_PRODUCT_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_pow f (ring_sub f z c) ((n:A->num) c) = ring_0 f` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
                 RING_SUB_EQ_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) KPC_EVAL_XDS o lhand o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT] THEN ASM_MESON_TAC[poly_lead];
    DISCH_THEN SUBST1_TAC] THEN
  UNDISCH_TAC
   `poly_eval f (ring_product (poly_ring f (:1)) s (L:A->(1->num)->A)) z =
    ring_0 (f:A ring)` THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[DELETE_SUBSET; RING_MUL_RZERO; RING_ADD_LZERO; RING_SUM] THEN
  MATCH_MP_TAC KPC_RING_SUM_SINGLE_NZ THEN EXISTS_TAC `z:A` THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "R" (MP_TAC o SPEC `z:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `~(ring_product f (s DELETE z)
       (\c. ring_pow f (ring_sub f z c) ((n:A->num) c)) = ring_0 f)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 FINITE_DELETE; IN_DELETE; NOT_EXISTS_THM] THEN
    X_GEN_TAC `c:A` THEN ASM_CASES_TAC `(c:A) IN s` THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `c:A = z` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_SUB_EQ_0] THEN
    UNDISCH_TAC `~(c:A = z)` THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; POLY_EVAL; RING_PRODUCT];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 POLY_EVAL; RING_PRODUCT];
    X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_product f (s DELETE c)
        (\c. ring_pow f (ring_sub f z c) ((n:A->num) c)) = ring_0 f`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO; POLY_EVAL]) THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `z:A` THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_SUB_REFL; RING_POW_ZERO] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC]);;
let KPC_HOM_FRAC = prove
 (`!P K (h:B->C) x0 (s:A->bool) W L R.
        ring_homomorphism(P,K) h /\ FINITE s /\ x0 IN ring_carrier P /\
        (!c. c IN s
             ==> W c IN ring_carrier K /\ L c IN ring_carrier P /\
                 R c IN ring_carrier P /\
                 ring_mul K (W c) (h(L c)) = h(R c))
        ==> ring_mul K (ring_add K (h x0) (ring_sum K s W))
                       (h(ring_product P s L)) =
            h(ring_add P (ring_mul P x0 (ring_product P s L))
                (ring_sum P s
                   (\c. ring_mul P (R c) (ring_product P (s DELETE c) L))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "W")))) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier P ==> (h:B->C) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 RING_MUL; RING_SUM; RING_PRODUCT]) THEN
  FIRST_ASSUM(MP_TAC o ISPECL
    [`\c. ring_mul P ((R:A->B) c) (ring_product P (s DELETE c) L)`;
     `s:A->bool`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_PRODUCT]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_SUM; RING_PRODUCT] THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
  ASM_SIMP_TAC[RING_PRODUCT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "W" (MP_TAC o SPEC `c:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`P:B ring`; `L:A->B`; `s:A->bool`; `c:A`]
    RING_PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_PRODUCT]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `(h:B->C)(L(c:A)) IN ring_carrier K /\
    h(ring_product P (s DELETE c) L) IN ring_carrier K`
  MP_TAC THENL [ASM_SIMP_TAC[RING_PRODUCT]; ALL_TAC] THEN
  UNDISCH_TAC `(W:A->C) c IN ring_carrier K` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;
let KPC_TU_FIELD = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ring_add f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
              (ec_vgx(f,a1,a2,a3,a4,a6)
                (x,ring_neg f
                     (ring_add f y (ring_add f (ring_mul f a1 x) a3)))) =
            ring_add f (ring_mul f (ring_of_num f 6) (ring_pow f x 2))
              (ring_add f (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) x)
                          (ec_b4(f,a1,a2,a3,a4,a6))) /\
            ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2 =
            ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f x 3))
              (ring_add f
                (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_pow f x 2))
                (ring_add f
                  (ring_mul f
                    (ring_mul f (ring_of_num f 2) (ec_b4(f,a1,a2,a3,a4,a6))) x)
                  (ec_b6(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_vgx; ec_vgy; ec_b2; ec_b4; ec_b6] THEN
  CONJ_TAC THEN RING_TAC);;

let KPC_NEG_FIXED = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> (ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = SOME(x,y) <=>
             ec_vgy(f,a1,a2,a3,a4,a6) (x,y) = ring_0 f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_neg; ec_vgy; option_INJ; PAIR_EQ] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC(RING_RULE
     `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                ring_neg r (ring_add r a b) = a
                ==> ring_neg r
                     (ring_add r (ring_mul r (ring_of_num r 2) a) b) =
                    ring_0 r`) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL];
    DISCH_TAC THEN MATCH_MP_TAC(RING_RULE
     `!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r /\
                ring_neg r (ring_add r (ring_mul r (ring_of_num r 2) a) b) =
                ring_0 r
                ==> ring_neg r (ring_add r a b) = a`) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL]]);;
let KPC_FIBRE_SUM = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                 {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
                 (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_ftrans(f,a1,a2,a3,a4,a6) q
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                        (ec_fpoly(f,a1,a2,a3,a4,a6)
                           (poly_const f (FST(ec_coords q))))))
              (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6)
                    (poly_sub f (poly_var f one) (poly_const f x))) 2) =
            ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f,a1,a2,a3,a4,a6)
                    (poly_const f
                      (ring_sum f
                         {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
                         (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)))))
                 (ec_fpoly(f,a1,a2,a3,a4,a6)
                    (poly_sub f (poly_var f one) (poly_const f x))))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (poly_const f
                   (ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`; `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                 `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                    (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x))`;
                 `ring_sum f
                    {SOME(x:A,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
                    (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q))`;
                 `ring_pow f (ec_vgy(f:A ring,a1,a2,a3,a4,a6) (x,y)) 2`]
    VELU_ORBIT_X) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EC_FPOLY_XMINUS] THEN
  MATCH_MP_TAC FIELD_DIV_RMUL THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `poly_sub f (poly_var f one) (poly_const f (x:A))`]
    EC_FPOLY_NONZERO) THEN
  ASM_SIMP_TAC[KPC_LIN; POLY_X_MINUS_A_NONZERO; FIELD_IMP_NONTRIVIAL_RING;
               EC_FPOLY_XMINUS] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN TRY(MATCH_MP_TAC RING_MUL) THEN
  ASM_SIMP_TAC[RING_SUM; RING_POW; VTR_VG_CARRIER]);;
let KPC_R_PROPS = prove
 (`!(f:A ring) t u c.
        t IN ring_carrier f /\ u IN ring_carrier f /\ c IN ring_carrier f
        ==> ring_add (poly_ring f (:1))
              (ring_mul (poly_ring f (:1)) (poly_const f t)
                 (poly_sub f (poly_var f one) (poly_const f c)))
              (poly_const f u) IN ring_carrier(poly_ring f (:1)) /\
            poly_deg f
             (ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1)) (poly_const f t)
                  (poly_sub f (poly_var f one) (poly_const f c)))
               (poly_const f u)) < 2 /\
            poly_eval f
             (ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1)) (poly_const f t)
                  (poly_sub f (poly_var f one) (poly_const f c)))
               (poly_const f u)) c = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[POLY_CLAUSES] THEN
  SUBGOAL_THEN
   `poly_lead (f:A ring) 1
     (ring_add (poly_ring f (:1))
       (ring_mul (poly_ring f (:1)) (poly_const f t)
          (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f c)))
       (poly_const f u))
     (ring_add f (ring_mul f t (ring_1 f)) (ring_0 f))`
  MP_TAC THENL
   [MATCH_MP_TAC POLY_LEAD_ADD THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[ARITH_RULE `1 = 0 + 1`] THEN
      MATCH_MP_TAC POLY_LEAD_MUL THEN
      ASM_SIMP_TAC[POLY_LEAD_CONST; POLY_LEAD_X_MINUS];
      MATCH_MP_TAC POLY_LEAD_LT THEN MAP_EVERY EXISTS_TAC [`0`; `u:A`] THEN
      ASM_SIMP_TAC[POLY_LEAD_CONST; ARITH]];
    ALL_TAC] THEN
  REWRITE_TAC[poly_lead] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `c:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th);
                 BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th);
                 RING_MUL; RING_SUB; POLY_CONST; POLY_VAR_UNIV]) THEN
  ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_EVAL_VAR; RING_SUB_REFL;
               RING_MUL_RZERO; RING_ADD_LZERO]);;
let KPC_FIBRE_ODD = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = SOME(x,y))
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                 {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
                 (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_ftrans(f,a1,a2,a3,a4,a6) q
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                        (ec_fpoly(f,a1,a2,a3,a4,a6)
                           (poly_const f (FST(ec_coords q))))))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (ring_pow (poly_ring f (:1))
                    (poly_sub f (poly_var f one) (poly_const f x)) 2)) =
            ec_fpoly(f,a1,a2,a3,a4,a6)
             (ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1))
                 (poly_const f
                   (ring_add f (ring_mul f (ring_of_num f 6) (ring_pow f x 2))
                     (ring_add f (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) x)
                                 (ec_b4(f,a1,a2,a3,a4,a6)))))
                 (poly_sub f (poly_var f one) (poly_const f x)))
               (poly_const f
                 (ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f x 3))
                   (ring_add f
                     (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_pow f x 2))
                     (ring_add f
                       (ring_mul f
                         (ring_mul f (ring_of_num f 2)
                                     (ec_b4(f,a1,a2,a3,a4,a6))) x)
                       (ec_b6(f,a1,a2,a3,a4,a6)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] KPC_FIBRE_SUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] KPC_TU_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
      (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) =
    ring_add f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
      (ec_vgx(f,a1,a2,a3,a4,a6)
        (x,ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) (a3:A)))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`;
                   `\q. ec_vgx(f:A ring,a1,a2,a3,a4,a6) (ec_coords q)`;
                   `SOME(x:A,y:A)`;
                   `ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))`]
      VTR_RING_SUM_PAIR) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_neg; ec_coords] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ec_vgx] THEN CONJ_TAC THEN RING_CARRIER_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `x:A`] KPC_LIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(fun (asl,w) ->
    let r = rand(rand w) in
    let pc1 = lhand(lhand r) and pc2 = rand r in
    let mk_mem t = mk_comb(mk_comb(`(IN):((1->num)->A)->(((1->num)->A)->bool)
                                     ->bool`,t),
                           `ring_carrier(poly_ring (f:A ring) (:1))`) in
    SUBGOAL_THEN (mk_mem pc1) ASSUME_TAC THENL
     [REWRITE_TAC[POLY_CONST] THEN RING_CARRIER_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (mk_mem pc2) ASSUME_TAC THENL
     [REWRITE_TAC[POLY_CONST] THEN RING_CARRIER_TAC; ALL_TAC]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]));;
let KPC_FIBRE_TWO = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = SOME(x,y)
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                 {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
                 (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_ftrans(f,a1,a2,a3,a4,a6) q
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                        (ec_fpoly(f,a1,a2,a3,a4,a6)
                           (poly_const f (FST(ec_coords q))))))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (ring_pow (poly_ring f (:1))
                    (poly_sub f (poly_var f one) (poly_const f x)) 1)) =
            ec_fpoly(f,a1,a2,a3,a4,a6)
              (poly_const f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))) /\
            ~(ec_vgx(f,a1,a2,a3,a4,a6) (x,y) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_vgy(f:A ring,a1,a2,a3,a4,a6) (x,y) = ring_0 f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[KPC_NEG_FIXED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] VTR_VG_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                   `y:A`] EC_SINGULAR_DISC) THEN
    ASM_REWRITE_TAC[VNS_SINGULAR_POINT] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_vgx(f:A ring,a1,a2,a3,a4,a6) (x,y) = ring_0 f` THEN
    UNDISCH_TAC `ec_vgy(f:A ring,a1,a2,a3,a4,a6) (x,y) = ring_0 f` THEN
    REWRITE_TAC[ec_vgx; ec_vgy] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] KPC_FIBRE_SUM) THEN
  ASM_REWRITE_TAC[INSERT_INSERT; ec_coords] THEN
  SUBGOAL_THEN
   `ring_sum f {SOME(x:A,y:A)}
      (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) =
    ec_vgx(f,a1,a2,a3,a4,a6) (x,y)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[RING_SUM_SING; ec_coords]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FKAPPA_CLAUSES) THEN
  ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `poly_sub f (poly_var f one) (poly_const f (x:A))`]
    EC_FPOLY_NONZERO) THEN
  ASM_SIMP_TAC[KPC_LIN; POLY_X_MINUS_A_NONZERO; FIELD_IMP_NONTRIVIAL_RING;
               RING_POW_1] THEN STRIP_TAC THEN
  ABBREV_TAC `D = ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
                    (poly_sub f (poly_var f one) (poly_const f x))` THEN
  ABBREV_TAC `W = ring_sum (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) {SOME(x,y)}
                (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_ftrans(f,a1,a2,a3,a4,a6) q
                          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                       (ec_fpoly(f,a1,a2,a3,a4,a6)
                          (poly_const f (FST(ec_coords q)))))` THEN
  SUBGOAL_THEN `W IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [EXPAND_TAC "W" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
      (poly_const f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))) IN
    ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `D:ecL`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && free_in `W:ecL` (concl th) &&
    not(is_var(rand(concl th))))) THEN
  PURE_GEN_RING_TAC);;
let KPC_FIBRE_GEN = prove
 (`!f a1 a2 a3 a4 a6:A g q0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ q0 IN g /\ ~(q0 = NONE)
        ==> ?R. R IN ring_carrier(poly_ring f (:1)) /\
                poly_deg f R <
                CARD {q | q IN g DELETE NONE /\
                          FST(ec_coords q) = FST(ec_coords q0)} /\
                ~(poly_eval f R (FST(ec_coords q0)) = ring_0 f) /\
                ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                     {q | q IN g DELETE NONE /\
                          FST(ec_coords q) = FST(ec_coords q0)}
                     (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_ftrans(f,a1,a2,a3,a4,a6) q
                               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                            (ec_fpoly(f,a1,a2,a3,a4,a6)
                               (poly_const f (FST(ec_coords q))))))
                  (ec_fpoly(f,a1,a2,a3,a4,a6)
                     (ring_pow (poly_ring f (:1))
                        (poly_sub f (poly_var f one)
                                    (poly_const f (FST(ec_coords q0))))
                        (CARD {q | q IN g DELETE NONE /\
                                   FST(ec_coords q) = FST(ec_coords q0)}))) =
                ec_fpoly(f,a1,a2,a3,a4,a6) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `q0:(A#A)option`] KPA_FIBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `q0:(A#A)option` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(q0:(A#A)option = NONE)` THEN
  SPEC_TAC(`q0:(A#A)option`,`q0:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_coords] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] VTR_VG_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) = SOME(x,y)` THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                   `y:A`] KPC_FIBRE_TWO) THEN
    ASM_REWRITE_TAC[INSERT_INSERT; CARD_SING] THEN STRIP_TAC THEN
    EXISTS_TAC `poly_const f (ec_vgx(f:A ring,a1,a2,a3,a4,a6) (x,y)):
                (1->num)->A` THEN
    ASM_SIMP_TAC[POLY_CONST; POLY_DEG_CONST; POLY_EVAL_CONST; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] KPC_FIBRE_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `CARD {SOME(x:A,y:A), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))} = 2`
  SUBST1_TAC THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      concl th = `~(ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y)) =
                    SOME(x,y))`)) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC(rand(rand(concl th))) THEN
                          REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o lhand o rand) KPC_R_PROPS o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC);
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] KPC_TU_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] KPC_NEG_FIXED) THEN
  ASM_REWRITE_TAC[]);;
let KPC_VELU_X_FIBRES = prove
 (`!f a1 a2 a3 a4 a6:A g.
        FINITE g
        ==> ec_velu_x(f,a1,a2,a3,a4,a6) g =
            ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
             (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_kerset(f,a1,a2,a3,a4,a6) g)
                (\c. ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                       {q | q IN g DELETE NONE /\ FST(ec_coords q) = c}
                       (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                              (ec_ftrans(f,a1,a2,a3,a4,a6) q
                                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                              (ec_fpoly(f,a1,a2,a3,a4,a6)
                                 (poly_const f (FST(ec_coords q)))))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_velu_x; ec_kerset] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\q:(A#A)option. FST(ec_coords q)`;
    `\q. ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
           (ec_ftrans(f,a1,a2,a3,a4,a6) q
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
           (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (FST(ec_coords q))))`;
    `(g:(A#A)option->bool) DELETE NONE`] RING_SUM_IMAGE_GEN) THEN
  ASM_SIMP_TAC[FINITE_DELETE]);;
let KPC_KERSET_FIBRE_ODD = prove
 (`!f a1 a2 a3 a4 a6:A g c.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        c IN ec_kerset(f,a1,a2,a3,a4,a6) g
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                 {q | q IN g DELETE NONE /\ FST(ec_coords q) = c}
                 (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_ftrans(f,a1,a2,a3,a4,a6) q
                           (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                        (ec_fpoly(f,a1,a2,a3,a4,a6)
                           (poly_const f (FST(ec_coords q))))))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (ring_pow (poly_ring f (:1))
                    (poly_sub f (poly_var f one) (poly_const f c)) 2)) =
            ec_fpoly(f,a1,a2,a3,a4,a6)
             (ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1))
                 (poly_const f
                   (ring_add f (ring_mul f (ring_of_num f 6) (ring_pow f c 2))
                     (ring_add f (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) c)
                                 (ec_b4(f,a1,a2,a3,a4,a6)))))
                 (poly_sub f (poly_var f one) (poly_const f c)))
               (poly_const f
                 (ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f c 3))
                   (ring_add f
                     (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_pow f c 2))
                     (ring_add f
                       (ring_mul f
                         (ring_mul f (ring_of_num f 2)
                                     (ec_b4(f,a1,a2,a3,a4,a6))) c)
                       (ec_b6(f,a1,a2,a3,a4,a6))))))) /\
            ~(ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f c 3))
               (ring_add f
                 (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_pow f c 2))
                 (ring_add f
                   (ring_mul f
                     (ring_mul f (ring_of_num f 2)
                                 (ec_b4(f,a1,a2,a3,a4,a6))) c)
                   (ec_b6(f,a1,a2,a3,a4,a6)))) = ring_0 f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_kerset; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:(A#A)option` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_DELETE]) THEN SPLIT_ASSUM_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `q0:(A#A)option`] KPA_FIBER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERSET_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `q0:(A#A)option` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `q0:(A#A)option` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(ec_neg(f:A ring,a1,a2,a3,a4,a6) q0 = q0)` THEN
  UNDISCH_TAC `~(q0:(A#A)option = NONE)` THEN
  SPEC_TAC(`q0:(A#A)option`,`q0:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_coords] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] KPC_FIBRE_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] KPC_TU_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] VTR_VG_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`;
                 `y:A`] KPC_NEG_FIXED) THEN
  ASM_REWRITE_TAC[]);;
let KPC_FPOLY_X = prove
 (`!f a1 a2 a3 a4 a6:A.
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_var f one) =
        ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)`,
  REWRITE_TAC[ec_fpoly; ec_X]);;

let KOHEL_X = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g)
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_velu_x(f,a1,a2,a3,a4,a6) g)
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (ring_pow (poly_ring f (:1))
                    (ec_kerpoly(f,a1,a2,a3,a4,a6) g) 2)) =
            ec_fpoly(f,a1,a2,a3,a4,a6) (ec_kohel_num(f,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KPA_KERSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[KPC_VELU_X_FIBRES; KPC_KOHEL_SUM] THEN
  REWRITE_TAC[ec_kerpoly] THEN
  SUBGOAL_THEN
   `!c. c IN ec_kerset(f,a1,a2,a3,a4,a6) g
        ==> poly_sub f (poly_var f one) (poly_const f c) IN
            ring_carrier(poly_ring (f:A ring) (:1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[KPC_LIN]];
    ALL_TAC] THEN
  W(fun (asl,w) ->
     let wl = rand(rand(lhand(lhs w))) in
     let lam = rand(rand(rand(rhs w))) in
     let bv,bod = dest_abs lam in
     let rl = mk_abs(bv,lhand bod) in
     MP_TAC(ISPECL
      [`poly_ring (f:A ring) (:1)`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
       `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `poly_var (f:A ring) one`;
       `ec_kerset(f:A ring,a1,a2,a3,a4,a6) g`; wl;
       `\c. ring_pow (poly_ring f (:1))
              (poly_sub f (poly_var f one) (poly_const (f:A ring) c)) 2`;
       rl] KPC_HOM_FRAC)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_FFIELD_BASICS) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; POLY_VAR_UNIV] THEN
    DISCH_TAC THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `c:A`] KPC_KERSET_FIBRE_ODD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM; RING_POW] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_INVARIANTS_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o lhand o rand) KPC_R_PROPS o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC);
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_POW; FINITE_DELETE; IN_DELETE; KPC_FPOLY_X]);;
let KPC_COPRIME_SQUARE = prove
 (`!r a b:A.
        ring_coprime r (a,ring_pow r b 2) /\ b IN ring_carrier r
        ==> ring_coprime r (a,b)`,
  REWRITE_TAC[ring_coprime] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_POW_2] THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
  ASM_REWRITE_TAC[]);;

let KOHEL_NUM = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g)
        ==> ec_kohel_num(f,a1,a2,a3,a4,a6) g IN
            ring_carrier(poly_ring f (:1)) /\
            poly_deg f (ec_kohel_num(f,a1,a2,a3,a4,a6) g) = CARD g /\
            coeff (CARD g) (ec_kohel_num(f,a1,a2,a3,a4,a6) g) = ring_1 f /\
            ring_coprime (poly_ring f (:1))
              (ec_kohel_num(f,a1,a2,a3,a4,a6) g,
               ec_kerpoly(f,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KPA_KERSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERSET_ODD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[KPC_KOHEL_SUM] THEN REWRITE_TAC[ec_kerpoly] THEN
  SUBGOAL_THEN
   `!c. c IN ec_kerset(f,a1,a2,a3,a4,a6) g
        ==> poly_sub f (poly_var f one) (poly_const f c) IN
            ring_carrier(poly_ring (f:A ring) (:1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[KPC_LIN]];
    ALL_TAC] THEN
  W(fun (asl,w) ->
     let n = lhand(lhand w) in
     let lam = rand(rand n) in
     let bv,bod = dest_abs lam in
     let rl = mk_abs(bv,lhand bod) in
     MP_TAC(ISPECL
      [`f:A ring`; `ec_kerset(f:A ring,a1,a2,a3,a4,a6) g`;
       `\c:A. 2`; rl] KPC_FRAC_POLY)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `c:A`] KPC_KERSET_FIBRE_ODD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_INVARIANTS_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o lhand o rand) KPC_R_PROPS o
      lhand o lhand o snd) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE RING_CARRIER_TAC);
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_POW; FINITE_DELETE; IN_DELETE; NSUM_CONST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[ARITH_RULE `CARD(s:A->bool) * 2 + 1 = 2 * CARD s + 1`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [poly_lead]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC POLY_LEAD_DEG THEN EXISTS_TAC `ring_1(f:A ring)` THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    MATCH_MP_TAC KPC_COPRIME_SQUARE THEN ASM_REWRITE_TAC[RING_PRODUCT]]);;
let KPC_HEIGHT_FROM_FRAC = prove
 (`!(f:A ring) (l:B ring) iota z N D k.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        z IN ring_carrier l /\
        poly_lead f k D (ring_1 f) /\ poly_lead f (k + 1) N (ring_1 f) /\
        ring_coprime (poly_ring f (:1)) (N,D) /\
        ring_mul l z (iota D) = iota N
        ==> ratfun_height f l iota z = k + 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `z:B`;
                 `N:(1->num)->A`; `D:(1->num)->A`] RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `poly_lead f k (D:(1->num)->A) (ring_1 f)` THEN
    ASM_REWRITE_TAC[poly_lead; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES);
                    COEFF_POLY_0] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `poly_deg f (N:(1->num)->A) = k + 1 /\
                poly_deg f (D:(1->num)->A) = k`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC POLY_LEAD_DEG THEN
    EXISTS_TAC `ring_1(f:A ring)` THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ARITH_TAC]);;
let KPC_NSUM_FIBRES = prove
 (`!f a1 a2 a3 a4 a6:A g.
        FINITE g
        ==> nsum (ec_kerset(f,a1,a2,a3,a4,a6) g)
              (\c. CARD {q | q IN g DELETE NONE /\ FST(ec_coords q) = c}) =
            CARD(g DELETE NONE)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE((g:(A#A)option->bool) DELETE NONE)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
  MP_TAC(ISPECL [`\q:(A#A)option. FST(ec_coords q)`; `\q:(A#A)option. 1`;
                 `(g:(A#A)option->bool) DELETE NONE`] NSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ec_kerset] THEN MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CARD_EQ_NSUM THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `(g:(A#A)option->bool) DELETE NONE` THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;
let VELU_DEGREE = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> ratfun_height f (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6)) (ec_velu_x(f,a1,a2,a3,a4,a6) g) =
            CARD g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KPA_KERSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_VELU_NONE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(NONE:(A#A)option) IN g` ASSUME_TAC THENL
   [ASM_SMT_TAC[VIN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(g:(A#A)option->bool) =
    nsum (ec_kerset(f,a1,a2,a3,a4,a6) g)
      (\c. CARD {q | q IN g DELETE NONE /\ FST(ec_coords q) = c}) + 1`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[KPC_NSUM_FIBRES; CARD_DELETE] THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n = n - 1 + 1`) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ec_kerset(f,a1,a2,a3,a4,a6) g
        ==> ?R. R IN ring_carrier(poly_ring f (:1)) /\
                poly_deg f R <
                CARD {q | q IN g DELETE NONE /\ FST(ec_coords q) = c} /\
                ~(poly_eval f R c = ring_0 f) /\
                ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                     {q | q IN g DELETE NONE /\ FST(ec_coords q) = c}
                     (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_ftrans(f,a1,a2,a3,a4,a6) q
                               (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                            (ec_fpoly(f,a1,a2,a3,a4,a6)
                               (poly_const f (FST(ec_coords q))))))
                  (ec_fpoly(f,a1,a2,a3,a4,a6)
                     (ring_pow (poly_ring f (:1))
                        (poly_sub f (poly_var f one) (poly_const f c))
                        (CARD {q | q IN g DELETE NONE /\
                                   FST(ec_coords q) = c}))) =
                ec_fpoly(f:A ring,a1,a2,a3,a4,a6) R`
  MP_TAC THENL
   [REWRITE_TAC[ec_kerset; IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `q0:(A#A)option`
     (CONJUNCTS_THEN2 SUBST1_TAC (STRIP_ASSUME_TAC o
        REWRITE_RULE[IN_DELETE]))) THEN
    MATCH_MP_TAC KPC_FIBRE_GEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `R:A->(1->num)->A`)] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_kerset(f:A ring,a1,a2,a3,a4,a6) g`;
    `\c:A. CARD {q | q IN g DELETE NONE /\ FST(ec_coords q) = c}`;
    `R:A->(1->num)->A`] KPC_FRAC_POLY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  W(fun (asl,w) ->
     let th = UNDISCH(SPEC_ALL KPC_VELU_X_FIBRES) in
     let wl = rand(rand(rhs(concl th))) in
     MP_TAC(ISPECL
      [`poly_ring (f:A ring) (:1)`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
       `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `poly_var (f:A ring) one`;
       `ec_kerset(f:A ring,a1,a2,a3,a4,a6) g`; wl;
       `\c. ring_pow (poly_ring f (:1))
              (poly_sub f (poly_var f one) (poly_const (f:A ring) c))
              (CARD {q | q IN g DELETE NONE /\ FST(ec_coords q) = c})`;
       `R:A->(1->num)->A`] KPC_HOM_FRAC)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; POLY_VAR_UNIV] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM; RING_POW; KPC_LIN];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE
    [KPC_FPOLY_X; GSYM(UNDISCH(SPEC_ALL KPC_VELU_X_FIBRES))]) THEN
  DISCH_TAC THEN MATCH_MP_TAC KPC_HEIGHT_FROM_FRAC THEN
  FIRST_ASSUM((fun th ->
    let n,d = dest_pair(rand(concl th)) in MAP_EVERY EXISTS_TAC [n; d]) o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "ring_coprime" with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Kohel's formula for Y_G, and phi_G on points over a subfield.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Carrier goals through ring and polynomial expressions, with implicational *)
(* assumptions as rules (one subgoal per conjunct).                          *)
(* ------------------------------------------------------------------------- *)

let KPD_POLY_SUB_IN = prove
 (`!f p q:(1->num)->A.
        p IN ring_carrier(poly_ring f (:1)) /\
        q IN ring_carrier(poly_ring f (:1))
        ==> poly_sub f p q IN ring_carrier(poly_ring f (:1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `poly_sub f (p:(1->num)->A) q =
                ring_sub (poly_ring f (:1)) p q`
  SUBST1_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES]; ASM_SIMP_TAC[RING_SUB]]);;

let rec KPD_CAR_TAC g =
  (REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          MATCH_ACCEPT_TAC RING_0; MATCH_ACCEPT_TAC RING_1;
          MATCH_ACCEPT_TAC RING_OF_NUM; MATCH_ACCEPT_TAC RING_SUM;
          MATCH_ACCEPT_TAC RING_PRODUCT; MATCH_ACCEPT_TAC POLY_VAR_UNIV;
          MATCH_ACCEPT_TAC POLY_EVAL;
          GEN_REWRITE_TAC I [POLY_CONST] THEN KPD_CAR_TAC;
          MATCH_MP_TAC POLY_DERIV_IN_CARRIER THEN KPD_CAR_TAC;
          MATCH_MP_TAC KPD_POLY_SUB_IN THEN KPD_CAR_TAC;
          MATCH_MP_TAC RING_NEG THEN KPD_CAR_TAC;
          MATCH_MP_TAC RING_POW THEN KPD_CAR_TAC;
          MATCH_MP_TAC RING_ADD THEN KPD_CAR_TAC;
          MATCH_MP_TAC RING_SUB THEN KPD_CAR_TAC;
          MATCH_MP_TAC RING_MUL THEN KPD_CAR_TAC;
          FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN KPD_CAR_TAC)]) g;;

(* Split assumptions !x. P x ==> A x /\ B x into one rule per conjunct.    *)

let KPD_SPLIT_RULE =
  CONV_RULE(REPEATC(CHANGED_CONV(ONCE_DEPTH_CONV
   (REWR_CONV(TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`) ORELSEC
    REWR_CONV FORALL_AND_THM))));;

let KPD_SIDE_TAC =
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(GEN_TAC THEN DISCH_TAC) THEN BETA_TAC THEN KPD_CAR_TAC;;

(* Push the homomorphism hth through the ring expression tm in the goal.  *)

let KPD_HOM_TAC (hth:thm) (tm:term) : tactic =
  let th = BETA_RULE(RING_HOMOMORPHISM_IMAGE_RULE hth tm) in
  let hs = filter (fun h -> not(mem h (hyp hth))) (hyp th) in
  MP_TAC(itlist DISCH hs th) THEN
  REPEAT(ANTS_TAC THENL [KPD_CAR_TAC; ALL_TAC]) THEN
  DISCH_THEN SUBST1_TAC;;

let KPD_HOM_ASM_TAC (tm:term) : tactic =
  FIRST_ASSUM((fun hth -> KPD_HOM_TAC hth tm) o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "ring_homomorphism" with Failure _ -> false));;

let KPD_HOM_BY_TAC (h:term) (tm:term) : tactic =
  FIRST_ASSUM((fun hth -> KPD_HOM_TAC hth tm) o
    check (fun th -> try let c,args = strip_comb(concl th) in
                         fst(dest_const c) = "ring_homomorphism" &&
                         aconv (last args) h
                     with Failure _ -> false));;

(* ------------------------------------------------------------------------- *)
(* Generic algebra: splitting a product, and sums of orbit terms times       *)
(* powers of the kernel polynomial, for any homomorphism k : q -> r.         *)
(* ------------------------------------------------------------------------- *)

let KPD_LSUM_X = prove
 (`!r q (k:B->A) (s:K->bool) X psi Vx D psic pc A.
        ring_homomorphism(q,r) k /\ FINITE s /\
        psi IN ring_carrier q /\ Vx IN ring_carrier q /\ X = k Vx /\
        (!c. c IN s
             ==> D c IN ring_carrier q /\ psic c IN ring_carrier q /\
                 pc c IN ring_carrier q /\ A c IN ring_carrier r /\
                 psi = ring_mul q (D c) (psic c) /\
                 ring_mul r (ring_pow r (k(D c)) 2) (A c) = k(pc c))
        ==> ring_mul r (ring_add r X (ring_sum r s A))
                       (k(ring_pow q psi 2)) =
            k(ring_add q (ring_mul q Vx (ring_pow q psi 2))
                (ring_sum q s
                   (\c. ring_mul q (ring_pow q (psic c) 2) (pc c))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN ring_carrier q ==> (k:B->A) x IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY (fun l -> ASSUME_TAC(MATCH_MP l th))
     [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_POW]) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUM] THEN
  FIRST_ASSUM(MP_TAC o ISPECL
    [`\c:K. ring_mul q (ring_pow q ((psic:K->B) c) 2) ((pc:K->B) c)`;
     `s:K->bool`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_SUM; RING_POW] THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:K`) THEN ASM_REWRITE_TAC[o_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(k:B->A)(D(c:K)) IN ring_carrier r /\
                k(psic c) IN ring_carrier r /\ k(pc c) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `psi:B`)) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
  UNDISCH_TAC `ring_mul r (ring_pow r ((k:B->A)(D(c:K))) 2) (A c) =
               k(pc c)` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let KPD_LSUM_Y = prove
 (`!r q (k:B->A) (s:K->bool) X Y a1 a3 W psi D psic qc A B.
        ring_homomorphism(q,r) k /\ FINITE s /\ psi IN ring_carrier q /\
        X IN ring_carrier r /\ Y IN ring_carrier r /\
        a1 IN ring_carrier r /\ a3 IN ring_carrier r /\
        W = ring_add r (ring_mul r (ring_of_num r 2) Y)
                       (ring_add r (ring_mul r a1 X) a3) /\
        (!c. c IN s
             ==> D c IN ring_carrier q /\ psic c IN ring_carrier q /\
                 qc c IN ring_carrier q /\
                 A c IN ring_carrier r /\ B c IN ring_carrier r /\
                 psi = ring_mul q (D c) (psic c) /\
                 ring_mul r (ring_pow r (k(D c)) 3)
                   (ring_add r (ring_mul r (ring_of_num r 2) (B c))
                               (ring_mul r a1 (A c))) =
                 ring_neg r (ring_mul r W (k(qc c))))
        ==> ring_mul r
              (ring_add r
                (ring_mul r (ring_of_num r 2) (ring_add r Y (ring_sum r s B)))
                (ring_add r (ring_mul r a1 (ring_add r X (ring_sum r s A)))
                            a3))
              (k(ring_pow q psi 3)) =
            ring_mul r W
              (k(ring_sub q (ring_pow q psi 3)
                  (ring_sum q s
                     (\c. ring_mul q (ring_pow q (psic c) 3) (qc c)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o KPD_SPLIT_RULE o
    check (is_forall o concl)) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier q ==> (k:B->A) x IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(W:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN KPD_CAR_TAC; ALL_TAC] THEN
  KPD_HOM_ASM_TAC
   `ring_sub (q:B ring) (ring_pow q (psi:B) 3)
      (ring_sum q (s:K->bool)
        (\c:K. ring_mul q (ring_pow q ((psic:K->B) c) 3) ((qc:K->B) c)))` THEN
  KPD_HOM_ASM_TAC `ring_pow (q:B ring) (psi:B) 3` THEN
  FIRST_ASSUM(MP_TAC o ISPECL
    [`\c:K. ring_mul q (ring_pow q ((psic:K->B) c) 3) ((qc:K->B) c)`;
     `s:K->bool`] o MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN KPD_SIDE_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN
   `ring_mul r
      (ring_add r (ring_mul r (ring_of_num r 2) (ring_sum r s (B:K->A)))
                  (ring_mul r a1 (ring_sum r s (A:K->A))))
      (ring_pow r ((k:B->A) psi) 3) =
    ring_neg r (ring_mul r W
      (ring_sum r s (\x:K. k(ring_mul q (ring_pow q (psic x) 3) (qc x)))))`
  MP_TAC THENL
   [ALL_TAC;
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`r:A ring`; `s:K->bool`; t] RING_SUM))
     [`A:K->A`; `B:K->A`;
      `\x:K. (k:B->A)(ring_mul q (ring_pow q (psic x) 3) (qc x))`] THEN
    SUBGOAL_THEN `(k:B->A) psi IN ring_carrier r` MP_TAC THENL
     [KPD_CAR_TAC; ALL_TAC] THEN
    UNDISCH_TAC `W = ring_add r (ring_mul r (ring_of_num r 2) Y)
                       (ring_add r (ring_mul r a1 X) (a3:A))` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN RING_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\c:K. ring_mul r
       (ring_add r (ring_mul r (ring_of_num r 2) (B c))
                   (ring_mul r a1 (A c)))
       (ring_pow r ((k:B->A) psi) 3))` THEN
  CONJ_TAC THENL
   [REPEAT(FIRST(map (VEQ_SUM_RULE_TAC KPD_SIDE_TAC)
      [RING_SUM_RMUL; RING_SUM_ADD; RING_SUM_LMUL])) THEN
    REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\x:K. ring_neg r (ring_mul r W
      ((k:B->A) (ring_mul q (ring_pow q (psic x) 3) (qc x)))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT(FIRST(map (VEQ_SUM_RULE_TAC KPD_SIDE_TAC)
      [RING_SUM_NEG; RING_SUM_LMUL])) THEN
    REWRITE_TAC[ETA_AX]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `c:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:K` o check (fun th ->
    is_forall(concl th) && is_eq(rand(snd(dest_forall(concl th)))) &&
    is_comb(lhs(rand(snd(dest_forall(concl th))))) &&
    rator(rator(lhs(rand(snd(dest_forall(concl th)))))) =
      `ring_mul (r:A ring)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:K` o check (fun th ->
    is_forall(concl th) && is_eq(rand(snd(dest_forall(concl th)))) &&
    lhs(rand(snd(dest_forall(concl th)))) = `psi:B`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  KPD_HOM_ASM_TAC `ring_mul (q:B ring) (D(c:K)) (psic c)` THEN
  KPD_HOM_ASM_TAC `ring_mul (q:B ring) (ring_pow q (psic(c:K)) 3) (qc c)` THEN
  SUBGOAL_THEN
   `(k:B->A)(D(c:K)) IN ring_carrier r /\ k(psic c) IN ring_carrier r /\
    k(qc c) IN ring_carrier r /\ A c IN ring_carrier r /\
    B c IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [KPD_CAR_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    rator(rator(lhs(concl th))) = `ring_mul (r:A ring)`)) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  DISCH_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Velu's orbit terms for {Q, -Q}: with A and B the sums of x o tau - x(q)   *)
(* and y o tau - y(q), D^2 A = t D + u and D^3 (2 B + a1 A) = -W (t D + 2u). *)
(* ------------------------------------------------------------------------- *)

let KPD_ORBIT_RING = prove
 (`!r X Y D W x y a1 a3 gx gy t u w v AX AY:A.
        X IN ring_carrier r /\ Y IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        a1 IN ring_carrier r /\ a3 IN ring_carrier r /\
        gx IN ring_carrier r /\ v IN ring_carrier r /\
        D = ring_sub r X x /\
        W = ring_add r (ring_mul r (ring_of_num r 2) Y)
                       (ring_add r (ring_mul r a1 X) a3) /\
        gy = ring_neg r (ring_add r (ring_mul r (ring_of_num r 2) y)
                                    (ring_add r (ring_mul r a1 x) a3)) /\
        t = ring_sub r (ring_mul r (ring_of_num r 2) gx) (ring_mul r a1 gy) /\
        u = ring_pow r gy 2 /\
        w = ring_sub r (ring_mul r a1 u) (ring_mul r gx gy) /\
        ring_mul r D v = ring_1 r /\
        AX = ring_mul r (ring_add r (ring_mul r t D) u) (ring_pow r v 2) /\
        AY = ring_neg r
              (ring_mul r
                (ring_add r (ring_mul r u W)
                  (ring_add r
                    (ring_mul r
                      (ring_mul r t (ring_add r (ring_mul r a1 D)
                                                (ring_sub r Y y)))
                      D)
                    (ring_mul r w D)))
                (ring_pow r v 3))
        ==> ring_mul r (ring_pow r D 2) AX = ring_add r (ring_mul r t D) u /\
            ring_mul r (ring_pow r D 3)
              (ring_add r (ring_mul r (ring_of_num r 2) AY)
                          (ring_mul r a1 AX)) =
            ring_neg r
              (ring_mul r W
                 (ring_add r (ring_mul r t D)
                             (ring_mul r (ring_of_num r 2) u)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) &&
    not(mem (lhs(concl th)) [`X:A`; `Y:A`; `x:A`; `y:A`])))) THEN
  CONJ_TAC THEN RING_TAC);;

let KPD_ORBIT_T = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = SOME(x,y))
        ==> ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) =
            ring_sub f (ring_mul f (ring_of_num f 2)
                                   (ec_vgx(f,a1,a2,a3,a4,a6) (x,y)))
                       (ring_mul f a1 (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_neg] THEN STRIP_TAC THEN
  ABBREV_TAC `y' = ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x)
                                                         (a3:A)))` THEN
  SUBGOAL_THEN `(y':A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "y'" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] VTR_VG_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y':A`] VTR_VG_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[VTR_RING_SUM_PAIR; ec_coords] THEN
  EXPAND_TAC "y'" THEN REWRITE_TAC[ec_vgx; ec_vgy] THEN RING_TAC);;

let KPD_ORBIT_FFIELD = prove
 (`!f a1 a2 a3 a4 a6:A x y t u.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ~(ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)) = SOME(x,y)) /\
        t = ring_sum f {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
              (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q)) /\
        u = ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                   (poly_sub f (poly_var f one) (poly_const f x))) 2)
              (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
                (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_ftrans(f,a1,a2,a3,a4,a6) q
                          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                       (ec_fpoly(f,a1,a2,a3,a4,a6)
                          (poly_const f (FST(ec_coords q)))))) =
            ec_fpoly(f,a1,a2,a3,a4,a6)
              (ring_add (poly_ring f (:1))
                (ring_mul (poly_ring f (:1)) (poly_const f t)
                   (poly_sub f (poly_var f one) (poly_const f x)))
                (poly_const f u)) /\
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                   (poly_sub f (poly_var f one) (poly_const f x))) 3)
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
                  (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                    {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
                    (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                           (ec_ftrans(f,a1,a2,a3,a4,a6) q
                              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                           (ec_fpoly(f,a1,a2,a3,a4,a6)
                              (poly_const f (SND(ec_coords q)))))))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                  (ring_sum (ec_ffield(f,a1,a2,a3,a4,a6))
                    {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
                    (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
                           (ec_ftrans(f,a1,a2,a3,a4,a6) q
                              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                           (ec_fpoly(f,a1,a2,a3,a4,a6)
                              (poly_const f (FST(ec_coords q)))))))) =
            ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                  (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                    (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))))
                (ec_fpoly(f,a1,a2,a3,a4,a6)
                  (ring_add (poly_ring f (:1))
                    (ring_mul (poly_ring f (:1)) (poly_const f t)
                       (poly_sub f (poly_var f one) (poly_const f x)))
                    (poly_const f (ring_mul f (ring_of_num f 2) u)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check ((=) v o lhs o concl))) [`t:A`; `u:A`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th ->
      rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FPOLY_CONST_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_FCOEFF_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1))
        ==> ec_fpoly(f:A ring,a1,a2,a3,a4,a6) p IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_FPOLY_NONZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] VTR_VG_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier f /\ (u:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[RING_SUM];
      EXPAND_TAC "u" THEN KPD_CAR_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) IN
    ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ~(ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) =
      ring_0(ec_ffield(f:A ring,a1,a2,a3,a4,a6)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [KPD_CAR_TAC; ALL_TAC] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUB_EQ_0
                              (rand w))) THEN
    ANTS_TAC THENL [KPD_CAR_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC ECFTRANS_X_NONCONST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x:A`]
    EC_FPOLY_XMINUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `D = ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
                   (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f))
                   (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x))` THEN
  ABBREV_TAC `v = ring_inv (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) D` THEN
  SUBGOAL_THEN
   `v IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    ring_mul (ec_ffield(f:A ring,a1,a2,a3,a4,a6)) D v =
    ring_1(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  KPD_HOM_BY_TAC `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`
   `ring_add (poly_ring f (:1))
      (ring_mul (poly_ring f (:1)) (poly_const f (t:A))
         (poly_sub f (poly_var f one) (poly_const f x)))
      (poly_const f u)` THEN
  KPD_HOM_BY_TAC `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`
   `ring_add (poly_ring f (:1))
      (ring_mul (poly_ring f (:1)) (poly_const f (t:A))
         (poly_sub f (poly_var f one) (poly_const f x)))
      (poly_const f (ring_mul f (ring_of_num f 2) u))` THEN
  KPD_HOM_BY_TAC
   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`
   `ring_mul f (ring_of_num f 2) (u:A)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
                       (poly_sub f (poly_var f one) (poly_const f x))`)) THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                 `D:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#
                     ((1->num)->A))->bool)`; `t:A`; `u:A`]
    VELU_ORBIT_X) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                 `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
                 `D:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#
                     ((1->num)->A))->bool)`; `t:A`; `u:A`]
    VELU_ORBIT_Y) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `ec_Y(f:A ring)`)) (lhs(concl th)))) THEN
  KPD_HOM_BY_TAC
   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`
   `ring_sub f (ring_mul f a1 u)
      (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))
                  (ec_vgy(f:A ring,a1,a2,a3,a4,a6) (x,y)))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `D:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#
                     ((1->num)->A))->bool)`; `v:((((1->num)->A)#
                     ((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`]
    VTR_DIV_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN
   `t = ring_sub f (ring_mul f (ring_of_num f 2)
                               (ec_vgx(f,a1,a2,a3,a4,a6) (x,y)))
                   (ring_mul f a1 (ec_vgy(f:A ring,a1,a2,a3,a4,a6) (x,y)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC KPD_ORBIT_T THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
    `D:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`;
    `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
       (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f x)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f y)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
       (poly_const f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y)))`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)
       (poly_const f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)))`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f t)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
    `ring_sub (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
          (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u)))
       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ec_fpoly(f,a1,a2,a3,a4,a6)
             (poly_const f (ec_vgx(f,a1,a2,a3,a4,a6) (x,y))))
          (ec_fpoly(f,a1,a2,a3,a4,a6)
             (poly_const f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)))))`;
    `v:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`;
    `ring_sum (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
       (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_ftrans(f,a1,a2,a3,a4,a6) q
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (poly_const f (FST(ec_coords q)))))`;
    `ring_sum (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       {SOME(x,y), ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))}
       (\q. ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
              (ec_ftrans(f,a1,a2,a3,a4,a6) q
                 (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (poly_const f (SND(ec_coords q)))))`]
   KPD_ORBIT_RING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [KPD_CAR_TAC; KPD_CAR_TAC; KPD_CAR_TAC; KPD_CAR_TAC;
      KPD_CAR_TAC; KPD_CAR_TAC; KPD_CAR_TAC; KPD_CAR_TAC;
      ASM_REWRITE_TAC[];
      REFL_TAC;
      REWRITE_TAC[ec_vgy] THEN
      KPD_HOM_BY_TAC
       `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`
       `ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) y)
                               (ring_add f (ring_mul f a1 x) (a3:A)))` THEN
      REFL_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `t:A`)) THEN
      KPD_HOM_BY_TAC
       `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`
       `ring_sub f (ring_mul f (ring_of_num f 2)
                               (ec_vgx(f,a1,a2,a3,a4,a6) (x,y)))
                   (ring_mul f a1
                      (ec_vgy(f:A ring,a1,a2,a3,a4,a6) (x,y)))` THEN
      REFL_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `u:A`)) THEN
      KPD_HOM_BY_TAC
       `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`
       `ring_pow f (ec_vgy(f:A ring,a1,a2,a3,a4,a6) (x,y)) 2` THEN
      REFL_TAC;
      REFL_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Derivative rules in poly_ring f (:1), and the derivative of Kohel's       *)
(* numerator written over the orbits: N' psi - 2 N psi' from the expansion   *)
(* N = X psi^2 + sum of psi_c^2 (t_c (X - c) + u_c).                         *)
(* ------------------------------------------------------------------------- *)

let KPD_DERIV_ATOMS = prove
 (`!f c:A.
        c IN ring_carrier f
        ==> poly_deriv f (poly_const f c) = ring_0(poly_ring f (:1)) /\
            poly_deriv f (poly_var f one) = ring_1(poly_ring f (:1)) /\
            poly_deriv f (poly_sub f (poly_var f one) (poly_const f c)) =
            ring_1(poly_ring f (:1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[POLY_DERIV_CONST; POLY_DERIV_VAR; POLY_RING_CLAUSES;
              POLY_CONST_1] THEN
  ASM_SIMP_TAC[POLY_DERIV_SUB; RING_POWERSERIES_VAR; RING_POWERSERIES_CONST;
               POLY_DERIV_CONST; POLY_DERIV_VAR; POLY_CONST_1] THEN
  REWRITE_TAC[POLY_CLAUSES] THEN SIMP_TAC[RING_SUB_RZERO; RING_1]);;

let KPD_DERIV_SUM = prove
 (`!f (h:K->(1->num)->A) s.
        FINITE s /\ (!x. x IN s ==> h x IN ring_carrier(poly_ring f (:1)))
        ==> poly_deriv f (ring_sum (poly_ring f (:1)) s h) =
            ring_sum (poly_ring f (:1)) s (\x. poly_deriv f (h x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; POLY_DERIV_IN_CARRIER] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; POLY_DERIV_0] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `(h:K->(1->num)->A) x`;
                 `ring_sum (poly_ring f (:1)) s (h:K->(1->num)->A)`]
    KPD_DERIV_RULES) THEN
  ASM_REWRITE_TAC[RING_SUM; POLY_RING_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  ASM_SIMP_TAC[]);;

let KPD_DERIV_VAR = prove
 (`!f:A ring. poly_deriv f (poly_var f one) = ring_1(poly_ring f (:1))`,
  REWRITE_TAC[POLY_DERIV_VAR; POLY_CONST_1; POLY_RING_CLAUSES]);;

let KPD_DERIV_POW2 = prove
 (`!f p:(1->num)->A.
        p IN ring_carrier(poly_ring f (:1))
        ==> poly_deriv f (ring_pow (poly_ring f (:1)) p 2) =
            ring_add (poly_ring f (:1))
              (ring_mul (poly_ring f (:1)) (poly_deriv f p) p)
              (ring_mul (poly_ring f (:1)) p (poly_deriv f p))`,
  SIMP_TAC[RING_POW_2; KPD_DERIV_RULES]);;

(* One step of differentiation: the outermost poly_deriv f e of the goal   *)
(* with e a sum, difference, product or square in poly_ring f (:1), or a   *)
(* constant, the variable or X - c, not under a binder.                    *)

let KPD_DERIV_TAC : tactic =
  let rule tm =
    let f = rand(rator tm) and e = rand tm in
    let op,args = strip_comb e in
    match fst(dest_const op),args with
      "ring_add",[_;p;q] ->
         let th = ISPECL [f;p;q] KPD_DERIV_RULES in
         let a = lhand(concl th) in DISCH a (CONJUNCT1(UNDISCH th))
    | "ring_sub",[_;p;q] ->
         let th = ISPECL [f;p;q] KPD_DERIV_RULES in
         let a = lhand(concl th) in
         DISCH a (CONJUNCT1(CONJUNCT2(UNDISCH th)))
    | "ring_mul",[_;p;q] ->
         let th = ISPECL [f;p;q] KPD_DERIV_RULES in
         let a = lhand(concl th) in
         DISCH a (CONJUNCT2(CONJUNCT2(UNDISCH th)))
    | "ring_pow",[_;p;n] when n = mk_small_numeral 2 ->
         ISPECL [f;p] KPD_DERIV_POW2
    | "poly_var",[_;_] -> ISPEC f KPD_DERIV_VAR
    | "poly_const",[_;c] ->
         let th = ISPECL [f;c] KPD_DERIV_ATOMS in
         let a = lhand(concl th) in DISCH a (CONJUNCT1(UNDISCH th))
    | "poly_sub",[_;_;cc] ->
         let th = ISPECL [f;rand cc] KPD_DERIV_ATOMS in
         let a = lhand(concl th) in
         DISCH a (CONJUNCT2(CONJUNCT2(UNDISCH th)))
    | _ -> failwith "KPD_DERIV_TAC" in
  let is_cand t =
    match t with
      Comb(Comb(Const("poly_deriv",_),_),e) -> can rule t
    | _ -> false in
  fun (asl,w as g) ->
    let tm = find_term (fun t -> is_cand t && subset (frees t) (frees w)) w in
    let th = rule tm in
    if is_imp(concl th) then
      (MP_TAC th THEN ANTS_TAC THENL [KPD_CAR_TAC; ALL_TAC] THEN
       DISCH_THEN SUBST1_TAC) g
    else SUBST1_TAC th g;;

let KPD_PHI_TERM = prove
 (`!f (c:A) t u (psi:(1->num)->A) psic.
        field f /\ c IN ring_carrier f /\ t IN ring_carrier f /\
        u IN ring_carrier f /\ psic IN ring_carrier(poly_ring f (:1)) /\
        psi = ring_mul (poly_ring f (:1))
                (poly_sub f (poly_var f one) (poly_const f c)) psic
        ==> ring_sub (poly_ring f (:1))
              (ring_mul (poly_ring f (:1))
                (poly_deriv f
                  (ring_mul (poly_ring f (:1))
                    (ring_pow (poly_ring f (:1)) psic 2)
                    (ring_add (poly_ring f (:1))
                      (ring_mul (poly_ring f (:1)) (poly_const f t)
                        (poly_sub f (poly_var f one) (poly_const f c)))
                      (poly_const f u))))
                psi)
              (ring_mul (poly_ring f (:1)) (poly_const f (ring_of_num f 2))
                (ring_mul (poly_ring f (:1))
                  (ring_mul (poly_ring f (:1))
                    (ring_pow (poly_ring f (:1)) psic 2)
                    (ring_add (poly_ring f (:1))
                      (ring_mul (poly_ring f (:1)) (poly_const f t)
                        (poly_sub f (poly_var f one) (poly_const f c)))
                      (poly_const f u)))
                  (poly_deriv f psi))) =
            ring_neg (poly_ring f (:1))
              (ring_mul (poly_ring f (:1))
                (ring_pow (poly_ring f (:1)) psic 3)
                (ring_add (poly_ring f (:1))
                  (ring_mul (poly_ring f (:1)) (poly_const f t)
                    (poly_sub f (poly_var f one) (poly_const f c)))
                  (poly_const f (ring_mul f (ring_of_num f 2) u))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  REPEAT KPD_DERIV_TAC THEN
  KPD_HOM_TAC (ISPECL [`f:A ring`; `(:1)`] RING_HOMOMORPHISM_POLY_CONST)
    `ring_mul f (ring_of_num f 2) (u:A)` THEN
  REWRITE_TAC[POLY_CONST_OF_NUM] THEN
  SUBGOAL_THEN
   `poly_deriv f psic IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (t:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_const f (u:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_sub f (poly_var f one) (poly_const f (c:A)) IN
    ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL [KPD_CAR_TAC; ALL_TAC] THEN
  GEN_RING_TAC);;

let KPD_PHI_LIN = prove
 (`!r a b c d e g h:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        d IN ring_carrier r /\ e IN ring_carrier r /\ g IN ring_carrier r /\
        h IN ring_carrier r
        ==> ring_sub r (ring_mul r (ring_add r a b) c)
                       (ring_mul r d (ring_mul r (ring_add r e g) h)) =
            ring_add r
              (ring_sub r (ring_mul r a c) (ring_mul r d (ring_mul r e h)))
              (ring_sub r (ring_mul r b c) (ring_mul r d (ring_mul r g h)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let KPD_ADD_NEG = prove
 (`!r a b x y:A.
        a = x /\ b = ring_neg r y ==> ring_add r a b = ring_sub r x y`,
  SIMP_TAC[ring_sub]);;

let KPD_SUM_LIN = prove
 (`!r (s:K->bool) ff gg hh (a:A) b c.
        FINITE s /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\
        (!x. x IN s ==> ff x IN ring_carrier r /\ gg x IN ring_carrier r /\
                        hh x IN ring_carrier r) /\
        (!x. x IN s
             ==> ring_sub r (ring_mul r (ff x) a)
                            (ring_mul r b (ring_mul r (gg x) c)) =
                 ring_neg r (hh x))
        ==> ring_sub r (ring_mul r (ring_sum r s ff) a)
                       (ring_mul r b (ring_mul r (ring_sum r s gg) c)) =
            ring_neg r (ring_sum r s hh)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o KPD_SPLIT_RULE o
    check (fun th -> is_forall(concl th) &&
                     is_conj(rand(snd(dest_forall(concl th)))))) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\x:K. ring_sub r (ring_mul r ((ff:K->A) x) a)
                                   (ring_mul r b (ring_mul r (gg x) c)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    REPEAT(FIRST(map (VEQ_SUM_RULE_TAC KPD_SIDE_TAC)
      [RING_SUM_SUB; RING_SUM_RMUL; RING_SUM_LMUL])) THEN
    REWRITE_TAC[ETA_AX];
    TRANS_TAC EQ_TRANS `ring_sum r s (\x:K. ring_neg r ((hh:K->A) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_SUM_NEG THEN ASM_SIMP_TAC[]]]);;

let KPD_PHI = prove
 (`!f (s:A->bool) (psi:(1->num)->A) psic t u N.
        field f /\ FINITE s /\ s SUBSET ring_carrier f /\
        psi IN ring_carrier(poly_ring f (:1)) /\
        (!c. c IN s
             ==> psic c IN ring_carrier(poly_ring f (:1)) /\
                 t c IN ring_carrier f /\ u c IN ring_carrier f /\
                 psi = ring_mul (poly_ring f (:1))
                         (poly_sub f (poly_var f one) (poly_const f c))
                         (psic c)) /\
        N = ring_add (poly_ring f (:1))
              (ring_mul (poly_ring f (:1)) (poly_var f one)
                 (ring_pow (poly_ring f (:1)) psi 2))
              (ring_sum (poly_ring f (:1)) s
                 (\c. ring_mul (poly_ring f (:1))
                        (ring_pow (poly_ring f (:1)) (psic c) 2)
                        (ring_add (poly_ring f (:1))
                          (ring_mul (poly_ring f (:1)) (poly_const f (t c))
                             (poly_sub f (poly_var f one) (poly_const f c)))
                          (poly_const f (u c)))))
        ==> ring_sub (poly_ring f (:1))
              (ring_mul (poly_ring f (:1)) (poly_deriv f N) psi)
              (ring_mul (poly_ring f (:1)) (poly_const f (ring_of_num f 2))
                 (ring_mul (poly_ring f (:1)) N (poly_deriv f psi))) =
            ring_sub (poly_ring f (:1))
              (ring_pow (poly_ring f (:1)) psi 3)
              (ring_sum (poly_ring f (:1)) s
                 (\c. ring_mul (poly_ring f (:1))
                        (ring_pow (poly_ring f (:1)) (psic c) 3)
                        (ring_add (poly_ring f (:1))
                          (ring_mul (poly_ring f (:1)) (poly_const f (t c))
                             (poly_sub f (poly_var f one) (poly_const f c)))
                          (poly_const f (ring_mul f (ring_of_num f 2)
                                                    (u c))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o KPD_SPLIT_RULE o
    check (is_forall o concl)) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN `!c:A. c IN s ==> c IN ring_carrier f` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  KPD_DERIV_TAC THEN
  W(fun (asl,w) ->
    let tm = find_term (fun t -> match t with
        Comb(Comb(Const("poly_deriv",_),_),e) ->
          (try fst(dest_const(fst(strip_comb e))) = "ring_sum"
           with Failure _ -> false)
      | _ -> false) w in
    let s,h = rand(rator(rand tm)),rand(rand tm) in
    MP_TAC(ISPECL [`f:A ring`; h; s] KPD_DERIV_SUM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN KPD_SIDE_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) KPD_PHI_LIN (lhs w))) THEN
  ANTS_TAC THENL [KPD_CAR_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC KPD_ADD_NEG THEN CONJ_TAC THENL
   [REPEAT KPD_DERIV_TAC THEN REWRITE_TAC[POLY_CONST_OF_NUM] THEN
    SUBGOAL_THEN
     `poly_deriv f (psi:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
      poly_var f one IN ring_carrier(poly_ring f (:1))`
    STRIP_ASSUME_TAC THENL [KPD_CAR_TAC; ALL_TAC] THEN
    GEN_RING_TAC;
    MATCH_MP_TAC KPD_SUM_LIN THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; KPD_CAR_TAC; KPD_CAR_TAC; KPD_CAR_TAC;
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN KPD_CAR_TAC;
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC KPD_PHI_TERM THEN KPD_CAR_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Sums over G - {O} as sums over the fibres of x, i.e. over the pairs      *)
(* {Q, -Q}, indexed by the kernel set.                                       *)
(* ------------------------------------------------------------------------- *)

let KPD_SUM_FIBRES = prove
 (`!r (h:(A#A)option->B) f a1 a2 a3 a4 a6 g.
        FINITE g
        ==> ring_sum r (g DELETE NONE) h =
            ring_sum r (ec_kerset(f,a1,a2,a3,a4,a6) g)
              (\c. ring_sum r {q | q IN g DELETE NONE /\ FST(ec_coords q) = c}
                     h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_kerset] THEN
  MP_TAC(ISPECL [`r:B ring`; `\q:(A#A)option. FST(ec_coords q)`;
                 `h:(A#A)option->B`; `(g:(A#A)option->bool) DELETE NONE`]
    RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[FINITE_DELETE]);;

let KPD_KOHEL_NUM_IN = prove
 (`!f a1 a2 a3 a4 a6:A g.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_kerpoly(f,a1,a2,a3,a4,a6) g IN
            ring_carrier(poly_ring f (:1)) /\
            ec_kohel_num(f,a1,a2,a3,a4,a6) g IN
            ring_carrier(poly_ring f (:1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_INVARIANTS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g IN ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL [REWRITE_TAC[ec_kerpoly; RING_PRODUCT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_kohel_num; ec_vtpoly; ec_vupoly] THEN KPD_CAR_TAC);;

(* ------------------------------------------------------------------------- *)
(* Kohel's formula for Y_G.                                                  *)
(* ------------------------------------------------------------------------- *)

let KOHEL_Y = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g)
        ==> ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
                   (ec_velu_y(f,a1,a2,a3,a4,a6) g))
                (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                     (ec_velu_x(f,a1,a2,a3,a4,a6) g))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                 (ring_pow (poly_ring f (:1))
                    (ec_kerpoly(f,a1,a2,a3,a4,a6) g) 3)) =
            ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
              (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                   (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
                   (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
                (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
                     (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3))))
              (ec_fpoly(f,a1,a2,a3,a4,a6)
                (ring_sub (poly_ring f (:1))
                  (ring_mul (poly_ring f (:1))
                    (poly_deriv f (ec_kohel_num(f,a1,a2,a3,a4,a6) g))
                    (ec_kerpoly(f,a1,a2,a3,a4,a6) g))
                  (ring_mul (poly_ring f (:1))
                    (poly_const f (ring_of_num f 2))
                    (ring_mul (poly_ring f (:1))
                      (ec_kohel_num(f,a1,a2,a3,a4,a6) g)
                      (poly_deriv f (ec_kerpoly(f,a1,a2,a3,a4,a6) g))))))`,
  let axl = rand(rand(rhs(concl(SPEC_ALL ec_velu_x)))) in
  let ayl = rand(rand(rhs(concl(SPEC_ALL ec_velu_y)))) in
  let dl = `\c:A. poly_sub f (poly_var f one) (poly_const f c)` in
  let psicl = `\c:A. ring_product (poly_ring f (:1))
               (ec_kerset(f:A ring,a1,a2,a3,a4,a6) g DELETE c)
               (\c. poly_sub f (poly_var f one) (poly_const f c))` in
  let tcl = `\c:A. ring_sum f {SOME(c,(yc:A->A) c),
                             ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(c,yc c))}
                   (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q))` in
  let ucl = `\c:A. ring_pow f
                 (ec_vgy(f:A ring,a1,a2,a3,a4,a6) (c,(yc:A->A) c)) 2` in
  let pcl = `\c:A. ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1))
                  (poly_const f (ring_sum f {SOME(c,(yc:A->A) c),
                     ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(c,yc c))}
                     (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q))))
                  (poly_sub f (poly_var f one) (poly_const f c)))
               (poly_const f
                  (ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (c,yc c)) 2))` in
  let qcl = `\c:A. ring_add (poly_ring f (:1))
               (ring_mul (poly_ring f (:1))
                  (poly_const f (ring_sum f {SOME(c,(yc:A->A) c),
                     ec_neg(f:A ring,a1,a2,a3,a4,a6) (SOME(c,yc c))}
                     (\q. ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords q))))
                  (poly_sub f (poly_var f one) (poly_const f c)))
               (poly_const f (ring_mul f (ring_of_num f 2)
                  (ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (c,yc c)) 2)))` in
  let al = mk_abs(`c:A`, mk_comb(mk_comb(
  `ring_sum (ec_ffield(f:A ring,a1,a2,a3,a4,a6)):
     ((A#A)option->bool)->((A#A)option->((((1->num)->A)#((1->num)->A))#
     (((1->num)->A)#((1->num)->A))->bool))->
     ((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`,
  `{q | q IN (g:(A#A)option->bool) DELETE NONE /\ FST(ec_coords q) = c}`),
  axl)) in
  let bl = mk_abs(`c:A`, mk_comb(rator(body al), ayl)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERPOLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o CONJUNCT1))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KPD_KOHEL_NUM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_X) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `?yc. !c. c IN ec_kerset(f:A ring,a1,a2,a3,a4,a6) g
             ==> SOME(c,yc c) IN g`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REWRITE_TAC[ec_kerset; IN_IMAGE; IN_DELETE] THEN
    X_GEN_TAC `c:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(A#A)option` MP_TAC) THEN
    SPEC_TAC(`q:(A#A)option`,`q:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                ec_coords] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ec_kerset(f:A ring,a1,a2,a3,a4,a6) g
        ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(c,yc c)) /\
            ~(ec_neg(f,a1,a2,a3,a4,a6) (SOME(c,yc c)) = SOME(c,yc c)) /\
            {q | q IN g DELETE NONE /\ FST(ec_coords q) = c} =
            {SOME(c,yc c), ec_neg(f,a1,a2,a3,a4,a6) (SOME(c,yc c))}`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `SOME(c:A,(yc:A->A) c) IN g` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:(A#A)option->bool`; `SOME(c:A,(yc:A->A) c)`]
        KPA_NO_2TORSION) THEN
      ASM_REWRITE_TAC[option_DISTINCT];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:(A#A)option->bool`; `SOME(c:A,(yc:A->A) c)`]
        KPA_FIBER) THEN
      ASM_REWRITE_TAC[option_DISTINCT; ec_coords]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `ec_velu_x(f:A ring,a1,a2,a3,a4,a6) g`))
        (concl th))) THEN
  REWRITE_TAC[ec_velu_x; ec_velu_y] THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; axl;
                 `f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KPD_SUM_FIBRES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; ayl;
                 `f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KPD_SUM_FIBRES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th ->
      rand(concl th) = `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`)) THEN
  SUBGOAL_THEN `!c:A. c IN ec_kerset(f,a1,a2,a3,a4,a6) g
                      ==> c IN ring_carrier f`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `poly_ring (f:A ring) (:1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_kerset(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g`; `poly_var (f:A ring) one`;
    dl; psicl; pcl; al] KPD_LSUM_X)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[POLY_VAR_UNIV]; REWRITE_TAC[ec_X; ec_fpoly];
      ALL_TAC] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ec_coords:(A#A)option->A#A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f /\ (yc:A->A) c IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c:A`; `(yc:A->A) c`] VTR_VG_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [KPD_CAR_TAC; KPD_CAR_TAC; KPD_CAR_TAC; REWRITE_TAC[RING_SUM];
      REWRITE_TAC[ec_kerpoly] THEN MATCH_MP_TAC(GSYM RING_PRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[] THEN KPD_CAR_TAC;
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `c:A`; `(yc:A->A) c`; body tcl; body ucl]
        KPD_ORBIT_FFIELD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    DISCH_TAC] THEN
  FIRST_ASSUM((fun thx ->
    let expn = rand(rhs(concl thx)) in
    SUBGOAL_THEN (mk_eq(`ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g`, expn))
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g`; expn]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN KPD_CAR_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(rhs(concl th)) = `ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g`)) THEN
      ACCEPT_TAC thx;
      ALL_TAC]) o
  check (fun th -> is_eq(concl th) &&
    can (find_term ((=) `poly_var (f:A ring) one`)) (rhs(concl th)))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `ec_kerset(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g`; psicl; tcl; ucl;
    `ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g`] KPD_PHI)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ec_coords:(A#A)option->A#A`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f /\ (yc:A->A) c IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c:A`; `(yc:A->A) c`] VTR_VG_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [KPD_CAR_TAC; KPD_CAR_TAC; KPD_CAR_TAC;
      REWRITE_TAC[ec_kerpoly] THEN MATCH_MP_TAC(GSYM RING_PRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[] THEN KPD_CAR_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1))
        ==> ec_fpoly(f:A ring,a1,a2,a3,a4,a6) p IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_FPOLY_NONZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (K ALL_TAC))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`; `poly_ring (f:A ring) (:1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_kerset(f:A ring,a1,a2,a3,a4,a6) g`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
    `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
    `ring_add (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
          (ring_of_num (ec_ffield(f,a1,a2,a3,a4,a6)) 2)
          (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)))
       (ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
         (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
            (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a1))
            (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)))
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f a3)))`;
    `ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g`;
    dl; psicl; qcl; al; bl] KPD_LSUM_Y)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; KPD_CAR_TAC;
      KPD_CAR_TAC; REFL_TAC; ALL_TAC] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ec_coords:(A#A)option->A#A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f /\ (yc:A->A) c IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c:A`; `(yc:A->A) c`] VTR_VG_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [KPD_CAR_TAC; KPD_CAR_TAC; KPD_CAR_TAC; REWRITE_TAC[RING_SUM];
      REWRITE_TAC[RING_SUM];
      REWRITE_TAC[ec_kerpoly] THEN MATCH_MP_TAC(GSYM RING_PRODUCT_DELETE) THEN
      ASM_REWRITE_TAC[] THEN KPD_CAR_TAC;
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `c:A`; `(yc:A->A) c`; body tcl; body ucl]
        KPD_ORBIT_FFIELD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Polynomials with coefficients in a subring k: closure, values at points   *)
(* of k, and quotients in a subfield.                                        *)
(* ------------------------------------------------------------------------- *)

let KPD_KCOEFF = prove
 (`!(f:A ring) k.
        k subring_of f
        ==> (!p q. (!i. coeff i p IN k) /\ (!i. coeff i q IN k)
                   ==> !i. coeff i (ring_add (poly_ring f (:1)) p q) IN k) /\
            (!p q. (!i. coeff i p IN k) /\ (!i. coeff i q IN k)
                   ==> !i. coeff i (ring_sub (poly_ring f (:1)) p q) IN k) /\
            (!p q. (!i. coeff i p IN k) /\ (!i. coeff i q IN k)
                   ==> !i. coeff i (ring_mul (poly_ring f (:1)) p q) IN k) /\
            (!p n. (!i. coeff i p IN k)
                   ==> !i. coeff i (ring_pow (poly_ring f (:1)) p n) IN k) /\
            (!p. (!i. coeff i p IN k) ==> !i. coeff i (poly_deriv f p) IN k) /\
            (!c. c IN k ==> !i. coeff i (poly_const f c) IN k) /\
            (!i. coeff i (poly_var f one) IN k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p q. (!i. coeff i p IN k) /\ (!i. coeff i q IN k)
          ==> !i. coeff i (ring_mul (poly_ring f (:1)) p q) IN (k:A->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_MUL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_SIMP_TAC[IN_SUBRING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_ADD] THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD];
    REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_SUB] THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB];
    GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow] THEN
    REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_1] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1];
    REWRITE_TAC[COEFF_POLY_DERIV] THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_NUM];
    REWRITE_TAC[COEFF_POLY_CONST] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0];
    REWRITE_TAC[COEFF_POLY_VAR] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1]]);;

(* Goals !i. coeff i p IN k, for p built by ring operations of             *)
(* poly_ring f (:1), poly_deriv, constants and the variable; leaves from   *)
(* the assumptions, constants c IN k by the given tactic.                   *)

let KPD_KC_TAC (kth:thm) (ctac:tactic) : tactic =
  let radd,kth1 = CONJ_PAIR kth in let rsub,kth2 = CONJ_PAIR kth1 in
  let rmul,kth3 = CONJ_PAIR kth2 in let rpow,kth4 = CONJ_PAIR kth3 in
  let rder,kth5 = CONJ_PAIR kth4 in let rcon,rvar = CONJ_PAIR kth5 in
  let rec tac g =
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     MATCH_ACCEPT_TAC rvar ORELSE
     (MATCH_MP_TAC rcon THEN ctac) ORELSE
     (MATCH_MP_TAC rder THEN tac) ORELSE
     (MATCH_MP_TAC rpow THEN tac) ORELSE
     ((MATCH_MP_TAC radd ORELSE MATCH_MP_TAC rsub ORELSE MATCH_MP_TAC rmul)
      THEN CONJ_TAC THEN tac)) g in
  tac;;

let KPD_EVAL_IN = prove
 (`!(f:A ring) k p x.
        k subring_of f /\ p IN ring_carrier(poly_ring f (:1)) /\
        (!i. coeff i p IN k) /\ x IN k
        ==> poly_eval f p x IN k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM SET_TAC[]; ASM_SIMP_TAC[POLY_EVAL_EXPAND]] THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW]);;

let rec KPD_KIN_TAC g =
  (REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC IN_SUBRING_NUM THEN KPD_KIN_TAC;
          MATCH_MP_TAC IN_SUBRING_0 THEN KPD_KIN_TAC;
          MATCH_MP_TAC IN_SUBRING_1 THEN KPD_KIN_TAC;
          MATCH_MP_TAC IN_SUBRING_NEG THEN KPD_KIN_TAC;
          MATCH_MP_TAC IN_SUBRING_POW THEN KPD_KIN_TAC;
          MATCH_MP_TAC IN_SUBRING_ADD THEN KPD_KIN_TAC;
          MATCH_MP_TAC IN_SUBRING_SUB THEN KPD_KIN_TAC;
          MATCH_MP_TAC IN_SUBRING_MUL THEN KPD_KIN_TAC]) g;;

let KPD_EVAL_POW = prove
 (`!(f:A ring) p x n.
        p IN ring_carrier(poly_ring f (:1)) /\ x IN ring_carrier f
        ==> poly_eval f (ring_pow (poly_ring f (:1)) p n) x =
            ring_pow f (poly_eval f p x) n`,
  REWRITE_TAC[GSYM RING_POLYNOMIAL; POLY_RING_CLAUSES] THEN
  SIMP_TAC[POLY_EVAL_POW]);;

(* ------------------------------------------------------------------------- *)
(* phi_G on points over k.                                                   *)
(* ------------------------------------------------------------------------- *)

let VELU_MAP_RATIONAL = prove
 (`!f a1 a2 a3 a4 a6:A g k x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        ~(ring_char f = 2) /\
        k subfield_of f /\
        a1 IN k /\ a2 IN k /\ a3 IN k /\ a4 IN k /\ a6 IN k /\
        (!i. coeff i (ec_kerpoly(f,a1,a2,a3,a4,a6) g) IN k) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ x0 IN k /\ y0 IN k /\
        ~(SOME(x0,y0) IN g)
        ==> ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) IN k /\
            ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)) IN k`,
  let wtm = `ring_sub (poly_ring f (:1))
             (ring_mul (poly_ring f (:1))
               (poly_deriv f (ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g))
               (ec_kerpoly(f,a1,a2,a3,a4,a6) g))
             (ring_mul (poly_ring f (:1)) (poly_const f (ring_of_num f 2))
               (ring_mul (poly_ring f (:1))
                 (ec_kohel_num(f,a1,a2,a3,a4,a6) g)
                 (poly_deriv f (ec_kerpoly(f,a1,a2,a3,a4,a6) g))))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERPOLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o last o CONJUNCTS)))) THEN
  DISCH_THEN(MP_TAC o SPEC `x0:A`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((x0:A) IN ec_kerset(f,a1,a2,a3,a4,a6) g)`
  (fun th -> REWRITE_TAC[th] THEN DISCH_TAC) THENL
   [REWRITE_TAC[ec_kerset; IN_IMAGE; IN_DELETE; NOT_EXISTS_THM] THEN
    X_GEN_TAC `q:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `x0:A`; `y0:A`; `q:(A#A)option`]
      VMA_X_DIFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KPD_KOHEL_NUM_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `ec_b2(f:A ring,a1,a2,a3,a4,a6) IN k /\ ec_b4(f,a1,a2,a3,a4,a6) IN k /\
    ec_b6(f,a1,a2,a3,a4,a6) IN k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN KPD_KIN_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `k:A->bool`;
                 `ec_kerset(f:A ring,a1,a2,a3,a4,a6) g`]
    SYM_SUMS_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ec_kerpoly]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN `!i. coeff i (ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g) IN k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_kohel_num; ec_vtpoly; ec_vupoly] THEN
    FIRST_ASSUM((fun th -> KPD_KC_TAC (MATCH_MP KPD_KCOEFF th) KPD_KIN_TAC) o
      check (fun th -> concl th = `(k:A->bool) subring_of f`));
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_forall(`i:num`,
     mk_comb(mk_comb(`(IN):A->(A->bool)->bool`, mk_comb(mk_comb(
       `coeff:num->((1->num)->A)->A`,`i:num`), wtm)), `k:A->bool`)))
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> KPD_KC_TAC (MATCH_MP KPD_KCOEFF th) KPD_KIN_TAC) o
      check (fun th -> concl th = `(k:A->bool) subring_of f`));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval f (ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g) x0 IN k /\
    poly_eval f (ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g) x0 IN k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC KPD_EVAL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,
     mk_comb(mk_comb(mk_comb(`poly_eval:A ring->((1->num)->A)->A->A`,
       `f:A ring`), wtm), `x0:A`)), `k:A->bool`))
  ASSUME_TAC THENL
   [MATCH_MP_TAC KPD_EVAL_IN THEN ASM_REWRITE_TAC[] THEN KPD_CAR_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun p ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; p] EC_FAT_FPOLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN KPD_CAR_TAC; DISCH_TAC])
   [`ring_pow (poly_ring f (:1)) (ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g) 2`;
    `ring_pow (poly_ring f (:1)) (ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g) 3`;
    `ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g`; wtm] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_X) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> W(fun (asl,w) ->
    ASSUME_TAC(EC_FAT_EQ_RULE (map snd asl) th))) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_Y) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> W(fun (asl,w) ->
    ASSUME_TAC(EC_FAT_EQ_RULE (map snd asl) th))) THEN
  MAP_EVERY (fun n ->
    MP_TAC(ISPECL [`f:A ring`; `ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g`;
                   `x0:A`; n] KPD_EVAL_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))])
   [`2`; `3`] THEN
  SUBGOAL_THEN
   `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0)) IN ring_carrier f /\
    ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0)) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FAT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(ring_pow f (poly_eval f (ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g) x0)
                    n = ring_0 f)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 POLY_EVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0)) IN k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_MUL_CANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`f:A ring`;
      `ring_pow f (poly_eval f (ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g) x0) 2`]
    THEN ASM_REWRITE_TAC[] THEN KPD_KIN_TAC;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_add f
      (ring_mul f (ring_of_num f 2)
         (ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
      (ring_add f
         (ring_mul f a1 (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
         a3) IN k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_MUL_CANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`f:A ring`;
      `ring_pow f (poly_eval f (ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g) x0) 3`]
    THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [KPD_CAR_TAC; KPD_KIN_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBFIELD_MUL_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_of_num (f:A ring) 2`] THEN
  ASM_SIMP_TAC[FIELD_TWO_NZ] THEN CONJ_TAC THENL [KPD_KIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0)))
               (ring_of_num f 2) =
    ring_sub f
      (ring_add f
        (ring_mul f (ring_of_num f 2)
           (ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
        (ring_add f
           (ring_mul f a1 (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
           a3))
      (ring_add f
         (ring_mul f a1 (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
         a3)`
  SUBST1_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;
    KPD_KIN_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Rational isogenies.                                                       *)
(* ------------------------------------------------------------------------- *)

(* phi_G is an epimorphism with kernel G, for any finite subgroup G.         *)

let KPE_VELU_MAP_EPI_KERNEL = prove
 (`!f a1 a2 a3 a4 a6:A g.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g
        ==> group_epimorphism
              (ec_group(f,a1,a2,a3,a4,a6),
               ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
              (ec_velu_map(f,a1,a2,a3,a4,a6) g) /\
            group_kernel
              (ec_group(f,a1,a2,a3,a4,a6),
               ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
              (ec_velu_map(f,a1,a2,a3,a4,a6) g) = g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(SPEC_ALL VELU_MAP_HOM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL VME_VELU_GROUP) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[group_epimorphism] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      VME_EC_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:(A#A)option` THEN
    REWRITE_TAC[IN_IMAGE] THEN REWRITE_TAC[IN] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VELU_MAP_CURVE THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:(A#A)option->bool`; `q:(A#A)option`]
        VELU_MAP_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    REWRITE_TAC[group_kernel] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `p:(A#A)option` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) p` THEN
    ASM_SIMP_TAC[VELU_MAP_KERNEL] THEN ASM_MESON_TAC[]]);;

let EC_RATIONAL_ISOGENY_VELU = prove
 (`!f a1 a2 a3 a4 a6:A k n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        k subfield_of f /\
        a1 IN k /\ a2 IN k /\ a3 IN k /\ a4 IN k /\ a6 IN k /\
        ODD n /\ ec_rational_isogeny(f,a1,a2,a3,a4,a6) k n
        ==> ?g. g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
                CARD g = n /\
                ec_velu_a4(f,a1,a2,a3,a4,a6) g IN k /\
                ec_velu_a6(f,a1,a2,a3,a4,a6) g IN k /\
                ~(ec_disc(ec_velu(f,a1,a2,a3,a4,a6) g) = ring_0 f) /\
                group_epimorphism
                  (ec_group(f,a1,a2,a3,a4,a6),
                   ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
                  (ec_velu_map(f,a1,a2,a3,a4,a6) g) /\
                group_kernel
                  (ec_group(f,a1,a2,a3,a4,a6),
                   ec_group(ec_velu(f,a1,a2,a3,a4,a6) g))
                  (ec_velu_map(f,a1,a2,a3,a4,a6) g) = g /\
                ratfun_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6))
                  (ec_velu_x(f,a1,a2,a3,a4,a6) g) = n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_rational_isogeny] THEN
  STRIP_TAC THEN EXISTS_TAC `g:(A#A)option->bool` THEN
  SUBGOAL_THEN `ODD(CARD(g:(A#A)option->bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL VELU_RATIONAL) THEN
  MP_TAC(SPEC_ALL VELU_NONSINGULAR) THEN
  MP_TAC(SPEC_ALL KPE_VELU_MAP_EPI_KERNEL) THEN
  MP_TAC(SPEC_ALL VELU_DEGREE) THEN
  ASM_SIMP_TAC[]);;

(* The points of the subgroup generated by a point over k are over k.        *)

let KPE_SUBGROUP_GENERATED_SUBFIELD = prove
 (`!f a1 a2 a3 a4 a6:A k x0 y0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        k subfield_of f /\
        a1 IN k /\ a2 IN k /\ a3 IN k /\ a4 IN k /\ a6 IN k /\
        x0 IN k /\ y0 IN k
        ==> !q. q IN group_carrier(subgroup_generated
                       (ec_group(f,a1,a2,a3,a4,a6)) {SOME(x0,y0)})
                ==> !x y. q = SOME(x,y) ==> x IN k /\ y IN k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT_STRONG THEN
  ASM_REWRITE_TAC[IN_SING; option_DISTINCT] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN ASM_MESON_TAC[];
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `k:A->bool`; `p:(A#A)option`; `p:(A#A)option`]
      EC_SUBFIELD_ADD_NEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    MAP_EVERY X_GEN_TAC [`p:(A#A)option`; `r:(A#A)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `k:A->bool`; `p:(A#A)option`; `r:(A#A)option`]
      EC_SUBFIELD_ADD_NEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]);;

let EC_TORSION_RATIONAL_ISOGENY = prove
 (`!f a1 a2 a3 a4 a6:A k x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        k subfield_of f /\
        a1 IN k /\ a2 IN k /\ a3 IN k /\ a4 IN k /\ a6 IN k /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ x0 IN k /\ y0 IN k /\
        ~(group_element_order (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x0,y0)) = 0)
        ==> ec_rational_isogeny(f,a1,a2,a3,a4,a6) k
              (group_element_order (ec_group(f,a1,a2,a3,a4,a6))
                 (SOME(x0,y0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `SOME(x0:A,y0:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      DVB_EC_GROUP_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_rational_isogeny] THEN
  EXISTS_TAC
   `group_carrier(subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
                    {SOME(x0:A,y0:A)})` THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER]; DISCH_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUP_ORDER]; ALL_TAC] THEN
  MATCH_MP_TAC EC_KERPOLY_SUBFIELD THEN
  ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              ec_coords; FST] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `k:A->bool`; `x0:A`; `y0:A`]
    KPE_SUBGROUP_GENERATED_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `SOME(x:A,y:A)`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`]) THEN SIMP_TAC[]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_kohel_iface;;
type_invention_error := ellport_kohel_tie;;
