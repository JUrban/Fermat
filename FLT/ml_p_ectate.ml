(* ========================================================================= *)
(* The Tate module of an elliptic curve at a prime of multiplicative         *)
(* reduction: the sign character on all points, the stable line with its     *)
(* two characters, and strict ordinarity of T_p(E) at a multiplicative p.    *)
(*                                                                           *)
(* E is an integral Weierstrass model (A1,A2,A3,A4,A6), k an algebraic       *)
(* closure of Q, (v,m) a place of k over a prime q with q | disc and q not   *)
(* dividing c4, D and I the decomposition and inertia groups of m, E_0 the   *)
(* zero component (ec_zero_component: the points with nonsingular            *)
(* reduction).                                                               *)
(*                                                                           *)
(*   EC_DECOMPOSITION_SIGN_CHARACTER_POINTS: there is psi : D -> {1,-1},     *)
(*   multiplicative and trivial on I, with sg R - psi(sg) R in E_0 for       *)
(*   EVERY point R of the curve over k and every sg in D. (Elliptic/         *)
(*   ecmultsign.ml has this for torsion points of odd prime order.)          *)
(*   EC_DECOMPOSITION_SIGN_CHARACTER_ODD: the case of torsion of odd order.  *)
(*   Proof: psi(sg) = 1 if sg fixes the two tangent slopes a, b at the node  *)
(*   and -1 if it swaps them (the tree's SGN_CENTRE, SGN_PERM). A point      *)
(*   R = (x,y) outside E_0 reduces to the node: X = x - x0 lies in m. With   *)
(*   F0 the value of the equation at the critical centre (x0,y0), either     *)
(*   F0 / X^2 lies in m (R is shallow; then sg R has the level of R and the  *)
(*   slope sg(Y / X), and the tree's branch lemma puts sg R - R, resp.       *)
(*   sg R + R, in E_0: the proof of the tree's SGN_OFF_ZERO), or X^2 / F0    *)
(*   lies in v (R is at the deepest level; then so are sg R and -R, and the  *)
(*   sum of two such points is in E_0 by the tree's                          *)
(*   EC_ZERO_COMPONENT_ADD_ANTIPODAL: both sg R - R and sg R + R are in      *)
(*   E_0). No torsion hypothesis is used.                                    *)
(*                                                                           *)
(*   EC_TATE_REP_LINE_QUOTIENT (generic, over any k -> l): a subgroup L      *)
(*   with p^e points of order dividing p^e for every e, stable under a set   *)
(*   D of Galois elements, such that sg R - psi(sg) R lies in L for sg in    *)
(*   D and R in E[p^e] (psi integer valued), gives a line of Z_p^2 (first    *)
(*   column of a matrix of unit determinant) stable under ec_tate_rep sg,    *)
(*   on whose quotient ec_tate_rep sg is the scalar psi(sg). Proof: the      *)
(*   tower of generators of L[p^e] and the Z_p calculus of the tree's        *)
(*   TOR_TATE_LINE, with the coordinates of sg P_e = s R_e + psi(sg) P_e.    *)
(*                                                                           *)
(*   EC_ZERO_COMPONENT_FILTRATION: E_0 is a subgroup with p^e points of      *)
(*   order dividing p^e, stable under D, absorbing the inertia               *)
(*   displacements (the tree's TOL_MULT with its witness).                   *)
(*                                                                           *)
(*   EC_TATE_REP_LINE_MULTIPLICATIVE: for every prime p (p = q and p = 2     *)
(*   included) T_p(E) has a line at (v,m), stable under D, with quotient     *)
(*   character psi and line character x, x - c psi(sg) in (p^n) whenever sg  *)
(*   raises the p^n-th roots of unity to the power c: the line character is  *)
(*   cyclotomic times psi, since the determinant is cyclotomic and           *)
(*   psi^2 = 1.                                                              *)
(*                                                                           *)
(*   EC_TATE_REP_STRICT_ORDINARY_AT_EVERY: T_p(E) is strictly ordinary at a  *)
(*   multiplicative p (galois_rep_strict_ordinary_at of FLT/                 *)
(*   galrepcond.ml: at every place over p a line stable under D, inertia     *)
(*   trivial on the quotient, quotient scalar z and line scalar x with       *)
(*   x - c z in (p^n)); here z = psi(sg).                                    *)
(*   EC_TATE_REP_STRICT_ORDINARY_CONDITION_EVERY: the strict ordinary        *)
(*   condition after base change along a ring homomorphism f : Z_p -> O.     *)
(*   Both hold for every prime p. EC_TATE_REP_STRICT_ORDINARY_AT and         *)
(*   EC_TATE_REP_STRICT_ORDINARY_CONDITION are the same statements with the  *)
(*   hypothesis ~(p = 2) (the forms used by modularity lifting; the          *)
(*   hypothesis is not needed).                                              *)
(*                                                                           *)
(* The lemmas with the prefix ECS_ are local: the dichotomy at a point near  *)
(* the node, the two cases of the sign argument, and the calculus of the     *)
(* quotient scalar (level n, then Z_p).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 theorems of this file are kept.  *)

needs "Elliptic/ecgalcond.ml";;

(* The body runs under the settings of the Elliptic files (num, then real    *)
(* on top; type_invention_error on); the caller's interface and flag are     *)
(* saved here and restored at the end. FLT/strictpoints.ml (for              *)
(* RING_MATRIX_DET_2_EIGEN_QUOTIENT; with FLT/ordinarypoints.ml, two         *)
(* files of theorems only: no definition, no change of the interface) is     *)
(* read, if it is not loaded yet, as a fresh load of its users reads it:     *)
(* type_invention_error off, priorities num, real, int from the top.         *)
let ml_p_ectate_iface = !the_interface;;
let ml_p_ectate_tie = !type_invention_error;;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/strictpoints.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sign character on all points.                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A point with X = x - x0 is at the deepest level (X^2 / F0 in v) or        *)
(* shallow (X <> 0 and F0 / X^2 in m): v is a valuation ring.                *)
(* ------------------------------------------------------------------------- *)

let ECS_NODE_DICHOTOMY = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        x IN ring_carrier k
        ==> ring_div k (ring_pow k (ring_sub k x x0) 2)
                       (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v \/
            ~(x = x0) /\
            ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                       (ring_pow k (ring_sub k x x0) 2) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:A = x0` THENL
   [DISJ1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO; ARITH_EQ; ring_div;
                 RING_MUL_LZERO; RING_INV] THEN
    ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_sub k x x0) 2 IN ring_carrier k /\
    ~(ring_pow k (ring_sub k x x0) 2 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
      (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2
     (MP_TAC o SPECL
       [`ring_pow k (ring_sub k x x0) 2:A`;
        `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`])
     (MP_TAC o SPECL
       [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
        `ring_pow k (ring_sub k x x0) 2:A`])))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A point at the deepest level: sg R and -R are at the deepest level too,   *)
(* so sg R - R and sg R + R are in E_0 (EC_ZERO_COMPONENT_ADD_ANTIPODAL).    *)
(* ------------------------------------------------------------------------- *)

let ECS_SIGN_ANTIPODAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 sg x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        sg IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        ring_sub k x x0 IN m /\
        ring_div k (ring_pow k (ring_sub k x x0) 2)
                   (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6)
               (ec_map sg (SOME(x,y)))
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) (SOME(x,y)))) /\
            ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6)
               (ec_map sg (SOME(x,y))) (SOME(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `sg:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `sg:A->A`] EC_CRITICAL_CENTRE_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`]
    FIELD_HOMOMORPHISM_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`]
    RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "hpow") THEN
  DISCH_THEN(LABEL_TAC "hsub") THEN DISCH_THEN(LABEL_TAC "hdiv") THEN
  SUBGOAL_THEN
   `(sg:A->A)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
    ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `A1:int`; `A2:int`; `A3:int`;
                   `A4:int`; `A6:int`; `x0:A`; `y0:A`]
      FRC_CENTRE_VALUE_HOM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k ((sg:A->A) x) x0 IN m` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub k ((sg:A->A) x) x0 = sg(ring_sub k x x0)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_pow k (ring_sub k ((sg:A->A) x) x0) 2)
               (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ring_pow k (ring_sub k ((sg:A->A) x) x0) 2)
                 (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
      sg(ring_div k (ring_pow k (ring_sub k x x0) 2)
                    (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME((sg:A->A) x,sg y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[RING_OF_INT; ec_map; MATCH_MP
      RING_HOMOMORPHISM_RING_OF_INT
      (ASSUME `ring_homomorphism(k,k) (sg:A->A)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
     (SOME(x:A,ring_neg k
                (ring_add k y (ring_add k (ring_mul k (ring_of_int k A1) x)
                                          (ring_of_int k A3)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[RING_OF_INT; ec_neg];
    ALL_TAC] THEN
  REWRITE_TAC[ec_map; ec_neg] THEN CONJ_TAC THEN
  MATCH_MP_TAC EC_ZERO_COMPONENT_ADD_ANTIPODAL THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `x0:A`; `y0:A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A shallow point R = (x,y) of the curve: sg R has the same level           *)
(* (EC_DECOMPOSITION_RATIO_UNIT) and the slope sg s; with SGN_SLOPE, sg R    *)
(* and R (if sg fixes a, b) or sg R and -R (if sg swaps them,                *)
(* MRC_NEG_SLOPE) have the same branch, and                                  *)
(* EC_ZERO_COMPONENT_SUB_BRANCH_EQ puts sg R - R, resp. sg R + R, in E_0.    *)
(* This is the proof of SGN_OFF_ZERO (Elliptic/ecmultsign.ml), where the     *)
(* point has odd prime order and is shallow by EC_MULT_TORSION_LEVEL.        *)
(* ------------------------------------------------------------------------- *)

let ECS_SIGN_SHALLOW = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 a b sg x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        a IN v /\ b IN v /\
        ring_add k a b = ring_neg k (ring_of_int k A1) /\
        ring_mul k a b =
        ring_neg k (ring_add k (ring_of_int k A2)
                               (ring_mul k (ring_of_num k 3) x0)) /\
        sg IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        ring_sub k x x0 IN m /\ ~(x = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                   (ring_pow k (ring_sub k x x0) 2) IN m
        ==> (sg a = a /\ sg b = b
             ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (ec_map sg (SOME(x,y)))
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) (SOME(x,y))))) /\
            (sg a = b /\ sg b = a
             ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                  (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                    (ec_map sg (SOME(x,y))) (SOME(x,y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `sg:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `sg:A->A`] EC_CRITICAL_CENTRE_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`]
    FIELD_HOMOMORPHISM_DIV) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`]
    RING_HOMOMORPHISM_SUB) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "hpow") THEN
  DISCH_THEN(LABEL_TAC "hsub") THEN DISCH_THEN(LABEL_TAC "hdiv") THEN
  SUBGOAL_THEN
   `(sg:A->A)(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) =
    ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `sg:A->A`; `A1:int`; `A2:int`; `A3:int`;
                   `A4:int`; `A6:int`; `x0:A`; `y0:A`]
      FRC_CENTRE_VALUE_HOM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k ((sg:A->A) x) x0 IN m` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub k ((sg:A->A) x) x0 = sg(ring_sub k x x0)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`;
                 `ring_sub k x x0:A`] EC_DECOMPOSITION_RATIO_UNIT) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
               (ring_pow k (ring_sub k ((sg:A->A) x) x0) 2) IN m`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                 (ring_pow k (ring_sub k ((sg:A->A) x) x0) 2) =
      sg(ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                    (ring_pow k (ring_sub k x x0) 2))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k ((sg:A->A) y) y0) (ring_sub k (sg x) x0) =
    sg(ring_div k (ring_sub k y y0) (ring_sub k x x0))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `sg:A->A`; `ring_of_int k A1:A`;
    `ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0):A`;
    `a:A`; `b:A`; `ring_div k (ring_sub k y y0) (ring_sub k x x0):A`]
   SGN_SLOPE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fix") (LABEL_TAC "swap")) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME((sg:A->A) x,sg y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `sg:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[RING_OF_INT; ec_map; MATCH_MP
      RING_HOMOMORPHISM_RING_OF_INT
      (ASSUME `ring_homomorphism(k,k) (sg:A->A)`)];
    ALL_TAC] THEN
  REWRITE_TAC[ec_map] THEN CONJ_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`;
      `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`; `(sg:A->A) x`; `(sg:A->A) y`;
      `x:A`; `y:A`] EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REMOVE_THEN "fix" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
     (SOME(x:A,ring_neg k
                (ring_add k y (ring_add k (ring_mul k (ring_of_int k A1) x)
                                          (ring_of_int k A3)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `SOME(x:A,y:A)`] EC_CURVE_NEG) THEN
    ASM_REWRITE_TAC[RING_OF_INT; ec_neg];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`;
    `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`; `(sg:A->A) x`; `(sg:A->A) y`;
    `x:A`;
    `ring_neg k (ring_add k y (ring_add k (ring_mul k (ring_of_int k A1) x)
                                          (ring_of_int k A3))):A`]
   EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A3:int`; `x0:A`; `y0:A`; `x:A`;
                   `y:A`] MRC_NEG_SLOPE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)` THEN
      SIMP_TAC[ec_critical_centre];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "swap" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN ring_carrier k /\
    ring_of_int k A3 IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
  ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sign character on every point of the curve.                           *)
(* ------------------------------------------------------------------------- *)

let EC_DECOMPOSITION_SIGN_CHARACTER_POINTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> ?psi:(A->A)->int.
              (!sg. sg IN group_carrier
                          (decomposition_group(subfield_generated k {},
                                               k) I m)
                    ==> psi sg = &1 \/ psi sg = -- &1) /\
              (!sg t. sg IN group_carrier
                            (decomposition_group(subfield_generated k
                                                  {},k) I m) /\
                      t IN group_carrier
                            (decomposition_group(subfield_generated k
                                                  {},k) I m)
                      ==> psi(sg o t) = psi sg * psi t) /\
              (!sg. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m)
                    ==> psi sg = &1) /\
              (!sg R.
                  sg IN group_carrier
                         (decomposition_group(subfield_generated k {},
                                              k) I m) /\
                  ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) R
                  ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                       (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                         (ec_map sg R)
                         (if psi sg = &1
                          then ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) R
                          else R)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`] SGN_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A`
    (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            (LABEL_TAC "inert"))))))))))) THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
               (decomposition_group(subfield_generated k {},k) I m)
         ==> (sg:A->A) a = a /\ sg b = b \/ sg a = b /\ sg b = a`
  (LABEL_TAC "perm") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SGN_PERM THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b:A = a) /\ ~(-- &1 = &1:int)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_ARITH `~(-- &1 = &1:int)`]; ALL_TAC] THEN
  EXISTS_TAC `\sg:A->A. if sg a = a then &1 else -- &1:int` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "perm" (MP_TAC o SPEC `sg:A->A`) THEN
    USE_THEN "perm" (MP_TAC o SPEC `t:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    REPEAT STRIP_TAC THEN USE_THEN "inert" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`sg:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`;
                   `R:(A#A)option`] SGN_IN_ZERO) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x y. (R:(A#A)option) = SOME(x,y)`
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THEN
    SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_INJ;
                option_DISTINCT; PAIR_EQ] THEN
    REWRITE_TAC[ec_zero_component] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] MRC_NODE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`] ECS_NODE_DICHOTOMY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `sg:A->A`; `x:A`; `y:A`] ECS_SIGN_ANTIPODAL) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                 `y0:A`; `a:A`; `b:A`; `sg:A->A`; `x:A`; `y:A`]
    ECS_SIGN_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "perm" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(sg:A->A) a = a` THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The line of the Tate module and its quotient character.                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Small algebra: integers in Z_p as constant coset sequences; a matrix M    *)
(* with M - z in the line of w column by column acts as z modulo that line   *)
(* (TOR_LINE_DISPLACEMENT of Elliptic/ecgalcond.ml is the case z = 1); the   *)
(* point x - z y for z = 1, -1; and x - c z in an ideal from x z - c in it   *)
(* when z z = 1.                                                             *)
(* ------------------------------------------------------------------------- *)

let ECS_ZP_OF_INT = prove
 (`!p x. prime p
         ==> ring_of_int (padic_integer_ring p) x =
             (\m. ring_coset integer_ring
                   (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                              m) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)]) THEN
  REWRITE_TAC[INTEGER_RING_OF_INT; I_THM; TRA_PADIC_INTEGER_MAP]);;

let ECS_LINE_QUOTIENT = prove
 (`!r (M:A^2^2) (w:A^2) z s s'.
        ring_matrix r M /\ ring_vector r w /\ z IN ring_carrier r /\
        s IN ring_carrier r /\ s' IN ring_carrier r /\
        ring_sub r (M$1$1) z = ring_mul r s (w$1) /\
        M$2$1 = ring_mul r s (w$2) /\
        M$1$2 = ring_mul r s' (w$1) /\
        ring_sub r (M$2$2) z = ring_mul r s' (w$2)
        ==> !x. ring_vector r x
                ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r M x$i)
                                           (ring_mul r z (x$i))):A^2) IN
                    ring_vector_line r w`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TRA_RING_MATRIX_2; ring_vector; DIMINDEX_2; FORALL_1_2] THEN
  STRIP_TAC THEN X_GEN_TAC `x:A^2` THEN STRIP_TAC THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  EXISTS_TAC `ring_add r (ring_mul r s ((x:A^2)$1))
                         (ring_mul r s' (x$2))` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH] THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL] THEN
  CONJ_TAC THEN REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let ECS_SIGN_ZPOW = prove
 (`!G (x:A) y z.
        x IN group_carrier G /\ y IN group_carrier G /\
        (z = &1 \/ z = -- &1)
        ==> group_mul G x (group_zpow G y (--z)) =
            group_mul G x (if z = &1 then group_inv G y else y)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_NEG_NEG; INT_ARITH `~(-- &1:int = &1)`;
                  GROUP_ZPOW_POW] THEN
  ASM_SIMP_TAC[GROUP_POW_1]);;

let ECS_UNIT_SQUARE_IDEAL = prove
 (`!r j (x:A) z c.
        ring_ideal r j /\ x IN ring_carrier r /\ z IN ring_carrier r /\
        c IN ring_carrier r /\ ring_mul r z z = ring_1 r /\
        ring_sub r (ring_mul r x z) c IN j
        ==> ring_sub r x (ring_mul r c z) IN j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub r x (ring_mul r c z):A =
    ring_mul r (ring_sub r (ring_mul r x z) c) z`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_mul r z z:A = ring_1 r` THEN RING_TAC;
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates at one level n: the points s R + z P and s' R + z Q in the    *)
(* basis (P,Q) (the tree's TOR_LEVEL_DISPLACE is the case z = 1).            *)
(* ------------------------------------------------------------------------- *)

let ECS_LEVEL_QUOTIENT = prove
 (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q R s s' z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(n = 0) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
        R IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
                    (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) R s)
                      (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P z)))):int ==
             &s * &(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)) + z)
            (mod &n) /\
            (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
                    (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) R s)
                      (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) P z)))):int ==
             &s * &(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
            (mod &n) /\
            (&(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
                    (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) R s')
                      (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) Q z)))):int ==
             &s' * &(FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)))
            (mod &n) /\
            (&(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q)
                    (group_mul (ec_group(f,a1,a2,a3,a4,a6))
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) R s')
                      (group_zpow (ec_group(f,a1,a2,a3,a4,a6)) Q z)))):int ==
             &s' * &(SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R)) + z)
            (mod &n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`]
                GRC_COORDS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`; `P:(A#A)option`; `&s:int`; `z:int`]
    ORG_VC_ZLINEAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `n:num`; `P:(A#A)option`; `Q:(A#A)option`;
                 `R:(A#A)option`; `Q:(A#A)option`; `&s':int`; `z:int`]
    ORG_VC_ZLINEAR) THEN
  ASM_REWRITE_TAC[ORG_VECTOR_EQ; GROUP_NPOW; FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_REM_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_MUL_RID; INT_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* The Z_p side: if sg P_m - z P_m = s_m R_m and sg Q_m - z Q_m = s'_m R_m   *)
(* for compatible sequences s, s' and an integer z, then ec_tate_rep sg is   *)
(* the scalar z modulo the line of the coordinate vector of (R_m) (the       *)
(* tree's TOR_TATE_DISPLACE is the case z = 1).                              *)
(* ------------------------------------------------------------------------- *)

let ECS_TATE_QUOTIENT = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q sg (R:num->(B#B)option)
    s s' z (v:(num->int->bool)^2).
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        (!m. R m IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)) /\
        (!m. group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
               (ec_map sg (P m))
               (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P m)
                           (--z)) =
             group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (R m) (s m)) /\
        (!m. group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
               (ec_map sg (Q m))
               (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (Q m)
                           (--z)) =
             group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (R m) (s' m)) /\
        (!m. s(SUC m) MOD (p EXP m) = s m) /\
        (!m. s'(SUC m) MOD (p EXP m) = s' m) /\
        ring_vector (padic_integer_ring p) v /\
        v$1 = (\m. ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    (&(FST(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6)
                             (p EXP m) (P m,Q m) (R m))))) /\
        v$2 = (\m. ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    (&(SND(ec_torsion_coords (l,h a1,h a2,h a3,h a4,h a6)
                             (p EXP m) (P m,Q m) (R m)))))
        ==> !x. ring_vector (padic_integer_ring p) x
                ==> ((lambda i. ring_sub (padic_integer_ring p)
                        (ring_matrix_vector_mul (padic_integer_ring p)
                          (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
                             sg)
                          x$i)
                        (ring_mul (padic_integer_ring p)
                          (ring_of_int (padic_integer_ring p) z) (x$i)))
                     :(num->int->bool)^2) IN
                    ring_vector_line (padic_integer_ring p) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `sg:B->B`] TRA_EC_TATE_REP_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `sg:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `(!m. ec_map (sg:B->B) ((P:num->(B#B)option) m) =
         group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
           (group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (R m) (s m))
           (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P m) z)) /\
    (!m. ec_map (sg:B->B) ((Q:num->(B#B)option) m) =
         group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
           (group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (R m) (s' m))
           (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (Q m) z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `m:num` THEN
    MATCH_MP_TAC ORG_GROUP_ZPOW_SHIFT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                   `(h:A->B) a4`; `(h:A->B) a6`; `p EXP m`;
                   `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`]
                  GRC_BASIS_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ECS_LINE_QUOTIENT THEN
  EXISTS_TAC
   `\m. ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
         (&((s:num->num) m))` THEN
  EXISTS_TAC
   `\m. ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
         (&((s':num->num) m))` THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  CONJ_TAC THENL [MATCH_MP_TAC TOR_ZP_COMPAT THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC TOR_ZP_COMPAT THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int (padic_integer_ring p) z =
    (\m. ring_coset integer_ring
          (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m) z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ECS_ZP_OF_INT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TOR_TATE_REP_ENTRIES; TRA_ZP_ARITH; TRA_ZP_EQ] THEN
  REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p EXP m`;
                 `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`;
                 `(R:num->(B#B)option) m`; `(s:num->num) m`;
                 `(s':num->num) m`; `z:int`] ECS_LEVEL_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[EXP_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!x y z n:int. (x == y + z) (mod n) ==> (x - z == y) (mod n)`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a compatible sequence (P_e) of points of E[p^e] and an integer z the  *)
(* points sg P_e + z P_e form a compatible sequence (the tree's              *)
(* TOR_GALOIS_SEQ has sg P_e and sg P_e - P_e).                              *)
(* ------------------------------------------------------------------------- *)

let ECS_GALOIS_SEQ_ZPOW = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p sg (P:num->(B#B)option) z.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        sg IN group_carrier(galois_group(k,l) h) /\
        (!e. P e IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e)) /\
        (!e. group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P(SUC e)) p =
             P e)
        ==> !e. group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                  (ec_map sg (P e))
                  (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P e)
                              z) IN
                ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e) /\
                group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                  (group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                    (ec_map sg (P(SUC e)))
                    (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                                (P(SUC e)) z)) p =
                group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                  (ec_map sg (P e))
                  (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P e)
                              z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `sg:B->B`;
                 `P:num->(B#B)option`] TOR_GALOIS_SEQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM] o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n. ec_tors (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) n subgroup_of
        ec_group(l,h a1,h a2,h a3,h a4,h a6)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abelian_group(ec_group(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. (P:num->(B#B)option) e IN
        group_carrier(ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) /\
        ec_map (sg:B->B) (P e) IN
        group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6))`
  MP_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC(SET_RULE `!s t (x:(B#B)option). s SUBSET t /\ x IN s
                           ==> x IN t`) THEN
    EXISTS_TAC
     `ec_tors (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP e)` THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM])] THEN
  X_GEN_TAC `e:num` THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_ZPOW THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_ZPOW; TMA_POW_ZPOW]]);;

(* ------------------------------------------------------------------------- *)
(* The generic form over (k,l) h: a subgroup L with p^e points of order      *)
(* dividing p^e for every e, stable under D, with sg R - psi(sg) R in L for  *)
(* sg in D and R in E[p^e], gives a line of Z_p^2 that ec_tate_rep sg        *)
(* stabilises, acting on the quotient as the integer psi(sg). The tree's     *)
(* TOR_TATE_LINE is the statement for psi = 1 (on a second set J).           *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_LINE_QUOTIENT = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q L D (psi:(B->B)->int).
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        L subgroup_of ec_group(l,h a1,h a2,h a3,h a4,h a6) /\
        (!e. FINITE(L INTER ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e)) /\
             CARD(L INTER ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e)) =
             p EXP e) /\
        D SUBSET group_carrier(galois_group(k,l) h) /\
        (!sg R. sg IN D /\ R IN L ==> ec_map sg R IN L) /\
        (!sg e R. sg IN D /\
                  R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) (p EXP e)
                  ==> group_mul (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                        (ec_map sg R)
                        (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) R
                                    (--(psi sg))) IN L)
        ==> ?M:(num->int->bool)^2^2.
              ring_matrix (padic_integer_ring p) M /\
              ring_unit (padic_integer_ring p)
                (ring_matrix_det (padic_integer_ring p) M) /\
              (!sg. sg IN D
                    ==> ring_matrix_vector_mul (padic_integer_ring p)
                          (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
                             sg)
                          (lambda i. M$i$1) IN
                        ring_vector_line (padic_integer_ring p)
                          (lambda i. M$i$1)) /\
              (!sg w. sg IN D /\ ring_vector (padic_integer_ring p) w
                      ==> ((lambda i. ring_sub (padic_integer_ring p)
                              (ring_matrix_vector_mul (padic_integer_ring p)
                                (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p
                                   (P,Q) sg)
                                w$i)
                              (ring_mul (padic_integer_ring p)
                                (ring_of_int (padic_integer_ring p) (psi sg))
                                (w$i))):(num->int->bool)^2) IN
                          ring_vector_line (padic_integer_ring p)
                            (lambda i. M$i$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
   ["k"; "l"; "mono"; "c1"; "c2"; "c3"; "c4"; "c6"; "disc"; "prime";
    "bases"; "sub"; "card"; "dsub"; "dst"; "quo"]
   (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`;
                 `L:(B#B)option->bool`] TOR_EC_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:num->(B#B)option` (CONJUNCTS_THEN2
    (LABEL_TAC "r") (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "scal")))) THEN
  SUBGOAL_THEN
   `(!e. (P:num->(B#B)option) e IN
         ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP e)) /\
    (!e. group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P(SUC e)) p =
         P e) /\
    (!e. (Q:num->(B#B)option) e IN
         ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP e)) /\
    (!e. group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (Q(SUC e)) p =
         Q e)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "bases" (MP_TAC o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
    REWRITE_TAC[ec_torsion_basis] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `p:num`;
                 `P:num->(B#B)option`; `Q:num->(B#B)option`;
                 `R:num->(B#B)option`] TOR_TATE_VECTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `w1 = \m. ring_coset integer_ring
              (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
              (&(FST(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                       (p EXP m) ((P:num->(B#B)option) m,
                                  (Q:num->(B#B)option) m)
                       ((R:num->(B#B)option) m))))` THEN
  ABBREV_TAC
   `w2 = \m. ring_coset integer_ring
              (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
              (&(SND(ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6)
                       (p EXP m) ((P:num->(B#B)option) m,
                                  (Q:num->(B#B)option) m)
                       ((R:num->(B#B)option) m))))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `w1:num->int->bool`;
                 `w2:num->int->bool`] TOR_UNIT_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int->bool` (X_CHOOSE_THEN
    `d:num->int->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `ring_mat2 (w1:num->int->bool) c w2 d` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MAT2]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_vector (padic_integer_ring p)
      ((lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
       :(num->int->bool)^2) /\
    ((lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
     :(num->int->bool)^2)$1 = w1 /\
    ((lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
     :(num->int->bool)^2)$2 = w2`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH;
             RING_MAT2_COMPONENT] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(sg:B->B) IN group_carrier(galois_group(k:A ring,l) h)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(sg:B->B) IN D` THEN USE_THEN "dsub" MP_TAC THEN
      SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p:num`; `sg:B->B`;
                   `R:num->(B#B)option`] TOR_GALOIS_SEQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "scal" (MP_TAC o BETA_RULE o
      SPEC `\e. ec_map (sg:B->B) ((R:num->(B#B)option) e)`) THEN
    ANTS_TAC THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "dst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `t:num->num`)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                   `Q:num->(B#B)option`; `sg:B->B`; `R:num->(B#B)option`;
                   `t:num->num`;
                   `(lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
                    :(num->int->bool)^2`] TOR_TATE_STABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`sg:B->B`; `x:(num->int->bool)^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(sg:B->B) IN group_carrier(galois_group(k:A ring,l) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:B->B) IN D` THEN USE_THEN "dsub" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `sg:B->B`;
                 `P:num->(B#B)option`; `--((psi:(B->B)->int) sg)`]
    ECS_GALOIS_SEQ_ZPOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `sg:B->B`;
                 `Q:num->(B#B)option`; `--((psi:(B->B)->int) sg)`]
    ECS_GALOIS_SEQ_ZPOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "scal" (MP_TAC o BETA_RULE o SPEC
   `\e. group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
          (ec_map (sg:B->B) ((P:num->(B#B)option) e))
          (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (P e)
                      (--(psi sg)))`) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN USE_THEN "quo" MATCH_MP_TAC THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `s:num->num`)] THEN
  USE_THEN "scal" (MP_TAC o BETA_RULE o SPEC
   `\e. group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
          (ec_map (sg:B->B) ((Q:num->(B#B)option) e))
          (group_zpow (ec_group(l,h a1,h a2,h a3,h a4,h a6)) (Q e)
                      (--(psi sg)))`) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[] THEN USE_THEN "quo" MATCH_MP_TAC THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `s':num->num`)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `sg:B->B`; `R:num->(B#B)option`;
                 `s:num->num`; `s':num->num`; `(psi:(B->B)->int) sg`;
                 `(lambda i. ring_mat2 (w1:num->int->bool) c w2 d$i$1)
                  :(num->int->bool)^2`] ECS_TATE_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The zero component at a multiplicative prime q as a filtration of the     *)
(* p-power torsion, for every prime p: a subgroup with p^e points of order   *)
(* dividing p^e, stable under the decomposition group, absorbing the         *)
(* inertia displacements. This is TOL_MULT of Elliptic/ecgalcond.ml (the     *)
(* case p = q) with its witness, and its proof.                              *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_FILTRATION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime q /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ prime p
        ==> {R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) R /\
                 ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
            subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) /\
            (!e. FINITE ({R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) R /\
                              ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
                         INTER
                         ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) (p EXP e)) /\
                 CARD ({R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) R /\
                            ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
                       INTER
                       ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) (p EXP e)) = p EXP e) /\
            (!sg R. sg IN group_carrier
                          (decomposition_group
                            (subfield_generated k {},k) I m) /\
                    R IN {R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) R /\
                              ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}
                    ==> ec_map sg R IN
                        {R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) R /\
                             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}) /\
            (!sg e R. sg IN group_carrier
                            (inertia_group
                              (subfield_generated k {},k) I
                              (subring_generated k v) m) /\
                      R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) (p EXP e)
                      ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                            (ec_map sg R)
                            (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) R) IN
                          {R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6) R /\
                               ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                                 R})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) R /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)} =
      {R | R IN group_carrier
                 (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)) /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`] MRE_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; th]) THEN
      REWRITE_TAC[IN];
      MATCH_MP_TAC VCO_ZERO_SUBGROUP THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `e:num` THEN
    SUBGOAL_THEN
     `{R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) R /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}
      INTER
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e) =
      {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) (p EXP e) /\
           ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; ec_tors] THEN
      SMT_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `p:num`; `e:num`; `v:A->bool`;
                     `m:A->bool`]
        EC_ZERO_COMPONENT_POWER_TORSION_CARD_EVERY) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `R:(A#A)option`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `sg:A->A`]
      ZCA_DECOMPOSITION_V) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC TOL_CURVE_MAP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC EC_ZERO_COMPONENT_DECOMPOSITION THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `e:num`; `R:(A#A)option`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(R:(A#A)option) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`;
                   `sg:A->A`] ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `sg:A->A`; `p EXP e`; `R:(A#A)option`]
      ORF_GALOIS_DISPLACEMENT_TORS) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_INERTIA_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The line of T_p(E) at a place over a multiplicative prime q, for every    *)
(* prime p: the sign character psi of the place, a matrix M of unit          *)
(* determinant whose first column spans a line stable under the              *)
(* decomposition group, with quotient character psi and line character x,    *)
(* where x is congruent to c psi(sg) modulo p^n when sg raises the p^n-th    *)
(* roots of unity to the power c.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_LINE_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q p P Q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime q /\
        (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ prime p /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> ?(psi:(A->A)->int) (M:(num->int->bool)^2^2).
              (!sg. sg IN group_carrier
                          (decomposition_group(subfield_generated k {},
                                               k) I m)
                    ==> psi sg = &1 \/ psi sg = -- &1) /\
              (!sg t. sg IN group_carrier
                            (decomposition_group(subfield_generated k
                                                  {},k) I m) /\
                      t IN group_carrier
                            (decomposition_group(subfield_generated k
                                                  {},k) I m)
                      ==> psi(sg o t) = psi sg * psi t) /\
              (!sg. sg IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m)
                    ==> psi sg = &1) /\
              (!sg R.
                  sg IN group_carrier
                         (decomposition_group(subfield_generated k {},
                                              k) I m) /\
                  ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) R
                  ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                       (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                         (ec_map sg R)
                         (if psi sg = &1
                          then ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6) R
                          else R))) /\
              ring_matrix (padic_integer_ring p) M /\
              ring_unit (padic_integer_ring p)
                (ring_matrix_det (padic_integer_ring p) M) /\
              (!sg. sg IN group_carrier
                          (decomposition_group(subfield_generated k {},
                                               k) I m)
                    ==> ring_matrix_vector_mul (padic_integer_ring p)
                          (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) p (P,Q) sg)
                          (lambda i. M$i$1) IN
                        ring_vector_line (padic_integer_ring p)
                          (lambda i. M$i$1)) /\
              (!sg w. sg IN group_carrier
                            (decomposition_group(subfield_generated k {},
                                                 k) I m) /\
                      ring_vector (padic_integer_ring p) w
                      ==> ((lambda i. ring_sub (padic_integer_ring p)
                              (ring_matrix_vector_mul (padic_integer_ring p)
                                (ec_tate_rep
                                  (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p (P,Q) sg)
                                w$i)
                              (ring_mul (padic_integer_ring p)
                                (ring_of_int (padic_integer_ring p) (psi sg))
                                (w$i))):(num->int->bool)^2) IN
                          ring_vector_line (padic_integer_ring p)
                            (lambda i. M$i$1)) /\
              (!sg. sg IN group_carrier
                          (decomposition_group(subfield_generated k {},
                                               k) I m)
                    ==> ?x. x IN ring_carrier (padic_integer_ring p) /\
                            ring_matrix_vector_mul (padic_integer_ring p)
                              (ec_tate_rep
                                (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6) p (P,Q) sg)
                              (lambda i. M$i$1) =
                            (lambda i. ring_mul (padic_integer_ring p) x
                                         (M$i$1)) /\
                            (!n c. (!y. y IN ring_carrier k /\
                                        ring_pow k y (p EXP n) = ring_1 k
                                        ==> sg y = ring_pow k y c)
                                   ==> ring_sub (padic_integer_ring p) x
                                         (ring_mul (padic_integer_ring p)
                                           (ring_of_num (padic_integer_ring p)
                                              c)
                                           (ring_of_int (padic_integer_ring p)
                                              (psi sg))) IN
                                       ideal_generated (padic_integer_ring p)
                                         {ring_of_num (padic_integer_ring p)
                                            (p EXP n)}))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_DECOMPOSITION_SIGN_CHARACTER_POINTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(A->A)->int` (CONJUNCTS_THEN2
   (LABEL_TAC "pm") (CONJUNCTS_THEN2 (LABEL_TAC "mult") (CONJUNCTS_THEN2
     (LABEL_TAC "iner") (LABEL_TAC "sign"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_ZERO_COMPONENT_FILTRATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
               (decomposition_group(subfield_generated k {},k) I m)
         ==> (sg:A->A) IN group_carrier
                           (galois_group(subfield_generated k {},k) I)`
  (LABEL_TAC "gal") THENL
   [SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:num->(A#A)option`; `Q:num->(A#A)option`;
    `{R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) R /\
          ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}`;
    `group_carrier(decomposition_group(subfield_generated k {},k) I
                     (m:A->bool))`;
    `psi:(A->A)->int`] EC_TATE_REP_LINE_QUOTIENT) THEN
  REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `e:num`; `R:(A#A)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `sg:A->A`] ORG_QBAR_GALOIS_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "gal" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`p EXP e`; `R:(A#A)option`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R /\
      ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)
               (ec_map (sg:A->A) R)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `ec_map (sg:A->A) R IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
      UNDISCH_TAC
       `(R:(A#A)option) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "pm" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "sign" (MP_TAC o SPECL [`sg:A->A`; `R:(A#A)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6)`;
      `ec_map (sg:A->A) R`; `R:(A#A)option`; `(psi:(A->A)->int) sg`]
     ECS_SIGN_ZPOW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:(num->int->bool)^2^2` (CONJUNCTS_THEN2
   ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "stab") (LABEL_TAC "quot"))))) THEN
  MAP_EVERY EXISTS_TAC [`psi:(A->A)->int`; `M:(num->int->bool)^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
  USE_THEN "gal" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "stab" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_RING_VECTOR_LINE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->int->bool` (CONJUNCTS_THEN2
    ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `ring_matrix_vector_mul (padic_integer_ring p)
        (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p (P,Q) (sg:A->A))
        (lambda i. (M:(num->int->bool)^2^2)$i$1) =
      (lambda i. ring_mul (padic_integer_ring p) x (M$i$1))`
    ASSUME_TAC THENL
     [SUBST1_TAC th THEN SIMP_TAC[CART_EQ; LAMBDA_BETA]; ALL_TAC]) THEN
  EXISTS_TAC `x:num->int->bool` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC ECS_UNIT_SQUARE_IDEAL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_OF_INT; RING_OF_NUM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_1] THEN
    AP_TERM_TAC THEN
    USE_THEN "pm" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `M:(num->int->bool)^2^2`;
    `ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) p (P,Q) (sg:A->A)`;
    `x:num->int->bool`;
    `ring_of_int (padic_integer_ring p) ((psi:(A->A)->int) sg)`]
   RING_MATRIX_DET_2_EIGEN_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
        `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
        `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
        `P:num->(A#A)option`; `Q:num->(A#A)option`; `sg:A->A`]
       TRA_EC_TATE_REP_MATRIX) THEN
      ASM_REWRITE_TAC[I_THM];
      X_GEN_TAC `w:(num->int->bool)^2` THEN DISCH_TAC THEN
      USE_THEN "quot" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:num->(A#A)option`; `Q:num->(A#A)option`]
   EC_TATE_REP_DET_CYCLOTOMIC) THEN
  ASM_REWRITE_TAC[I_THM; galois_rep_det_cyclotomic] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* T_p(E) is strictly ordinary at a multiplicative prime p.                  *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_STRICT_ORDINARY_AT_EVERY = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> galois_rep_strict_ordinary_at (subfield_generated k {},k) I
             (padic_integer_ring p)
             (ideal_generated (padic_integer_ring p)
                {padic_integer_map p (&p)})
             (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p (P,Q)) p`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_strict_ordinary_at] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
      `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
      `P:num->(A#A)option`; `Q:num->(A#A)option`]
     EC_TATE_REP_DET_CYCLOTOMIC) THEN
    ASM_REWRITE_TAC[I_THM; galois_rep_det_cyclotomic] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    TOL_DECOMPOSITION_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`; `v:A->bool`; `m:A->bool`]
    EC_TATE_REP_LINE_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:(A->A)->int` (X_CHOOSE_THEN
   `M:(num->int->bool)^2^2`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "iner") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "stab") (CONJUNCTS_THEN2
        (LABEL_TAC "quot") (LABEL_TAC "eig"))))))))))) THEN
  EXISTS_TAC `M:(num->int->bool)^2^2` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`sg:A->A`; `x:(num->int->bool)^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `sg:A->A`] ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "quot" (MP_TAC o SPECL [`sg:A->A`; `x:(num->int->bool)^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "iner" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_vector]) THEN
    ASM_SIMP_TAC[RING_OF_INT_1; RING_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
  USE_THEN "eig" (MP_TAC o SPEC `sg:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->int->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`x:num->int->bool`;
    `ring_of_int (padic_integer_ring p) ((psi:(A->A)->int) sg)`] THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  X_GEN_TAC `w:(num->int->bool)^2` THEN DISCH_TAC THEN
  USE_THEN "quot" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The strict ordinary condition after base change along f : Z_p -> O: the   *)
(* proof of EC_TATE_REP_ORDINARY_CONDITION (Elliptic/ecgalcond.ml) with the  *)
(* strict base change of FLT/galrepcond.ml.                                  *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_STRICT_ORDINARY_CONDITION_EVERY = prove
 (`!(k:A ring) (O:C ring) jO f A1 A2 A3 A4 A6 p P Q Sp.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        ring_homomorphism(padic_integer_ring p,O) f /\
        IMAGE f (ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}) SUBSET jO /\
        p IN Sp /\
        (!q. prime q /\ ~(q IN Sp)
             ==> ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))
        ==> galois_rep_strict_ordinary_condition
             (subfield_generated k {},k) I O jO
             (\sg. ring_matrix_map f
                    (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p (P,Q) sg))
             p Sp`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_CONDITION_BASE_CHANGE THEN
  MAP_EVERY EXISTS_TAC
   [`padic_integer_ring p`;
    `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_REWRITE_TAC[galois_rep_strict_ordinary_condition] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:num->(A#A)option`;
                   `Q:num->(A#A)option`] EC_TATE_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[I_THM];
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:num->(A#A)option`;
                   `Q:num->(A#A)option`] EC_TATE_REP_DET_CYCLOTOMIC) THEN
    ASM_REWRITE_TAC[I_THM];
    MATCH_MP_TAC EC_TATE_REP_STRICT_ORDINARY_AT_EVERY THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EC_TATE_REP_UNRAMIFIED THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[]]);;

let EC_TATE_REP_STRICT_ORDINARY_CONDITION = prove
 (`!(k:A ring) (O:C ring) jO f A1 A2 A3 A4 A6 p P Q Sp.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        ring_homomorphism(padic_integer_ring p,O) f /\
        IMAGE f (ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}) SUBSET jO /\
        p IN Sp /\
        (!q. prime q /\ ~(q IN Sp)
             ==> ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)))
        ==> galois_rep_strict_ordinary_condition
             (subfield_generated k {},k) I O jO
             (\sg. ring_matrix_map f
                    (ec_tate_rep (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) p (P,Q) sg))
             p Sp`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EC_TATE_REP_STRICT_ORDINARY_CONDITION_EVERY THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ml_p_ectate_iface;;
type_invention_error := ml_p_ectate_tie;;
