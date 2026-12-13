(* ========================================================================= *)
(* Automorphisms of a Weierstrass curve as its stabilizer in the variable    *)
(* changes.                                                                  *)
(*                                                                           *)
(* A curve is (f,a1,a2,a3,a4,a6) with the a_i in ring_carrier f; a variable  *)
(* change C is (u,r,s,t) IN ec_covs f; the action of C on a curve W is       *)
(* ec_cov W C (Elliptic/ecmorph.ml); the stabilizer of E is ec_aut E         *)
(* (EC_AUT_GROUP_STABILIZER); j, c4, c6 are ec_jinv, ec_c4, ec_c6; elliptic  *)
(* over a field is ~(ec_disc E = ring_0 f); the short normal form (a1 = a2   *)
(* = a3 = 0) and a4 = 0 or a6 = 0 are substituted; n <> 0 in f is            *)
(* ~(ring_of_num f n = ring_0 f); the action of C on points is ec_cov_point  *)
(* f C; -P is group_inv (ec_group E) P on ec_points E (the nonsingular       *)
(* points). Over a ring the hypothesis that u is a unit is dropped: u^3 = 1  *)
(* or u^2 = -1 makes u a unit.                                               *)
(*                                                                           *)
(* EC_AUT_CARD_J1728 and EC_AUT_CARD_J0, after EC_AUT_CARD_LE, give the    *)
(* number of automorphisms as the number of 4th roots of unity (j = 1728)  *)
(* and of 6th roots of unity (j = 0) when 2 <> 0 and 3 <> 0; the n-th      *)
(* roots of unity are {u | u IN ring_carrier f /\ ring_pow f u n = ring_1  *)
(* f}, with FINITE stated for both sides.                                  *)
(*                                                                           *)
(* After EC_AUT_CARD_J0, two j = 0 orbit identities on y^2 = x^3 + a6, with  *)
(* + and - as group_mul and group_inv (ec_group E) and the points in         *)
(* ec_points E: (x,y) + (w x,y) = -(w^2 x,y) when w^3 = 1, w <> 1 and x <> 0 *)
(* (EC_A6_MODEL_ORBIT_ADD_EQ_NEG), and (0,y) + (0,y) = -(0,y) when 2 <> 0    *)
(* and y <> 0 (EC_A6_MODEL_ZERO_DOUBLE_EQ_NEG).                              *)
(*                                                                           *)
(* After these, the j = 0 automorphisms in characteristic 3 on y^2 = x^3 - x *)
(* (the curve as a variable E with its equation): the points (x,y), (x +     *)
(* 1,y), (x - 1,y) lie on the line Y = y (EC_CHAR3_0_SHIFT_ADD_EQ_NEG), and  *)
(* with i^2 = -1 the changes alpha = (i,0,0,0) and beta = (1,1,0,0) act as   *)
(* group homomorphisms with alpha^2 = -1, beta^2 + beta + 1 = 0 and alpha    *)
(* beta = beta^2 alpha, every automorphism acts as plus or minus one of the  *)
(* six words I, alpha, beta, beta^2, alpha beta, alpha beta^2, and each word *)
(* comes from an automorphism (EC_AUT_CHAR3_0_WORDS).                        *)
(*                                                                           *)
(* In the char-2 j = 0 section after EC_AUT_CHAR2_0_CARD_LE, the statement   *)
(* on y^2 + y = x^3 over an algebraically closed field of characteristic 2   *)
(* (EC_AUT_CHAR2_0_MAPS): with w^3 = 1 and w <> 1 the changes (w,0,0,0) and  *)
(* (1,1,1,w) act as group homomorphisms sg(x,y) = (w x,y) and io(x,y) = (x + *)
(* 1,y + x + 1 + w) with sg^2 + sg + 1 = 0 and io^2 = -1                     *)
(* (EC_AUT_CHAR2_0_POINT_MAPS), their powers act by iteration                *)
(* (EC_COV_POINT_POW, over any field), and when ~(ring_char f divides n)     *)
(* each moves some point of each prime order p dividing n off its cyclic     *)
(* subgroup (EC_AUT_CHAR2_0_NONSCALAR).                                      *)
(*                                                                           *)
(* Char 2 torsion bases (EC_AUT_CHAR2_0_TORSION_BASES, a helper step): on    *)
(* y^2 + y = x^3 with ~(ring_char f divides M), E[M] has a basis (P,Q) with  *)
(* sg P = Q and sg Q = -P - Q, and one with io P = Q and io Q = -P.          *)
(*                                                                           *)
(* After EC_AUT_CARD_J1728, with Elliptic/ecgalrep.ml, FLT/ecdivmul.ml,      *)
(* FLT/ectorscoords.ml and FLT/ecdivdeg.ml loaded: a scalar automorphism     *)
(* (u,0,0,0) of a short model with u^2 <> 1 moves some point of each prime   *)
(* order p <> char off its cyclic subgroup (EC_AUT_SHORT_NONSCALAR, the      *)
(* helper of EC_J1728_TORSION_BASIS_ORDER_FOUR and                           *)
(* EC_J0_TORSION_BASIS_ORDER_THREE), and EC_J1728_TORSION_BASIS_ORDER_FOUR:  *)
(* over an algebraically closed field with ~(ring_char f divides n) a curve  *)
(* with j = 1728 has an automorphism (u,r,s,t) and a basis (P,Q) of E[n]     *)
(* with P -> Q -> -P.                                                        *)
(*                                                                           *)
(* At the end of the j = 0 section, after EC_AUT_CHAR3_0_WORDS,              *)
(* EC_J0_TORSION_BASIS_ORDER_THREE: over an algebraically closed field with  *)
(* ~(ring_char f divides n) a curve with j = 0 has an automorphism (u,r,s,t) *)
(* and a basis (P,Q) of E[n] with P -> Q -> -P - Q.                          *)
(*                                                                           *)
(* Before EC_COV_POINT_POW, the point action of a product of variable        *)
(* changes (EC_COV_POINT_MUL) and of the conjugate of an automorphism by a   *)
(* variable change (EC_AUT_CONJ_COV_POINT); at the end of the char-2 j = 0   *)
(* section, after EC_AUT_CHAR2_0_TORSION_BASES, the abelian group lemma for  *)
(* the char 2 quaternionic words (ABELIAN_GROUP_QUATERNIONIC_CHAR2_WORDS)    *)
(* and EC_AUT_CHAR2_0_WORDS: over a field of char 2 with w^2 + w + 1 = 0,    *)
(* the curve y^2 + y = x^3 has group endomorphisms sigma, i, j given by the  *)
(* variable changes (w,0,0,0), (1,1,1,w) and (1,w,w^2,w), with sigma^3 = 1,  *)
(* i^2 = j^2 = -1, ij = -ji, sigma i = j sigma and sigma j = j i sigma;      *)
(* every automorphism acts on points as one of 12 words in sigma, i, j or    *)
(* its negative, and each word is induced by an automorphism.                *)
(*                                                                           *)
(* At the end of the char-2 j = 0 section, after EC_AUT_CHAR2_0_WORDS,       *)
(* EC_AUT_CHAR2_JINV_0_TRACE: over an algebraically closed field of char 2,  *)
(* every automorphism g of an elliptic curve E with j-invariant 0 acts on    *)
(* points as a map phi with phi(phi P) - n phi P + P = 0 for all points P,   *)
(* for an integer n in {-2,-1,0,1,2}, and phi = id if n = 2, phi = -id if n  *)
(* = -2.                                                                     *)
(*                                                                           *)
(* Before EC_AUT_CHAR2_JINV_0_TRACE, its two helpers as the top-level        *)
(* GROUP_TRACE_RELATION_PULLBACK and GROUP_TRACE_RELATION_INV; after it,     *)
(* EC_AUT_JINV_1728_TRACE and EC_AUT_JINV_0_TRACE: over an algebraically     *)
(* closed field with 2 != 0 and 3 != 0, every automorphism g of an elliptic  *)
(* curve E with j-invariant 1728 (resp. 0) acts on points as a map phi with  *)
(* phi(phi P) - n phi P + P = 0 for all points P, for an integer n in        *)
(* {-2,-1,0,1,2}, and phi = id if n = 2, phi = -id if n = -2.                *)
(* EC_AUT_JINV_0_TRACE stands later, after EC_A6_MODEL_ZERO_DOUBLE_EQ_NEG,   *)
(* which its proof uses (with EC_A6_MODEL_ORBIT_ADD_EQ_NEG).                 *)
(*                                                                           *)
(* After EC_COV_POINT_NEG_ONE, EC_COV_POINT_ONE: the identity variable       *)
(* change acts on points as the identity; after EC_AUT_JINV_0_TRACE,         *)
(* EC_AUT_HAS_SIZE_2_TRACE: over any field, every automorphism g of an       *)
(* elliptic curve E with exactly two automorphisms acts on points as a map   *)
(* phi with phi(phi P) - n phi P + P = 0 for all points P, for n = 2 (phi =  *)
(* id) or n = -2 (phi = -id).                                                *)
(*                                                                           *)
(* After ABELIAN_GROUP_QUATERNIONIC_CHAR2_WORDS, the dicyclic analog         *)
(* ABELIAN_GROUP_DICYCLIC_CHAR3_WORDS: for endomorphisms alpha, beta of an   *)
(* abelian group with alpha^2 = -1, beta^2 + beta + 1 = 0 and alpha beta =   *)
(* beta^2 alpha, each of the 6 words m in alpha, beta has m(m x) - t m x + x *)
(* = 0 for some t in {-1,0,1,2}, and m = id if t = 2; after                  *)
(* EC_AUT_CHAR3_0_WORDS, EC_AUT_CHAR3_JINV_0_TRACE: over an algebraically    *)
(* closed field of characteristic 3, every automorphism g of an elliptic     *)
(* curve E with j-invariant 0 acts on points as a map phi with phi(phi P) -  *)
(* n phi P + P = 0 for all points P, for an integer n in {-2,-1,0,1,2}, and  *)
(* phi = id if n = 2, phi = -id if n = -2.                                   *)
(*                                                                           *)
(* After GROUP_TRACE_RELATION_INV, GROUP_TRACE_RELATION_EIGENVALUE: if an    *)
(* endomorphism m of a group G has m(m x) - t m x + x = 0 for all x and m P  *)
(* = c P, then (c^2 - t c + 1) P = 0; after EC_AUT_CHAR3_JINV_0_TRACE,       *)
(* EC_AUT_TRACE: over an algebraically closed field, every automorphism g of *)
(* an elliptic curve E acts on points as a map phi with phi(phi P) - n phi P *)
(* + P = 0 for all points P, for an integer n in {-2,-1,0,1,2}, and phi = id *)
(* if n = 2, phi = -id if n = -2; and EC_AUT_TRACE_EIGENVALUE: if moreover P *)
(* has order M and phi P = lam P, then lam^2 - t lam + 1 == 0 (mod M) for    *)
(* some t in {-2,...,2}, with lam == 1 (mod M) if t = 2 and lam == -1 (mod   *)
(* M) if t = -2. EC_AUT_TRACE_EIGENVALUE_FIELD: the same over any field      *)
(* (base change to an algebraic closure); with INT_CONG_TRACE_ROOT_MOD12     *)
(* (x^2 - t x + 1, t in {-1,0,1}, has no root mod a prime l = 11 (mod 12))   *)
(* this gives EC_AUT_COV_POINT_EQ_OR_NEG_MOD12: over any field, if g P = n P *)
(* with l P = 0, then g P = +/-P.                                            *)
(*                                                                           *)
(* After EC_AUT_CARD_LE, EC_AUT_CARD_DIVIDES_EXTENSION (the order of the     *)
(* automorphism group divides that of the base change along a field          *)
(* monomorphism), EC_AUT_CARD_DIVIDES: if 6 <> 0, the order of Aut E divides *)
(* 4 if j = 1728 and 6 if j = 0; the orbit-stabilizer helper                 *)
(* EC_AUT_POINTSET_ORBIT_CARD for the action of Aut E on sets of points;     *)
(* EC_AUT_SUBGROUP_ORBIT_CARD_DIVIDES: for a finite subgroup H, twice the    *)
(* number of subgroups K with CARD K = CARD H that some automorphism maps    *)
(* into H divides the order of Aut E; and EC_AUT_TORS_PAIR_ORBIT_CARD: for a *)
(* point p of order >= 4, twice the number of pairs {q, -q} that some        *)
(* automorphism maps into {p, -p} is the order of Aut E.                     *)
(*                                                                           *)
(* After EC_AUT_CHAR2_0_CARD_LE, EC_AUT_CHAR2_0_CARD (j = 0 in               *)
(* characteristic 2 over an algebraically closed field: exactly 24           *)
(* automorphisms); before EC_COV_EQ_OF_POINT_MAPS_EQ,                        *)
(* EC_COV_OF_COORDINATE_RING_HOM (a ring homomorphism of coordinate rings    *)
(* that fixes the constants and is triangular on X and Y comes from a        *)
(* variable change (u,r,s0,t) with u^2 = v1, u^3 = v2); after                *)
(* EC_AUT_CHAR3_0_CARD_LE, EC_AUT_CHAR3_0_CARD (j = 0 in characteristic 3:   *)
(* exactly 12 automorphisms).                                                *)
(*                                                                           *)
(* After EC_AUT_CARD_J0, the definition ec_jwidth (3 at j = 0, 2 at j =      *)
(* 1728, else 1) and EC_AUT_CARD_JWIDTH: over an algebraically closed field  *)
(* of characteristic not 2 or 3, an elliptic curve E has finitely many       *)
(* automorphisms, 2 * ec_jwidth f (ec_jinv E) of them.                       *)
(*                                                                           *)
(* After the definition ec_jwidth, its basic laws: the width ec_jwidth is 3  *)
(* at j = 0 (EC_JWIDTH_ZERO); the width ec_jwidth is 2 at j = 1728 when 1728 *)
(* is not 0 (EC_JWIDTH_1728); the width ec_jwidth is 1 away from j = 0 and j *)
(* = 1728 (EC_JWIDTH_GENERIC); the width ec_jwidth is positive               *)
(* (EC_JWIDTH_POS); the width ec_jwidth is 1, 2 or 3 (EC_JWIDTH_CASES); the  *)
(* width ec_jwidth divides 6 (EC_JWIDTH_DIVIDES_6); a ring homomorphism h    *)
(* between fields f and g preserves the width: ec_jwidth g (h j) = ec_jwidth *)
(* f j (EC_JWIDTH_RING_HOMOMORPHISM).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 67 theorems of this file are kept.  *)

needs "Elliptic/ecjinv.ml";;
needs "Elliptic/ecgalrep.ml";;
needs "FLT/ecdivmul.ml";;
needs "FLT/ectorscoords.ml";;
needs "FLT/ecdivdeg.ml";;

(* ------------------------------------------------------------------------- *)
(* Variable changes that fix a curve: the change by -1, and the scalings by  *)
(* u with u^3 = 1 or u^2 = -1 (over any ring).                               *)
(* ------------------------------------------------------------------------- *)

let EC_COV_NEG_ONE_EQ_SELF = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_cov(f,a1,a2,a3,a4,a6)
              (ring_neg f (ring_1 f),ring_0 f,ring_neg f a1,ring_neg f a3) =
            (f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv f (ring_neg f (ring_1 f)) = ring_neg f (ring_1 f):A`
   (fun th -> REWRITE_TAC[ec_cov; ring_div; PAIR_EQ] THEN
              SIMP_TAC[RING_INV_POW; RING_NEG; RING_1] THEN
              REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN SIMP_TAC[RING_NEG; RING_1] THEN
    RING_TAC;
    REPEAT CONJ_TAC THEN RING_TAC]);;

let EC_COV_SCALAR_CUBE_EQ_SELF = prove
 (`!f u a6:A.
        u IN ring_carrier f /\ ring_pow f u 3 = ring_1 f /\ a6 IN ring_carrier f
        ==> ec_cov(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6)
              (u,ring_0 f,ring_0 f,ring_0 f) =
            (f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv f u = ring_pow f u 2:A`
   (fun th -> REWRITE_TAC[ec_cov; ring_div; PAIR_EQ] THEN
              SIMP_TAC[RING_INV_POW; ASSUME `(u:A) IN ring_carrier f`] THEN
              REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW] THEN
    RING_TAC;
    REPEAT CONJ_TAC THEN RING_TAC]);;

let EC_COV_SCALAR_SQ_NEG_EQ_SELF = prove
 (`!f u a4:A.
        u IN ring_carrier f /\ ring_pow f u 2 = ring_neg f (ring_1 f) /\
        a4 IN ring_carrier f
        ==> ec_cov(f,ring_0 f,ring_0 f,ring_0 f,a4,ring_0 f)
              (u,ring_0 f,ring_0 f,ring_0 f) =
            (f,ring_0 f,ring_0 f,ring_0 f,a4,ring_0 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv f u = ring_neg f u:A`
   (fun th -> REWRITE_TAC[ec_cov; ring_div; PAIR_EQ] THEN
              SIMP_TAC[RING_INV_POW; ASSUME `(u:A) IN ring_carrier f`] THEN
              REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_NEG] THEN
    RING_TAC;
    REPEAT CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The variable change by -1 acts on the points as the group negation.       *)
(* ------------------------------------------------------------------------- *)

let EC_COV_POINT_NEG_ONE = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        p IN ec_points(f,a1,a2,a3,a4,a6)
        ==> ec_cov_point f
              (ring_neg f (ring_1 f),ring_0 f,ring_neg f a1,ring_neg f a3) p =
            group_inv(ec_group(f,a1,a2,a3,a4,a6)) p`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL [ALL_TAC; MAP_EVERY X_GEN_TAC [`x:A`; `y:A`]] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[EC_GROUP; ec_cov_point; ec_neg] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SOME(x:A,y:A) IN ec_points(f,a1,a2,a3,a4,a6)` THEN
    SIMP_TAC[IN; ec_points; ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f (ring_neg f (ring_1 f)) = ring_neg f (ring_1 f):A`
   (fun th -> REWRITE_TAC[ring_div] THEN
              SIMP_TAC[RING_INV_POW; RING_NEG; RING_1] THEN
              REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN SIMP_TAC[RING_NEG; RING_1] THEN
    RING_TAC;
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN RING_TAC]);;

let EC_COV_POINT_ONE = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        p IN ec_points(f,a1,a2,a3,a4,a6)
        ==> ec_cov_point f (ring_1 f,ring_0 f,ring_0 f,ring_0 f) p = p`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_cov_point]; MAP_EVERY X_GEN_TAC [`x:A`; `y:A`]] THEN
  STRIP_TAC THEN REWRITE_TAC[ec_cov_point] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SOME(x:A,y:A) IN ec_points(f,a1,a2,a3,a4,a6)` THEN
    SIMP_TAC[IN; ec_points; ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f (ring_1 f) = ring_1 f:A`
   (fun th -> REWRITE_TAC[ring_div] THEN
              SIMP_TAC[RING_INV_POW; RING_1] THEN
              REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN SIMP_TAC[RING_1] THEN RING_TAC;
    REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Only the automorphisms +1 and -1: curves with c4 and c6 nonzero, and      *)
(* curves with j <> 0 in characteristic 2 or 3.                              *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_CHAR23_CARD = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ (ring_char f = 2 \/ ring_char f = 3) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_AUT_GENERIC_CARD THEN
  ASM_SIMP_TAC[EC_CHAR23_1728]);;

(* ------------------------------------------------------------------------- *)
(* Bounds on CARD(ec_aut E) over any field: the <= analogs of                *)
(* HAS_SIZE_PRODUCT_DEPENDENT, HAS_SIZE_TRIPLE_DEPENDENT and of the HAS_SIZE *)
(* family of Elliptic/ecjinv.ml (EC_AUT_CHAR2_0_HAS_SIZE,                    *)
(* EC_AUT_CHAR3_0_HAS_SIZE, EC_AUT_SHORT_HAS_SIZE, EC_AUT_CARD).             *)
(* ------------------------------------------------------------------------- *)

let CARD_TRIPLE_DEPENDENT_LE = prove
 (`!s:A->bool t:A->B->bool w:A->B->C->bool m n k.
        FINITE s /\ CARD s <= m /\
        (!x. x IN s ==> FINITE(t x) /\ CARD(t x) <= n) /\
        (!x y. x IN s /\ y IN t x ==> FINITE(w x y) /\ CARD(w x y) <= k)
        ==> FINITE {(x,y,z) | x IN s /\ y IN t x /\ z IN w x y} /\
            CARD {(x,y,z) | x IN s /\ y IN t x /\ z IN w x y} <= m * n * k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{(x,y,z) | x IN s /\ y IN t x /\ z IN w x y} =
    {(x:A,p:B#C) | x IN s /\ p IN {(y,z) | y IN t x /\ z IN w x y}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
    REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MAP_EVERY EXISTS_TAC [`x:A`; `(y:B,z:C)`] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`y:B`; `z:C`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_pair(lhs(concl th)) &&
        is_var(rhs(concl th)))) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `y:B`; `z:C`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_PRODUCT_DEPENDENT_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC CARD_PRODUCT_DEPENDENT_LE THEN ASM_SIMP_TAC[]);;

let EC_AUT_CHAR2_0_CARD_LE = prove
 (`!f b3 b4 b6:A.
        field f /\ ring_char f = 2 /\
        b3 IN ring_carrier f /\ b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(b3 = ring_0 f)
        ==> FINITE(ec_aut(f,ring_0 f,ring_0 f,b3,b4,b6)) /\
            CARD(ec_aut(f,ring_0 f,ring_0 f,b3,b4,b6)) <= 24`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EC_AUT_CHAR2_0] THEN
  MATCH_MP_TAC(MESON[FINITE_IMAGE; CARD_IMAGE_LE; LE_TRANS]
   `!h:B->C s n. FINITE s /\ CARD s <= n
                 ==> FINITE(IMAGE h s) /\ CARD(IMAGE h s) <= n`) THEN
  MP_TAC(ISPECL
   [`{u | u IN ring_carrier f /\ ring_pow f u 3 = ring_1 f:A}`;
    `\u. {s | s IN ring_carrier f /\
              ring_add f (ring_pow f s 4) (ring_mul f b3 s) =
              ring_mul f (ring_add f (ring_1 f) u) b4:A}`;
    `\u:A s. {t | t IN ring_carrier f /\
                  ring_add f (ring_pow f t 2) (ring_mul f b3 t) =
                  ring_add f (ring_mul f (ring_pow f s 2) b4)
                             (ring_pow f s 6):A}`;
    `3:num`; `4:num`; `2:num`] CARD_TRIPLE_DEPENDENT_LE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(TAUT `(a /\ b) /\ c /\ d ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `3:num`; `ring_0 f:A`; `ring_1 f:A`]
        FIELD_XPOW_LIN_ROOTS_LE) THEN
      ASM_REWRITE_TAC[RING_0; RING_1; RING_XPOW_LIN_0; ARITH_EQ];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `v:A` THEN STRIP_TAC THEN
      MATCH_MP_TAC FIELD_XPOW_LIN_ROOTS_LE THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1; ARITH_EQ];
      MAP_EVERY X_GEN_TAC [`v:A`; `w:A`] THEN STRIP_TAC THEN
      MATCH_MP_TAC FIELD_XPOW_LIN_ROOTS_LE THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_POW; ARITH_EQ]];
    MATCH_MP_TAC(MESON[]
     `!s t:B->bool n. s = t ==> FINITE s /\ CARD s <= n
                                ==> FINITE t /\ CARD t <= n`) THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
    MESON_TAC[]]);;

let EC_AUT_CHAR2_0_CARD = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\ ring_char f = 2 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) = 24`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL EC_AUT_CARD) THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let EC_COV_POINT_MUL = prove
 (`!f a1 a2 a3 a4 a6 g h (P:(A#A)option).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ec_covs f /\ h IN ec_covs f /\
        P IN ec_points(f,a1,a2,a3,a4,a6)
        ==> ec_cov_point f (ec_cov_mul f g h) P =
            ec_cov_point f h (ec_cov_point f g P)`,
  let lemma1 = prove
   (`!f u1 r1 s1 t1 u2 r2 s2 t2 x y:A.
        field f /\
        u1 IN ring_carrier f /\ ~(u1 = ring_0 f) /\
        r1 IN ring_carrier f /\ s1 IN ring_carrier f /\
        t1 IN ring_carrier f /\
        u2 IN ring_carrier f /\ ~(u2 = ring_0 f) /\
        r2 IN ring_carrier f /\ s2 IN ring_carrier f /\
        t2 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (ec_cov_mul f (u1,r1,s1,t1) (u2,r2,s2,t2))
             (SOME(x,y)) =
            ec_cov_point f (u2,r2,s2,t2)
             (ec_cov_point f (u1,r1,s1,t1) (SOME(x,y)))`,
    REWRITE_TAC[ec_cov_mul; ec_cov_point; option_INJ; PAIR_EQ] THEN
    FIELD_TAC) in
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS] THEN
  MAP_EVERY X_GEN_TAC
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `u1:A`; `r1:A`; `s1:A`; `t1:A`; `u2:A`; `r2:A`; `s2:A`; `t2:A`] THEN
  MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_cov_mul; ec_cov_point];
    REWRITE_TAC[IN; ec_points; ec_curve] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC[IN]]);;

let EC_AUT_CONJ_COV_POINT = prove
 (`!f a1 a2 a3 a4 a6 (c:A#A#A#A) g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        c IN ec_covs f /\ g IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> ec_cov_mul f (ec_cov_inv f c) (ec_cov_mul f g c) IN
            ec_aut(ec_cov(f,a1,a2,a3,a4,a6) c) /\
            !P. P IN ec_points(f,a1,a2,a3,a4,a6)
                ==> ec_cov_point f
                     (ec_cov_mul f (ec_cov_inv f c) (ec_cov_mul f g c))
                     (ec_cov_point f c P) =
                    ec_cov_point f c (ec_cov_point f g P)`,
  let lemma = prove
   (`!f x y:A#A#A#A.
        field f /\ x IN ec_covs f /\ y IN ec_covs f
        ==> ec_cov_mul f x (ec_cov_mul f (ec_cov_inv f x) y) = y`,
    REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS; ec_cov_mul; ec_cov_inv;
                PAIR_EQ] THEN
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:A#A#A#A) IN ec_covs f` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A#A#A#A) IN ec_aut(f,a1,a2,a3,a4,a6)` THEN
    REWRITE_TAC[ec_aut; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov_mul f (ec_cov_inv f c) (ec_cov_mul f g c) IN ec_covs (f:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_COVS_MUL; EC_COVS_INV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `?b1 b2 b3 b4 b6:A.
                    ec_cov(f,a1,a2,a3,a4,a6) c = (f,b1,b2,b3,b4,b6)`
    STRIP_ASSUME_TAC THENL
     [SPEC_TAC(`c:A#A#A#A`,`c:A#A#A#A`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; ec_cov; PAIR_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `c:A#A#A#A`]
           EC_AUT_CONJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g:A#A#A#A` THEN BETA_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `c:A#A#A#A`;
                   `ec_cov_mul f (ec_cov_inv f c) (ec_cov_mul f g c)
                    :A#A#A#A`; `P:(A#A)option`] EC_COV_POINT_MUL) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:A#A#A#A`; `c:A#A#A#A`; `P:(A#A)option`]
                  EC_COV_POINT_MUL) THEN
    ASM_SIMP_TAC[lemma; EC_COVS_MUL] THEN MESON_TAC[]]);;

(* Powers of a variable change act on points by iteration; P with carrier    *)
(* coordinates.                                                              *)
let EC_COV_POINT_POW = prove
 (`!f g k (P:(A#A)option).
    field f /\ g IN ec_covs f /\
    (!x y. P = SOME(x,y) ==> x IN ring_carrier f /\ y IN ring_carrier f)
    ==> ec_cov_point f (group_pow (ec_cov_group f) g k) P =
        ITER k (ec_cov_point f g) P`,
  let lemma0 = prove
   (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (ring_1 f,ring_0 f,ring_0 f,ring_0 f)
             (SOME(x,y)) = SOME(x,y)`,
    REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN FIELD_TAC)
  and lemma1 = prove
   (`!f u1 r1 s1 t1 u2 r2 s2 t2 x y:A.
        field f /\
        u1 IN ring_carrier f /\ ~(u1 = ring_0 f) /\
        r1 IN ring_carrier f /\ s1 IN ring_carrier f /\
        t1 IN ring_carrier f /\
        u2 IN ring_carrier f /\ ~(u2 = ring_0 f) /\
        r2 IN ring_carrier f /\ s2 IN ring_carrier f /\
        t2 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (ec_cov_mul f (u1,r1,s1,t1) (u2,r2,s2,t2))
             (SOME(x,y)) =
            ec_cov_point f (u2,r2,s2,t2)
             (ec_cov_point f (u1,r1,s1,t1) (SOME(x,y)))`,
    REWRITE_TAC[ec_cov_mul; ec_cov_point; option_INJ; PAIR_EQ] THEN
    FIELD_TAC) in
  let lemma2 = prove
   (`!f g h (P:(A#A)option).
        field f /\ g IN ec_covs f /\ h IN ec_covs f /\
        (!x y. P = SOME(x,y) ==> x IN ring_carrier f /\ y IN ring_carrier f)
        ==> ec_cov_point f (ec_cov_mul f g h) P =
            ec_cov_point f h (ec_cov_point f g P) /\
            (!x y. ec_cov_point f g P = SOME(x,y)
                   ==> x IN ring_carrier f /\ y IN ring_carrier f)`,
    REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS] THEN
    MAP_EVERY X_GEN_TAC [`f:A ring`; `u1:A`; `r1:A`; `s1:A`; `t1:A`;
                         `u2:A`; `r2:A`; `s2:A`; `t2:A`] THEN
    MATCH_MP_TAC option_INDUCT THEN
    REWRITE_TAC[FORALL_PAIR_THM; option_DISTINCT; option_INJ; PAIR_EQ] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ec_cov_mul; ec_cov_point; option_DISTINCT]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    REWRITE_TAC[MESON[]
     `(!a b. (x:A) = a /\ (y:A) = b ==> P a b) <=> P x y`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[lemma1] THEN
    REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    RING_CARRIER_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_carrier(ec_cov_group f) = ec_covs (f:A ring)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_COV_GROUP]; ALL_TAC] THEN
  UNDISCH_TAC
   `!x y. (P:(A#A)option) = SOME(x,y)
          ==> x IN ring_carrier f /\ y IN ring_carrier f` THEN
  SPEC_TAC(`P:(A#A)option`,`P:(A#A)option`) THEN
  SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[group_pow; ITER; EC_COV_GROUP] THEN
    MATCH_MP_TAC option_INDUCT THEN
    CONJ_TAC THENL [REWRITE_TAC[ec_cov_point]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; option_INJ; PAIR_EQ] THEN
    REWRITE_TAC[MESON[]
     `(!a b. (x:A) = a /\ (y:A) = b ==> P a b) <=> P x y`] THEN
    ASM_SIMP_TAC[lemma0];
    ALL_TAC] THEN
  X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
  REWRITE_TAC[group_pow; ITER_ALT] THEN
  ASM_SIMP_TAC[EC_COV_GROUP] THEN
  MP_TAC(ISPECL [`f:A ring`; `g:A#A#A#A`;
                 `group_pow (ec_cov_group f) (g:A#A#A#A) k`;
                 `P:(A#A)option`] lemma2) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[GROUP_POW]; ASM_MESON_TAC[]]);;

(* Part a of EC_AUT_CHAR2_0_MAPS: the two automorphisms of                   *)
(* y^2 + y = x^3 in char 2, sg(x,y) = (w x,y) and io(x,y) =                  *)
(* (x + 1,y + x + 1 + w), with sg^2 + sg + 1 = 0 and io^2 = -1.              *)
let EC_AUT_CHAR2_0_POINT_MAPS = prove
 (`!f (w:A) E.
    field f /\ ring_char f = 2 /\
    w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\ ~(w = ring_1 f) /\
    E = (f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
    ==> (w,ring_0 f,ring_0 f,ring_0 f) IN ec_aut E /\
        (ring_1 f,ring_1 f,ring_1 f,w) IN ec_aut E /\
        (!P. P IN ec_points E
             ==> group_mul (ec_group E)
                  (group_mul (ec_group E)
                    (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f)
                      (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) P))
                    (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) P)) P =
                 group_id (ec_group E)) /\
        (!P. P IN ec_points E
             ==> ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w)
                  (ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w) P) =
                 group_inv (ec_group E) P)`,
  let chareq_lemma = prove
   (`!f p x y z:A.
        ring_char f = p /\ y IN ring_carrier f /\ z IN ring_carrier f /\
        x = ring_add f y (ring_mul f (ring_of_num f p) z)
        ==> x = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num f p = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL];
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO]]) in
  let chareq z =
    MATCH_MP_TAC(ISPEC `f:A ring` chareq_lemma) THEN
    MAP_EVERY EXISTS_TAC [`2`; z] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(RING_CARRIER_TAC THEN NO_TAC) THEN RING_TAC in
  let sg_pt = prove
   (`!f w x y:A.
        field f /\ w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y)) =
            SOME(ring_mul f w x,y)`,
    REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN FIELD_TAC)
  and w2 = prove
   (`!f w:A.
        field f /\ w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\
        ~(w = ring_1 f)
        ==> ring_add f (ring_add f (ring_pow f w 2) w) (ring_1 f) =
            ring_0 f`,
    FIELD_TAC)
  and pm4 = prove
   (`!f w x y:A.
        field f /\ ring_char f = 2 /\ w IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w)
             (ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w) (SOME(x,y))) =
            ec_neg(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
             (SOME(x,y))`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_cov_point; ec_neg; option_INJ; PAIR_EQ; ring_div;
                RING_POW_ONE; RING_INV_1] THEN
    CONJ_TAC THENL
     [chareq `ring_neg f (ring_1 f):A`;
      chareq
       `ring_add f (ring_sub f y x) (ring_sub f (ring_of_num f 2) w):A`])
  and is_ecp th = can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "ec_points")) (concl th) in
  let pm3 = prove
   (`!f (w:A) P.
      field f /\ w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\
      ~(w = ring_1 f) /\
      P IN ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
      ==> ec_add(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
           (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f)
             (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) P))
           (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) P) =
          ec_neg(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) P`,
    GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
    CONJ_TAC THENL [REWRITE_TAC[ec_cov_point; ec_add; ec_neg]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN] o check is_ecp) THEN
    REWRITE_TAC[ec_points; ec_curve] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[sg_pt; RING_MUL] THEN
    MP_TAC(ISPECL [`f:A ring`; `w:A`] w2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ASM_CASES_TAC `x:A = ring_0 f` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN REWRITE_TAC[ec_add; ec_neg] THEN
      SUBGOAL_THEN
       `~(ring_add f y (ring_add f y (ring_add f
           (ring_mul f (ring_0 f) (ring_0 f)) (ring_1 f))) = ring_0 f:A)`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        MATCH_MP_TAC(TAUT `(b <=> a) /\ c ==> ~(a /\ c) ==> ~b`) THEN
        CONJ_TAC THEN RING_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; option_INJ; PAIR_EQ] THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
        (can (find_term is_eq) o concl))) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_POW_ZERO; ARITH_EQ;
        RING_0; RING_1; RING_OF_NUM; RING_ADD_RZERO; RING_ADD_LZERO;
        RING_SUB_RZERO; RING_SUB_LZERO; RING_SUB_REFL; ring_div; RING_INV;
        RING_MUL; RING_ADD; RING_POW] THEN
      ASM_SIMP_TAC[RING_NEG_0; RING_MUL_LZERO; RING_INV; RING_ADD; RING_MUL;
        RING_OF_NUM; RING_1] THEN
      RING_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w = ring_0 f:A)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `ring_pow f w 3 = ring_1 f:A` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_mul f w (ring_mul f w x) = ring_mul f w x:A)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(RING_RULE
       `ring_mul f w (ring_mul f w x) = ring_mul f w x
        ==> ring_mul f (ring_sub f w (ring_1 f)) (ring_mul f w x) =
            ring_0 f:A`) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_SUB; RING_1; RING_MUL; RING_SUB_EQ_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_add; ec_neg; LET_DEF; LET_END_DEF; option_INJ;
                    PAIR_EQ] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; ring_div; RING_MUL_LZERO; RING_INV; RING_SUB;
                 RING_MUL] THEN
    SUBGOAL_THEN
     `ring_inv f (ring_sub f (ring_mul f w x)
                   (ring_mul f w (ring_mul f w (x:A)))) IN ring_carrier f`
    ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) &&
      not(concl th =
          `ring_add f (ring_add f (ring_pow f w 2) w) (ring_1 f) =
           ring_0 f:A`)))) THEN
    RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `w:A`] w2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)) =
    ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) /\
    group_mul(ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)) =
    ec_add(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) /\
    group_inv(ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 (f:A ring),
                       ring_0 f)) =
    ec_neg(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP; RING_0; RING_1]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[EC_AUT_CHAR2_0; RING_0; RING_1; FIELD_NONTRIVIAL] THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[IN_ELIM_TRIPLE_THM; PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC [`w:A`; `ring_0 f:A`; `ring_0 f:A`] THEN
    REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN RING_TAC;
    ASM_SIMP_TAC[EC_AUT_CHAR2_0; RING_0; RING_1; FIELD_NONTRIVIAL] THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[IN_ELIM_TRIPLE_THM; PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 f:A`; `ring_1 f:A`; `w:A`] THEN
    REPEAT CONJ_TAC THEN TRY(RING_CARRIER_TAC THEN NO_TAC) THEN
    TRY(RING_TAC THEN NO_TAC) THENL
     [chareq `ring_1 f:A`; chareq `ring_neg f (ring_1 f):A`];
    X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[]
     `!G (a:(A#A)option) b c. group_mul G a b = group_inv G c /\
                group_mul G (group_inv G c) c = group_id G
                ==> group_mul G (group_mul G a b) c = group_id G`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC pm3 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_MUL_LINV THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC option_INDUCT THEN
    CONJ_TAC THENL [REWRITE_TAC[ec_cov_point; ec_neg]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [IN] THEN
    REWRITE_TAC[ec_points; ec_curve] THEN STRIP_TAC THEN
    MATCH_MP_TAC pm4 THEN ASM_REWRITE_TAC[]]);;

(* Part b of EC_AUT_CHAR2_0_MAPS: each map moves some point of each prime    *)
(* order p dividing n off its cyclic subgroup (else it acts on E[p] as a     *)
(* scalar and commutes with the other map, but io(sg P) <> sg(io P)).        *)
let EC_AUT_CHAR2_0_NONSCALAR = prove
 (`!f (w:A) n E.
     algebraically_closed_field f /\ ring_char f = 2 /\
     w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\ ~(w = ring_1 f) /\
     ~(ring_char f divides n) /\
     E = (f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
     ==> !g p. g IN {(w,ring_0 f,ring_0 f,ring_0 f),
                     (ring_1 f,ring_1 f,ring_1 f,w)} /\
               prime p /\ p divides n
               ==> ?x. x IN ec_points E /\
                       group_element_order (ec_group E) x = p /\
                       !k. ~(ec_cov_point f g x = group_pow (ec_group E) x k)`,
  let aut_facts = prove
   (`!G (g:A->A).
        group_automorphism G g
        ==> (!x. x IN group_carrier G ==> g x IN group_carrier G) /\
            g(group_id G) = group_id G /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> g(group_mul G x y) = group_mul G (g x) (g y)) /\
            (!x n. x IN group_carrier G
                   ==> g(group_pow G x n) = group_pow G (g x) n) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G /\ g x = g y
                   ==> x = y)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM o
                GEN_REWRITE_RULE I [group_automorphism]) THEN
    REWRITE_TAC[group_monomorphism] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_MESON_TAC[]))
  and mulpow = prove
   (`!G (x:A) y n.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_pow G (group_mul G x y) n =
            group_mul G (group_pow G x n) (group_pow G y n)`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL_POW THEN
    ASM_MESON_TAC[abelian_group])
  and ac_lemma = prove
   (`!G x y z w:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\ w IN group_carrier G
        ==> group_mul G (group_mul G x y) (group_mul G z w) =
            group_mul G (group_mul G x z) (group_mul G y w)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL] THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[abelian_group])
  and inv_lemma = prove
   (`!G (P:A) Y q k.
        P IN group_carrier G /\ Y IN group_carrier G /\
        group_pow G P (q + 1) = group_id G /\
        group_mul G (group_pow G P k) Y = group_id G
        ==> Y = group_pow G P (q * k)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul G (group_pow G (P:A) (q * k)) (group_pow G P k) = group_id G`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
      REWRITE_TAC[ARITH_RULE `(q:num) * k + k = (q + 1) * k`] THEN
      ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_mul G (group_mul G (group_pow G P (q * k)) (group_pow G P k))
                  (Y:A)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID];
      SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_POW;
               ASSUME `(P:A) IN group_carrier G`;
               ASSUME `(Y:A) IN group_carrier G`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_POW]]) in
  let grp_lemma = prove
   (`!G (g:A->A) h q P.
        abelian_group G /\ group_automorphism G g /\ group_automorphism G h /\
        prime(q + 1) /\ P IN group_carrier G /\
        group_element_order G P = q + 1 /\
        (!Q. Q IN group_carrier G /\ ~(Q = group_id G)
             ==> ~(h(g Q) = g(h Q))) /\
        (!Q. Q IN group_carrier G /\ group_element_order G Q = q + 1
             ==> ?k. g Q = group_pow G Q k)
        ==> F`,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      let nc = el 6 ths and sc = el 7 ths in
      MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths;
                            el 4 ths; el 5 ths] THEN
      MP_TAC(ISPECL [`G:A group`; `g:A->A`] aut_facts) THEN
      MP_TAC(ISPECL [`G:A group`; `h:A->A`] aut_facts) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `~(P:A = group_id G) /\ group_pow G P (q + 1) = group_id G`
        STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `group_element_order G (P:A) = q + 1` THEN
        ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->A) P IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_pow G ((h:A->A) P) (q + 1) = group_id G`
        ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_element_order G ((h:A->A) P) = q + 1`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME] THEN
        ASM_SMT_TAC[GROUP_ID];
        ALL_TAC] THEN
      MP_TAC(SPEC `P:A` sc) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
      MP_TAC(SPEC `(h:A->A) P` sc) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
      SUBGOAL_THEN `~(group_pow G ((h:A->A) P) a = group_pow G (h P) b)`
        ASSUME_TAC THENL
       [MP_TAC(SPEC `P:A` nc) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `!m. ~((h:A->A) P = group_pow G P m)` (LABEL_TAC "nin")
      THENL
       [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
        UNDISCH_TAC `~(group_pow G ((h:A->A) P) a = group_pow G (h P) b)` THEN
        REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check
         (fun th -> concl th =
            `(g:A->A)((h:A->A) P) = group_pow G (h P) b`)) THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_POW_POW] THEN
        REWRITE_TAC[MULT_SYM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!i j. group_mul G (group_pow G P i) (group_pow G ((h:A->A) P) j) =
              group_id G ==> (q + 1) divides j`
      (LABEL_TAC "S") THENL
       [REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
        DISCH_TAC THEN
        MP_TAC(SPECL [`j:num`; `1:num`; `(q:num) + 1`] CONG_SOLVE) THEN
        ANTS_TAC THENL
         [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_TAC `j':num`) THEN
        SUBGOAL_THEN `group_pow G ((h:A->A) P) (j * j') = h P` ASSUME_TAC
        THENL
         [TRANS_TAC EQ_TRANS `group_pow G ((h:A->A) P) 1` THEN
          CONJ_TAC THENL
           [ASM_SIMP_TAC[GROUP_POW_EQ]; ASM_SIMP_TAC[GROUP_POW_1]];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_pow G (group_mul G (group_pow G P i)
                                   (group_pow G ((h:A->A) P) j)) j' =
          group_mul G (group_pow G P (i * j')) (h P)`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[mulpow; GROUP_POW; GROUP_POW_POW]; ALL_TAC] THEN
        DISCH_TAC THEN
        USE_THEN "nin" (MP_TAC o SPEC `q * (i * j'):num`) THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC inv_lemma THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[GEN_ALL GROUP_POW_ID];
        ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G P ((h:A->A) P) IN group_carrier G`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_element_order G (group_mul G P ((h:A->A) P)) = q + 1`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME; mulpow; GROUP_MUL_LID;
                     GROUP_ID] THEN
        DISCH_TAC THEN USE_THEN "S" (MP_TAC o SPECL [`1:num`; `1:num`]) THEN
        ASM_SIMP_TAC[GROUP_POW_1] THEN REWRITE_TAC[DIVIDES_ONE] THEN
        ASM_SMT_TAC[PRIME_1];
        ALL_TAC] THEN
      MP_TAC(SPEC `group_mul G P ((h:A->A) P)` sc) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
      SUBGOAL_THEN
       `group_mul G (group_pow G P (a + q * c))
                    (group_pow G ((h:A->A) P) (b + q * c)) = group_id G`
      ASSUME_TAC THENL
       [TRANS_TAC EQ_TRANS
         `group_mul G
           (group_mul G (group_pow G P a) (group_pow G ((h:A->A) P) b))
           (group_mul G (group_pow G P (q * c)) (group_pow G (h P) (q * c)))`
        THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[GROUP_POW_ADD] THEN MATCH_MP_TAC ac_lemma THEN
          ASM_SIMP_TAC[GROUP_POW];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul G (group_pow G P a) (group_pow G ((h:A->A) P) b) =
          group_pow G (group_mul G P (h P)) c`
        SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[GSYM mulpow; GSYM GROUP_POW_ADD; GROUP_POW_EQ_ID;
                     GROUP_MUL] THEN
        CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      USE_THEN "S" (MP_TAC o SPECL [`(a:num) + q * c`; `(b:num) + q * c`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN `group_pow G ((h:A->A) P) (b + q * c) = group_id G`
        ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW_EQ_ID]; ALL_TAC] THEN
      SUBGOAL_THEN `((q:num) + 1) divides (a + q * c)` ASSUME_TAC THENL
       [SUBGOAL_THEN `group_pow G (P:A) (a + q * c) = group_id G` MP_TAC
        THENL
         [ASM_SMT_TAC[GROUP_MUL_RID; GROUP_POW];
          ASM_SIMP_TAC[GROUP_POW_EQ_ID]];
        ALL_TAC] THEN
      UNDISCH_TAC `~(group_pow G ((h:A->A) P) a = group_pow G (h P) b)` THEN
      ASM_SIMP_TAC[GROUP_POW_EQ] THEN
      UNDISCH_TAC `((q:num) + 1) divides (b + q * c)` THEN
      UNDISCH_TAC `((q:num) + 1) divides (a + q * c)` THEN
      CONV_TAC NUMBER_RULE)) in
  let disc0 = prove
   (`!f:A ring.
        ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
        ring_neg f (ring_of_num f 27)`,
    GEN_TAC THEN REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_TAC) in
  let disc_lemma = prove
   (`!f:A ring.
        ring_char f = 2
        ==> ~(ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
              ring_0 f)`,
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[disc0] THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[])
  and pts_lemma = prove
   (`!f:A ring Q.
        field f /\ ring_char f = 2 /\
        ec_curve(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) Q
        ==> ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) Q`,
    GEN_TAC THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_points; ec_curve] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_1; RING_0;
                 FIELD_NONTRIVIAL])
  and nc_lemma = prove
   (`!f w x y:A.
        field f /\ w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\
        ~(w = ring_1 f) /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> ~(ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w)
               (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y))) =
              ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f)
               (ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w) (SOME(x,y))))`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[ec_cov_point; option_INJ; PAIR_EQ; DE_MORGAN_THM] THEN
    STRIP_TAC THEN DISJ1_TAC THEN
    UNDISCH_TAC `~(w:A = ring_1 f)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `w:A`;
    `(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):A ring#A#A#A#A#A`]
    EC_AUT_CHAR2_0_POINT_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
                 `ring_0 f:A`; `ring_0 f:A`] EC_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
                 `ring_0 f:A`; `ring_0 f:A`] ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q:(A#A)option.
        Q IN ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) /\
        ~(Q = NONE)
        ==> ~(ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w)
               (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) Q) =
              ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f)
               (ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w) Q))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    GEN_REWRITE_TAC LAND_CONV [IN] THEN
    REWRITE_TAC[ec_points; ec_curve] THEN STRIP_TAC THEN
    MATCH_MP_TAC nc_lemma THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:A#A#A#A`; `p:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?q. (p:num) = q + 1` (X_CHOOSE_THEN `q:num` SUBST_ALL_TAC)
  THENL
   [EXISTS_TAC `(p:num) - 1` THEN FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(2 divides (q:num) + 1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
                 `ring_0 f:A`; `ring_0 f:A`; `(q:num) + 1`]
    EC_TORSION_CARD) THEN
  ASM_SIMP_TAC[RING_0; RING_1; disc_lemma] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?P. P IN {P | ec_curve(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) P /\
                  group_pow
                   (ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f))
                   P (q + 1) = NONE} /\
        ~(P = NONE:(A#A)option)`
  MP_TAC THENL
   [MATCH_MP_TAC(SET_RULE `~(s SUBSET {a:B}) ==> ?x. x IN s /\ ~(x = a)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`{P | ec_curve(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) P /\
            group_pow
             (ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f))
             P (q + 1) = NONE:(A#A)option}`;
      `{NONE:(A#A)option}`] CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING; NOT_LE; EXP_2] THEN
    MP_TAC(SPEC `(q:num) + 1` LE_SQUARE_REFL) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `(P:(A#A)option) IN
    ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN] THEN MATCH_MP_TAC pts_lemma THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order
     (ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f))
     (P:(A#A)option) = q + 1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_PRIME]; ALL_TAC] THEN
  REWRITE_TAC[MESON[]
   `(?x:B. a x /\ b x /\ !k:num. ~c x k) <=> ~(!x. a x /\ b x ==> ?k. c x k)`]
  THEN DISCH_TAC THEN
  UNDISCH_TAC
   `(g:A#A#A#A) IN {(w,ring_0 f,ring_0 f,ring_0 f),
                    (ring_1 f,ring_1 f,ring_1 f,w)}` THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):
       ((A#A)option)group`;
      `ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f):
       (A#A)option->(A#A)option`;
      `ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w):
       (A#A)option->(A#A)option`;
      `q:num`; `P:(A#A)option`] grp_lemma);
    MATCH_MP_TAC(ISPECL
     [`ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):
       ((A#A)option)group`;
      `ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w):
       (A#A)option->(A#A)option`;
      `ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f):
       (A#A)option->(A#A)option`;
      `q:num`; `P:(A#A)option`] grp_lemma)] THEN
  ASM_SIMP_TAC[EC_AUT_POINTS; RING_0; RING_1] THEN ASM_MESON_TAC[]);;

let EC_AUT_CHAR2_0_MAPS = prove
 (`!f (w:A) n E.
     algebraically_closed_field f /\ ring_char f = 2 /\
     w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\ ~(w = ring_1 f) /\
     ~(ring_char f divides n) /\
     E = (f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
     ==> ?sg io.
           group_homomorphism (ec_group E,ec_group E) sg /\
           group_homomorphism (ec_group E,ec_group E) io /\
           (!k P. P IN ec_points E
                  ==> ec_cov_point f
                       (group_pow (ec_cov_group f)
                         (w,ring_0 f,ring_0 f,ring_0 f) k) P =
                      ITER k sg P) /\
           (!k P. P IN ec_points E
                  ==> ec_cov_point f
                       (group_pow (ec_cov_group f)
                         (ring_1 f,ring_1 f,ring_1 f,w) k) P =
                      ITER k io P) /\
           (!P. P IN ec_points E
                ==> group_mul (ec_group E)
                     (group_mul (ec_group E) (sg(sg P)) (sg P)) P =
                    group_id (ec_group E)) /\
           (!P. P IN ec_points E ==> io(io P) = group_inv (ec_group E) P) /\
           (!p. prime p /\ p divides n
                ==> ?x. x IN ec_points E /\
                        group_element_order (ec_group E) x = p /\
                        !k. ~(sg x = group_pow (ec_group E) x k)) /\
           (!p. prime p /\ p divides n
                ==> ?x. x IN ec_points E /\
                        group_element_order (ec_group E) x = p /\
                        !k. ~(io x = group_pow (ec_group E) x k))`,
  let aut_covs = prove
   (`!f a1 a2 a3 a4 a6 (g:A#A#A#A).
        g IN ec_aut(f,a1,a2,a3,a4,a6) ==> g IN ec_covs f`,
    REWRITE_TAC[FORALL_PAIR_THM; ec_aut; IN_ELIM_THM; PAIR_EQ] THEN
    MESON_TAC[])
  and pts_carrier = prove
   (`!f a1 a2 a3 a4 a6 (P:(A#A)option).
        P IN ec_points(f,a1,a2,a3,a4,a6)
        ==> !x y. P = SOME(x,y)
                  ==> x IN ring_carrier f /\ y IN ring_carrier f`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [IN] THEN
    REWRITE_TAC[ec_points; ec_curve] THEN MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `w:A`; `n:num`;
    `(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):A ring#A#A#A#A#A`]
    EC_AUT_CHAR2_0_NONSCALAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `w:A`;
    `(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):A ring#A#A#A#A#A`]
    EC_AUT_CHAR2_0_POINT_MAPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f):
     (A#A)option->(A#A)option`;
    `ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w):
     (A#A)option->(A#A)option`] THEN
  SUBGOAL_THEN
   `group_automorphism
     (ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f))
     (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f)) /\
    group_automorphism
     (ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f))
     (ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w:A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_AUT_POINTS; RING_0; RING_1]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM; group_endomorphism];
    ASM_MESON_TAC[GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM; group_endomorphism];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_COV_POINT_POW THEN
    ASM_SMT_TAC[aut_covs; pts_carrier];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_COV_POINT_POW THEN
    ASM_SMT_TAC[aut_covs; pts_carrier];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

(* Char 2 torsion bases: for y^2 + y = x^3 over an algebraically closed      *)
(* field of characteristic 2 and ~(ring_char f divides M), E[M] has a basis  *)
(* (P,Q) with sg P = Q and sg Q = -P - Q for sg = (w,0,0,0), and one with    *)
(* io P = Q and io Q = -P for io = (1,1,1,w). A helper step, by              *)
(* EC_AUT_CHAR2_0_MAPS and TORSION_BASIS_ENDOMORPHISM_IMAGE with             *)
(* EC_TORSION_BASIS_EXISTS.                                                  *)
(* Degenerate sanity: M = 1: P = Q = NONE, the only point of E[1].           *)
let EC_AUT_CHAR2_0_TORSION_BASES =
  let EC_DEV_L_BASIS = prove
   (`!f a1 a2 a3 a4 a6 (sg:(A#A)option->(A#A)option) n.
       algebraically_closed_field f /\ ~(ring_char f divides n) /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
       a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
       a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       group_endomorphism (ec_group(f,a1,a2,a3,a4,a6)) sg
       ==> (!p. prime p /\ p divides n
                ==> ?x. x IN ec_points(f,a1,a2,a3,a4,a6) /\
                        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) x = p
                            /\
                        !k. ~(sg x = group_pow (ec_group(f,a1,a2,a3,a4,a6)) x
                            k))
           ==> ?P. P IN ec_points(f,a1,a2,a3,a4,a6) /\
                   sg P IN ec_points(f,a1,a2,a3,a4,a6) /\
                   ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,sg P)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `group_homomorphism (ec_group(f,a1,a2,a3,a4,a6),ec_group(f,a1,a2,a3,a4,a6))
                         (sg:(A#A)option->(A#A)option)`
    ASSUME_TAC THENL [ASM_MESON_TAC[group_endomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f,a1,a2,a3,a4,a6)) = ec_points(f,a1,a2,a3,a4,a6) /\
      group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE:(A#A)option`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!R:(A#A)option. R IN ec_tors(f,a1,a2,a3,a4,a6) n <=>
          R IN ec_points(f,a1,a2,a3,a4,a6) /\
          group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n = NONE`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `R:(A#A)option`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
      EC_TORSION_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; ec_torsion_basis] THEN
    MAP_EVERY X_GEN_TAC [`P0:(A#A)option`; `Q0:(A#A)option`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `?P:(A#A)option.
        P IN ec_points(f,a1,a2,a3,a4,a6) /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) P n = NONE /\
        (!R. R IN ec_points(f,a1,a2,a3,a4,a6) /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n = NONE
             ==> ?!c. FST c < n /\ SND c < n /\
                      R = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                           (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P (FST c))
                           (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (sg P)
                             (SND c)))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `sg:(A#A)option->(A#A)option`; `n:num`;
                     `P0:(A#A)option`; `Q0:(A#A)option`]
        TORSION_BASIS_ENDOMORPHISM_IMAGE) THEN
      ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN
      DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `P:(A#A)option` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!R:(A#A)option. R IN ec_points(f,a1,a2,a3,a4,a6)
         ==> sg R IN ec_points(f,a1,a2,a3,a4,a6) /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) (sg R) n =
             sg(group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `sg:(A#A)option->(A#A)option`]
        GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`R:(A#A)option`; `n:num`]) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:(A#A)option->(A#A)option) P IN ec_points(f,a1,a2,a3,a4,a6) /\
      sg(sg P) IN ec_points(f,a1,a2,a3,a4,a6) /\
      group_pow (ec_group(f,a1,a2,a3,a4,a6)) (sg P) n = NONE`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `P:(A#A)option` THEN ASM_SIMP_TAC[ec_torsion_basis]) in
  prove
   (`!f (w:A) M E.
    algebraically_closed_field f /\ ring_char f = 2 /\
    w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\ ~(w = ring_1 f) /\
    ~(ring_char f divides M) /\
    E = (f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
    ==> (?P Q. ec_torsion_basis E M (P,Q) /\
               ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) P = Q /\
               ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) Q =
               group_mul (ec_group E) (group_inv (ec_group E) P)
                                      (group_inv (ec_group E) Q)) /\
        (?P Q. ec_torsion_basis E M (P,Q) /\
               ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w) P = Q /\
               ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w) Q =
               group_inv (ec_group E) P)`,
  REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(w:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow f (ring_0 f:A) 3 = ring_1 f` THEN
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                ring_neg f (ring_of_num f 27):A` ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                  ring_0 f:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)) =
    ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):(A#A)option->bool`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP; RING_0; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `w:A`; `M:num`;
    `(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):A ring#A#A#A#A#A`]
    EC_AUT_CHAR2_0_MAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:(A#A)option->(A#A)option`
   (X_CHOOSE_THEN `io:(A#A)option->(A#A)option` (fun th ->
     let ths = CONJUNCTS th in
     MP_TAC(SPEC `1` (el 2 ths)) THEN MP_TAC(SPEC `1` (el 3 ths)) THEN
     MAP_EVERY ASSUME_TAC (map (C el ths) [0; 1; 4; 5; 6; 7])))) THEN
  ASM_SIMP_TAC[GROUP_POW_1; EC_COV_GROUP; IN_EC_COVS; RING_0; RING_1;
               FIELD_NONTRIVIAL] THEN
  REWRITE_TAC[ONE; ITER] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!R. R IN ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)
        ==> (sg:(A#A)option->(A#A)option) R IN
              ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) /\
            (io:(A#A)option->(A#A)option) R IN
              ec_points(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f),
        ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f))
       (io:(A#A)option->(A#A)option)` THEN
    UNDISCH_TAC
     `group_homomorphism
       (ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f),
        ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f))
       (sg:(A#A)option->(A#A)option)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
      `ring_0 f:A`; `ring_0 f:A`; `sg:(A#A)option->(A#A)option`; `M:num`]
      EC_DEV_L_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0; RING_1] THEN ASM_SMT_TAC[group_endomorphism];
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`P:(A#A)option`; `(sg:(A#A)option->(A#A)option) P`] THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_INV_MUL] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[GROUP_RINV_EQ; GROUP_MUL; GROUP_MUL_ASSOC];
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
      `ring_0 f:A`; `ring_0 f:A`; `io:(A#A)option->(A#A)option`; `M:num`]
      EC_DEV_L_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0; RING_1] THEN ASM_SMT_TAC[group_endomorphism];
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`P:(A#A)option`; `(io:(A#A)option->(A#A)option) P`] THEN
    ASM_SIMP_TAC[]]);;

let EC_AUT_CHAR3_0_CARD_LE = prove
 (`!f b4 b6:A.
        field f /\ ring_char f = 3 /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\ ~(b4 = ring_0 f)
        ==> FINITE(ec_aut(f,ring_0 f,ring_0 f,ring_0 f,b4,b6)) /\
            CARD(ec_aut(f,ring_0 f,ring_0 f,ring_0 f,b4,b6)) <= 12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EC_AUT_CHAR3_0] THEN
  MATCH_MP_TAC(MESON[FINITE_IMAGE; CARD_IMAGE_LE; LE_TRANS]
   `!h:B->C s n. FINITE s /\ CARD s <= n
                 ==> FINITE(IMAGE h s) /\ CARD(IMAGE h s) <= n`) THEN
  MP_TAC(ISPECL
   [`{u | u IN ring_carrier f /\ ring_pow f u 4 = ring_1 f:A}`;
    `\u. {r | r IN ring_carrier f /\
              ring_add f (ring_pow f r 3) (ring_mul f b4 r) =
              ring_mul f (ring_sub f (ring_pow f u 2) (ring_1 f)) b6:A}`;
    `4:num`; `3:num`] CARD_PRODUCT_DEPENDENT_LE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(TAUT `(a /\ b) /\ c ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `4:num`; `ring_0 f:A`; `ring_1 f:A`]
        FIELD_XPOW_LIN_ROOTS_LE) THEN
      ASM_REWRITE_TAC[RING_0; RING_1; RING_XPOW_LIN_0; ARITH_EQ];
      X_GEN_TAC `v:A` THEN STRIP_TAC THEN
      MATCH_MP_TAC FIELD_XPOW_LIN_ROOTS_LE THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; RING_1; ARITH_EQ]];
    MATCH_MP_TAC(MESON[]
     `!s t:B->bool n. s = t ==> FINITE s /\ CARD s <= n
                                ==> FINITE t /\ CARD t <= n`) THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
    MESON_TAC[]]);;

let EC_AUT_CHAR3_0_CARD = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\ ring_char f = 3 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) = 12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC_ALL EC_AUT_CARD) THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let EC_AUT_SHORT_CARD_LE = prove
 (`!f b4 b6:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,b4,b6) = ring_0 f)
        ==> (b4 = ring_0 f
             ==> FINITE(ec_aut(f,ring_0 f,ring_0 f,ring_0 f,b4,b6)) /\
                 CARD(ec_aut(f,ring_0 f,ring_0 f,ring_0 f,b4,b6)) <= 6) /\
            (b6 = ring_0 f
             ==> FINITE(ec_aut(f,ring_0 f,ring_0 f,ring_0 f,b4,b6)) /\
                 CARD(ec_aut(f,ring_0 f,ring_0 f,ring_0 f,b4,b6)) <= 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b4:A`; `b6:A`] EC_SHORT_DISC_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[EC_AUT_SHORT] THEN
  CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  MATCH_MP_TAC(MESON[FINITE_IMAGE; CARD_IMAGE_LE; LE_TRANS]
   `!h:B->C s n. FINITE s /\ CARD s <= n
                 ==> FINITE(IMAGE h s) /\ CARD(IMAGE h s) <= n`) THEN
  MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
   `!s t:B->bool n. (FINITE t /\ CARD t <= n) /\ s SUBSET t
                    ==> FINITE s /\ CARD s <= n`) THENL
   [EXISTS_TAC `{u | u IN ring_carrier f /\ ring_pow f u 6 = ring_1 f:A}`;
    EXISTS_TAC `{u | u IN ring_carrier f /\ ring_pow f u 4 = ring_1 f:A}`] THEN
  (CONJ_TAC THENL
   [REWRITE_TAC[GSYM RING_XPOW_LIN_0] THEN
    MATCH_MP_TAC FIELD_XPOW_LIN_ROOTS_LE THEN
    ASM_REWRITE_TAC[RING_0; RING_1; ARITH_EQ];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `u:A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_SELF_EQ; RING_POW; RING_MUL_RZERO]]));;

let EC_AUT_CARD_BOUND = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) <=
            (if ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f) /\
                ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728) then 2
             else if ring_char f = 2 then 24
             else if ring_char f = 3 then 12
             else if ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f then 6
             else 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[EC_AUT_GENERIC_CARD; LE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  SUBGOAL_THEN
   `ring_char(f:A ring) = 2 \/ ring_char f = 3
    ==> ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f`
  ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPEC `f:A ring` EC_CHAR23_1728) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b1 b2 b3 b4 b6:A n.
      ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6) /\
      FINITE(ec_aut(f,b1,b2,b3,b4,b6)) /\ CARD(ec_aut(f,b1,b2,b3,b4,b6)) <= n
      ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
          CARD(ec_aut(f,a1,a2,a3,a4,a6)) <= n`
  (LABEL_TAC "transfer") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_AUT_ISOMORPHIC) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 2` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CHAR2_FORM) THEN
    ASM_SIMP_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`u:A`; `r:A`; `s:A`; `t:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    STRIP_TAC THEN REMOVE_THEN "transfer" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:A`; `ring_0 f:A`; `b3:A`; `b4:A`;
                          `b6:A`] THEN
    ASM_SIMP_TAC[EC_AUT_CHAR2_0_CARD_LE] THEN REWRITE_TAC[ec_isomorphic] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 3` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CHAR3_FORM) THEN
    ASM_SIMP_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`; `b4:A`; `b6:A`] THEN
    STRIP_TAC THEN REMOVE_THEN "transfer" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `b4:A`;
                          `b6:A`] THEN
    ASM_SIMP_TAC[EC_AUT_CHAR3_0_CARD_LE] THEN REWRITE_TAC[ec_isomorphic] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_SHORT_FORM) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ec_isomorphic (f,a1,a2,a3,a4,a6)
                  (f,ring_0 f,ring_0 f,ring_0 f,b4,b6:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_isomorphic] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `b4:A`; `b6:A`]
    EC_ISOMORPHIC_JINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b4:A`; `b6:A`; `b4:A`; `b6:A`] EC_SHORT_JINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "transfer" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `b4:A`;
                        `b6:A`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `b4:A = ring_0 f \/ b6 = ring_0 f` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `b4:A`; `b6:A`] EC_AUT_SHORT_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `b4:A = ring_0 f` THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness of the automorphism group and the bound on its order.          *)
(* ------------------------------------------------------------------------- *)

let FINITE_EC_AUT = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EC_AUT_CARD_BOUND]);;

(* Helper of EC_AUT_SUBGROUP_ORBIT_CARD_DIVIDES and                          *)
(* EC_AUT_TORS_PAIR_ORBIT_CARD: orbit-stabilizer for the action of the       *)
(* automorphism group on sets of points.                                     *)
let EC_AUT_POINTSET_ORBIT_CARD = prove
 (`!f a1 a2 a3 a4 a6 (H:(A#A)option->bool).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        H SUBSET ec_points(f,a1,a2,a3,a4,a6)
        ==> {t | t SUBSET ec_points(f,a1,a2,a3,a4,a6) /\
                 ?c. c IN ec_aut(f,a1,a2,a3,a4,a6) /\
                     IMAGE (ec_cov_point f c) t = H} =
            {IMAGE (ec_cov_point f c) H | c |
             c IN ec_aut(f,a1,a2,a3,a4,a6)} /\
            FINITE {IMAGE (ec_cov_point f c) H | c |
                    c IN ec_aut(f,a1,a2,a3,a4,a6)} /\
            CARD {IMAGE (ec_cov_point f c) H | c |
                  c IN ec_aut(f,a1,a2,a3,a4,a6)} *
            CARD {c | c IN ec_aut(f,a1,a2,a3,a4,a6) /\
                      IMAGE (ec_cov_point f c) H = H} =
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) /\
            {c | c IN ec_aut(f,a1,a2,a3,a4,a6) /\
                 IMAGE (ec_cov_point f c) H = H}
            subgroup_of ec_aut_group(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_COV_POINT_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c:A#A#A#A.
        c IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> ec_cov_inv f c IN ec_aut(f,a1,a2,a3,a4,a6) /\
            ec_cov_mul f c (ec_cov_inv f c) =
            (ring_1 f,ring_0 f,ring_0 f,ring_0 f) /\
            ec_cov_mul f (ec_cov_inv f c) c =
            (ring_1 f,ring_0 f,ring_0 f,ring_0 f)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `ec_aut_group(f:A ring,a1,a2,a3,a4,a6)` GROUP_INV) THEN
    MP_TAC(ISPEC `ec_aut_group(f:A ring,a1,a2,a3,a4,a6)` GROUP_MUL_RINV) THEN
    MP_TAC(ISPEC `ec_aut_group(f:A ring,a1,a2,a3,a4,a6)` GROUP_MUL_LINV) THEN
    ASM_SIMP_TAC[EC_AUT_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c P. c IN ec_aut(f,a1,a2,a3,a4,a6) /\
          P IN ec_points(f,a1,a2,a3,a4,a6)
          ==> ec_cov_point f c (P:(A#A)option) IN
              ec_points(f,a1,a2,a3,a4,a6) /\
              ec_cov_point f (ec_cov_inv f c) (ec_cov_point f c P) = P /\
              ec_cov_point f c (ec_cov_point f (ec_cov_inv f c) P) = P`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:A#A#A#A`; `P:(A#A)option`] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(c:A#A#A#A) IN ec_aut(f,a1,a2,a3,a4,a6)`))) THEN
    SUBGOAL_THEN
     `(c:A#A#A#A) IN ec_covs f /\ ec_cov_inv f c IN ec_covs f`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_EC_AUT_GEN]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `c:A#A#A#A`] EC_AUT_POINTS) THEN
      ASM_REWRITE_TAC[group_automorphism] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_SIMP_TAC[group_monomorphism; group_homomorphism; EC_GROUP;
                   SUBSET; FORALL_IN_IMAGE];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
        EC_COV_POINT_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th])];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `t:(A#A)option->bool` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:A#A#A#A` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `ec_cov_inv f (c:A#A#A#A)` THEN
      ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:A#A#A#A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `ec_cov_inv f (c:A#A#A#A)` THEN
      ASM_SIMP_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; FINITE_EC_AUT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (opposite_group(ec_aut_group(f,a1,a2,a3,a4,a6)))
                 (ec_points(f,a1,a2,a3,a4,a6)) (ec_cov_point (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_action; OPPOSITE_GROUP; EC_AUT_GROUP] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_COV_POINT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SMT_TAC[th; IN_EC_AUT_GEN]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (opposite_group(ec_aut_group(f,a1,a2,a3,a4,a6)))
                 {t | t SUBSET ec_points(f,a1,a2,a3,a4,a6)}
                 (IMAGE o ec_cov_point (f:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_IMAGE THEN
    EXISTS_TAC `ec_points(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; OPPOSITE_GROUP; EC_AUT_GROUP] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`opposite_group(ec_aut_group(f:A ring,a1,a2,a3,a4,a6))`;
    `{t | t SUBSET ec_points(f:A ring,a1,a2,a3,a4,a6)}`;
    `IMAGE o ec_cov_point (f:A ring)`; `H:(A#A)option->bool`]
   SUBGROUP_OF_GROUP_STABILIZER) THEN
  MP_TAC(ISPECL
   [`opposite_group(ec_aut_group(f:A ring,a1,a2,a3,a4,a6))`;
    `{t | t SUBSET ec_points(f:A ring,a1,a2,a3,a4,a6)}`;
    `IMAGE o ec_cov_point (f:A ring)`; `H:(A#A)option->bool`]
   ORBIT_STABILIZER_MUL) THEN
  MP_TAC(ISPECL
   [`opposite_group(ec_aut_group(f:A ring,a1,a2,a3,a4,a6))`;
    `{t | t SUBSET ec_points(f:A ring,a1,a2,a3,a4,a6)}`;
    `IMAGE o ec_cov_point (f:A ring)`; `H:(A#A)option->bool`]
   GROUP_ORBIT) THEN
  ASM_SIMP_TAC[OPPOSITE_GROUP; EC_AUT_GROUP; FINITE_EC_AUT; IN_ELIM_THM;
               group_stabilizer; o_THM; SUBGROUP_OF_OPPOSITE_GROUP]);;

let EC_AUT_CARD_J1728 = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        ~(ring_of_num f 3 = ring_0 f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
            FINITE {u | u IN ring_carrier f /\ ring_pow f u 4 = ring_1 f} /\
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) =
            CARD {u | u IN ring_carrier f /\ ring_pow f u 4 = ring_1 f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char(f:A ring) = 2) /\ ~(ring_char f = 3)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(ring_of_num f 2 = ring_0(f:A ring))` THEN
    UNDISCH_TAC `~(ring_of_num f 3 = ring_0(f:A ring))` THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_CASES_TAC `ring_char(f:A ring) = 2` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ring_char(f:A ring) = 3` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {u | u IN ring_carrier f /\ ring_pow f u 4 = ring_1(f:A ring)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_XPOW_LIN_0] THEN
    MP_TAC(ISPECL [`f:A ring`; `4`; `ring_0(f:A ring)`; `ring_1(f:A ring)`]
      FIELD_XPOW_LIN_ROOTS_LE) THEN
    ASM_REWRITE_TAC[RING_0; RING_1; ARITH_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_SHORT_FORM) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:A`; `r0:A`; `s0:A`; `t0:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ec_isomorphic (f,a1,a2,a3,a4,a6)
                  (f,ring_0 f,ring_0 f,ring_0 f,b4,b6:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_isomorphic] THEN
    MAP_EVERY EXISTS_TAC [`u0:A`; `r0:A`; `s0:A`; `t0:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `b4:A`; `b6:A`]
    EC_ISOMORPHIC_JINV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b4:A`; `b6:A`; `b4:A`; `b6:A`]
    EC_SHORT_JINV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(ec_aut(f,a1,a2,a3,a4,a6:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EC_AUT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `b4:A`; `b6:A`]
    EC_AUT_ISOMORPHIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `b4:A`; `b6:A`] EC_SHORT_DISC_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[EC_AUT_SHORT] THEN
  ASM_SIMP_TAC[EC_AUT_SHORT; RING_0] THEN
  SUBGOAL_THEN
   `{u | u IN ring_carrier f /\ ~(u = ring_0 f) /\
         ring_mul f (ring_pow f u 4) b4 = b4 /\
         ring_mul f (ring_pow f u 6) (ring_0 f) = ring_0 f} =
    {u | u IN ring_carrier f /\ ring_pow f u 4 = ring_1(f:A ring)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_SELF_EQ; RING_POW; RING_MUL_RZERO] THEN
    ASM_CASES_TAC `x:A = ring_0 f` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  SIMP_TAC[]);;

(* Helper of EC_J1728_TORSION_BASIS_ORDER_FOUR and                           *)
(* EC_J0_TORSION_BASIS_ORDER_THREE (for y^2 = x^3 + A x and (i,0,0,0), and   *)
(* for y^2 = x^3 + B and (u,0,0,0) with u^3 = 1, u <> 1), one statement for  *)
(* both: a scalar automorphism (u,0,0,0) of a short model with u^2 <> 1 (so  *)
(* u^2 = -1 and a6 = 0, or u^2 a primitive cube root of 1 and a4 = 0) is not *)
(* a scalar on E[p] for any prime p <> char: the x-coordinate of sigma x is  *)
(* c X(x), c = 1 / u^2 <> 1, and X(k x) = phi_k / psi_k^2 (EC_ZPOW_DIVPOLY)  *)
(* would make phi_k - c X psi_k^2 (degree <= k^2, k <= p / 2) vanish on the  *)
(* (p^2 - 1) / 2 x-coordinates of E[p] (EC_ZPOW_EQ_NONE_PSI, EC_PSI_AT_SQ,   *)
(* EC_TORSION_STRUCTURE); a common scalar gives one k for all.               *)
(* Sanity: p = 2, y^2 = x^3 - x, u = i: x = (1,0) has order 2 and            *)
(* sigma x = (-1,0) is not in {NONE,(1,0)}.  With u = -1 (u^2 = 1) sigma x   *)
(* = -x = x^(p-1) and the conclusion fails; for p = char (e.g. a             *)
(* supersingular curve) E[p] has no point of order p.                        *)
let EC_AUT_SHORT_NONSCALAR =
  let EC_DEV_U12_GOAL = `!f a4 a6 u:A.
       field f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
       (u,ring_0 f,ring_0 f,ring_0 f) IN
       ec_aut(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)
       ==> u IN ring_carrier f /\ ~(u = ring_0 f) /\
           ring_pow f u 12 = ring_1 f` in
  let EC_DEV_CLEAN_TAC =
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o
      check (fun th -> is_eq(concl th) || is_neg(concl th)))) in
  let EC_DEV_U12_TAC5 =
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_AUT; IN_EC_COVS] THEN
    REWRITE_TAC[ec_cov; PAIR_EQ; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (f:A ring) a4 (ring_sub f (ring_pow f u 4) (ring_1 f)) =
      ring_0 f /\
      ring_mul f a6 (ring_sub f (ring_pow f u 6) (ring_1 f)) = ring_0 f`
    MP_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `a4:A`));
        FIRST_X_ASSUM(MP_TAC o check (fun th -> rand(concl th) = `a6:A`))] THEN
      UNDISCH_TAC `~(u:A = ring_0 f)` THEN EC_DEV_CLEAN_TAC THEN FIELD_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl) o
      check (fun th -> not(free_in `u:A` (concl th)))) THEN
    EC_DEV_CLEAN_TAC THEN
    ASM_CASES_TAC `a4:A = ring_0 f` THENL
     [ASM_CASES_TAC `a6:A = ring_0 f` THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
        RING_TAC;
        UNDISCH_TAC `~(a6:A = ring_0 f)`];
      UNDISCH_TAC `~(a4:A = ring_0 f)`] THEN
    EC_DEV_CLEAN_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> r) ==> p ==> q ==> r`) THEN FIELD_TAC in
  let EC_DEV_U12 = prove(EC_DEV_U12_GOAL, EC_DEV_U12_TAC5) in
  let EC_DEV_XMUL = prove
   (`!f a1 a2 a3 a4 a6 (x:A) y m.
       field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
       a3 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       ec_curve (f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
       ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) m = NONE)
       ==> ~(poly_eval f (ec_psisq (f,a1,a2,a3,a4,a6) (&m)) x = ring_0 f) /\
           ?y'. group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) m =
                SOME(ring_div f
                      (poly_eval f (ec_bigphi (f,a1,a2,a3,a4,a6) (&m)) x)
                      (poly_eval f (ec_psisq (f,a1,a2,a3,a4,a6) (&m)) x),
                     y')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `x:A`; `y:A`; `&m:int`] EC_ZPOW_EQ_NONE_PSI) THEN
    ASM_REWRITE_TAC[GROUP_ZPOW_POW] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `x:A`; `y:A`; `&m:int`] EC_PSI_AT_SQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ec_psi_at (f,a1,a2,a3,a4,a6) (&m) (x:A,y:A) IN ring_carrier f`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[EC_PSI_AT_EDS]; ASM_SIMP_TAC[FIELD_POW_EQ_0; ARITH_EQ]];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `x:A`; `y:A`; `&m:int`] EC_ZPOW_DIVPOLY) THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_POW]]) in
  let EC_DEV_KEEP_TAC =
    let keep c = match c with
        Comb(Comb(Const("IN",_),_),Comb(Const("ring_carrier",_),_)) -> true
      | Comb(Const("field",_),_) -> true
      | _ -> false in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> not(keep(concl th))))) in
  let EC_DEV_POINTS_ROOTS = prove
   (`!f a1 a2 a3 a4 a6 (pf:(1->num)->A) s.
       field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
       a3 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       pf IN ring_carrier (poly_ring f (:1)) /\
       ~(pf = ring_0 (poly_ring f (:1))) /\
       (!z. z IN s ==> ?x y. z = SOME(x,y) /\
                             ec_curve (f,a1,a2,a3,a4,a6) z /\
                             poly_eval f pf x = ring_0 f)
       ==> FINITE s /\ CARD s <= 2 * poly_deg f pf`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `R = {x:A | x IN ring_carrier f /\ poly_eval f pf x = ring_0 f}`
        THEN
    MP_TAC(ISPECL [`f:A ring`; `pf:(1->num)->A`] POLY_ROOT_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `s SUBSET UNIONS {{z | z IN s /\ ?y. z = SOME(x:A,y:A)} | x IN R}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
      X_GEN_TAC `z:(A#A)option` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `x:A` THEN
      EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[ec_curve];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN R
            ==> FINITE {z | z IN s /\ ?y. z = SOME(x,y:A)} /\
                CARD {z | z IN s /\ ?y. z = SOME(x,y:A)} <= 2`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC `?y:A. SOME(x:A,y) IN s` THENL
       [FIRST_X_ASSUM(X_CHOOSE_TAC `y0:A`) THEN
        MATCH_MP_TAC(MESON[FINITE_SUBSET; CARD_SUBSET; LE_TRANS]
         `!t u:(A#A)option->bool. FINITE t /\ CARD t <= 2 /\ u SUBSET t
              ==> FINITE u /\ CARD u <= 2`) THEN
        EXISTS_TAC
         `{SOME(x:A,y0:A),
           SOME(x,ring_neg f (ring_add f y0 (ring_add f (ring_mul f a1 x)
               a3)))}`
        THEN REPEAT CONJ_TAC THENL
         [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
          SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY] THEN
          COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV;
          REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
          X_GEN_TAC `z:(A#A)option` THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `y:A`)) THEN
          FIRST_X_ASSUM SUBST_ALL_TAC THEN
          SUBGOAL_THEN
           `ec_curve (f,a1,a2,a3,a4,a6) (SOME(x:A,y:A)) /\
            ec_curve (f,a1,a2,a3,a4,a6) (SOME(x:A,y0:A))`
          STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
          REWRITE_TAC[option_INJ; PAIR_EQ] THEN
          MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
            `x:A`; `y0:A`; `y:A`] EC_CURVE_SAME_X) THEN
          ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
          MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
          SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f /\
                        (y0:A) IN ring_carrier f` STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[ec_curve]; EC_DEV_KEEP_TAC THEN FIELD_TAC]];
        SUBGOAL_THEN `{z | z IN s /\ ?y:A. z = SOME(x:A,y)} = {}`
        SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
             ASM_SMT_TAC[];
          REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES] THEN ARITH_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:A->bool`; `\x:A. {z | z IN s /\ ?y:A. z = SOME(x,y)}`;
      `CARD(R:A->bool)`; `2`] CARD_UNIONS_LE) THEN
    ASM_SIMP_TAC[HAS_SIZE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `FINITE(UNIONS {{z | z IN s /\ ?y. z = SOME(x:A,y:A)} | x IN R})`
    ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[FINITE_IMAGE];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:(A#A)option->bool`;
      `UNIONS {{z | z IN s /\ ?y. z = SOME(x:A,y:A)} | x IN R}`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  let EC_DEV_SIGMA = prove
   (`!f a4 a6 u:A.
       field f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
       (u,ring_0 f,ring_0 f,ring_0 f) IN
       ec_aut(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
       ~(ring_pow f u 2 = ring_1 f)
       ==> u IN ring_carrier f /\ ~(u = ring_0 f) /\
           ring_inv f (ring_pow f u 2) IN ring_carrier f /\
           ~(ring_inv f (ring_pow f u 2) = ring_1 f) /\
           ring_pow f (ring_inv f (ring_pow f u 2)) 6 = ring_1 f /\
           group_isomorphism
            (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6),
             ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
            (ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f)) /\
           (!x y. x IN ring_carrier f /\ y IN ring_carrier f
                  ==> ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f)
                        (SOME(x,y)) =
                      SOME(ring_mul f (ring_inv f (ring_pow f u 2)) x,
                           ring_mul f (ring_inv f (ring_pow f u 3)) y))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`f:A ring`; `a4:A`; `a6:A`; `u:A`] EC_DEV_U12) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_POW];
      UNDISCH_TAC `~(ring_pow f (u:A) 2 = ring_1 f)` THEN
      REWRITE_TAC[CONTRAPOS_THM] THEN
      UNDISCH_TAC `~(u:A = ring_0 f)` THEN EC_DEV_KEEP_TAC THEN FIELD_TAC;
      UNDISCH_TAC `ring_pow f (u:A) 12 = ring_1 f` THEN
      UNDISCH_TAC `~(u:A = ring_0 f)` THEN EC_DEV_KEEP_TAC THEN FIELD_TAC;
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
      DISCH_THEN(fun th ->
        MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                       `a4:A`; `a6:A`; `u:A`; `ring_0 f:A`; `ring_0 f:A`;
                       `ring_0 f:A`] EC_COV_GROUP_ISOMORPHISM) THEN
        REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[RING_0];
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[ec_cov_point; injectivity "option"; PAIR_EQ] THEN
      CONJ_TAC THEN UNDISCH_TAC `~(u:A = ring_0 f)` THEN
      EC_DEV_KEEP_TAC THEN FIELD_TAC]) in
  let EC_DEV_POWMOD = prove
   (`!G (x:A) p n. x IN group_carrier G /\ group_pow G x p = group_id G
          ==> group_pow G x (n MOD p) = group_pow G x n`,
    (* Library/grouptheory.ml *)
    ACCEPT_TAC GROUP_POW_MOD) in
  let EC_DEV_COMMON = prove
   (`!G (sg:A->A) p P Q.
       abelian_group G /\ group_homomorphism(G,G) sg /\ prime p /\
       P IN group_carrier G /\ Q IN group_carrier G /\
       group_pow G P p = group_id G /\ group_pow G Q p = group_id G /\
       (!i j i' j'. i < p /\ j < p /\ i' < p /\ j' < p /\
          group_mul G (group_pow G P i) (group_pow G Q j) =
          group_mul G (group_pow G P i') (group_pow G Q j')
          ==> i = i' /\ j = j') /\
       (!x. x IN group_carrier G /\ ~(x = group_id G) /\
            group_pow G x p = group_id G
            ==> ?k. sg x = group_pow G x k)
       ==> ?d. !i j. sg(group_mul G (group_pow G P i) (group_pow G Q j)) =
                     group_pow G (group_mul G (group_pow G P i)
                                              (group_pow G Q j)) d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `0 < p /\ 1 < p` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(P:A = group_id G) /\ ~(Q:A = group_id G) /\
                  ~(group_mul G P Q:A = group_id G)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN DISCH_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`1`; `0`; `0`; `0`]);
        FIRST_ASSUM(MP_TAC o SPECL [`0`; `1`; `0`; `0`]);
        FIRST_ASSUM(MP_TAC o SPECL [`1`; `1`; `0`; `0`])] THEN
      ASM_SIMP_TAC[GROUP_POW_0; GROUP_POW_1; GROUP_POW_ID; GROUP_MUL_LID;
                   GROUP_MUL_RID; GROUP_ID; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_pow G (group_mul G P Q) p:A = group_id G` ASSUME_TAC
    THENL [ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_ID];
           ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `P:A` th) THEN MP_TAC(SPEC `Q:A` th) THEN
      MP_TAC(SPEC `group_mul G P Q:A` th)) THEN
    SIMP_TAC[GROUP_MUL; ASSUME `P:A IN group_carrier G`;
             ASSUME `Q:A IN group_carrier G`] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
    DISCH_THEN(X_CHOOSE_TAC `a:num`) THEN
    SUBGOAL_THEN `group_mul G (group_pow G P a) (group_pow G Q b):A =
                  group_mul G (group_pow G P d) (group_pow G Q d)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`P:A`; `Q:A`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[ABELIAN_GROUP_MUL_POW; ASSUME `abelian_group(G:A group)`;
               ASSUME `P:A IN group_carrier G`;
               ASSUME `Q:A IN group_carrier G`] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `a MOD p = d MOD p /\ b MOD p = d MOD p` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`a MOD p`; `b MOD p`; `d MOD p`; `d MOD p`])
      THEN ASM_REWRITE_TAC[MOD_LT_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[EC_DEV_POWMOD];
      ALL_TAC] THEN
    SUBGOAL_THEN `(sg:A->A) P = group_pow G P d /\ sg Q = group_pow G Q d`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `Q:A`; `p:num`] EC_DEV_POWMOD) THEN
      MP_TAC(ISPECL [`G:A group`; `P:A`; `p:num`] EC_DEV_POWMOD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun thp -> DISCH_THEN(fun thq ->
        ONCE_REWRITE_TAC[GSYM thp; GSYM thq])) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `d:num` THEN REPEAT GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    DISCH_THEN(fun th -> SIMP_TAC[th; GROUP_POW;
      ASSUME `P:A IN group_carrier G`; ASSUME `Q:A IN group_carrier G`]) THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th;
      ASSUME `P:A IN group_carrier G`; ASSUME `Q:A IN group_carrier G`]) THEN
    REWRITE_TAC[ASSUME `(sg:A->A) P = group_pow G P d`;
                ASSUME `(sg:A->A) Q = group_pow G Q d`] THEN
    SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GSYM GROUP_POW_MUL; MULT_AC;
      ASSUME `abelian_group(G:A group)`;
      ASSUME `P:A IN group_carrier G`; ASSUME `Q:A IN group_carrier G`]) in
  let EC_DEV_EP = prove
   (`!f a4 a6 (u:A) p P Q.
       field f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
       (u,ring_0 f,ring_0 f,ring_0 f) IN
       ec_aut(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
       ~(ring_pow f u 2 = ring_1 f) /\ prime p /\
       ec_torsion_basis (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p (P,Q) /\
       (!x. x IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
            group_element_order (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
              x = p
            ==> ?k. ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f) x =
                    group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) x
                        k)
       ==> ?d. !R. R IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p
                   ==> ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f) R =
                       group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                         R d`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `u:A`] EC_DEV_SIGMA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)) =
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
      group_id(ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) = NONE /\
      abelian_group(ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_GROUP; ABELIAN_EC_GROUP; RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!R. R IN ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) p
          ==> R IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
              group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) R p =
              NONE`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
      X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `R:(A#A)option`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(P:(A#A)option) IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p /\
      (Q:(A#A)option) IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_homomorphism
       (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6),
        ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
       (ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ec_points(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
          ~(x = NONE) /\
          group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) x p = NONE
          ==> ?k. ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f) x =
                  group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) x k`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:(A#A)option` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
        `x:(A#A)option`; `p:num`] GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC
       `group_element_order (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0
           f,a4,a6))
         (x:(A#A)option)` o CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
      ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j i' j'.
        i < p /\ j < p /\ i' < p /\ j' < p /\
        group_mul (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
         (group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) P i)
         (group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) Q j) =
        group_mul (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
         (group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) P i')
         (group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) Q j')
        ==> i = i' /\ j = j'`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
        `i:num`; `j:num`] EC_TORSION_COORDS_UNIQUE) THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
        `i':num`; `j':num`] EC_TORSION_COORDS_UNIQUE) THEN
      ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
      `ec_cov_point (f:A ring) (u,ring_0 f,ring_0 f,ring_0 f)`;
      `p:num`; `P:(A#A)option`; `Q:(A#A)option`] EC_DEV_COMMON) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN EXISTS_TAC `d:num` THEN
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`;
      `R:(A#A)option`] EC_TORSION_COORDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC) in
  let EC_DEV_CARD = prove
   (`!f a1 a2 a3 a4 a6 n (P:(A#A)option) Q.
       field f /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
       ==> ec_tors (f,a1,a2,a3,a4,a6) n HAS_SIZE (n * n)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_tors (f,a1,a2,a3,a4,a6) n =
      IMAGE (\c. group_mul (ec_group(f:A ring,a1,a2,a3,a4,a6))
                   (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P (FST c))
                   (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q (SND c)))
            ({i | i < n} CROSS {j | j < n})`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
        `n:num`] EC_TORS_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_torsion_basis]) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM;
        FST; SND] THEN
      X_GEN_TAC `R:(A#A)option` THEN EQ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
          `n:num`; `P:(A#A)option`; `Q:(A#A)option`; `R:(A#A)option`]
          EC_TORSION_COORDS) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_POW]];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    SIMP_TAC[HAS_SIZE_CROSS; HAS_SIZE_NUMSEG_LT] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `n:num`; `P:(A#A)option`; `Q:(A#A)option`; `i:num`; `j:num`]
      EC_TORSION_COORDS_UNIQUE) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `n:num`; `P:(A#A)option`; `Q:(A#A)option`; `i':num`; `j':num`]
      EC_TORSION_COORDS_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]) in
  let EC_DEV_XC = prove
   (`!f a1 a2 a3 a4 a6 (c:A) m x y.
       field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
       a3 IN ring_carrier f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ c IN ring_carrier f /\
       poly_eval f (ec_bigphi (f,a1,a2,a3,a4,a6) (&m)) x =
       ring_mul f c
        (ring_mul f x (poly_eval f (ec_psisq (f,a1,a2,a3,a4,a6) (&m)) x)) /\
       ec_curve (f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
       ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) m = NONE)
       ==> ?y'. group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x,y)) m =
                SOME(ring_mul f c x,y')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
     [UNDISCH_TAC `ec_curve (f,a1,a2,a3,a4,a6) (SOME(x:A,y))` THEN
      REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `x:A`; `y:A`; `m:num`] EC_DEV_XMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y':A` SUBST1_TAC))
        THEN
    EXISTS_TAC `y':A` THEN REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    ASM_REWRITE_TAC[ring_div] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL; RING_INV; POLY_EVAL;
      FIELD_MUL_RINV; RING_MUL_RID]) in
  let EC_DEV_ITER = prove
   (`!f a4 a6 (c:A) m q S.
       field f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
       c IN ring_carrier f /\ ring_pow f c 6 = ring_1 f /\
       2 <= m /\ prime q /\ m EXP 6 + 1 < q /\
       S IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) q /\ ~(S = NONE) /\
       (!x y. ec_curve (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x,y)) /\
              ~(group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                  (SOME(x,y)) m = NONE)
              ==> ?y'. group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                         (SOME(x,y)) m = SOME(ring_mul f c x,y'))
       ==> F`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)) =
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
      group_id(ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) = NONE /\
      group_inv(ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) =
      ec_neg(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_GROUP; RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!R. R IN ec_points(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)
          ==> ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) R`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `R:(A#A)option`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular; RING_0] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(S:(A#A)option) IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
      group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) S q = NONE`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(S:(A#A)option) IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) q` THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `S:(A#A)option`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_element_order (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
       (S:(A#A)option) = q`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
        `S:(A#A)option`; `q:num`] GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC
       `group_element_order (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0
           f,a4,a6))
         (S:(A#A)option)` o CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
      ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `m < m EXP 6` ASSUME_TAC THENL
     [MP_TAC(SPECL [`m:num`; `1`; `6`] LT_EXP) THEN REWRITE_TAC[EXP_1] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. ~(q divides m EXP n)` ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(q:num) divides m` MP_TAC THENL
       [UNDISCH_TAC `q divides m EXP n` THEN UNDISCH_TAC `prime q` THEN
        MESON_TAC[PRIME_DIVEXP];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ~(group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)) S
             (m EXP n) = NONE)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL
       [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
        `S:(A#A)option`; `m EXP n`] GROUP_POW_EQ_ID) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?x0:A y0:A. (S:(A#A)option) = SOME(x0,y0)`
    (X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` SUBST_ALL_TAC)) THENL
     [MP_TAC(ISPEC `S:(A#A)option` (cases "option")) THEN
      ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
       `SOME(x0:A,y0:A) IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)`)) THEN
      REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j x y. group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                (SOME(x0,y0)) (m EXP j) = SOME(x,y)
              ==> ?y'. group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                         (SOME(x0,y0)) (m EXP SUC j) = SOME(ring_mul f c x,y')`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
          (SOME(x0,y0)) (m EXP SUC j) =
        group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
          (SOME(x:A,y:A)) m`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
            (SOME(x0,y0)) (m EXP j) = SOME(x:A,y:A)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[GROUP_POW_POW; EXP; MULT_SYM];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC
         `group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
            (SOME(x0,y0)) (m EXP j) = SOME(x:A,y:A)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL
         [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
          `SOME(x0:A,y0:A)`; `m EXP j`] GROUP_POW) THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
            (SOME(x0,y0)) (m EXP SUC j) =
          group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
            (SOME(x:A,y:A)) m` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ?y'. group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                 (SOME(x0,y0)) (m EXP j) =
               SOME(ring_mul f (ring_pow f c j) x0,y')`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [EXISTS_TAC `y0:A` THEN
        MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
          `SOME(x0:A,y0:A)`] GROUP_POW_1) THEN
        ASM_REWRITE_TAC[EXP; ring_pow] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LID];
        FIRST_X_ASSUM(X_CHOOSE_THEN `yj:A` (fun th ->
          FIRST_ASSUM(MP_TAC o C MATCH_MP th))) THEN
        DISCH_THEN(X_CHOOSE_TAC `y':A`) THEN
        EXISTS_TAC `y':A` THEN ASM_REWRITE_TAC[ring_pow] THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `y6:A` o SPEC `6`) THEN
    SUBGOAL_THEN
     `group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
        (SOME(x0,y0)) (m EXP 6) = SOME(x0,y6)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_curve(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x0,y0)) /\
      ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x0,y6))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THENL
       [ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
            (SOME(x0,y0)) (m EXP 6) = SOME(x0,y6)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPECL
         [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
          `SOME(x0:A,y0:A)`; `m EXP 6`] GROUP_POW) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y6:A) IN ring_carrier f` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ec_curve(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x0,y6))` THEN
      REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `x0:A`; `y0:A`; `y6:A`] EC_CURVE_SAME_X) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_0]; ALL_TAC] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
        `SOME(x0:A,y0:A)`; `m EXP 6`; `1`] GROUP_POW_EQ) THEN
      ASM_SIMP_TAC[GROUP_POW_1; RING_MUL_LID] THEN DISCH_TAC THEN
      SUBGOAL_THEN `m EXP 6 = 1` MP_TAC THENL
       [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `q:num` THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        REWRITE_TAC[EXP_EQ_1] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `y6 = ring_neg f (y0:A)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`(y6:A) IN ring_carrier f`; `(y0:A) IN ring_carrier f`;
        `(x0:A) IN ring_carrier f`] THEN
      RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
        (SOME(x0,y0)) (m EXP 6 + 1) = NONE`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; RING_MUL_LID] THEN
      SUBGOAL_THEN
       `SOME(x0:A,ring_neg f y0) =
        ec_neg(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x0,y0))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[ec_neg; RING_MUL_LZERO; RING_ADD_RZERO; RING_0];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
        `SOME(x0:A,y0:A)`] GROUP_MUL_LINV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
      `SOME(x0:A,y0:A)`; `m EXP 6 + 1`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    ASM_ARITH_TAC) in
  let EC_DEV_ONE = prove
   (`!f a4 a6 (c:A) q P Q.
       field f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
       c IN ring_carrier f /\ ~(c = ring_1 f) /\ prime q /\
       ec_torsion_basis (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) q (P,Q) /\
       (!x y. ec_curve (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x,y)) /\
              ~(group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                  (SOME(x,y)) 1 = NONE)
              ==> ?y'. group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                         (SOME(x,y)) 1 = SOME(ring_mul f c x,y'))
       ==> F`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `integral_domain (f:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)) =
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_GROUP; RING_0]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `q:num`; `P:(A#A)option`; `Q:(A#A)option`]
      EC_DEV_CARD) THEN
    ASM_REWRITE_TAC[RING_0; HAS_SIZE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `poly_var f one:(1->num)->A`;
      `ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) q DELETE NONE`]
      EC_DEV_POINTS_ROOTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_VAR; SUBSET_UNIV];
        REWRITE_TAC[POLY_RING] THEN
        DISCH_THEN(MP_TAC o BETA_RULE o
          AP_TERM `\p:(1->num)->A. poly_eval (f:A ring) p (ring_1 f)`) THEN
        ASM_SIMP_TAC[POLY_EVAL_VAR; POLY_EVAL_0; RING_1; FIELD_NONTRIVIAL];
        ALL_TAC] THEN
      REWRITE_TAC[IN_DELETE; ec_tors; IN_ELIM_THM] THEN
      X_GEN_TAC `z:(A#A)option` THEN STRIP_TAC THEN
      SUBGOAL_THEN `?x:A y:A. (z:(A#A)option) = SOME(x,y)`
       (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC)) THENL
       [MP_TAC(ISPEC `z:(A#A)option` (cases "option")) THEN
        ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
       [UNDISCH_TAC
         `ec_curve(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x,y))` THEN
        REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[POLY_EVAL_VAR] THEN
      SUBGOAL_THEN
       `SOME(x:A,y:A) IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)`
      ASSUME_TAC THENL
       [REWRITE_TAC[IN] THEN
        MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
          `a4:A`; `a6:A`; `SOME(x:A,y:A)`] EC_POINTS_NONSINGULAR) THEN
        ASM_REWRITE_TAC[ec_nonsingular; RING_0];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
        `SOME(x:A,y:A)`] GROUP_POW_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[distinctness "option"; injectivity "option"; PAIR_EQ] THEN
      DISCH_THEN(X_CHOOSE_THEN `y':A` (MP_TAC o CONJUNCT1)) THEN
      SUBGOAL_THEN `ring_sub f c (ring_1 f) IN ring_carrier (f:A ring)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_sub f c (ring_1 f):A`; `x:A`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      MP_TAC(ISPECL [`f:A ring`; `c:A`; `ring_1 f:A`] RING_SUB_EQ_0) THEN
      ASM_REWRITE_TAC[RING_1; RING_SUB] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MAP_EVERY UNDISCH_TAC
       [`(c:A) IN ring_carrier f`; `(x:A) IN ring_carrier f`] THEN
      RING_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_DEG_VAR; FIELD_NONTRIVIAL; CARD_DELETE; FINITE_DELETE]
        THEN
    REPEAT COND_CASES_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    MP_TAC(SPECL [`2`; `q:num`; `2`; `q:num`] LE_MULT2) THEN ARITH_TAC) in
  let EC_DEV_FNZ = prove
   (`!f a4 a6 (c:A) m.
       algebraically_closed_field f /\
       a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
       c IN ring_carrier f /\ ring_pow f c 6 = ring_1 f /\ ~(c = ring_1 f) /\
       1 <= m
       ==> ~(ring_sub (poly_ring f (:1))
               (ec_bigphi (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))
               (ring_mul (poly_ring f (:1)) (poly_const f c)
                 (ring_mul (poly_ring f (:1)) (poly_var f one)
                   (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)))) =
             ring_0 (poly_ring f (:1)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (f:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_polynomial f
        (ec_bigphi (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)) /\
      ring_polynomial f (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `&m:int`] EC_BIGPHI_IN_POLY) THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `&m:int`] EC_PSISQ_IN_POLY) THEN
      ASM_REWRITE_TAC[RING_0; POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier f
            ==> poly_eval f (ec_bigphi (f,ring_0 f,ring_0 f,ring_0 f,a4,a6)
                (&m))
                  x =
                ring_mul f c
                 (ring_mul f x
                   (poly_eval f
                     (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)) x))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o BETA_RULE o
        AP_TERM `\p:(1->num)->A. poly_eval (f:A ring) p x` o
        REWRITE_RULE[POLY_RING_CLAUSES]) THEN
      ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_MUL; POLY_EVAL_CONST; POLY_EVAL_VAR;
        POLY_EVAL_0; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
        RING_POLYNOMIAL_VAR; RING_SUB_EQ_0; POLY_EVAL; RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. ec_curve (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x,y)) /\
            ~(group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                (SOME(x,y)) m = NONE)
            ==> ?y'. group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                       (SOME(x,y)) m = SOME(ring_mul f c x,y')`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
       [UNDISCH_TAC
         `ec_curve (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x,y))` THEN
        REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC EC_DEV_XC THEN ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    MP_TAC(SPEC `m EXP 6 + 1 + ring_char(f:A ring)` EUCLID) THEN
    REWRITE_TAC[GT] THEN DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(ring_char (f:A ring) divides q)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `ring_char (f:A ring) = 1 \/ ring_char f = q` MP_TAC THENL
       [ASM_MESON_TAC[prime]; ALL_TAC] THEN
      STRIP_TAC THENL
       [ASM_SMT_TAC[RING_CHAR_EQ_1; TRIVIAL_RING_10; FIELD_NONTRIVIAL];
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `q:num`] EC_TORSION_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`))
        THEN
    ASM_CASES_TAC `m = 1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `c:A`; `q:num`;
        `P:(A#A)option`; `Q:(A#A)option`] EC_DEV_ONE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?S. S IN ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) q /\
          ~(S = NONE)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `q:num`; `P:(A#A)option`; `Q:(A#A)option`]
        EC_DEV_CARD) THEN
      ASM_REWRITE_TAC[RING_0; HAS_SIZE] THEN STRIP_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `~((s:(A#A)option->bool) SUBSET {a}) ==> ?x. x IN s /\ ~(x = a)`) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) q`;
        `{NONE:(A#A)option}`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      MP_TAC(SPECL [`2`; `q:num`; `2`; `q:num`] LE_MULT2) THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `c:A`; `m:num`; `q:num`;
      `S:(A#A)option`] EC_DEV_ITER) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC) in
  let EC_DEV_XROOT = prove
   (`!f a4 a6 (c:A) m x y y'.
       field f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
       c IN ring_carrier f /\
       ec_curve (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x,y)) /\
       group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) (SOME(x,y)) m =
       SOME(ring_mul f c x,y')
       ==> poly_eval f
            (ring_sub (poly_ring f (:1))
               (ec_bigphi (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))
               (ring_mul (poly_ring f (:1)) (poly_const f c)
                 (ring_mul (poly_ring f (:1)) (poly_var f one)
                   (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)))))
            x = ring_0 f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
     [UNDISCH_TAC
       `ec_curve (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x,y))` THEN
      REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_polynomial f
        (ec_bigphi (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)) /\
      ring_polynomial f (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `&m:int`] EC_BIGPHI_IN_POLY) THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `&m:int`] EC_PSISQ_IN_POLY) THEN
      ASM_REWRITE_TAC[RING_0; POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `x:A`; `y:A`; `m:num`] EC_DEV_XMUL) THEN
    ASM_REWRITE_TAC[RING_0; distinctness "option"] THEN
    REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `y'':A` (MP_TAC o CONJUNCT1))) THEN
    DISCH_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_MUL; POLY_EVAL_CONST; POLY_EVAL_VAR;
      RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR] THEN
    SUBGOAL_THEN
     `poly_eval f (ec_bigphi (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))
        x =
      ring_mul f
       (ring_div f
         (poly_eval f (ec_bigphi (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)) x)
         (poly_eval f (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)) x))
       (poly_eval f (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
        RING_MUL_RID; POLY_EVAL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; POLY_EVAL; RING_MUL_ASSOC]) in
  let EC_DEV_DEGF = prove
   (`!f a4 a6 (c:A) m.
       field f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       c IN ring_carrier f /\ 1 <= m
       ==> poly_deg f
            (ring_sub (poly_ring f (:1))
               (ec_bigphi (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))
               (ring_mul (poly_ring f (:1)) (poly_const f c)
                 (ring_mul (poly_ring f (:1)) (poly_var f one)
                   (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))))) <=
           m EXP 2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_polynomial f
        (ec_bigphi (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)) /\
      ring_polynomial f (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `&m:int`] EC_BIGPHI_IN_POLY) THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `&m:int`] EC_PSISQ_IN_POLY) THEN
      ASM_REWRITE_TAC[RING_0; POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `&m:int`] EC_PSISQ_DEG) THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `&m:int`] EC_BIGPHI_DEG) THEN
    ASM_REWRITE_TAC[RING_0; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `poly_deg f (poly_var f one:(1->num)->A) <= 1` ASSUME_TAC THENL
     [REWRITE_TAC[POLY_DEG_VAR] THEN COND_CASES_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `1 <= m EXP 2` ASSUME_TAC THENL
     [REWRITE_TAC[EXP_2] THEN
      MP_TAC(SPECL [`1`; `m:num`; `1`; `m:num`] LE_MULT2) THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MP_TAC(ISPECL [`f:A ring`;
      `ec_bigphi (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)`;
      `poly_mul f (poly_const f c)
        (poly_mul f (poly_var f one)
          (ec_psisq (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)))`]
      POLY_DEG_SUB_LE) THEN
    MP_TAC(ISPECL [`f:A ring`; `poly_const f (c:A):(1->num)->A`;
      `poly_mul f (poly_var f one)
        (ec_psisq (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))`]
      POLY_DEG_MUL_LE) THEN
    MP_TAC(ISPECL [`f:A ring`; `poly_var f one:(1->num)->A`;
      `ec_psisq (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)`]
      POLY_DEG_MUL_LE) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
      RING_POLYNOMIAL_VAR; POLY_DEG_CONST] THEN
    REWRITE_TAC[MAX] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC) in
  let EC_DEV_MPOW = prove
   (`!f a4 a6 (c:A) p d S.
       field f /\ a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
       ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) = ring_0 f) /\
       c IN ring_carrier f /\ prime p /\
       S IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p /\ ~(S = NONE) /\
       (!x y. SOME(x,y) IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p
              ==> ?y1. group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                         (SOME(x,y)) d = SOME(ring_mul f c x,y1))
       ==> ?m. 1 <= m /\ 2 * m <= p /\
               !x y. SOME(x,y) IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p
                     ==> ?y'. group_pow
                                (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                                (SOME(x,y)) m = SOME(ring_mul f c x,y')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)) =
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
      group_id(ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) = NONE /\
      group_inv(ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) =
      ec_neg(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_GROUP; RING_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!R. R IN ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) p
          ==> R IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
              group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) R p =
              NONE`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `R:(A#A)option`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. SOME(x,y) IN ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) p
            ==> ?y1. group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                       (SOME(x,y)) (d MOD p) = SOME(ring_mul f c x,y1)`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
       `SOME(x:A,y:A) IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p`)) THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
        `SOME(x:A,y:A)`; `p:num`; `d:num`] EC_DEV_POWMOD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(d MOD p = 0) /\ d MOD p < p` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `?x0:A y0:A. (S:(A#A)option) = SOME(x0,y0)`
        (X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` SUBST_ALL_TAC)) THENL
         [MP_TAC(ISPEC `S:(A#A)option` (cases "option")) THEN
          ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`x0:A`; `y0:A`]) THEN
        ASM_REWRITE_TAC[GROUP_POW_0; distinctness "option"];
        ASM_MESON_TAC[DIVISION; ARITH_RULE `2 <= p ==> ~(p = 0)`]];
      ALL_TAC] THEN
    ASM_CASES_TAC `2 * d MOD p <= p` THENL
     [EXISTS_TAC `d MOD p` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `p - d MOD p` THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y1:A`) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `SOME(x:A,y:A) IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p`)) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
      `SOME(x:A,y:A)`; `d MOD p`] GROUP_POW) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
      `SOME(x:A,y:A)`; `p - d MOD p`] GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `group_mul (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
        (SOME(ring_mul f c x,y1))
        (group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
          (SOME(x,y)) (p - d MOD p)) = NONE`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
        `SOME(x:A,y:A)`; `d MOD p`; `p - d MOD p`] GROUP_POW_ADD) THEN
      ASM_SIMP_TAC[ARITH_RULE `d MOD p < p ==> d MOD p + (p - d MOD p) = p`]
          THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6)`;
      `SOME(ring_mul f c x:A,y1:A)`;
      `group_pow (ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6))
         (SOME(x:A,y:A)) (p - d MOD p)`] GROUP_LINV_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ec_neg; injectivity "option"; PAIR_EQ] THEN MESON_TAC[]) in
  prove
   (`!f a4 a6 (u:A) p E.
      algebraically_closed_field f /\ ~(ring_char f = 2) /\
      a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
      E = (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
      ~(ec_disc E = ring_0 f) /\
      (u,ring_0 f,ring_0 f,ring_0 f) IN ec_aut E /\
      ~(ring_pow f u 2 = ring_1 f) /\
      prime p /\ ~(ring_char f divides p)
      ==> ?x. x IN ec_points E /\
              group_element_order (ec_group E) x = p /\
              !k. ~(ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f) x =
                    group_pow (ec_group E) x k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `field (f:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `p:num`] EC_TORSION_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[RING_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`))
        THEN
    MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `u:A`] EC_DEV_SIGMA) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `c = ring_inv f (ring_pow f (u:A) 2)` THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> (~p ==> F)`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN ec_points(f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) /\
          group_element_order (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
            x = p
          ==> ?k. ec_cov_point f (u,ring_0 f,ring_0 f,ring_0 f) x =
                  group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6)) x k`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `u:A`; `p:num`;
      `P:(A#A)option`; `Q:(A#A)option`] EC_DEV_EP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
    SUBGOAL_THEN
     `!x y. SOME(x,y) IN ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) p
            ==> ?y1. group_pow (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a4,a6))
                       (SOME(x,y)) d = SOME(ring_mul f c x,y1)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `SOME(x:A,y:A) IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p` THEN
        REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve] THEN SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x:A,y:A)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[injectivity "option"; PAIR_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?S. S IN ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) p /\
          ~(S = NONE)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
        EC_DEV_CARD) THEN
      ASM_REWRITE_TAC[RING_0; HAS_SIZE] THEN STRIP_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `~((s:(A#A)option->bool) SUBSET {a}) ==> ?x. x IN s /\ ~(x = a)`) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) p`;
        `{NONE:(A#A)option}`] CARD_SUBSET) THEN
      ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      MP_TAC(SPECL [`2`; `p:num`; `2`; `p:num`] LE_MULT2) THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `c:A`; `p:num`; `d:num`;
      `S:(A#A)option`] EC_DEV_MPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)
        THEN
    SUBGOAL_THEN
     `ring_polynomial f
        (ec_bigphi (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m)) /\
      ring_polynomial f (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `&m:int`] EC_BIGPHI_IN_POLY) THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `a4:A`; `a6:A`; `&m:int`] EC_PSISQ_IN_POLY) THEN
      ASM_REWRITE_TAC[RING_0; POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`;
      `ring_sub (poly_ring f (:1))
         (ec_bigphi (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))
         (ring_mul (poly_ring f (:1)) (poly_const f c)
           (ring_mul (poly_ring f (:1)) (poly_var f one)
             (ec_psisq (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) (&m))))`;
      `ec_tors (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) p DELETE NONE`]
      EC_DEV_POINTS_ROOTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[POLY_RING_CLAUSES; POLY_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
        ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_MUL;
          RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
        MATCH_MP_TAC EC_DEV_FNZ THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `z:(A#A)option` THEN STRIP_TAC THEN
      SUBGOAL_THEN `?x:A y:A. (z:(A#A)option) = SOME(x,y)`
       (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC)) THENL
       [MP_TAC(ISPEC `z:(A#A)option` (cases "option")) THEN
        ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ec_curve (f:A ring,ring_0 f,ring_0 f,ring_0 f,a4,a6) (SOME(x,y))`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `SOME(x:A,y:A) IN ec_tors (f,ring_0 f,ring_0 f,ring_0 f,a4,a6) p` THEN
        REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `y':A`) THEN
      MATCH_MP_TAC EC_DEV_XROOT THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `y':A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a4:A`; `a6:A`; `c:A`; `m:num`] EC_DEV_DEGF) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `a4:A`; `a6:A`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
      EC_DEV_CARD) THEN
    ASM_REWRITE_TAC[RING_0; HAS_SIZE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CARD_DELETE; FINITE_DELETE] THEN REWRITE_TAC[EXP_2] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    MP_TAC(SPECL [`2`; `p:num`; `2`; `p:num`] LE_MULT2) THEN
    MP_TAC(SPECL [`2 * m`; `p:num`; `2 * m`; `p:num`] LE_MULT2) THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ARITH_TAC);;

(* Proof: char <> 2: y^2 = x^3 - x with (i,0,0,0), i^2 = -1                  *)
(* (EC_COV_SCALAR_SQ_NEG_EQ_SELF), the helper and                            *)
(* TORSION_BASIS_ENDOMORPHISM_IMAGE give (P, sigma P); char 2: y^2 + y = x^3 *)
(* (j = 0 = 1728) with io = (1,1,1,w) of EC_AUT_CHAR2_0_MAPS.                *)
(* Degenerate sanity: n = 1: P = Q = NONE is a basis of E[1] and             *)
(* NONE -> NONE = -NONE; n = 0 is excluded (ring_char f divides 0).          *)
(* Small check, char 0, y^2 = x^3 - x, n = 2, (u,r,s,t) = (i,0,0,0):         *)
(* (x,y) -> (-x,i y); P = (1,0) -> Q = (-1,0) -> (1,0) = P = -P.             *)
let EC_J1728_TORSION_BASIS_ORDER_FOUR =
  let EC_DEV_KEEP_TAC =
    let keep c = match c with
        Comb(Comb(Const("IN",_),_),Comb(Const("ring_carrier",_),_)) -> true
      | Comb(Const("field",_),_) -> true
      | _ -> false in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> not(keep(concl th))))) in
  let EC_DEV_J_BASIS = prove
   (`!f a1 a2 a3 a4 a6 (sg:(A#A)option->(A#A)option) n.
       algebraically_closed_field f /\ ~(ring_char f divides n) /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
       a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
       a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       group_endomorphism (ec_group(f,a1,a2,a3,a4,a6)) sg /\
       (!P. P IN ec_points(f,a1,a2,a3,a4,a6)
            ==> sg(sg P) = group_inv (ec_group(f,a1,a2,a3,a4,a6)) P) /\
       (!p. prime p /\ p divides n
            ==> ?x. x IN ec_points(f,a1,a2,a3,a4,a6) /\
                    group_element_order (ec_group(f,a1,a2,a3,a4,a6)) x = p /\
                    !k. ~(sg x = group_pow (ec_group(f,a1,a2,a3,a4,a6)) x k))
       ==> ?P Q. ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
                 sg P = Q /\
                 sg Q = group_inv (ec_group(f,a1,a2,a3,a4,a6)) P`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `group_homomorphism (ec_group(f,a1,a2,a3,a4,a6),ec_group(f,a1,a2,a3,a4,a6))
                         (sg:(A#A)option->(A#A)option)`
    ASSUME_TAC THENL [ASM_MESON_TAC[group_endomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f,a1,a2,a3,a4,a6)) = ec_points(f,a1,a2,a3,a4,a6) /\
      group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE:(A#A)option`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!R:(A#A)option. R IN ec_tors(f,a1,a2,a3,a4,a6) n <=>
          R IN ec_points(f,a1,a2,a3,a4,a6) /\
          group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n = NONE`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `R:(A#A)option`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
      EC_TORSION_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; ec_torsion_basis] THEN
    MAP_EVERY X_GEN_TAC [`P0:(A#A)option`; `Q0:(A#A)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `sg:(A#A)option->(A#A)option`; `n:num`;
                   `P0:(A#A)option`; `Q0:(A#A)option`]
      TORSION_BASIS_ENDOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(sg:(A#A)option->(A#A)option) P IN ec_points(f,a1,a2,a3,a4,a6) /\
      group_pow (ec_group(f,a1,a2,a3,a4,a6)) (sg P) n = NONE`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `sg:(A#A)option->(A#A)option`]
        GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`P:(A#A)option`; `n:num`]) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`P:(A#A)option`; `(sg:(A#A)option->(A#A)option) P`] THEN
    ASM_SIMP_TAC[ec_torsion_basis]) in
  let EC_DEV_J_DBL = prove
   (`!f i x y:A.
       field f /\ i IN ring_carrier f /\
       ring_pow f i 2 = ring_neg f (ring_1 f) /\
       x IN ring_carrier f /\ y IN ring_carrier f
       ==> ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f)
             (ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y))) =
           ec_cov_point f (ring_neg f (ring_1 f),ring_0 f,
                           ring_neg f (ring_0 f),ring_neg f (ring_0 f))
             (SOME(x,y))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(i:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow f (ring_0 f:A) 2 = ring_neg f (ring_1 f)` THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    REWRITE_TAC[ec_cov_point; injectivity "option"; PAIR_EQ] THEN
    CONJ_TAC THEN
    UNDISCH_TAC `ring_pow f (i:A) 2 = ring_neg f (ring_1 f)` THEN
    UNDISCH_TAC `~(i:A = ring_0 f)` THEN
    EC_DEV_KEEP_TAC THEN FIELD_TAC) in
  let EC_DEV_J_C2 = prove
   (`!f n.
      algebraically_closed_field f /\ ring_char f = 2 /\
      ~(ring_char f divides n)
      ==> ?a1 a2 a3 a4 a6 u r s t:A P Q.
            a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
            a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
            a6 IN ring_carrier f /\
            ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728 /\
            (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
            ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
            ec_cov_point f (u,r,s,t) P = Q /\
            ec_cov_point f (u,r,s,t) Q =
            group_inv (ec_group(f,a1,a2,a3,a4,a6)) P`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(f:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?w:A. w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\ ~(w = ring_1 f)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `3`]
        ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
      ASM_REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 f:A` o MATCH_MP (MESON[CARD_SUBSET;
        FINITE_SING; CARD_SING; HAS_SIZE; ARITH_RULE `~(3 <= 1)`]
       `!s a:A. s HAS_SIZE 3 ==> ~(s SUBSET {a})`) o CONJUNCT1) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                  ring_neg f (ring_of_num f 27):A` ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                    ring_0 f:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
      REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_jinv(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                  ring_of_num f 1728:A` ASSUME_TAC THENL
     [SUBGOAL_THEN `ec_c4(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                    ring_0 f:A` ASSUME_TAC THENL
       [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN EC_DEV_KEEP_TAC THEN RING_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[ec_jinv] THEN ASM_SIMP_TAC[EC_CHAR23_1728] THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_NEG; RING_OF_NUM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `w:A`;
      `(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):A ring#A#A#A#A#A`]
      EC_AUT_CHAR2_0_POINT_MAPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `w:A`; `n:num`;
      `(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):A ring#A#A#A#A#A`]
      EC_AUT_CHAR2_0_MAPS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:(A#A)option->(A#A)option`
     (X_CHOOSE_THEN `io:(A#A)option->(A#A)option`
       (MP_TAC o funpow 3 CONJUNCT2))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `1`)
      (MP_TAC o funpow 3 CONJUNCT2)) THEN
    ASM_SIMP_TAC[GROUP_POW_1; EC_COV_GROUP; IN_EC_COVS; RING_1; RING_0;
                 FIELD_NONTRIVIAL] THEN
    REWRITE_TAC[ONE; ITER] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
      `ring_0 f:A`; `ring_0 f:A`;
      `ec_cov_point f (ring_1 f,ring_1 f,ring_1 f,w:A)`; `n:num`]
      EC_DEV_J_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0; RING_1] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
          MATCH_MP_TAC EC_AUT_POINTS THEN
          ASM_REWRITE_TAC[RING_0; RING_1] THEN NO_TAC) THEN
      TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
     (X_CHOOSE_THEN `Q:(A#A)option` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `ring_1 f:A`; `ring_1 f:A`; `ring_1 f:A`; `w:A`;
      `P:(A#A)option`; `Q:(A#A)option`] THEN
    ASM_REWRITE_TAC[RING_0; RING_1]) in
  let EC_DEV_J_ODD = prove
   (`!f n.
      algebraically_closed_field f /\ ~(ring_char f = 2) /\
      ~(ring_char f divides n)
      ==> ?a1 a2 a3 a4 a6 u r s t:A P Q.
            a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
            a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
            a6 IN ring_carrier f /\
            ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728 /\
            (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
            ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
            ec_cov_point f (u,r,s,t) P = Q /\
            ec_cov_point f (u,r,s,t) Q =
            group_inv (ec_group(f,a1,a2,a3,a4,a6)) P`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(f:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_1 f):A`; `2`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1; ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(i:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow f (ring_0 f:A) 2 = ring_neg f (ring_1 f)` THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow f (i:A) 2 = ring_1 f)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FIELD_ONE_NE_NEG_ONE]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 f:A)` ASSUME_TAC THENL
     [MP_TAC(ISPEC `f:A ring` FIELD_ONE_NE_NEG_ONE) THEN
      ASM_REWRITE_TAC[CONTRAPOS_THM] THEN EC_DEV_KEEP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1
        f),ring_0 f) IN ring_carrier f /\
                  ~(ec_disc (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1
                      f),ring_0 f) = ring_0 f:A)` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ec_disc (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1
         f),ring_0 f) =
        ring_pow f (ring_of_num f 2) 6:A`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
        EC_DEV_KEEP_TAC THEN RING_TAC;
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_POW; RING_OF_NUM; ARITH_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_jinv (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1
        f),ring_0 f) = ring_of_num f 1728:A` ASSUME_TAC THENL
     [REWRITE_TAC[ec_jinv; ring_div] THEN
      SUBGOAL_THEN `ring_pow f (ec_c4 (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f
          (ring_1 f),ring_0 f)) 3 =
                    ring_mul f (ring_of_num f 1728) (ec_disc (f,ring_0 f,ring_0
                        f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)):A`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
        EC_DEV_KEEP_TAC THEN RING_TAC;
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_OF_NUM; RING_INV;
                     FIELD_MUL_RINV; RING_MUL_RID]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(i:A,ring_0 f,ring_0 f,ring_0 f) IN ec_aut (f:A ring,ring_0
        f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)` ASSUME_TAC
    THENL
     [REWRITE_TAC[IN_EC_AUT; IN_EC_COVS] THEN
      ASM_SIMP_TAC[RING_0; RING_NEG; RING_1; EC_COV_SCALAR_SQ_NEG_EQ_SELF];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `ring_neg f (ring_1 f):A`; `ring_0 f:A`;
      `ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f:A)`; `n:num`]
      EC_DEV_J_BASIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_0; RING_1; RING_NEG] THEN REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
          MATCH_MP_TAC EC_AUT_POINTS THEN
          ASM_SIMP_TAC[RING_0; RING_1; RING_NEG] THEN NO_TAC) THEN
      TRY(X_GEN_TAC `p:num` THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_1 f):A`; `ring_0 f:A`;
            `i:A`; `p:num`; `(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1
                f),ring_0 f):A ring#A#A#A#A#A`]
            EC_AUT_SHORT_NONSCALAR) THEN
          DISCH_THEN MATCH_MP_TAC THEN
          ASM_SIMP_TAC[RING_NEG; RING_1; RING_0] THEN
          ASM_MESON_TAC[DIVIDES_TRANS] THEN NO_TAC) THEN
      X_GEN_TAC `P:(A#A)option` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
        `ring_neg f (ring_1 f):A`; `ring_0 f:A`; `P:(A#A)option`]
        EC_COV_POINT_NEG_ONE) THEN
      ASM_SIMP_TAC[RING_NEG; RING_1; RING_0] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPEC `P:(A#A)option` (cases "option")) THEN
      REWRITE_TAC[EXISTS_PAIR_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [REWRITE_TAC[ec_cov_point];
        MATCH_MP_TAC EC_DEV_J_DBL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(P:(A#A)option) IN ec_points (f,ring_0 f,ring_0 f,ring_0
            f,ring_neg f (ring_1 f),ring_0 f)` THEN
        ASM_REWRITE_TAC[IN; ec_points; ec_curve] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
     (X_CHOOSE_THEN `Q:(A#A)option` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_neg f (ring_1 f):A`;
      `ring_0 f:A`; `i:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `P:(A#A)option`; `Q:(A#A)option`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG]) in
  prove
   (`!f n.
      algebraically_closed_field f /\ ~(ring_char f divides n)
      ==> ?a1 a2 a3 a4 a6 u r s t:A P Q.
            a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
            a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
            a6 IN ring_carrier f /\
            ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728 /\
            (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
            ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
            ec_cov_point f (u,r,s,t) P = Q /\
            ec_cov_point f (u,r,s,t) Q =
            group_inv (ec_group(f,a1,a2,a3,a4,a6)) P`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `ring_char(f:A ring) = 2` THENL
     [MATCH_MP_TAC EC_DEV_J_C2; MATCH_MP_TAC EC_DEV_J_ODD] THEN
    ASM_REWRITE_TAC[]);;

let EC_AUT_CARD_J0 = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        ~(ring_of_num f 3 = ring_0 f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
            FINITE {u | u IN ring_carrier f /\ ring_pow f u 6 = ring_1 f} /\
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) =
            CARD {u | u IN ring_carrier f /\ ring_pow f u 6 = ring_1 f}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char(f:A ring) = 2) /\ ~(ring_char f = 3)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(ring_of_num f 2 = ring_0(f:A ring))` THEN
    UNDISCH_TAC `~(ring_of_num f 3 = ring_0(f:A ring))` THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_CASES_TAC `ring_char(f:A ring) = 2` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ring_char(f:A ring) = 3` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {u | u IN ring_carrier f /\ ring_pow f u 6 = ring_1(f:A ring)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_XPOW_LIN_0] THEN
    MP_TAC(ISPECL [`f:A ring`; `6`; `ring_0(f:A ring)`; `ring_1(f:A ring)`]
      FIELD_XPOW_LIN_ROOTS_LE) THEN
    ASM_REWRITE_TAC[RING_0; RING_1; ARITH_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_SHORT_FORM) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:A`; `r0:A`; `s0:A`; `t0:A`; `b4:A`; `b6:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ec_isomorphic (f,a1,a2,a3,a4,a6)
                  (f,ring_0 f,ring_0 f,ring_0 f,b4,b6:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_isomorphic] THEN
    MAP_EVERY EXISTS_TAC [`u0:A`; `r0:A`; `s0:A`; `t0:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `b4:A`; `b6:A`]
    EC_ISOMORPHIC_JINV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `b4:A`; `b6:A`; `b4:A`; `b6:A`]
    EC_SHORT_JINV) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(ec_aut(f,a1,a2,a3,a4,a6:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EC_AUT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `b4:A`; `b6:A`]
    EC_AUT_ISOMORPHIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `b4:A`; `b6:A`] EC_SHORT_DISC_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[EC_AUT_SHORT] THEN
  ASM_SIMP_TAC[EC_AUT_SHORT; RING_0] THEN
  SUBGOAL_THEN
   `{u | u IN ring_carrier f /\ ~(u = ring_0 f) /\
         ring_mul f (ring_pow f u 4) (ring_0 f) = ring_0 f /\
         ring_mul f (ring_pow f u 6) b6 = b6} =
    {u | u IN ring_carrier f /\ ring_pow f u 6 = ring_1(f:A ring)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_SELF_EQ; RING_POW; RING_MUL_RZERO] THEN
    ASM_CASES_TAC `x:A = ring_0 f` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ec_jwidth: 3 at j = 0, 2 at j = 1728, else 1.                             *)
(* ------------------------------------------------------------------------- *)

let ec_jwidth = define
 `ec_jwidth (f:A ring) (j:A) =
        if j = ring_0 f then (3:num)
        else if j = ring_of_num f 1728 then 2 else 1`;;

(* The width ec_jwidth is 3 at j = 0 (EC_JWIDTH_ZERO).                       *)

let EC_JWIDTH_ZERO = prove
 (`!(f:A ring) (j:A). j = ring_0 f ==> ec_jwidth f j = (3:num)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ec_jwidth]);;

(* The width ec_jwidth is 2 at j = 1728 when 1728 is not 0 (EC_JWIDTH_1728). *)

let EC_JWIDTH_1728 = prove
 (`!(f:A ring) (j:A).
        j = ring_of_num f 1728 /\ ~(j = ring_0 f) ==> ec_jwidth f j = (2:num)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_jwidth] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]);;

(* The width ec_jwidth is 1 away from j = 0 and j = 1728                     *)
(* (EC_JWIDTH_GENERIC).                                                      *)

let EC_JWIDTH_GENERIC = prove
 (`!(f:A ring) (j:A).
        ~(j = ring_0 f) /\ ~(j = ring_of_num f 1728)
        ==> ec_jwidth f j = (1:num)`,
  SIMP_TAC[ec_jwidth]);;

let EC_AUT_CARD_JWIDTH = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) =
            2 * ec_jwidth f (ec_jinv(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(ring_char(f:A ring) divides 2) /\ ~(ring_char f divides 3) /\
    ~(ring_char f divides 4) /\ ~(ring_char f divides 6)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char(f:A ring) divides 2) /\ ~(ring_char f divides 3)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2; PRIME_3]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_RULE `(4:num) = 2 * 2 /\ (6:num) = 2 * 3`] THEN
    ASM_MESON_TAC[PRIME_DIVPROD];
    ALL_TAC] THEN
  REWRITE_TAC[ec_jwidth] THEN
  ASM_CASES_TAC `ec_jinv(f,a1,a2,a3,a4,a6) = ring_0(f:A ring)` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_AUT_CARD_J0) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ALGCLOSED_ROOTS_OF_UNITY] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_CASES_TAC `ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num(f:A ring) 1728` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_AUT_CARD_J1728) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ALGCLOSED_ROOTS_OF_UNITY] THEN CONV_TAC NUM_REDUCE_CONV;
    MP_TAC(SPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_AUT_GENERIC_CARD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The j = 0 orbit identities on y^2 = x^3 + a6: the points (x,y), (w x,y)   *)
(* and (w^2 x,y) with w^3 = 1 lie on the line Y = y, and the tangent at      *)
(* (0,y) has slope 0.                                                        *)
(* ------------------------------------------------------------------------- *)

let EC_A6_MODEL_ORBIT_ADD_EQ_NEG = prove
 (`!f a6 w x y:A.
        field f /\ a6 IN ring_carrier f /\ w IN ring_carrier f /\
        ring_pow f w 3 = ring_1 f /\ ~(w = ring_1 f) /\
        SOME(x,y) IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6) /\
        SOME(ring_mul f w x,y) IN
        ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6) /\
        SOME(ring_mul f (ring_pow f w 2) x,y) IN
        ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6) /\
        ~(x = ring_0 f)
        ==> group_mul(ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6))
              (SOME(x,y)) (SOME(ring_mul f w x,y)) =
            group_inv(ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6))
              (SOME(ring_mul f (ring_pow f w 2) x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6:A)` THEN
    SIMP_TAC[IN; ec_points; ec_curve];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_GROUP; RING_0] THEN REWRITE_TAC[ec_add; ec_neg] THEN
  SUBGOAL_THEN `~((x:A) = ring_mul f w x)` (fun th -> REWRITE_TAC[th]) THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul f (ring_sub f (w:A) (ring_1 f)) (x:A) = ring_0 f`
    MP_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sub f (ring_mul f (w:A) (x:A)) x` THEN
      CONJ_TAC THENL
       [RING_TAC;
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_SUB_REFL]];
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_1; RING_SUB_EQ_0]];
    ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `ring_div f (ring_sub f (y:A) y) (ring_sub f (ring_mul f (w:A) (x:A)) x) =
    ring_0 f`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ring_div; RING_SUB_REFL; RING_MUL_LZERO; RING_INV; RING_SUB;
                 RING_MUL] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[RING_INV; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f (ring_pow f (w:A) 2) (ring_add f w (ring_1 f)) = ring_0 f`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul f (ring_sub f (w:A) (ring_1 f))
        (ring_add f (ring_pow f w 2) (ring_add f w (ring_1 f))) = ring_0 f`
    MP_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sub f (ring_pow f (w:A) 3) (ring_1 f)` THEN
      CONJ_TAC THENL [RING_TAC; ASM_SIMP_TAC[RING_SUB_REFL; RING_1]];
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUB; RING_1; RING_ADD; RING_POW;
                   RING_SUB_EQ_0]];
    ALL_TAC] THEN
  REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sub f
       (ring_mul f (ring_add f (ring_pow f (w:A) 2) (ring_add f w (ring_1 f)))
          (x:A))
       (ring_add f x (ring_mul f w x))` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN RING_TAC; RING_TAC];
    RING_TAC]);;

let EC_A6_MODEL_ZERO_DOUBLE_EQ_NEG = prove
 (`!f a6 y:A.
        field f /\ a6 IN ring_carrier f /\ ~(ring_of_num f 2 = ring_0 f) /\
        ~(y = ring_0 f) /\
        SOME(ring_0 f,y) IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6)
        ==> group_mul(ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6))
              (SOME(ring_0 f,y)) (SOME(ring_0 f,y)) =
            group_inv(ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6))
              (SOME(ring_0 f,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier f` ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(ring_0 f:A,y:A) IN
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,a6:A)` THEN
    SIMP_TAC[IN; ec_points; ec_curve];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_GROUP; RING_0] THEN REWRITE_TAC[ec_add; ec_neg] THEN
  SUBGOAL_THEN
   `ring_add f (y:A)
     (ring_add f y (ring_add f (ring_mul f (ring_0 f) (ring_0 f)) (ring_0 f))) =
    ring_mul f (ring_of_num f 2) y`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `ring_sub f
     (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f (ring_0 f) 2))
       (ring_add f
         (ring_mul f (ring_of_num f 2) (ring_mul f (ring_0 f) (ring_0 f)))
         (ring_0 f)))
     (ring_mul f (ring_0 f) (y:A)) = ring_0 f`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:A. d IN ring_carrier f ==> ring_div f (ring_0 f) d = ring_0 f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div f (ring_0 f)
     (ring_add f (ring_mul f (ring_of_num f 2) (y:A))
       (ring_add f (ring_mul f (ring_0 f) (ring_0 f)) (ring_0 f))) = ring_0 f`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; RING_0];
    ALL_TAC] THEN
  REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The j = 0 automorphisms in characteristic 3 on y^2 = x^3 - x: the         *)
(* points (x,y), (x + 1,y) and (x - 1,y) lie on the line Y = y, and the      *)
(* automorphisms act as plus or minus the six words in alpha = (i,0,0,0)     *)
(* and beta = (1,1,0,0).                                                     *)
(* ------------------------------------------------------------------------- *)

(* Helper: (x,y), (x + 1,y), (x - 1,y) lie on the line Y = y.                *)
let EC_CHAR3_0_SHIFT_ADD_EQ_NEG = prove
 (`!f x y:A.
        field f /\ ring_char f = 3 /\
        SOME(x,y) IN
        ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)
        ==> group_mul
             (ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                       ring_0 f))
             (SOME(x,y)) (SOME(ring_add f x (ring_1 f),y)) =
            group_inv
             (ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                       ring_0 f))
             (SOME(ring_sub f x (ring_1 f),y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                ring_0 f)` THEN
    SIMP_TAC[IN; ec_points; ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num f 3:A = ring_0 f` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = ring_add f x (ring_1 f))` ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `\z:A. ring_sub f z x`) THEN BETA_TAC THEN
    SUBGOAL_THEN `ring_sub f (ring_add f x (ring_1 f)) x = ring_1 f:A`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EC_GROUP; RING_0; RING_1; RING_NEG] THEN
  REWRITE_TAC[ec_add; ec_neg] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_div f (ring_sub f y y) (ring_sub f (ring_add f x (ring_1 f)) x) =
    ring_0 f:A`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_REFL] THEN REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB; RING_ADD; RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; injectivity "option"; PAIR_EQ] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_add f (ring_sub f x (ring_1 f))
       (ring_mul f (ring_of_num f 3) (ring_neg f x)):A` THEN
    CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC];
    RING_TAC]);;

let EC_AUT_CHAR3_0_WORDS = prove
 (`!f (i:A) E.
        field f /\ ring_char f = 3 /\ i IN ring_carrier f /\
        ring_pow f i 2 = ring_neg f (ring_1 f) /\
        E = (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)
        ==> ?alpha beta.
              group_homomorphism (ec_group E,ec_group E) alpha /\
              group_homomorphism (ec_group E,ec_group E) beta /\
              (!P. P IN ec_points E
                   ==> alpha P =
                       ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f) P) /\
              (!P. P IN ec_points E
                   ==> beta P =
                       ec_cov_point f (ring_1 f,ring_1 f,ring_0 f,ring_0 f)
                                    P) /\
              (!P. P IN ec_points E
                   ==> alpha(alpha P) = group_inv (ec_group E) P) /\
              (!P. P IN ec_points E
                   ==> group_mul (ec_group E)
                        (group_mul (ec_group E) (beta(beta P)) (beta P)) P =
                       group_id (ec_group E)) /\
              (!P. P IN ec_points E
                   ==> alpha(beta P) = beta(beta(alpha P))) /\
              (!u r s t.
                 (u,r,s,t) IN ec_aut E
                 ==> ?m. m IN {I, alpha, beta, beta o beta, alpha o beta,
                               alpha o beta o beta} /\
                         ((!P. P IN ec_points E
                               ==> ec_cov_point f (u,r,s,t) P = m P) \/
                          (!P. P IN ec_points E
                               ==> ec_cov_point f (u,r,s,t) P =
                                   group_inv (ec_group E) (m P)))) /\
              (!m. m IN {I, alpha, beta, beta o beta, alpha o beta,
                         alpha o beta o beta}
                   ==> ?u r s t.
                         (u,r,s,t) IN ec_aut E /\
                         !P. P IN ec_points E
                             ==> ec_cov_point f (u,r,s,t) P = m P)`,
  let RTI = MP_TAC(ASSUME `ring_pow f (i:A) 2 = ring_neg f (ring_1 f)`) THEN
            RING_TAC
  and AUTMEM = ASM_SIMP_TAC[RING_0; RING_1; RING_NEG] THEN
               REPEAT CONJ_TAC THEN RING_TAC
  and CHAR3 = MP_TAC(ISPEC `f:A ring` RING_OF_NUM_CHAR) THEN
              ASM_REWRITE_TAC[]
  and PTW ths =
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[ec_cov_point; ec_neg; I_THM; o_THM];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC(ths @ [I_THM; o_THM; ec_neg; RING_NEG; RING_MUL; RING_POW;
                          RING_SUB; RING_ADD; RING_1; RING_0]) THEN
      REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN REPEAT CONJ_TAC THEN
      RING_TAC]
  and al = `ec_cov_point (f:A ring) (i,ring_0 f,ring_0 f,ring_0 f)`
  and be = `ec_cov_point (f:A ring) (ring_1 f,ring_1 f,ring_0 f,ring_0 f)`
  and D1 =
   `!u r x y:A.
       u IN ring_carrier f /\ r IN ring_carrier f /\
       x IN ring_carrier f /\ y IN ring_carrier f /\
       ring_pow f u 4 = ring_1 f
       ==> ec_cov_point f (u,r,ring_0 f,ring_0 f) (SOME(x,y)) =
           SOME(ring_mul f (ring_pow f u 2) (ring_sub f x r),
                ring_mul f u y)` in
  let WORDS =
   [`I:(A#A)option->(A#A)option`; al; be;
    `ec_cov_point (f:A ring) (ring_1 f,ring_1 f,ring_0 f,ring_0 f) o
     ec_cov_point f (ring_1 f,ring_1 f,ring_0 f,ring_0 f)`;
    `ec_cov_point (f:A ring) (i,ring_0 f,ring_0 f,ring_0 f) o
     ec_cov_point f (ring_1 f,ring_1 f,ring_0 f,ring_0 f)`;
    `ec_cov_point (f:A ring) (i,ring_0 f,ring_0 f,ring_0 f) o
     ec_cov_point f (ring_1 f,ring_1 f,ring_0 f,ring_0 f) o
     ec_cov_point f (ring_1 f,ring_1 f,ring_0 f,ring_0 f)`]
  and WIT = [`ring_1 f:A`,`ring_0 f:A`; `i:A`,`ring_0 f:A`;
             `ring_1 f:A`,`ring_1 f:A`; `ring_1 f:A`,`ring_neg f (ring_1 f):A`;
             `i:A`,`ring_1 f:A`; `i:A`,`ring_neg f (ring_1 f):A`] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!u r s t:A.
      (u,r,s,t) IN
      ec_aut(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) <=>
      u IN ring_carrier f /\ r IN ring_carrier f /\
      s = ring_0 f /\ t = ring_0 f /\ ring_pow f u 4 = ring_1 f /\
      ring_sub f (ring_pow f r 3) r = ring_0 f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_1 f):A`; `ring_0 f:A`]
      EC_AUT_CHAR3_0) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1; RING_0; RING_NEG_EQ_0; FIELD_NONTRIVIAL] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `!u r:A. u IN ring_carrier f /\ r IN ring_carrier f
              ==> (ring_add f (ring_pow f r 3)
                    (ring_mul f (ring_neg f (ring_1 f)) r) =
                   ring_mul f (ring_sub f (ring_pow f u 2) (ring_1 f))
                    (ring_0 f) <=>
                   ring_sub f (ring_pow f r 3) r = ring_0 f)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EQ_TAC THEN RING_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[PAIR_EQ] THEN EQ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`u:A`; `r:A`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN D1 ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv f (ring_pow f u 2) = ring_pow f u 2 /\
      ring_inv f (ring_pow f u 3) = u:A`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_POW] THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      RING_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ec_cov_point; ring_div; injectivity "option"; PAIR_EQ] THEN
    CONJ_TAC THEN RING_TAC THEN ASM_SIMP_TAC[RING_INV; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier f
      ==> ring_sub f (ring_sub f x (ring_1 f)) (ring_1 f) =
          ring_add f x (ring_1 f) /\
          ring_add f (ring_add f x (ring_1 f)) (ring_1 f) =
          ring_sub f x (ring_1 f) /\
          ring_sub f (ring_pow f (ring_sub f x (ring_1 f)) 3)
                     (ring_sub f x (ring_1 f)) =
          ring_sub f (ring_pow f x 3) x /\
          ring_sub f (ring_pow f (ring_add f x (ring_1 f)) 3)
                     (ring_add f x (ring_1 f)) =
          ring_sub f (ring_pow f x 3) x`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_of_num f 3:A = ring_0 f` MP_TAC THENL
     [CHAR3; ALL_TAC] THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN DISCH_TAC THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN
    UNDISCH_TAC `ring_of_num f 3:A = ring_0 f` THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow f i 4 = ring_1 f /\ ring_pow f (ring_neg f i) 4 = ring_1 f /\
    ring_pow f (ring_1 f) 4 = ring_1 f /\
    ring_pow f (ring_neg f (ring_1 f)) 4 = ring_1 f:A`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN RTI; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,
                           ring_neg f (ring_1 f),ring_0 f)) =
    ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) /\
    group_id(ec_group(f,ring_0 f,ring_0 f,ring_0 f,
                      ring_neg f (ring_1 f),ring_0 f)) = NONE /\
    group_inv(ec_group(f,ring_0 f,ring_0 f,ring_0 f,
                       ring_neg f (ring_1 f),ring_0 f)) =
    ec_neg(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_GROUP; RING_0; RING_1; RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A.
      SOME(x,y) IN
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) <=>
      x IN ring_carrier f /\ y IN ring_carrier f /\
      ring_pow f y 2 = ring_sub f (ring_pow f x 3) x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN; ec_points; ec_curve] THEN
    ASM_CASES_TAC `ring_carrier f (x:A)` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ring_carrier f (y:A)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num f 3:A = ring_0 f` SUBST1_TAC THENL
     [CHAR3; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(a <=> b) /\ ~d ==> (a /\ ~(c /\ d) <=> b)`) THEN
    CONJ_TAC THENL
     [EQ_TAC THEN RING_TAC;
      MP_TAC(ISPEC `f:A ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `(d ==> p) ==> ~p ==> ~d`) THEN DISCH_TAC THEN
      RING_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:A. x IN ring_carrier f /\ y IN ring_carrier f
       ==> ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y)) =
           SOME(ring_neg f x,ring_mul f i y)) /\
    (!x y:A. x IN ring_carrier f /\ y IN ring_carrier f
       ==> ec_cov_point f (ring_1 f,ring_1 f,ring_0 f,ring_0 f) (SOME(x,y)) =
           SOME(ring_sub f x (ring_1 f),y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_0; RING_1] THEN
    REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN REPEAT CONJ_TAC THEN RTI;
    ALL_TAC] THEN
  UNDISCH_TAC D1 THEN DISCH_THEN(fun d1th ->
    let PT8 = PTW [d1th] in
    SUBGOAL_THEN
     `!x y:A. x IN ring_carrier f /\ y IN ring_carrier f
         ==> ec_cov_point f (ring_1 f,ring_1 f,ring_0 f,ring_0 f)
              (ec_cov_point f (ring_1 f,ring_1 f,ring_0 f,ring_0 f)
                (SOME(x,y))) =
             SOME(ring_add f x (ring_1 f),y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_1] THEN
      REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN REPEAT CONJ_TAC THEN
      RTI;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u r s t:A.
        (u,r,s,t) IN
        ec_aut(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)
        ==> group_homomorphism
             (ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                       ring_0 f),
              ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                       ring_0 f))
             (ec_cov_point f (u,r,s,t))`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      SUBGOAL_THEN
       `ec_cov(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f)
              (u,r,s,t) =
        (f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f:A)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th])
      THENL
       [UNDISCH_TAC
         `(u,r,s,t) IN
          ec_aut(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                 ring_0 f:A)` THEN
        REWRITE_TAC[ec_aut; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC EC_COV_GROUP_ISOMORPHISM THEN
      UNDISCH_TAC
       `(u,r,s,t) IN
        ec_aut(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
               ring_0 f:A)` THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_NEG] THEN
      MP_TAC(ISPEC `f:A ring` FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `(d ==> p) ==> ~p ==> ~d`) THEN DISCH_TAC THEN
      RING_TAC;
      ALL_TAC] THEN
    EXISTS_TAC al THEN EXISTS_TAC be THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN AUTMEM;
      FIRST_X_ASSUM MATCH_MP_TAC THEN AUTMEM;
      PTW [];
      MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ec_cov_point] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[EC_GROUP; RING_0; RING_1; RING_NEG] THEN
        REWRITE_TAC[ec_add];
        MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`f:A ring`; `ring_add f x (ring_1 f):A`; `y:A`]
          EC_CHAR3_0_SHIFT_ADD_EQ_NEG) THEN
        ASM_SIMP_TAC[RING_ADD; RING_1] THEN DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN `ring_sub f (ring_add f x (ring_1 f)) (ring_1 f) = x:A`
        SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
        MP_TAC(ISPECL
         [`ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                    ring_0 f):((A#A)option)group`; `SOME(x:A,y:A)`]
          GROUP_MUL_LINV) THEN
        ASM_REWRITE_TAC[]];
      PTW [];
      REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
      SUBGOAL_THEN
       `ring_mul f (ring_mul f (ring_sub f u (ring_1 f))
                               (ring_sub f u (ring_neg f (ring_1 f))))
                   (ring_mul f (ring_sub f u i) (ring_sub f u (ring_neg f i))) =
        ring_0 f /\
        ring_mul f r (ring_mul f (ring_sub f r (ring_1 f))
                                 (ring_sub f r (ring_neg f (ring_1 f)))) =
        ring_0 f:A`
      MP_TAC THENL [CONJ_TAC THEN RING_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul f (ring_sub f (u:A) (ring_1 f))
                   (ring_sub f u (ring_neg f (ring_1 f))) IN ring_carrier f /\
        ring_mul f (ring_sub f u i) (ring_sub f u (ring_neg f i))
          IN ring_carrier f /\
        ring_mul f (ring_sub f (r:A) (ring_1 f))
                   (ring_sub f r (ring_neg f (ring_1 f))) IN ring_carrier f`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_NEG; RING_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_MUL; RING_SUB; RING_NEG; RING_1;
                   RING_SUB_EQ_0] THEN
      DISCH_THEN(CONJUNCTS_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
      FIRST (map (fun w -> EXISTS_TAC w THEN REWRITE_TAC[IN_INSERT] THEN
                   ((DISJ1_TAC THEN PT8) ORELSE (DISJ2_TAC THEN PT8)))
                 WORDS);
      GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      FIRST (map (fun (u,r) ->
               MAP_EVERY EXISTS_TAC [u; r; `ring_0 f:A`; `ring_0 f:A`] THEN
               CONJ_TAC THENL [AUTMEM; PT8]) WIT)]));;

(* Proof: char <> 2, 3: y^2 = x^3 + 1 with (w,0,0,0), w^3 = 1, w <> 1        *)
(* (EC_COV_SCALAR_CUBE_EQ_SELF), the helper and                              *)
(* TORSION_BASIS_ENDOMORPHISM_IMAGE give (P, sigma P), and sigma^2 P = -P -  *)
(* sigma P by EC_A6_MODEL_ORBIT_ADD_EQ_NEG and                               *)
(* EC_A6_MODEL_ZERO_DOUBLE_EQ_NEG; char 2: y^2 + y = x^3 with sg = (w,0,0,0) *)
(* of EC_AUT_CHAR2_0_MAPS (sg^2 + sg + 1 = 0) and                            *)
(* TORSION_BASIS_ENDOMORPHISM_IMAGE; char 3: y^2 = x^3 - x with beta of      *)
(* EC_AUT_CHAR3_0_WORDS and TORSION_BASIS_DICYCLIC_RELATIONS (3 does not     *)
(* divide n).                                                                *)
(* Degenerate sanity: n = 1: P = Q = NONE is a basis of E[1] and any         *)
(* automorphism sends NONE to NONE = -P - Q; n = 0 is excluded.              *)
(* Small check, char 0, y^2 = x^3 + 1, n = 2, (u,r,s,t) = (w,0,0,0):         *)
(* (x,y) -> (w x,y): (-1,0) -> (-w,0) -> (-w^2,0), and (-w^2,0) = P + Q =    *)
(* -P - Q for P = (-1,0), Q = (-w,0) (the three points of order 2).          *)
let EC_J0_TORSION_BASIS_ORDER_THREE =
  let EC_DEV_KEEP_TAC =
    let keep c = match c with
        Comb(Comb(Const("IN",_),_),Comb(Const("ring_carrier",_),_)) -> true
      | Comb(Const("field",_),_) -> true
      | _ -> false in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> not(keep(concl th))))) in
  let EC_DEV_K_BASIS = prove
   (`!f a1 a2 a3 a4 a6 (sg:(A#A)option->(A#A)option) n.
       algebraically_closed_field f /\ ~(ring_char f divides n) /\
       a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
       a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
       a6 IN ring_carrier f /\
       ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
       group_endomorphism (ec_group(f,a1,a2,a3,a4,a6)) sg /\
       (!P. P IN ec_points(f,a1,a2,a3,a4,a6)
            ==> group_mul (ec_group(f,a1,a2,a3,a4,a6))
                 (group_mul (ec_group(f,a1,a2,a3,a4,a6)) (sg(sg P)) (sg P))
                 P = NONE)
       ==> (!p. prime p /\ p divides n
                ==> ?x. x IN ec_points(f,a1,a2,a3,a4,a6) /\
                        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) x = p
                            /\
                        !k. ~(sg x = group_pow (ec_group(f,a1,a2,a3,a4,a6)) x
                            k)) \/
           ~(3 divides n) /\
           (?al. group_endomorphism (ec_group(f,a1,a2,a3,a4,a6)) al /\
                 (!x. x IN ec_points(f,a1,a2,a3,a4,a6)
                      ==> al(al x) = group_inv (ec_group(f,a1,a2,a3,a4,a6)) x)
                          /\
                 (!x. x IN ec_points(f,a1,a2,a3,a4,a6)
                      ==> al(sg x) = sg(sg(al x))))
       ==> ?P Q. ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
                 sg P = Q /\
                 sg Q = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                         (group_inv (ec_group(f,a1,a2,a3,a4,a6)) P)
                         (group_inv (ec_group(f,a1,a2,a3,a4,a6)) Q)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `group_homomorphism (ec_group(f,a1,a2,a3,a4,a6),ec_group(f,a1,a2,a3,a4,a6))
                         (sg:(A#A)option->(A#A)option)`
    ASSUME_TAC THENL [ASM_SMT_TAC[group_endomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f,a1,a2,a3,a4,a6)) = ec_points(f,a1,a2,a3,a4,a6) /\
      group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE:(A#A)option`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!R:(A#A)option. R IN ec_tors(f,a1,a2,a3,a4,a6) n <=>
          R IN ec_points(f,a1,a2,a3,a4,a6) /\
          group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n = NONE`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN REWRITE_TAC[IN] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `R:(A#A)option`] EC_POINTS_NONSINGULAR) THEN
      ASM_REWRITE_TAC[ec_nonsingular] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
      EC_TORSION_BASIS_EXISTS) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; ec_torsion_basis] THEN
    MAP_EVERY X_GEN_TAC [`P0:(A#A)option`; `Q0:(A#A)option`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `?P:(A#A)option.
        P IN ec_points(f,a1,a2,a3,a4,a6) /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) P n = NONE /\
        (!R. R IN ec_points(f,a1,a2,a3,a4,a6) /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n = NONE
             ==> ?!c. FST c < n /\ SND c < n /\
                      R = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                           (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P (FST c))
                           (group_pow (ec_group(f,a1,a2,a3,a4,a6)) (sg P)
                             (SND c)))`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
       [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                       `sg:(A#A)option->(A#A)option`; `n:num`;
                       `P0:(A#A)option`; `Q0:(A#A)option`]
          TORSION_BASIS_ENDOMORPHISM_IMAGE) THEN
        ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN
        DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` STRIP_ASSUME_TAC);
        MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                       `al:(A#A)option->(A#A)option`;
                       `sg:(A#A)option->(A#A)option`; `n:num`;
                       `P0:(A#A)option`; `Q0:(A#A)option`]
          TORSION_BASIS_DICYCLIC_RELATIONS) THEN
        ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN
        DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` STRIP_ASSUME_TAC o CONJUNCT1)]
      THEN EXISTS_TAC `P:(A#A)option` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!R:(A#A)option. R IN ec_points(f,a1,a2,a3,a4,a6)
         ==> sg R IN ec_points(f,a1,a2,a3,a4,a6) /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) (sg R) n =
             sg(group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `sg:(A#A)option->(A#A)option`]
        GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`R:(A#A)option`; `n:num`]) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:(A#A)option->(A#A)option) P IN ec_points(f,a1,a2,a3,a4,a6) /\
      sg(sg P) IN ec_points(f,a1,a2,a3,a4,a6) /\
      group_pow (ec_group(f,a1,a2,a3,a4,a6)) (sg P) n = NONE`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:(A#A)option->(A#A)option)(sg P) =
      group_mul (ec_group(f,a1,a2,a3,a4,a6))
       (group_inv (ec_group(f,a1,a2,a3,a4,a6)) P)
       (group_inv (ec_group(f,a1,a2,a3,a4,a6)) (sg P))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_INV_MUL] THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[GROUP_RINV_EQ; GROUP_MUL; GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`P:(A#A)option`; `(sg:(A#A)option->(A#A)option) P`] THEN
    ASM_SIMP_TAC[ec_torsion_basis]) in
  let EC_DEV_K_C2 = prove
   (`!f n.
      algebraically_closed_field f /\ ring_char f = 2 /\
      ~(ring_char f divides n)
      ==> ?a1 a2 a3 a4 a6 u r s t:A P Q.
            a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
            a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
            a6 IN ring_carrier f /\
            ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f /\
            (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
            ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
            ec_cov_point f (u,r,s,t) P = Q /\
            ec_cov_point f (u,r,s,t) Q =
            group_mul (ec_group(f,a1,a2,a3,a4,a6))
             (group_inv (ec_group(f,a1,a2,a3,a4,a6)) P)
             (group_inv (ec_group(f,a1,a2,a3,a4,a6)) Q)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(f:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?w:A. w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\ ~(w = ring_1 f)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `3`]
        ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
      ASM_REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 f:A` o MATCH_MP (MESON[CARD_SUBSET;
        FINITE_SING; CARD_SING; HAS_SIZE; ARITH_RULE `~(3 <= 1)`]
       `!s a:A. s HAS_SIZE 3 ==> ~(s SUBSET {a})`) o CONJUNCT1) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow f (ring_0 f:A) 3 = ring_1 f` THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                  ring_neg f (ring_of_num f 27):A` ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                    ring_0 f:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
      REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_jinv(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                  ring_0 f:A` ASSUME_TAC THENL
     [SUBGOAL_THEN `ec_c4(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
                    ring_0 f:A` ASSUME_TAC THENL
       [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN EC_DEV_KEEP_TAC THEN RING_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[ec_jinv] THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_NEG; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_id(ec_group(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)) =
      NONE:(A#A)option`
    ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP; RING_0; RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `w:A`;
      `(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):A ring#A#A#A#A#A`]
      EC_AUT_CHAR2_0_POINT_MAPS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `w:A`; `n:num`;
      `(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f):A ring#A#A#A#A#A`]
      EC_AUT_CHAR2_0_MAPS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:(A#A)option->(A#A)option`
     (X_CHOOSE_THEN `io:(A#A)option->(A#A)option`
       (MP_TAC o funpow 2 CONJUNCT2))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `1`)
      (MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2)) THEN
    ASM_SIMP_TAC[GROUP_POW_1; EC_COV_GROUP; IN_EC_COVS; RING_0] THEN
    REWRITE_TAC[ONE; ITER] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
      `ring_0 f:A`; `ring_0 f:A`;
      `ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f:A)`; `n:num`]
      EC_DEV_K_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0; RING_1] THEN
      MATCH_MP_TAC GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
      MATCH_MP_TAC EC_AUT_POINTS THEN ASM_REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [DISJ1_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
     (X_CHOOSE_THEN `Q:(A#A)option` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `w:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `P:(A#A)option`; `Q:(A#A)option`] THEN
    ASM_REWRITE_TAC[RING_0; RING_1]) in
  let EC_DEV_K_C3 = prove
   (`!f n.
      algebraically_closed_field f /\ ring_char f = 3 /\
      ~(ring_char f divides n)
      ==> ?a1 a2 a3 a4 a6 u r s t:A P Q.
            a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
            a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
            a6 IN ring_carrier f /\
            ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f /\
            (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
            ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
            ec_cov_point f (u,r,s,t) P = Q /\
            ec_cov_point f (u,r,s,t) Q =
            group_mul (ec_group(f,a1,a2,a3,a4,a6))
             (group_inv (ec_group(f,a1,a2,a3,a4,a6)) P)
             (group_inv (ec_group(f,a1,a2,a3,a4,a6)) Q)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(f:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_neg f (ring_1 f):A IN ring_carrier f` ASSUME_TAC THENL
     [SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_1 f):A`; `2`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ASM_SIMP_TAC[RING_NEG; RING_1; ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ec_disc(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) =
      ring_of_num f 64:A` ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      EC_DEV_KEEP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) =
        ring_0 f:A)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN REWRITE_TAC[DIVIDES_MOD] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) =
      ring_0 f:A` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ec_c4(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) =
        ring_0 f:A` ASSUME_TAC THENL
       [SUBGOAL_THEN
         `ec_c4(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) =
          ring_of_num f 48:A` SUBST1_TAC THENL
         [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN EC_DEV_KEEP_TAC THEN RING_TAC;
          ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN REWRITE_TAC[DIVIDES_MOD] THEN
          CONV_TAC NUM_REDUCE_CONV];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[ec_jinv] THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_NEG; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                             ring_0 f)) =
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f) /\
      group_id(ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                        ring_0 f)) = NONE:(A#A)option`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_GROUP; RING_0; RING_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `i:A`;
      `(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0 f):
       A ring#A#A#A#A#A`] EC_AUT_CHAR3_0_WORDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `alpha:(A#A)option->(A#A)option`
     (X_CHOOSE_THEN `beta:(A#A)option->(A#A)option`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
            STRIP_ASSUME_TAC)))))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `beta:(A#A)option->(A#A)option`) THEN
    REWRITE_TAC[IN_INSERT] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `r:A`
     (X_CHOOSE_THEN `s:A` (X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `!P:(A#A)option.
        P IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),
                       ring_0 f)
        ==> alpha P IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,
                                 ring_neg f (ring_1 f),ring_0 f) /\
            beta P IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,
                                ring_neg f (ring_1 f),ring_0 f)`
    ASSUME_TAC THENL
     [MAP_EVERY (MP_TAC o ASSUME)
       [`group_homomorphism
          (ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0
              f),
           ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0
               f))
          (alpha:(A#A)option->(A#A)option)`;
        `group_homomorphism
          (ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0
              f),
           ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_neg f (ring_1 f),ring_0
               f))
          (beta:(A#A)option->(A#A)option)`] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `ring_neg f (ring_1 f):A`; `ring_0 f:A`;
      `ec_cov_point f (u,r,s,t:A)`; `n:num`] EC_DEV_K_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0; RING_1] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
        MATCH_MP_TAC EC_AUT_POINTS THEN ASM_REWRITE_TAC[RING_0; RING_1];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [DISJ2_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `~(ring_char (f:A ring) divides n)` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `alpha:(A#A)option->(A#A)option` THEN
        ASM_SIMP_TAC[group_endomorphism]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
     (X_CHOOSE_THEN `Q:(A#A)option` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_neg f (ring_1 f):A`;
      `ring_0 f:A`; `u:A`; `r:A`; `s:A`; `t:A`;
      `P:(A#A)option`; `Q:(A#A)option`] THEN
    ASM_REWRITE_TAC[RING_0; RING_1]) in
  let EC_DEV_K_REL =
    let EC_DEV_K_ORBIT_ID = prove
     (`!G a b c:B.
         abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
         c IN group_carrier G /\ group_mul G a b = group_inv G c
         ==> group_mul G (group_mul G c b) a = group_id G`,
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      DISCH_THEN(MP_TAC o SPECL [`b:B`; `a:B`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_INV]) in
    prove
   (`!f w:A.
       field f /\ ~(ring_of_num f 2 = ring_0 f) /\
       w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\ ~(w = ring_1 f) /\
       ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f) = ring_0 f) /\
       (w,ring_0 f,ring_0 f,ring_0 f) IN
       ec_aut(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)
       ==> !P. P IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)
               ==> group_mul (ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,
                                       ring_1 f))
                    (group_mul (ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,
                                         ring_1 f))
                      (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f)
                        (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) P))
                      (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) P))
                    P = NONE`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(w:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow f (ring_0 f:A) 3 = ring_1 f` THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv f (ring_pow f w 2) = w:A` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW] THEN
      UNDISCH_TAC `ring_pow f w 3 = ring_1 f:A` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN EC_DEV_KEEP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:A. x IN ring_carrier f /\ y IN ring_carrier f
              ==> ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y)) =
                  SOME(ring_mul f w x,y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[ec_cov_point; ring_div; RING_INV_1] THEN
      AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
      EC_DEV_KEEP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)) =
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f) /\
      group_id(ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)) =
      NONE:(A#A)option /\
      abelian_group(ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EC_GROUP; ABELIAN_EC_GROUP; RING_0; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)
          ==> ec_cov_point f (w:A,ring_0 f,ring_0 f,ring_0 f) P IN
              ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_automorphism
         (ec_group(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f))
         (ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f:A))`
      MP_TAC THENL
       [MATCH_MP_TAC EC_AUT_POINTS THEN ASM_REWRITE_TAC[RING_0; RING_1];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
      REWRITE_TAC[group_endomorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[ec_cov_point] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`ec_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)`;
        `NONE:(A#A)option`] GROUP_MUL_LID) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN]) THEN
    REWRITE_TAC[ec_points; ec_curve] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul f w (ring_mul f w x) = ring_mul f (ring_pow f w 2) x:A`
    ASSUME_TAC THENL [EC_DEV_KEEP_TAC THEN RING_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `SOME(ring_mul f w x,y:A) IN
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `SOME(ring_mul f w x,y:A) =
        ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[]; FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SOME(ring_mul f (ring_pow f w 2) x,y:A) IN
      ec_points(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `SOME(ring_mul f (ring_pow f w 2) x,y:A) =
        ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f) (SOME(ring_mul f w x,y))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL]; FIRST_ASSUM MATCH_MP_TAC THEN
           ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> rand(concl th) = `NONE:(A#A)option`)) THEN
    MATCH_MP_TAC EC_DEV_K_ORBIT_ID THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `x:A = ring_0 f` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW] THEN
      MATCH_MP_TAC EC_A6_MODEL_ZERO_DOUBLE_EQ_NEG THEN
      ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(SIMP_RULE[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
        RING_ADD_RZERO; RING_POW_ZERO; ARITH_EQ; RING_OF_NUM; RING_0;
        RING_1]) THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      MATCH_MP_TAC EC_A6_MODEL_ORBIT_ADD_EQ_NEG THEN
      ASM_REWRITE_TAC[RING_1]]) in
  let EC_DEV_K_GEN = prove
   (`!f n.
      algebraically_closed_field f /\ ~(ring_char f = 2) /\
      ~(ring_char f = 3) /\ ~(ring_char f divides n)
      ==> ?a1 a2 a3 a4 a6 u r s t:A P Q.
            a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
            a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
            a6 IN ring_carrier f /\
            ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f /\
            (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
            ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
            ec_cov_point f (u,r,s,t) P = Q /\
            ec_cov_point f (u,r,s,t) Q =
            group_mul (ec_group(f,a1,a2,a3,a4,a6))
             (group_inv (ec_group(f,a1,a2,a3,a4,a6)) P)
             (group_inv (ec_group(f,a1,a2,a3,a4,a6)) Q)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(f:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char(f:A ring) divides 432)` ASSUME_TAC THENL
     [MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_CHAR) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN CONV_TAC NUM_REDUCE_CONV;
        ALL_TAC] THEN
      REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 4 * 3 EXP 3`)] THEN
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP_EQ; ARITH_EQ;
                   DE_MORGAN_THM] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
      CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `2 divides 432 /\ 3 divides 432` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[DIVIDES_MOD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_char(f:A ring) divides 2) /\ ~(ring_char f divides 3)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 f:A)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?w:A. w IN ring_carrier f /\ ring_pow f w 3 = ring_1 f /\ ~(w = ring_1 f)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `3`]
        ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 f:A` o MATCH_MP (MESON[CARD_SUBSET;
        FINITE_SING; CARD_SING; HAS_SIZE; ARITH_RULE `~(3 <= 1)`]
       `!s a:A. s HAS_SIZE 3 ==> ~(s SUBSET {a})`) o CONJUNCT1) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w:A = ring_0 f)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow f (ring_0 f:A) 3 = ring_1 f` THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow f (w:A) 2 = ring_1 f)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `ring_pow f (w:A) 3 = ring_mul f w (ring_pow f w 2)`
      MP_TAC THENL [EC_DEV_KEEP_TAC THEN RING_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RID] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ec_disc(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f) =
                  ring_neg f (ring_of_num f 432):A` ASSUME_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      EC_DEV_KEEP_TAC THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f) =
                    ring_0 f:A)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f) =
                  ring_0 f:A` ASSUME_TAC THENL
     [SUBGOAL_THEN `ec_c4(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f) =
                    ring_0 f:A` ASSUME_TAC THENL
       [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN EC_DEV_KEEP_TAC THEN RING_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[ec_jinv] THEN
      REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_NEG; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:A,ring_0 f,ring_0 f,ring_0 f) IN
                  ec_aut(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_EC_AUT; IN_EC_COVS; EC_COV_SCALAR_CUBE_EQ_SELF;
                   RING_0; RING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `w:A`] EC_DEV_K_REL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `ring_0 f:A`; `ring_1 f:A`;
      `ec_cov_point f (w,ring_0 f,ring_0 f,ring_0 f:A)`; `n:num`]
      EC_DEV_K_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_0; RING_1] THEN
      MATCH_MP_TAC GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
      MATCH_MP_TAC EC_AUT_POINTS THEN ASM_REWRITE_TAC[RING_0; RING_1];
      ALL_TAC] THEN
    ANTS_TAC THENL
     [DISJ1_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_1 f:A`; `w:A`; `p:num`;
        `(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_1 f):A ring#A#A#A#A#A`]
        EC_AUT_SHORT_NONSCALAR) THEN
      ASM_REWRITE_TAC[RING_0; RING_1] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
     (X_CHOOSE_THEN `Q:(A#A)option` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
      `w:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
      `P:(A#A)option`; `Q:(A#A)option`] THEN
    ASM_REWRITE_TAC[RING_0; RING_1]) in
  prove
   (`!f n.
      algebraically_closed_field f /\ ~(ring_char f divides n)
      ==> ?a1 a2 a3 a4 a6 u r s t:A P Q.
            a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
            a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
            a6 IN ring_carrier f /\
            ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f /\
            (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
            ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q) /\
            ec_cov_point f (u,r,s,t) P = Q /\
            ec_cov_point f (u,r,s,t) Q =
            group_mul (ec_group(f,a1,a2,a3,a4,a6))
             (group_inv (ec_group(f,a1,a2,a3,a4,a6)) P)
             (group_inv (ec_group(f,a1,a2,a3,a4,a6)) Q)`,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `ring_char(f:A ring) = 2` THENL
     [MATCH_MP_TAC EC_DEV_K_C2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `ring_char(f:A ring) = 3` THENL
     [MATCH_MP_TAC EC_DEV_K_C3 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC EC_DEV_K_GEN THEN ASM_REWRITE_TAC[]);;
