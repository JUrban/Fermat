(* ========================================================================= *)
(* Part A of the flat tangent bound: finite flat Hopf algebras over Z_p and  *)
(* their points in c, an algebraically closed field algebraic over Q_p       *)
(* through h. As in flatrep_padic.ml, Z_p = padic_integer_ring p sits in c   *)
(* through u = h o padic_integer_inclusion p, and g is an absolute value of  *)
(* c whose closed unit ball is the integral closure of Z_p, the hypotheses   *)
(* of localfield_l2g.ml's inertia theorems.                                  *)
(* The Galois group is G = galois_group(Z_p,c) u, the group of               *)
(* flat_galois_module, and its inertia elements are the t with g(t y - y) <  *)
(* 1 whenever g y <= 1.                                                      *)
(*                                                                           *)
(* A1, the reduction kernel. Every point of a finite algebra takes values    *)
(* integral over the base (ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL), so over    *)
(* Z_p every point takes values in the unit ball O_c. For a subring t of w   *)
(* that holds the values of all points and an ideal m of t, the points       *)
(* congruent to the counit modulo m form a subgroup of the point group       *)
(* (HOPF_POINTS_REDUCTION_SUBGROUP), and it contains f * g^-1 whenever f and *)
(* g are congruent modulo m (HOPF_POINTS_REDUCTION_CONGRUENT). Over a        *)
(* noetherian complete local ring, with w algebraically closed of            *)
(* characteristic 0 and a prime mw of t over the maximal ideal, every        *)
(* maximal ideal of s is the preimage of mw under some point                 *)
(* (HOPF_POINTS_MAXIMAL_IDEAL), so s is local when all points are congruent  *)
(* to the counit (HOPF_POINTS_REDUCTION_LOCAL). With t = O_c and its maximal *)
(* ideal, the open unit ball (NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL), which *)
(* G preserves (NONARCHIMEDEAN_AUTOMORPHISM_UNIT_BALL), this gives A1: the   *)
(* reduction kernel of a finite flat Hopf algebra over Z_p is a G-stable     *)
(* subgroup of its points that contains every inertia displacement (t o q) * *)
(* q^-1, and it is all the points only if s is local                         *)
(* (HOPF_POINTS_PADIC_REDUCTION). The reduction map stands in for the etale  *)
(* quotient.                                                                 *)
(*                                                                           *)
(* Connected and unipotent are stated inline, with no new constants: a       *)
(* finite flat Hopf algebra s over Z_p is connected when local_ring s, and   *)
(* unipotent when its Cartier dual, Algebra/hopf.ml's cartier_ring (r,s) h   *)
(* (d,e), is local. Since s is finite over the complete local ring Z_p,      *)
(* every maximal ideal of s contains p, so s is local exactly when its       *)
(* special fibre s/ps is; the same holds for the dual. A2: if the inertia    *)
(* displacements of a flat Galois module M over Z_p generate M, every finite *)
(* flat model of M is connected (HOPF_POINTS_PADIC_INERTIA_LOCAL,            *)
(* FLAT_GALOIS_MODULE_PADIC_CONNECTED). The span of the displacements is     *)
(* taken in the case split.                                                  *)
(*                                                                           *)
(* The Cartier pairing. For s with a finite basis b and the dual basis l, a  *)
(* point q of s and a point ph of the Cartier dual s* in w pair to <ph,q>,   *)
(* the sum of q(y) ph(l y) over y in b. The pairing is multiplicative in     *)
(* each variable and compatible with the counits, powers and ring            *)
(* endomorphisms of w. Over a field it separates the points of s when s* has *)
(* at least CARD b points, and then a proper subgroup of the points of s* is *)
(* killed by some point q <> 1 of s when s has at least as many points as s* *)
(* (CARTIER_POINTS_SUBGROUP_ANNIHILATOR, by Dedekind's independence of       *)
(* characters and counting).                                                 *)
(*                                                                           *)
(* A3: if M is killed by p and no x <> 0 in M has every inertia element t    *)
(* acting as x |-> x^n, with n the exponent of t on the p-th roots of unity, *)
(* then every finite flat model of M is unipotent                            *)
(* (HOPF_POINTS_PADIC_UNIPOTENT, FLAT_GALOIS_MODULE_PADIC_UNIPOTENT). If the *)
(* reduction kernel N of the dual s* were proper, some q <> 1 would have     *)
(* <N,q> = 1, and then t o q = q^n for every inertia element t.              *)
(*                                                                           *)
(* A4, the case split (FLAT_GALOIS_MODULE_PADIC_CASES), on the Z_p side. For *)
(* V = k^2 with a k-linear action of G such that V x V (the module of the    *)
(* zero cocycle) is a flat Galois module, V x V has a unipotent or a         *)
(* connected model, or V is ordinary: a G-stable line on which inertia acts  *)
(* by its exponent on the p-th roots of unity, with inertia trivial on the   *)
(* quotient. The statement assumes an inertia element whose exponent is not  *)
(* 1 mod p. That element comes from Q-bar                                    *)
(* (QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT through                           *)
(* LOCAL_GALOIS_TO_GLOBAL_INERTIA_SURJECTIVE) and is supplied in             *)
(* flattangent.ml, so this file stays free of Q-bar.                         *)
(*                                                                           *)
(* A5's general part. If bp: N x M -> w is a perfect Galois pairing of       *)
(* Galois modules (bimultiplicative, separating in N, with CARD N = CARD M   *)
(* and bp (m' t n) (m t x) = t(bp n x)), the Cartier dual of a model of M is *)
(* a model of N (FLAT_GALOIS_MODULE_CARTIER_DUAL_PAIRING), and a unipotent   *)
(* model at any type gives one at the type of flat_galois_module             *)
(* (HOPF_MODEL_UNIPOTENT_ANY_TYPE). flattangent.ml applies this to the       *)
(* determinant pairing on V x V when det = chi: the dual of a connected      *)
(* model of V x V is then a unipotent one (A5-det).                          *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 30 theorems of this file are kept.  *)

needs "FLT/flatrep_padic.ml";;
needs "Algebra/completelocal.ml";;
needs "FLT/hopfpoints.ml";;

(* ------------------------------------------------------------------------- *)
(* Points with values in a subring. A point of a finite algebra takes values *)
(* integral over the base (ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL). If a       *)
(* subring t of w holds u(r) and the values of all points, the points are    *)
(* algebra maps into t, with the same convolution                            *)
(* (HOPF_CONV_SUBRING_GENERATED). For an ideal m of t, the points congruent  *)
(* to the counit modulo m form a subgroup of the point group                 *)
(* (HOPF_POINTS_REDUCTION_SUBGROUP), and if f and g are congruent modulo m   *)
(* then f * g^-1 is congruent to the counit                                  *)
(* (HOPF_POINTS_REDUCTION_CONGRUENT): reduced to t/m, f and g become equal   *)
(* points, so f * g^-1 becomes the identity.                                 *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL = prove
 (`!r s w (h:A->B) (u:A->W) f x.
        finite_algebra (r,s) h /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (r,s,w) (h,u) f /\ x IN ring_carrier s
        ==> integral_element (r,w) u (f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
  REWRITE_TAC[integral_extension] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `w:W ring`; `h:A->B`;
                 `u:A->W`; `\a:A. a`; `f:B->W`; `x:B`]
    INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  UNDISCH_TAC `algebra_homomorphism (r,s,w) (h:A->B,u:A->W) f` THEN
  REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN
  ASM_MESON_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION;
                INTEGRAL_EXTENSION_IMP_HOMOMORPHISM]);;

let HOPF_CONV_SUBRING_GENERATED = prove
 (`!r s w (h:A->B) (u:A->W) d p q t x.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        ring_homomorphism(r,subring_generated w t) u /\
        algebra_homomorphism (r,s,subring_generated w t) (h,u) p /\
        algebra_homomorphism (r,s,subring_generated w t) (h,u) q /\
        x IN ring_carrier s
        ==> hopf_conv (r,s,subring_generated w t) (h,u) d p q x =
            hopf_conv (r,s,w) (h,u) d p q x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `subring_generated w (t:W->bool)`;
                 `w:W ring`; `h:A->B`; `u:A->W`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `p:B->W`; `q:B->W`; `\x:W. x`]
    HOPF_CONV_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM_INCLUSION];
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN BINOP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM]]);;

let HOPF_POINTS_REDUCTION_SUBGROUP = prove
 (`!r s w (h:A->B) (u:A->W) d e i t m.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        t subring_of w /\ IMAGE u (ring_carrier r) SUBSET t /\
        (!f x. f IN hopf_points (r,s,w) (h,u) /\ x IN ring_carrier s
               ==> f x IN t) /\
        ring_ideal (subring_generated w t) m
        ==> {f | f IN hopf_points (r,s,w) (h,u) /\
                 !x. x IN ring_carrier s
                     ==> ring_sub w (f x) (u(e x)) IN m}
            subgroup_of hopf_point_group (r,s,w) (h,u) (d,e,i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `tr = subring_generated w (t:W->bool)` THEN
  SUBGOAL_THEN
   `ring_carrier tr = (t:W->bool) /\ ring_sub tr = ring_sub (w:W ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tr" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                                      RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,tr) (u:A->W)` ASSUME_TAC THENL
   [EXPAND_TAC "tr" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN hopf_points (r,s,w) (h,u)
        ==> algebra_homomorphism (r,s,tr) (h:A->B,u:A->W) f`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->W` THEN DISCH_TAC THEN
    UNDISCH_TAC `f IN hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
    REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "tr" THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[IN_HOPF_POINTS; algebra_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(ISPEC `hopf_point_group (r,s,w) (h:A->B,u:A->W)
                                      (d:B->(B#B->A)->bool,e:B->A,i:B->B)` th))
   [GROUP_ID; GROUP_INV; GROUP_MUL] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_0 tr = ring_0 (w:W ring) /\ ring_0 w IN (m:W->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "tr" THEN REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0) THEN
    EXPAND_TAC "tr" THEN REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    SUBGOAL_THEN `(u:A->W)((e:B->A) x) IN ring_carrier w` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
      REWRITE_TAC[hopf_algebra; algebra_homomorphism] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[RING_SUB_REFL]];
    X_GEN_TAC `f:B->W` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    SUBGOAL_THEN `(i:B->B) x IN ring_carrier s` ASSUME_TAC THENL
     [UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
      REWRITE_TAC[hopf_algebra; algebra_homomorphism] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `x:B`] HOPF_COUNIT_ANTIPODE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:B->W`; `g:B->W`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                         (h,tensor_ring_inl (r,s,s) (h,h) o h)
                         (d:B->(B#B->A)->bool) /\
    (!y. y IN ring_carrier s ==> (e:B->A) y IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
    REWRITE_TAC[hopf_algebra; algebra_homomorphism] THEN
    SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `f:B->W`; `g:B->W`; `t:W->bool`;
                 `x:B`] HOPF_CONV_SUBRING_GENERATED) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s
        ==> (u:A->W)((e:B->A) y) IN t /\ (f:B->W) y IN t /\ (g:B->W) y IN t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [UNDISCH_TAC `IMAGE (u:A->W) (ring_carrier r) SUBSET t` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `hopf_conv (r,s,tr) (h:A->B,u:A->W) d f g x IN t`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tr:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `f:B->W`; `g:B->W`] HOPF_CONV) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_conv (r,s,tr) (h:A->B,u:A->W) d f g x IN ring_carrier tr`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr:W ring`; `m:W->bool`;
                 `hopf_conv (r,s,tr) (h:A->B,u:A->W) d f g x`;
                 `(u:A->W)((e:B->A) x)`] RING_COSET_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `pk = RESTRICTION (ring_carrier s)
                     ((ring_coset tr m o (u:A->W)) o (e:B->A))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(tr,quotient_ring tr m) (ring_coset tr (m:W->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,quotient_ring tr m)
                  (ring_coset tr (m:W->bool) o (u:A->W))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `tr:W ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tr:W ring`;
                 `quotient_ring tr (m:W->bool)`;
                 `h:A->B`; `u:A->W`; `ring_coset tr (m:W->bool) o (u:A->W)`;
                 `d:B->(B#B->A)->bool`; `f:B->W`; `g:B->W`;
                 `ring_coset tr (m:W->bool)`; `pk:B->W->bool`; `pk:B->W->bool`]
    HOPF_CONV_COMPOSE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    REWRITE_TAC[algebra_homomorphism; o_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN EXPAND_TAC "pk" THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN
    MP_TAC(ISPECL [`tr:W ring`; `m:W->bool`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `quotient_ring tr (m:W->bool)`;
                 `h:A->B`; `ring_coset tr (m:W->bool) o (u:A->W)`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `hopf_point_group (r,s,quotient_ring tr m)
                  (h:A->B,ring_coset tr (m:W->bool) o (u:A->W))
                  (d:B->(B#B->A)->bool,e:B->A,i:B->B)` GROUP_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `quotient_ring tr (m:W->bool)`;
                 `h:A->B`; `ring_coset tr (m:W->bool) o (u:A->W)`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `pk:B->W->bool`] HOPF_CONV_IDENTITY) THEN
  EXPAND_TAC "pk" THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_THEN `RESTRICTION (ring_carrier s)
                  ((ring_coset tr m o (u:A->W)) o (e:B->A)) = pk`
   (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RESTRICTION; o_THM] THEN ASM_REWRITE_TAC[]);;

let HOPF_POINTS_REDUCTION_CONGRUENT = prove
 (`!r s w (h:A->B) (u:A->W) d e i t m f g.
        hopf_algebra (r,s) h (d,e,i) /\ ring_homomorphism(r,w) u /\
        t subring_of w /\ IMAGE u (ring_carrier r) SUBSET t /\
        (!f x. f IN hopf_points (r,s,w) (h,u) /\ x IN ring_carrier s
               ==> f x IN t) /\
        ring_ideal (subring_generated w t) m /\
        f IN hopf_points (r,s,w) (h,u) /\ g IN hopf_points (r,s,w) (h,u) /\
        (!x. x IN ring_carrier s ==> ring_sub w (f x) (g x) IN m)
        ==> !x. x IN ring_carrier s
                ==> ring_sub w
                     (hopf_conv (r,s,w) (h,u) d f
                        (RESTRICTION (ring_carrier s) (g o i)) x)
                     (u(e x)) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ABBREV_TAC `tr = subring_generated w (t:W->bool)` THEN
  SUBGOAL_THEN
   `ring_carrier tr = (t:W->bool) /\ ring_sub tr = ring_sub (w:W ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tr" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                                      RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,tr) (u:A->W)` ASSUME_TAC THENL
   [EXPAND_TAC "tr" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN hopf_points (r,s,w) (h,u)
        ==> algebra_homomorphism (r,s,tr) (h:A->B,u:A->W) q`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
    UNDISCH_TAC `q IN hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
    REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "tr" THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[IN_HOPF_POINTS; algebra_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `hopf_point_group (r,s,w) (h:A->B,u:A->W)
                  (d:B->(B#B->A)->bool,e:B->A,i:B->B)` GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `g:B->W`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `gi = RESTRICTION (ring_carrier s) ((g:B->W) o (i:B->B))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                         (h,tensor_ring_inl (r,s,s) (h,h) o h)
                         (d:B->(B#B->A)->bool) /\
    (!y. y IN ring_carrier s ==> (e:B->A) y IN ring_carrier r) /\
    (!y. y IN ring_carrier s ==> (i:B->B) y IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
    REWRITE_TAC[hopf_algebra; algebra_homomorphism] THEN
    SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `f:B->W`; `gi:B->W`; `t:W->bool`;
                 `x:B`] HOPF_CONV_SUBRING_GENERATED) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s
        ==> (u:A->W)((e:B->A) y) IN t /\ (f:B->W) y IN t /\ (gi:B->W) y IN t /\
            (g:B->W) y IN t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [UNDISCH_TAC `IMAGE (u:A->W) (ring_carrier r) SUBSET t` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `hopf_conv (r,s,tr) (h:A->B,u:A->W) d f gi x IN t`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tr:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `f:B->W`; `gi:B->W`] HOPF_CONV) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_conv (r,s,tr) (h:A->B,u:A->W) d f gi x IN ring_carrier tr`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tr:W ring`; `m:W->bool`;
                 `hopf_conv (r,s,tr) (h:A->B,u:A->W) d f gi x`;
                 `(u:A->W)((e:B->A) x)`] RING_COSET_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_homomorphism(tr,quotient_ring tr m) (ring_coset tr (m:W->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,quotient_ring tr m)
                  (ring_coset tr (m:W->bool) o (u:A->W))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `tr:W ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `pg = RESTRICTION (ring_carrier s)
                     (ring_coset tr (m:W->bool) o (g:B->W))` THEN
  SUBGOAL_THEN
   `pg IN hopf_points (r,s,quotient_ring tr m)
          (h:A->B,ring_coset tr (m:W->bool) o (u:A->W))`
  ASSUME_TAC THENL
   [EXPAND_TAC "pg" THEN
    REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `tr:W ring` THEN
    EXISTS_TAC `u:A->W` THEN ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[algebra_homomorphism; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tr:W ring`;
                 `quotient_ring tr (m:W->bool)`;
                 `h:A->B`; `u:A->W`; `ring_coset tr (m:W->bool) o (u:A->W)`;
                 `d:B->(B#B->A)->bool`; `f:B->W`; `gi:B->W`;
                 `ring_coset tr (m:W->bool)`; `pg:B->W->bool`;
                 `RESTRICTION (ring_carrier s) ((pg:B->W->bool) o (i:B->B))`]
    HOPF_CONV_COMPOSE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    REWRITE_TAC[algebra_homomorphism; o_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["pg"; "gi"] THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
    MP_TAC(ISPECL [`tr:W ring`; `m:W->bool`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `quotient_ring tr (m:W->bool)`;
                 `h:A->B`; `ring_coset tr (m:W->bool) o (u:A->W)`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `pg:B->W->bool`] HOPF_CONV_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[RESTRICTION; o_THM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Maximal ideals as kernels of points. Let r be a noetherian complete local *)
(* ring with maximal ideal m, w an algebraically closed field of             *)
(* characteristic 0, and mw a prime of a subring t of w holding the values   *)
(* of all points, with u(a) in mw exactly when a is in m. For a maximal      *)
(* ideal n of a finite Hopf algebra s over r with a finite basis, the        *)
(* idempotent e_n of the local factor of s at n                              *)
(* (FINITE_ALGEBRA_COMPLETE_LOCAL_IDEMPOTENTS of Algebra/completelocal.ml)   *)
(* is nonzero, so some point f has f(e_n) <> 0 (HOPF_POINTS_SEPARATE_CHAR_0  *)
(* of finflat.ml), hence f(e_n) = 1. The preimage of mw under f is a prime   *)
(* of s over m, maximal since s is integral over r, and it is n because e_n  *)
(* is a unit modulo it (HOPF_POINTS_MAXIMAL_IDEAL). If every point is        *)
(* congruent to the counit e modulo mw, every maximal ideal of s is the      *)
(* preimage of m under e, so s is local (HOPF_POINTS_REDUCTION_LOCAL).       *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_MAXIMAL_IDEAL = prove
 (`!r s w (h:A->B) (u:A->W) d e i b m t mw n.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        algebraically_closed_field w /\ ring_char w = 0 /\
        ring_monomorphism(r,w) u /\ hopf_algebra (r,s) h (d,e,i) /\
        finite_algebra (r,s) h /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        t subring_of w /\
        (!f x. f IN hopf_points (r,s,w) (h,u) /\ x IN ring_carrier s
               ==> f x IN t) /\
        prime_ideal (subring_generated w t) mw /\
        (!a. a IN ring_carrier r ==> (u a IN mw <=> a IN m)) /\
        maximal_ideal s n
        ==> ?f. f IN hopf_points (r,s,w) (h,u) /\
                !x. x IN ring_carrier s ==> (f x IN mw <=> x IN n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `m:A->bool`]
    FINITE_ALGEBRA_COMPLETE_LOCAL_IDEMPOTENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fe:(B->bool)->B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`]
    HOPF_POINTS_SEPARATE_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `(fe:(B->bool)->B) n`) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `~((fe:(B->bool)->B) n = ring_0 s)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:B->bool`; `n:B->bool`] o check (fun th ->
      is_forall(concl th) &&
      is_iff(snd(dest_imp(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; IN_RING_IDEAL_0];
    ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B->W` THEN STRIP_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(s,w) (f:B->W) /\
                (!a. a IN ring_carrier r ==> f((h:A->B) a) = (u:A->W) a)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `f IN hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
    SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fe:(B->bool)->B) n IN ring_carrier s /\
                ring_mul s (fe n) (fe n) = fe n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->W) ((fe:(B->bool)->B) n) = ring_1 w` ASSUME_TAC THENL
   [ABBREV_TAC `z = (f:B->W) ((fe:(B->bool)->B) n)` THEN
    SUBGOAL_THEN `(z:W) IN ring_carrier w /\ ring_mul w z z = z`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`w:W ring`; `z:W`; `ring_sub w (z:W) (ring_1 w)`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; FIELD_IMP_INTEGRAL_DOMAIN;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; RING_SUB_EQ_0] THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q) ==> q`) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (r:W ring) z z = z
        ==> ring_mul r z (ring_sub r z (ring_1 r)) = ring_0 r`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_homomorphism(s,subring_generated w t) (f:B->W)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `K = {x | x IN ring_carrier s /\ (f:B->W) x IN mw}` THEN
  SUBGOAL_THEN `prime_ideal s (K:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    MP_TAC(ISPECL [`s:B ring`; `subring_generated w (t:W->bool)`; `f:B->W`;
                   `mw:W->bool`] PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{a | a IN ring_carrier r /\ (h:A->B) a IN K} = m`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` (fun th -> REWRITE_TAC[th])
      THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
        SIMP_TAC[hopf_algebra];
        ASM_SIMP_TAC[]];
      UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal s (K:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `K:B->bool`]
      MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_SIMP_TAC[FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `K:B->bool = n` MP_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "K" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MESON_TAC[]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:B->bool`; `K:B->bool`] o check (fun th ->
    is_forall(concl th) &&
    is_iff(snd(dest_imp(snd(strip_forall(concl th))))))) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "K" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `prime_ideal (subring_generated w t) (mw:W->bool)` THEN
  REWRITE_TAC[prime_ideal; PROPER_IDEAL; SUBRING_GENERATED] THEN
  MESON_TAC[]);;

let HOPF_POINTS_REDUCTION_LOCAL = prove
 (`!r s w (h:A->B) (u:A->W) d e i b m t mw.
        noetherian_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        algebraically_closed_field w /\ ring_char w = 0 /\
        ring_monomorphism(r,w) u /\ hopf_algebra (r,s) h (d,e,i) /\
        finite_algebra (r,s) h /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        t subring_of w /\
        (!f x. f IN hopf_points (r,s,w) (h,u) /\ x IN ring_carrier s
               ==> f x IN t) /\
        prime_ideal (subring_generated w t) mw /\
        (!a. a IN ring_carrier r ==> (u a IN mw <=> a IN m)) /\
        (!f x. f IN hopf_points (r,s,w) (h,u) /\ x IN ring_carrier s
               ==> ring_sub w (f x) (u(e x)) IN mw)
        ==> local_ring s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s) (h:A->B) /\ ring_homomorphism(s,r) (e:B->A) /\
    (!a. a IN ring_carrier r ==> e(h a) = a) /\
    ring_homomorphism(r,w) (u:A->W)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
    SIMP_TAC[hopf_algebra; algebra_homomorphism] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal s {x | x IN ring_carrier s /\ (e:B->A) x IN m}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHIC_PREIMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[ring_epimorphism] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. maximal_ideal s n
        ==> n = {x | x IN ring_carrier s /\ (e:B->A) x IN m}`
   (fun th -> MESON_TAC[th]) THEN
  X_GEN_TAC `n:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `m:A->bool`; `t:W->bool`; `mw:W->bool`; `n:B->bool`]
    HOPF_POINTS_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->W` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier s` THENL
   [ALL_TAC; ASM_SMT_TAC[MAXIMAL_IDEAL_IMP_SUBSET; SUBSET]] THEN
  SUBGOAL_THEN
   `(e:B->A) x IN ring_carrier r /\ (f:B->W) x IN ring_carrier w /\
    (u:A->W)(e x) IN ring_carrier w`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `f IN hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
    REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:B->W`; `x:B`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_sub"))
        (concl th))) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `n:B->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(e:B->A) x` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `m:A->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `(!a b. a IN mw /\ b IN mw ==> ring_add w a b IN mw) /\
    (!a. a IN mw ==> ring_neg w a IN (mw:W->bool))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated w (t:W->bool)`; `mw:W->bool`]
      IN_RING_IDEAL_ADD) THEN
    MP_TAC(ISPECL [`subring_generated w (t:W->bool)`; `mw:W->bool`]
      IN_RING_IDEAL_NEG) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`w:W ring`; `(f:B->W) x`; `(u:A->W)(e(x:B))`]
   (RING_RULE
     `!r a b:W.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> b = ring_add r a (ring_neg r (ring_sub r a b)) /\
            a = ring_add r (ring_sub r a b) b`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> EQ_TAC THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Cartier pairing. A finite basis b of s over r makes s finite and flat *)
(* (FINITE_FLAT_ALGEBRA_MODULE_BASIS) and has a dual basis l in the dual     *)
(* module (ALGEBRA_MODULE_DUAL_BASIS), with the r-linear maps commuting with *)
(* finite sums (DUAL_MODULE_RING_SUM). For s cocommutative the Cartier dual  *)
(* s* = cartier_ring (r,s) h (d,e) has the dual basis as a basis, with sums  *)
(* taken pointwise (CARTIER_RING_SUM_APPLY,                                  *)
(* CARTIER_RING_DUAL_BASIS_EXPANSION), so a point ph of s* in w is           *)
(* determined by the values ph(l y) (CARTIER_POINTS_DUAL_BASIS), and so is   *)
(* the convolution of two points of s (HOPF_CONV_POINTS_DUAL_BASIS, using    *)
(* MODULE_HOMOMORPHISM_ALGEBRA_RING_SUM and                                  *)
(* MODULE_HOMOMORPHISM_DUAL_ALGEBRA_SCALE) or of two points of s*            *)
(* (CARTIER_POINTS_CONV_DUAL_BASIS, with CARTIER_RING_EVALUATION_DUAL).      *)
(* Writing <ph,q> for the sum of q(y) ph(l y) over y in b, the two           *)
(* rearrangements of double sums (RING_SUM_DOUBLE_SWAP_FACTOR,               *)
(* RING_SUM_MUL_SUMS) give <ph, q * q'> = <ph,q> <ph,q'>                     *)
(* (CARTIER_PAIRING_MUL_RIGHT) and <ph * ph', q> = <ph,q> <ph',q>            *)
(* (CARTIER_PAIRING_MUL_LEFT). The counit of either side pairs to 1          *)
(* (CARTIER_PAIRING_UNITS), <ph, q^n> = <ph,q>^n (CARTIER_PAIRING_POW), and  *)
(* an endomorphism g of w applied to both points applies g to the pairing    *)
(* (CARTIER_PAIRING_GALOIS). When w is a domain, the points ph of s* are     *)
(* linearly independent as functions y |-> ph(l y) on b                      *)
(* (CARTIER_POINTS_INDEPENDENT_DUAL_BASIS, by                                *)
(* RING_HOMOMORPHISMS_INDEPENDENT_SET), so when w is a field and s* has at   *)
(* least CARD b points, q is determined by <.,q>                             *)
(* (CARTIER_PAIRING_SEPARATES_POINTS). In the same way the points of s are   *)
(* independent on b (HOPF_POINTS_INDEPENDENT_BASIS, expanding each point     *)
(* along b), so when s has at least CARD b points, ph is determined by       *)
(* <ph,.> (CARTIER_PAIRING_SEPARATES_DUAL_POINTS). If moreover s has at      *)
(* least as many points as s* and K is a proper subgroup of the points of    *)
(* s*, then the restrictions of the characters <.,q> to K cannot all be      *)
(* distinct, since a group K has at most |K| distinct characters into a      *)
(* domain (GROUP_CHARACTERS_INDEPENDENT); so some q <> 1 has <K,q> = 1       *)
(* (CARTIER_POINTS_SUBGROUP_ANNIHILATOR). Over an algebraically closed field *)
(* of characteristic 0, where s and s* both have CARD b points (finflat.ml's *)
(* HOPF_POINTS_CARD_CHAR_0), every character chi of the point group of s is  *)
(* <ph,.> for exactly one point ph of s*: otherwise chi and the <ph,.> would *)
(* be CARD b + 1 independent functions on CARD b points                      *)
(* (CARTIER_POINTS_CHARACTERS, by FUNCTIONS_INDEPENDENT_CARD_LE). The lemmas *)
(* named here up to MODULE_HOMOMORPHISM_DUAL_ALGEBRA_SCALE,                  *)
(* CARTIER_RING_EVALUATION_DUAL and RING_SUM_DOUBLE_SWAP_FACTOR are in       *)
(* FLT/hopfpoints.ml; RING_SUM_MUL_SUMS is in Library/ringtheory.ml.         *)
(* ------------------------------------------------------------------------- *)

let CARTIER_PAIRING_MUL_RIGHT = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph q q'.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        q IN hopf_points (r,s,w) (h,u) /\ q' IN hopf_points (r,s,w) (h,u)
        ==> ring_sum w b
             (\y. ring_mul w (hopf_conv (r,s,w) (h,u) d q q' y) (ph(l y))) =
            ring_mul w (ring_sum w b (\y. ring_mul w (q y) (ph(l y))))
                       (ring_sum w b (\y. ring_mul w (q' y) (ph(l y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(cartier_ring (r,s) h (d,e),w) (ph:(B->A)->W) /\
    ring_homomorphism(s,w) (q:B->W) /\ ring_homomorphism(s,w) (q':B->W)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2. y1 IN b /\ y2 IN b
            ==> hopf_conv (r,s,r) (h:A->B,(\x:A. x)) (d:B->(B#B->A)->bool)
                  ((l:B->B->A) y1) (l y2) IN
                group_carrier(FST(dual_module r (algebra_module (r,s) h))) /\
                (ph:(B->A)->W)(hopf_conv (r,s,r) (h,(\x. x)) d (l y1) (l y2)) =
                ring_mul w (ph(l y1)) (ph((l:B->B->A) y2))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_conv (r,s,r) (h:A->B,(\x:A. x)) (d:B->(B#B->A)->bool)
        ((l:B->B->A) y1) (l y2) IN
      group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOPF_CONV_DUAL THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
                   `ph:(B->A)->W`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN b
        ==> (q:B->W) y IN ring_carrier w /\ (q':B->W) y IN ring_carrier w /\
            (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w /\
            y IN ring_carrier s`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `s:B ring`; EXISTS_TAC `s:B ring`;
      EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2 y. y1 IN b /\ y2 IN b /\ y IN b
              ==> (u:A->W)(hopf_conv (r,s,r) (h,(\x. x)) d
                     ((l:B->B->A) y1) (l y2) y) IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`y1:B`; `y2:B`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "hopf_conv")) (concl th) &&
      length(fst(strip_forall(concl th))) = 2)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` MP_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w b
     (\y. ring_mul w
           (ring_sum w b (\y1. ring_sum w b
             (\y2. ring_mul w
                    ((u:A->W)(hopf_conv (r,s,r) (h:A->B,(\x:A. x))
                       (d:B->(B#B->A)->bool) ((l:B->B->A) y1) (l y2) y))
                    (ring_mul w ((q:B->W) y1) ((q':B->W) y2)))))
           ((ph:(B->A)->W)(l y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC HOPF_CONV_POINTS_DUAL_BASIS THEN
    MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_DOUBLE_SWAP_FACTOR o
    lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_MUL_SUMS o rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`y1:B`; `y2:B`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "hopf_conv")) (concl th) &&
      length(fst(strip_forall(concl th))) = 2)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `ph:(B->A)->W`;
                 `hopf_conv (r,s,r) (h:A->B,(\x:A. x)) (d:B->(B#B->A)->bool)
                    ((l:B->B->A) y1) (l y2)`]
    CARTIER_POINTS_DUAL_BASIS) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b c d:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r /\ d IN ring_carrier r
                  ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
                      ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
  ASM_SIMP_TAC[]);;

let CARTIER_POINTS_CONV_DUAL_BASIS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph ph' fm.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        ph' IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        fm IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))
        ==> hopf_conv (r,cartier_ring (r,s) h (d,e),w)
             ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),u)
             (cartier_comul (r,s) h) ph ph' fm =
            ring_sum w b
             (\y1. ring_sum w b
                    (\y2. ring_mul w (u(fm(ring_mul s y1 y2)))
                                     (ring_mul w (ph(l y1)) (ph'(l y2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `sc = cartier_ring (r,s) (h:A->B) (d,e)` THEN
  ABBREV_TAC
   `hc = \a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`]
    ALGEBRA_HOMOMORPHISM_CARTIER_COMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    is_conj(concl th) && can
      (find_term ((=) `ring_neg:(B->A)ring->(B->A)->(B->A)`)) (concl th))) THEN
  SUBGOAL_THEN `(fm:B->A) IN ring_carrier(sc:(B->A)ring)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[hopf_conv; RESTRICTION; o_THM] THEN
  SUBGOAL_THEN
   `cartier_comul (r,s) (h:A->B) fm IN
    ring_carrier(tensor_ring (r,sc,sc) (hc:A->B->A,hc))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `algebra_homomorphism (r,sc,tensor_ring (r,sc,sc) (hc:A->B->A,hc))
       (hc,tensor_ring_inl (r,sc,sc) (hc,hc) o hc)
       (cartier_comul (r,s) (h:A->B))` THEN
    REWRITE_TAC[algebra_homomorphism] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,sc,w) (hc:A->B->A,u:A->W) (ph:(B->A)->W) /\
    algebra_homomorphism (r,sc,w) (hc:A->B->A,u:A->W) (ph':(B->A)->W)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(ph:(B->A)->W) IN
                  hopf_points (r,sc,w) (hc:A->B->A,u:A->W)` THEN
    UNDISCH_TAC `(ph':(B->A)->W) IN
                  hopf_points (r,sc,w) (hc:A->B->A,u:A->W)` THEN
    SIMP_TAC[IN_HOPF_POINTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `sc:(B->A)ring`; `sc:(B->A)ring`; `w:W ring`;
                 `hc:A->B->A`; `hc:A->B->A`; `u:A->W`; `ph:(B->A)->W`;
                 `ph':(B->A)->W`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s
        ==> RESTRICTION (ring_carrier(sc:(B->A)ring)) (\f:B->A. f y) IN
            group_carrier(FST(dual_module r
              (algebra_module (r,sc) (hc:A->B->A))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `y:B`] CARTIER_RING_EVALUATION_DUAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2. y1 IN ring_carrier s /\ y2 IN ring_carrier s
            ==> tensor_ring_lift (r,sc,sc,r) (hc:A->B->A,hc,(\x:A. x))
                  (RESTRICTION (ring_carrier(sc:(B->A)ring)) (\f:B->A. f y1),
                   RESTRICTION (ring_carrier sc) (\f:B->A. f y2)) IN
                group_carrier(FST(dual_module r
                  (algebra_module (r,tensor_ring (r,sc,sc) (hc,hc))
                                  (tensor_ring_inl (r,sc,sc) (hc,hc) o hc)))) /\
                !p q. p IN ring_carrier sc /\ q IN ring_carrier sc
                      ==> tensor_ring_lift (r,sc,sc,r) (hc,hc,(\x. x))
                            (RESTRICTION (ring_carrier sc) (\f:B->A. f y1),
                             RESTRICTION (ring_carrier sc) (\f:B->A. f y2))
                            (module_tensor r
                              (algebra_module (r,sc) hc,
                               algebra_module (r,sc) hc)
                              p q) =
                          ring_mul r (p y1) (q y2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `sc:(B->A)ring`; `sc:(B->A)ring`;
                   `hc:A->B->A`; `hc:A->B->A`;
                   `RESTRICTION (ring_carrier(sc:(B->A)ring)) (\f:B->A. f y1)`;
                   `RESTRICTION (ring_carrier(sc:(B->A)ring)) (\f:B->A. f y2)`]
      TENSOR_RING_LIFT_DUAL) THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,sc,sc) (hc:A->B->A,hc))
        ==> tensor_ring_lift (r,sc,sc,w) (hc,hc,u) (ph,ph') z =
            ring_sum w b (\y1. ring_sum w b (\y2.
              ring_mul w
               ((u:A->W)(tensor_ring_lift (r,sc,sc,r) (hc,hc,(\x:A. x))
                  (RESTRICTION (ring_carrier sc) (\f:B->A. f y1),
                   RESTRICTION (ring_carrier sc) (\f:B->A. f y2)) z))
               (ring_mul w ((ph:(B->A)->W)((l:B->B->A) y1))
                           ((ph':(B->A)->W)(l y2)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TENSOR_RING_LINEAR_EQ THEN
     EXISTS_TAC `algebra_module (r,w) (u:A->W)` THEN
     ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
        ASM_SIMP_TAC[ETA_AX; RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_RING_SUM THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
        BETA_TAC THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_RING_SUM THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
        BETA_TAC THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_ALGEBRA_SCALE THEN
        ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPECL [`y1:B`; `y2:B`] o check (fun th ->
            is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "module_tensor")) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "RESTRICTION")) (concl th))) THEN
          ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
          SUBGOAL_THEN
           `module r (algebra_module (r,tensor_ring (r,sc,sc) (hc,hc))
                      (tensor_ring_inl (r,sc,sc) (hc:A->B->A,hc) o hc))`
          ASSUME_TAC THENL
           [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
            ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
            ALL_TAC] THEN
          FIRST_ASSUM(fun th ->
            REWRITE_TAC[CONJUNCT1(CONJUNCT2(MATCH_MP DUAL_MODULE th))]) THEN
          REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
          TRY(DISCH_THEN(ACCEPT_TAC o CONJUNCT2));
          MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `sc:(B->A)ring` THEN
          ASM_SMT_TAC[algebra_homomorphism]];
      MAP_EVERY X_GEN_TAC [`p:B->A`; `p':B->A`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `!y. y IN b
              ==> (u:A->W)((p:B->A) y) IN ring_carrier w /\
                  (u:A->W)((p':B->A) y) IN ring_carrier w /\
                  (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w /\
                  (ph':(B->A)->W)(l y) IN ring_carrier w /\
                  y IN ring_carrier s`
        ASSUME_TAC THENL
         [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
           [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
          SUBGOAL_THEN `(p:B->A) y IN ring_carrier r /\ (p':B->A) y IN
                        ring_carrier r`
          STRIP_ASSUME_TAC THENL
           [SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))`
            ASSUME_TAC THENL
             [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
            MP_TAC(ISPECL [`r:A ring`;
                           `algebra_module (r,s) (h:A->B)`; `p:B->A`]
              IN_DUAL_MODULE) THEN
            MP_TAC(ISPECL [`r:A ring`;
                           `algebra_module (r,s) (h:A->B)`; `p':B->A`]
              IN_DUAL_MODULE) THEN
            ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
            ALL_TAC] THEN
          REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
           [EXISTS_TAC `r:A ring`; EXISTS_TAC `r:A ring`;
            EXISTS_TAC `sc:(B->A)ring`; EXISTS_TAC `sc:(B->A)ring`] THEN
          ASM_SIMP_TAC[] THEN ASM_SMT_TAC[algebra_homomorphism];
          ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
         `ring_sum w b (\y1. ring_sum w b (\y2.
            ring_mul w (ring_mul w ((u:A->W)((p:B->A) y1))
                                   ((ph:(B->A)->W)((l:B->B->A) y1)))
                       (ring_mul w (u((p':B->A) y2))
                        ((ph':(B->A)->W)(l y2)))))` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                         `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                         `l:B->B->A`; `ph:(B->A)->W`; `p:B->A`]
            CARTIER_POINTS_DUAL_BASIS) THEN
          MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                         `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                         `l:B->B->A`; `ph':(B->A)->W`; `p':B->A`]
            CARTIER_POINTS_DUAL_BASIS) THEN
          ASM_REWRITE_TAC[] THEN
          REPEAT(DISCH_THEN SUBST1_TAC) THEN
          MATCH_MP_TAC RING_SUM_MUL_SUMS THEN ASM_SIMP_TAC[RING_MUL];
          ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o SPECL [`y1:B`; `y2:B`] o check (fun th ->
            is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "module_tensor")) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "RESTRICTION")) (concl th))) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`p:B->A`; `p':B->A`] o CONJUNCT2) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[ASSUME
          `ring_carrier (sc:(B->A)ring) =
           group_carrier (FST (dual_module r (algebra_module (r,s) (h:A->B))))`]
          th]) THEN
        SUBGOAL_THEN `(p:B->A) y1 IN ring_carrier r /\ (p':B->A) y2 IN
                      ring_carrier r`
        STRIP_ASSUME_TAC THENL
         [SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))`
          ASSUME_TAC THENL
           [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
          MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->B)`; `p:B->A`]
            IN_DUAL_MODULE) THEN
          MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->B)`; `p':B->A`]
            IN_DUAL_MODULE) THEN
          ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN ASM SET_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`]
             RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
        MATCH_MP_TAC(RING_RULE
         `!r a b c d:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                        c IN ring_carrier r /\ d IN ring_carrier r
                        ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
                            ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
        ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "tensor_ring_lift")) (concl th) &&
      length(fst(strip_forall(concl th))) = 1)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(y1:B) IN ring_carrier s /\ (y2:B) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`;
                 `tensor_ring_lift (r,sc,sc,r) (hc:A->B->A,hc,(\x:A. x))
                   (RESTRICTION (ring_carrier(sc:(B->A)ring)) (\f:B->A. f y1),
                    RESTRICTION (ring_carrier sc) (\f:B->A. f y2))`;
                 `module_tensor r (algebra_module (r,s) (h:A->B),
                                   algebra_module (r,s) h) y1 y2`;
                 `fm:B->A`] CARTIER_COMUL_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier s
        ==> RESTRICTION (group_carrier(FST(dual_module r
                           (algebra_module (r,s) (h:A->B))))) (\f:B->A. f y) IN
            group_carrier(FST(dual_module r
              (algebra_module (r,sc:(B->A)ring) (hc:A->B->A))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                   `e:B->A`; `i:B->B`; `y:B`] CARTIER_RING_EVALUATION_DUAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sc:(B->A)ring`; `sc:(B->A)ring`; `hc:A->B->A`; `hc:A->B->A`;
    `RESTRICTION (group_carrier(FST(dual_module r
       (algebra_module (r,s) (h:A->B))))) (\f:B->A. f y1)`;
    `RESTRICTION (group_carrier(FST(dual_module r
       (algebra_module (r,s) (h:A->B))))) (\f:B->A. f y2)`]
    TENSOR_RING_LIFT_DUAL) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        is_comb(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "tensor_ring_lift")) (concl th) &&
        not(is_forall(concl th)))) THEN
      SUBGOAL_THEN
       `module r (algebra_module (r,tensor_ring (r,sc,sc) (hc,hc))
                  (tensor_ring_inl (r,sc,sc) (hc:A->B->A,hc) o hc))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[CONJUNCT1(CONJUNCT2(MATCH_MP DUAL_MODULE th))]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
        TENSOR_RING_MODULE_TENSOR) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`p:B->A`; `q:B->A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                     `e:B->A`; `i:B->B`] TENSOR_MODULE_CARTIER_RING) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 th))]) THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                     `p:B->A`; `q:B->A`] TENSOR_RING_LIFT_DUAL) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `\x:B. x`; `\x:B. x`]
                   TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let CARTIER_PAIRING_MUL_LEFT = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph ph' q.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        ph' IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        q IN hopf_points (r,s,w) (h,u)
        ==> ring_sum w b
             (\y. ring_mul w (q y)
                   (hopf_conv (r,cartier_ring (r,s) h (d,e),w)
                     ((\a. RESTRICTION (ring_carrier s)
                             (\x. ring_mul r a (e x))),u)
                     (cartier_comul (r,s) h) ph ph' (l y))) =
            ring_mul w (ring_sum w b (\y. ring_mul w (q y) (ph(l y))))
                       (ring_sum w b (\y. ring_mul w (q y) (ph'(l y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w b
     (\y. ring_mul w
           (ring_sum w b (\y1. ring_sum w b (\y2.
              ring_mul w ((u:A->W)((l:B->B->A) y (ring_mul s y1 y2)))
                         (ring_mul w ((ph:(B->A)->W)(l y1))
                                     ((ph':(B->A)->W)(l y2))))))
           ((q:B->W) y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`; `ph':(B->A)->W`;
                   `(l:B->B->A) y`] CARTIER_POINTS_CONV_DUAL_BASIS) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `q IN hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
          SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism];
          ASM SET_TAC[]];
      REWRITE_TAC[RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,w) (q:B->W) /\
    ring_homomorphism(cartier_ring (r,s) h (d,e),w) (ph:(B->A)->W) /\
    ring_homomorphism(cartier_ring (r,s) h (d,e),w) (ph':(B->A)->W)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!y. y IN b
        ==> (q:B->W) y IN ring_carrier w /\
            (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w /\
            (ph':(B->A)->W)(l y) IN ring_carrier w /\
            y IN ring_carrier s /\
            (!x. x IN ring_carrier s ==> l y x IN ring_carrier r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `l:B->B->A`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "dual_module")) (concl th))) THEN
      ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_DOUBLE_SWAP_FACTOR o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_MUL_SUMS o rand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y1:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y2:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul s (y1:B) y2 IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum w b (\y. ring_mul w ((u:A->W)((l:B->B->A) y (ring_mul s y1 y2)))
                                 ((q:B->W) y)) =
    ring_mul w (q y1) (q y2)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(q:B->W)(ring_mul s y1 y2)` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [MATCH_MP th (ASSUME `ring_mul s (y1:B) y2 IN ring_carrier s`)]) THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                     `q:B->W`; `\y:B. (l:B->B->A) y (ring_mul s y1 y2)`;
                     `\y:B. y`; `b:B->bool`] HOPF_POINTS_RING_SUM) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      MP_TAC(ISPECL [`s:B ring`; `w:W ring`; `q:B->W`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b c d:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r /\ d IN ring_carrier r
                  ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
                      ring_mul r (ring_mul r c a) (ring_mul r d b)`) THEN
  ASM_SIMP_TAC[]);;

let CARTIER_PAIRING_UNITS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph q.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        q IN hopf_points (r,s,w) (h,u)
        ==> ring_sum w b
             (\y. ring_mul w (RESTRICTION (ring_carrier s) (u o e) y)
                             (ph(l y))) = ring_1 w /\
            ring_sum w b
             (\y. ring_mul w (q y)
                   (RESTRICTION (ring_carrier(cartier_ring (r,s) h (d,e)))
                     (u o (\ph. ph(ring_1 s))) (l y))) = ring_1 w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] HOPF_COUNIT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(cartier_ring (r,s) h (d,e),w) (ph:(B->A)->W) /\
    ring_homomorphism(s,w) (q:B->W)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum w b (\y. ring_mul w ((u:A->W)
         (RESTRICTION (ring_carrier s) (e:B->A) y)) ((ph:(B->A)->W)(l y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier s` ASSUME_TAC THENL
       [ASM SET_TAC[]; ASM_REWRITE_TAC[RESTRICTION; o_THM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`;
                   `RESTRICTION (ring_carrier s) (e:B->A)`]
      CARTIER_POINTS_DUAL_BASIS) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      is_const(rator(lhs(concl th))) &&
      fst(dest_const(rator(lhs(concl th)))) = "ring_1")) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w b (\y. ring_mul w ((u:A->W)((l:B->B->A) y (ring_1 s)))
                                ((q:B->W) y))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `l:B->B->A`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "dual_module")) (concl th))) THEN
      ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                   RING_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `q:B->W`; `\y:B. (l:B->B->A) y (ring_1 s)`; `\y:B. y`;
                 `b:B->bool`] HOPF_POINTS_RING_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `l:B->B->A`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "dual_module")) (concl th))) THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 s:B` o check (fun th ->
    is_forall(concl th) &&
    let c = snd(dest_imp(snd(dest_forall(concl th)))) in
    is_eq c && is_var(lhs c))) THEN
  REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]);;

let CARTIER_PAIRING_GALOIS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph q g.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(w,w) g /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        q IN hopf_points (r,s,w) (h,u)
        ==> ring_sum w b
             (\y. ring_mul w (hopf_point_action s g q y)
                   (hopf_point_action (cartier_ring (r,s) h (d,e)) g ph
                     (l y))) =
            g(ring_sum w b (\y. ring_mul w (q y) (ph(l y))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_homomorphism(cartier_ring (r,s) h (d,e),w) (ph:(B->A)->W) /\
    ring_homomorphism(s,w) (q:B->W)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN b ==> (q:B->W) y IN ring_carrier w /\
                   (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y:B. ring_mul w ((q:B->W) y) ((ph:(B->A)->W)((l:B->B->A) y))`;
    `b:B->bool`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (ASSUME `ring_homomorphism(w:W ring,w) g`))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier s /\
                (l:B->B->A) y IN ring_carrier(cartier_ring (r,s) h (d,e))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM] THEN
  MP_TAC(ISPECL [`w:W ring`; `w:W ring`; `g:W->W`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[]);;

let CARTIER_PAIRING_POW = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph q n.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        q IN hopf_points (r,s,w) (h,u)
        ==> ring_sum w b
             (\y. ring_mul w
                   (group_pow (hopf_point_group (r,s,w) (h,u) (d,e,i)) q n y)
                   (ph(l y))) =
            ring_pow w (ring_sum w b (\y. ring_mul w (q y) (ph(l y)))) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[group_pow; ring_pow] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`; `q:B->W`]
      CARTIER_PAIRING_UNITS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_pow; ring_pow] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CARTIER_PAIRING_MUL_RIGHT THEN
  MAP_EVERY EXISTS_TAC [`e:B->A`; `i:B->B`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    fst(dest_const(rator(lhs(concl th)))) = "group_carrier")) THEN
  MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]);;

let CARTIER_POINTS_INDEPENDENT_DUAL_BASIS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l c.
        integral_domain w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        (!ph. ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                     ((\a. RESTRICTION (ring_carrier s)
                             (\x. ring_mul r a (e x))),u)
              ==> c ph IN ring_carrier w) /\
        (!y. y IN b
             ==> ring_sum w
                  (hopf_points (r,cartier_ring (r,s) h (d,e),w)
                    ((\a. RESTRICTION (ring_carrier s)
                            (\x. ring_mul r a (e x))),u))
                  (\ph. ring_mul w (c ph) (ph(l y))) = ring_0 w)
        ==> !ph. ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                        ((\a. RESTRICTION (ring_carrier s)
                                (\x. ring_mul r a (e x))),u)
                 ==> c ph = ring_0 w`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = hopf_points (r,cartier_ring (r,s) h (d,e),w)
                   ((\a. RESTRICTION (ring_carrier s)
                     (\x. ring_mul r a ((e:B->A) x))),
                    (u:A->W))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
                 `P:((B->A)->W)->bool`; `c:((B->A)->W)->W`]
    RING_HOMOMORPHISMS_INDEPENDENT_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `!ph. ph IN P ==> ring_homomorphism(cartier_ring (r,s) h (d,e),w)
                       (ph:(B->A)->W) /\
                     ph IN EXTENSIONAL
                       (ring_carrier(cartier_ring (r,s) h (d,e)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:(B->A)->W`; `g:(B->A)->W`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM NOT_FORALL_THM; GSYM NOT_IMP] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(f:(B->A)->W = g)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(cartier_ring (r,s) (h:A->B) (d,e))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `fm:B->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(fm:B->A) IN group_carrier(FST(dual_module r (algebra_module (r,s) h)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!ph y. ph IN P /\ y IN b
            ==> (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w) /\
    (!y. y IN b ==> (u:A->W)((fm:B->A) y) IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` ASSUME_TAC THENL
       [ASM_SMT_TAC[MODULE_ALGEBRA_MODULE; hopf_algebra]; ALL_TAC] THEN
      UNDISCH_TAC `(fm:B->A) IN group_carrier(FST(dual_module r
                     (algebra_module (r,s) h)))` THEN
      ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w P
     (\ph. ring_mul w ((c:((B->A)->W)->W) ph)
            (ring_sum w b (\y. ring_mul w ((u:A->W)((fm:B->A) y))
                                          ((ph:(B->A)->W)((l:B->B->A)
                                                          y)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`; `fm:B->A`]
      CARTIER_POINTS_DUAL_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(ph:(B->A)->W) IN P` THEN EXPAND_TAC "P" THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w P (\ph. ring_sum w b
      (\y. ring_mul w ((u:A->W)((fm:B->A) y))
            (ring_mul w ((c:((B->A)->W)->W) ph)
                        ((ph:(B->A)->W)((l:B->B->A) y)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w b (\y. ring_mul w ((c:((B->A)->W)->W) ph)
         (ring_mul w ((u:A->W)((fm:B->A) y))
          ((ph:(B->A)->W)((l:B->B->A) y))))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b c:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                    c IN ring_carrier r
                    ==> ring_mul r a (ring_mul r b c) =
                        ring_mul r b (ring_mul r a c)`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul w ((u:A->W)((fm:B->A) y))
      (ring_sum w P (\ph. ring_mul w ((c:((B->A)->W)->W) ph)
                                   ((ph:(B->A)->W)((l:B->B->A) y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL];
    ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let CARTIER_PAIRING_SEPARATES_POINTS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l q q'.
        field w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        CARD b <= CARD(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        q IN hopf_points (r,s,w) (h,u) /\ q' IN hopf_points (r,s,w) (h,u) /\
        (!ph. ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                     ((\a. RESTRICTION (ring_carrier s)
                             (\x. ring_mul r a (e x))),u)
              ==> ring_sum w b (\y. ring_mul w (q y) (ph(l y))) =
                  ring_sum w b (\y. ring_mul w (q' y) (ph(l y))))
        ==> q = q'`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = hopf_points (r,cartier_ring (r,s) h (d,e),w)
                   ((\a. RESTRICTION (ring_carrier s)
                     (\x. ring_mul r a ((e:B->A) x))),
                    (u:A->W))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,w) (q:B->W) /\ ring_homomorphism(s,w) (q':B->W) /\
    q IN EXTENSIONAL(ring_carrier s) /\ q' IN EXTENSIONAL(ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!ph y. ph IN P /\ y IN b
            ==> (ph:(B->A)->W)((l:B->B->A) y) IN ring_carrier w) /\
    (!y. y IN b ==> (q:B->W) y IN ring_carrier w /\
                    (q':B->W) y IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN
      UNDISCH_TAC `(ph:(B->A)->W) IN P` THEN EXPAND_TAC "P" THEN
      SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN ASM_SIMP_TAC[];
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y0. y0 IN b ==> (q:B->W) y0 = q' y0` ASSUME_TAC THENL
   [X_GEN_TAC `y0:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`w:W ring`; `\(ph:(B->A)->W) y. ph((l:B->B->A) y)`;
                     `P:((B->A)->W)->bool`; `b:B->bool`]
        FUNCTIONS_INDEPENDENT_DUAL) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `c:((B->A)->W)->W` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                       `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                       `l:B->B->A`; `c:((B->A)->W)->W`]
          CARTIER_POINTS_INDEPENDENT_DUAL_BASIS) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y0:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:((B->A)->W)->W` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_sub w ((q:B->W) y0) (q' y0) = ring_0 w` MP_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0]] THEN
    SUBGOAL_THEN
     `ring_sub w ((q:B->W) y0) (q' y0) =
      ring_sum w b (\y. ring_mul w (ring_sub w ((q:B->W) y) (q' y))
                         (if y = y0 then ring_1 w else ring_0 w))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum w b (\y. if y = y0 then ring_sub w ((q:B->W) y0) (q' y0)
                          else ring_0 w)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SIMP_TAC[RING_SUB];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_SUB]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w b (\y. ring_mul w (ring_sub w ((q:B->W) y) (q' y))
        (ring_sum w P (\i. ring_mul w ((c:((B->A)->W)->W) i)
                                     (i((l:B->B->A) y)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w b (\y. ring_sum w P (\i. ring_mul w ((c:((B->A)->W)->W) i)
        (ring_mul w (ring_sub w ((q:B->W) y) (q' y)) (i((l:B->B->A) y)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w P (\i. ring_mul w (ring_sub w ((q:B->W) y) (q' y))
          (ring_mul w ((c:((B->A)->W)->W) i) (i((l:B->B->A) y))))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
        ASM_SIMP_TAC[RING_MUL; RING_SUB];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:(B->A)->W` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(RING_RULE
         `!r a b c:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                      c IN ring_carrier r
                      ==> ring_mul r a (ring_mul r b c) =
                          ring_mul r b (ring_mul r a c)`) THEN
        ASM_SIMP_TAC[RING_SUB]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_SUB]];
      DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `j:(B->A)->W` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul w ((c:((B->A)->W)->W) j)
       (ring_sum w b (\y. ring_mul w (ring_sub w ((q:B->W) y) (q' y))
                                    (j((l:B->B->A) y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL; RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum w b (\y. ring_mul w (ring_sub w ((q:B->W) y) (q' y))
                                  (j((l:B->B->A) y))) = ring_0 w`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO]) THEN
    TRANS_TAC EQ_TRANS
     `ring_sub w (ring_sum w b (\y. ring_mul w ((q:B->W) y) (j((l:B->B->A) y))))
                (ring_sum w b (\y. ring_mul w ((q':B->W) y) (j(l y))))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum w b (\y. ring_sub w
                      (ring_mul w ((q:B->W) y) (j((l:B->B->A) y)))
                                    (ring_mul w ((q':B->W) y) (j(l y))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_SUM_SUB THEN ASM_SIMP_TAC[RING_MUL]];
      ASM_SIMP_TAC[RING_SUB_REFL; RING_SUM]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(s:B ring)` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (BINOP_CONV o RAND_CONV)
    [MATCH_MP th (ASSUME `(x:B) IN ring_carrier s`)]) THEN
  SUBGOAL_THEN `!y. y IN b ==> (l:B->B->A) y x IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `l:B->B->A`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "dual_module")) (concl th))) THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `q:B->W`; `\y:B. (l:B->B->A) y x`; `\y:B. y`; `b:B->bool`]
    HOPF_POINTS_RING_SUM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `q':B->W`; `\y:B. (l:B->B->A) y x`; `\y:B. y`; `b:B->bool`]
    HOPF_POINTS_RING_SUM) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `!y. y IN b ==> (y:B) IN ring_carrier s` (fun th ->
    SIMP_TAC[th]) THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let HOPF_POINTS_INDEPENDENT_BASIS = prove
 (`!r s w (h:A->B) (u:A->W) b l c.
        integral_domain w /\ ring_homomorphism(r,s) h /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,s,w) (h,u)) /\
        (!q. q IN hopf_points (r,s,w) (h,u) ==> c q IN ring_carrier w) /\
        (!y. y IN b
             ==> ring_sum w (hopf_points (r,s,w) (h,u))
                  (\q. ring_mul w (c q) (q y)) = ring_0 w)
        ==> !q. q IN hopf_points (r,s,w) (h,u) ==> c q = ring_0 w`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN P ==> ring_homomorphism(s,w) (q:B->W) /\
                   q IN EXTENSIONAL (ring_carrier s)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `w:W ring`; `P:(B->W)->bool`; `c:(B->W)->W`]
    RING_HOMOMORPHISMS_INDEPENDENT_SET) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:B->W`; `g:B->W`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM NOT_FORALL_THM; GSYM NOT_IMP] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(f:B->W = g)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(s:B ring)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!y. y IN b ==> (l:B->B->A) y x IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `module r (algebra_module (r,s) (h:A->B))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `l:B->B->A`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "dual_module")) (concl th))) THEN
    ASM_SIMP_TAC[IN_DUAL_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN P
        ==> (q:B->W) x =
            ring_sum w b (\y. ring_mul w ((u:A->W)((l:B->B->A) y x)) (q y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [MATCH_MP th (ASSUME `(x:B) IN ring_carrier s`)]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sum")) (concl th) &&
        not(can (find_term ((=) `P:(B->W)->bool`)) (concl th)))) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `q:B->W`; `\y:B. (l:B->B->A) y x`; `\y:B. y`; `b:B->bool`]
      HOPF_POINTS_RING_SUM) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(q:B->W) IN P` THEN EXPAND_TAC "P" THEN
      ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q y. q IN P /\ y IN b ==> (q:B->W) y IN ring_carrier w) /\
    (!y. y IN b ==> (u:A->W)((l:B->B->A) y x) IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[];
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w P
     (\q. ring_mul w ((c:(B->W)->W) q)
            (ring_sum w b (\y. ring_mul w ((u:A->W)((l:B->B->A) y x))
                                          ((q:B->W) y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w P (\q. ring_sum w b
      (\y. ring_mul w ((u:A->W)((l:B->B->A) y x))
            (ring_mul w ((c:(B->W)->W) q) ((q:B->W) y))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w b (\y. ring_mul w ((c:(B->W)->W) q)
         (ring_mul w ((u:A->W)((l:B->B->A) y x)) ((q:B->W) y)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b c:W. a IN ring_carrier r /\ b IN ring_carrier r /\
                    c IN ring_carrier r
                    ==> ring_mul r a (ring_mul r b c) =
                        ring_mul r b (ring_mul r a c)`) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul w ((u:A->W)((l:B->B->A) y x))
      (ring_sum w P (\q. ring_mul w ((c:(B->W)->W) q) ((q:B->W) y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL];
    ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let CARTIER_PAIRING_SEPARATES_DUAL_POINTS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l ph ph'.
        field w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ b SUBSET ring_carrier s /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,s,w) (h,u)) /\
        CARD b <= CARD(hopf_points (r,s,w) (h,u)) /\
        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u) /\
        ph' IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u) /\
        (!q. q IN hopf_points (r,s,w) (h,u)
             ==> ring_sum w b (\y. ring_mul w (q y) (ph(l y))) =
                 ring_sum w b (\y. ring_mul w (q y) (ph'(l y))))
        ==> ph = ph'`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_homomorphism(cartier_ring (r,s) h (d,e),w) (ph:(B->A)->W) /\
    ring_homomorphism(cartier_ring (r,s) h (d,e),w) (ph':(B->A)->W) /\
    ph IN EXTENSIONAL(ring_carrier(cartier_ring (r,s) (h:A->B) (d,e))) /\
    ph' IN EXTENSIONAL(ring_carrier(cartier_ring (r,s) (h:A->B) (d,e)))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS; algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!q y. q IN P /\ y IN b ==> (q:B->W) y IN ring_carrier w) /\
    (!y. y IN b ==> (ph:(B->A)->W) ((l:B->B->A) y) IN ring_carrier w /\
                    (ph':(B->A)->W) (l y) IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `s:B ring` THEN
      UNDISCH_TAC `(q:B->W) IN P` THEN EXPAND_TAC "P" THEN
      SIMP_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
      DISCH_THEN(K ALL_TAC) THEN ASM SET_TAC[];
      EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `cartier_ring (r,s) (h:A->B) (d,e)` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y0. y0 IN b ==> (ph:(B->A)->W) ((l:B->B->A) y0) = ph' (l y0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y0:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `\(q:B->W) (y:B). q y`;
                   `P:(B->W)->bool`; `b:B->bool`]
      FUNCTIONS_INDEPENDENT_DUAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `c:(B->W)->W` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                     `b:B->bool`; `l:B->B->A`; `c:(B->W)->W`]
        HOPF_POINTS_INDEPENDENT_BASIS) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y0:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(B->W)->W` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_sub w ((ph:(B->A)->W) ((l:B->B->A) y0)) (ph' (l y0)) = ring_0 w`
    MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0]] THEN
    SUBGOAL_THEN
     `ring_sub w ((ph:(B->A)->W) ((l:B->B->A) y0)) (ph' (l y0)) =
      ring_sum w b (\y. ring_mul w (if y = y0 then ring_1 w else ring_0 w)
                         (ring_sub w (ph (l y)) (ph' (l y))))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum w b (\y. if y = y0
                          then ring_sub w ((ph:(B->A)->W) ((l:B->B->A) y0))
                                          (ph' (l y0))
                          else ring_0 w)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SIMP_TAC[RING_SUB];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_SUB]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w b (\y. ring_mul w
        (ring_sum w P (\q. ring_mul w ((c:(B->W)->W) q) ((q:B->W) y)))
        (ring_sub w ((ph:(B->A)->W) ((l:B->B->A) y)) (ph' (l y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w b (\y. ring_sum w P (\q. ring_mul w ((c:(B->W)->W) q)
        (ring_mul w ((q:B->W) y)
          (ring_sub w ((ph:(B->A)->W) ((l:B->B->A) y)) (ph' (l y))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum w P (\q. ring_mul w
          (ring_mul w ((c:(B->W)->W) q) ((q:B->W) y))
          (ring_sub w ((ph:(B->A)->W) ((l:B->B->A) y)) (ph' (l y))))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_RMUL THEN
        ASM_SIMP_TAC[RING_MUL; RING_SUB];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:B->W` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN ASM_SIMP_TAC[RING_SUB]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[]; MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_SUB]];
      DISCH_THEN SUBST1_TAC] THEN
    BETA_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `q:B->W` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul w ((c:(B->W)->W) q)
       (ring_sum w b (\y. ring_mul w ((q:B->W) y)
          (ring_sub w ((ph:(B->A)->W) ((l:B->B->A) y)) (ph' (l y)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL; RING_SUB];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum w b (\y. ring_mul w ((q:B->W) y)
        (ring_sub w ((ph:(B->A)->W) ((l:B->B->A) y)) (ph' (l y)))) =
      ring_0 w`
     (fun th -> ASM_SIMP_TAC[th; RING_MUL_RZERO]) THEN
    TRANS_TAC EQ_TRANS
     `ring_sub w
        (ring_sum w b (\y. ring_mul w ((q:B->W) y)
                            ((ph:(B->A)->W) ((l:B->B->A) y))))
        (ring_sum w b (\y. ring_mul w (q y) (ph' (l y))))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum w b (\y. ring_sub w
          (ring_mul w ((q:B->W) y) ((ph:(B->A)->W) ((l:B->B->A) y)))
          (ring_mul w (q y) (ph' (l y))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_LDISTRIB THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_SUM_SUB THEN ASM_SIMP_TAC[RING_MUL]];
      FIRST_X_ASSUM(MP_TAC o SPEC `q:B->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ph':(B->A)->W`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sum")) (concl th))) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `(q:B->W) IN P` THEN EXPAND_TAC "P" THEN SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_SUM]];
    ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `ring_carrier(cartier_ring (r,s) (h:A->B) (d,e))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `fm:B->A` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `ph':(B->A)->W`; `fm:B->A`]
    CARTIER_POINTS_DUAL_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                 `l:B->B->A`; `ph:(B->A)->W`; `fm:B->A`]
    CARTIER_POINTS_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

let GROUP_CHARACTERS_INDEPENDENT =
  let lemma = prove
   (`!G (l:B ring) (s:(A->B)->bool) d a y.
        FINITE s /\
        (!f. f IN s
             ==> (!x. x IN group_carrier G ==> f x IN ring_carrier l) /\
                 (!x y. x IN group_carrier G /\ y IN group_carrier G
                        ==> f(group_mul G x y) = ring_mul l (f x) (f y))) /\
        (!f. f IN s ==> d f IN ring_carrier l) /\
        a IN s /\ y IN group_carrier G /\
        (!x. x IN group_carrier G
             ==> ring_sum l s (\f. ring_mul l (d f) (f x)) = ring_0 l)
        ==> !x. x IN group_carrier G
                ==> ring_sum l s
                     (\f. ring_mul l
                           (ring_mul l (d f) (ring_sub l (f y) (a y)))
                           (f x)) = ring_0 l`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!f x. f IN s /\ x IN group_carrier G
            ==> (f:A->B) x IN ring_carrier l /\
                ring_mul l (d f) (f x) IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (y:A) x IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l s
        (\f. ring_sub l (ring_mul l (d f) ((f:A->B) (group_mul G y x)))
                        (ring_mul l (a y) (ring_mul l (d f) (f x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:A->B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!r c u v w:B.
          c IN ring_carrier r /\ u IN ring_carrier r /\
          v IN ring_carrier r /\ w IN ring_carrier r
          ==> ring_mul r (ring_mul r c (ring_sub r u v)) w =
              ring_sub r (ring_mul r c (ring_mul r u w))
                         (ring_mul r v (ring_mul r c w))`) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_SUM_SUB; RING_SUM_LMUL; RING_MUL; RING_MUL_RZERO;
                   RING_SUB_REFL; RING_0]]) in
  prove
   (`!G (l:B ring) (s:(A->B)->bool) c.
        integral_domain l /\ FINITE s /\
        (!f. f IN s
             ==> (!x. x IN group_carrier G ==> f x IN ring_carrier l) /\
                 f(group_id G) = ring_1 l /\
                 (!x y. x IN group_carrier G /\ y IN group_carrier G
                        ==> f(group_mul G x y) = ring_mul l (f x) (f y))) /\
        (!f g. f IN s /\ g IN s /\ ~(f = g)
               ==> ?x. x IN group_carrier G /\ ~(f x = g x)) /\
        (!f. f IN s ==> c f IN ring_carrier l) /\
        (!x. x IN group_carrier G
             ==> ring_sum l s (\f. ring_mul l (c f) (f x)) = ring_0 l)
        ==> !f. f IN s ==> c f = ring_0 l`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!t. FINITE t
          ==> t SUBSET (s:(A->B)->bool)
              ==> !d. (!f. f IN t ==> d f IN ring_carrier l) /\
                      (!x. x IN group_carrier G
                           ==> ring_sum l t (\f. ring_mul l (d f) (f x)) =
                               ring_0 l)
                      ==> !f. f IN t ==> d f = ring_0 l`
     (fun th -> MP_TAC(SPEC `s:(A->B)->bool` th) THEN
                ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
                ASM_REWRITE_TAC[]) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[NOT_IN_EMPTY; INSERT_SUBSET] THEN
    MAP_EVERY X_GEN_TAC [`a:A->B`; `t:(A->B)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    DISCH_THEN(fun ih -> STRIP_TAC THEN X_GEN_TAC `d:(A->B)->B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sum")) THEN
      MP_TAC(MP ih (ASSUME `(t:(A->B)->bool) SUBSET s`))) THEN
    SUBGOAL_THEN
     `!f x. f IN a INSERT t /\ x IN group_carrier G
            ==> (f:A->B) x IN ring_carrier l`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun ih ->
      SUBGOAL_THEN `!f. f IN t ==> (d:(A->B)->B) f = ring_0 l` ASSUME_TAC THENL
       [X_GEN_TAC `f:A->B` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`f:A->B`; `a:A->B`] o check (fun th ->
          is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
          is_exists(snd(dest_imp(snd(strip_forall(concl th))))))) THEN
        ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
        MP_TAC(SPEC
         `\g. ring_mul l (d g) (ring_sub l ((g:A->B) y) (a y))` ih) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; RING_SUB; IN_INSERT] THEN
          X_GEN_TAC `x:A` THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`G:A group`; `l:B ring`; `(a:A->B) INSERT t`;
                         `d:(A->B)->B`; `a:A->B`; `y:A`] lemma) THEN
          ANTS_TAC THENL
           [ASM_SIMP_TAC[FINITE_INSERT; IN_INSERT] THEN
            X_GEN_TAC `g:A->B` THEN DISCH_TAC THEN
            SUBGOAL_THEN `(g:A->B) IN s` ASSUME_TAC THENL
             [ASM SET_TAC[]; ASM_SIMP_TAC[]];
            ALL_TAC] THEN
          DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
          ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_SUB; RING_0; IN_INSERT;
                       RING_SUB_REFL; RING_MUL_LZERO; RING_MUL_RZERO;
                       RING_ADD_LZERO; RING_SUM];
          DISCH_THEN(MP_TAC o SPEC `f:A->B`) THEN
          ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_SUB_EQ_0;
                       IN_INSERT]];
        ALL_TAC]) THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT] THEN
    SUBGOAL_THEN
     `ring_sum l t (\f. ring_mul l (d f) ((f:A->B) (group_id G))) = ring_0 l`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ_0 THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; GROUP_ID; IN_INSERT];
      ALL_TAC] THEN
    REMOVE_THEN "sum" (MP_TAC o SPEC `group_id G:A`) THEN
    SUBGOAL_THEN `(a:A->B)(group_id G) = ring_1 l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; GROUP_ID; IN_INSERT;
                 RING_MUL_LZERO; RING_SUM_0; RING_ADD_RZERO; RING_MUL_RID]);;

let CARTIER_POINTS_SUBGROUP_ANNIHILATOR = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l K.
        field w /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        FINITE(hopf_points (r,s,w) (h,u)) /\
        FINITE(hopf_points (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                 u)) /\
        CARD(hopf_points (r,cartier_ring (r,s) h (d,e),w)
              ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
               u)) <= CARD(hopf_points (r,s,w) (h,u)) /\
        K subgroup_of
          hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
           ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),u)
           (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
            dual_module_map (algebra_module (r,s) h) i) /\
        ~(K = hopf_points (r,cartier_ring (r,s) h (d,e),w)
               ((\a. RESTRICTION (ring_carrier s) (\x. ring_mul r a (e x))),
                u))
        ==> ?q. q IN hopf_points (r,s,w) (h,u) /\
                ~(q = RESTRICTION (ring_carrier s) (u o e)) /\
                !ph. ph IN K
                     ==> ring_sum w b (\y. ring_mul w (q y) (ph(l y))) =
                         ring_1 w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`]
                   CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `sc = cartier_ring (r,s) (h:A->B) (d,e)` THEN
  ABBREV_TAC
   `hc = \a. RESTRICTION (ring_carrier s) (\x. ring_mul r a ((e:B->A) x))` THEN
  ABBREV_TAC `P = hopf_points (r,sc,w) (hc:A->B->A,u:A->W)` THEN
  ABBREV_TAC `Q = hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
  ABBREV_TAC
   `GP = hopf_point_group (r,sc,w) (hc:A->B->A,u:A->W)
          (cartier_comul (r,s) (h:A->B),(\ph:B->A. ph (ring_1 s)),
           dual_module_map (algebra_module (r,s) h) (i:B->B))` THEN
  ABBREV_TAC
   `GQ = hopf_point_group (r,s,w) (h:A->B,u:A->W) (d,e,i)` THEN
  MP_TAC(ISPECL [`r:A ring`; `sc:(B->A)ring`; `w:W ring`; `hc:A->B->A`;
                 `u:A->W`; `cartier_comul (r,s) (h:A->B)`;
                 `\ph:B->A. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (r,s) (h:A->B)) (i:B->B)`]
    HOPF_POINT_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!q. q IN Q /\
        (!ph. ph IN K
              ==> ring_sum w b (\y. ring_mul w ((q:B->W) y)
                                     ((ph:(B->A)->W)((l:B->B->A) y))) =
                  ring_1 w)
        ==> q = RESTRICTION (ring_carrier s) ((u:A->W) o (e:B->A))`
  (LABEL_TAC "ann") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `K SUBSET (P:((B->A)->W)->bool) /\
    group_id GP IN (K:((B->A)->W)->bool) /\
    (!x y. x IN K /\ y IN K ==> group_mul GP x y IN K)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(K:((B->A)->W)->bool) subgroup_of GP` THEN
    SIMP_TAC[subgroup_of] THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q ph. q IN Q /\ ph IN P
           ==> ring_sum w b (\y. ring_mul w ((q:B->W) y)
                                  ((ph:(B->A)->W)((l:B->B->A) y)))
               IN ring_carrier w`
  ASSUME_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q q' ph. q IN Q /\ q' IN Q /\ ph IN P
              ==> ring_sum w b (\y. ring_mul w (group_mul GQ q q' y)
                                     ((ph:(B->A)->W)((l:B->B->A) y))) =
                  ring_mul w
                   (ring_sum w b (\y. ring_mul w ((q:B->W) y) (ph(l y))))
                   (ring_sum w b (\y. ring_mul w ((q':B->W) y) (ph(l y))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`; `q:B->W`; `q':B->W`]
      CARTIER_PAIRING_MUL_RIGHT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ph. ph IN P
         ==> ring_sum w b (\y. ring_mul w (group_id GQ y)
                                ((ph:(B->A)->W)((l:B->B->A) y))) = ring_1 w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`;
                   `RESTRICTION (ring_carrier s) ((u:A->W) o (e:B->A))`]
      CARTIER_PAIRING_UNITS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        fst(dest_const(rator(lhs(concl th)))) = "group_id" &&
        rand(lhs(concl th)) = `GQ:(B->W)group`)) THEN
      ASM_SMT_TAC[GROUP_ID];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q q'. q IN Q /\ q' IN Q /\
           (!ph. ph IN K
                 ==> ring_sum w b (\y. ring_mul w ((q:B->W) y)
                                        ((ph:(B->A)->W)((l:B->B->A) y))) =
                     ring_sum w b (\y. ring_mul w ((q':B->W) y) (ph(l y))))
           ==> q = q'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_div GQ (q:B->W) q' = group_id GQ` MP_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[GROUP_DIV_EQ_ID]] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(dest_const(rator(lhs(concl th)))) = "group_id" &&
      rand(lhs(concl th)) = `GQ:(B->W)group`)) THEN
    REMOVE_THEN "ann" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_DIV]; ALL_TAC] THEN
    X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ph:(B->A)->W) IN P` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `m = group_div GQ (q:B->W) q'` THEN
    ABBREV_TAC `qi = group_inv GQ (q':B->W)` THEN
    SUBGOAL_THEN `(m:B->W) IN Q /\ (qi:B->W) IN Q /\
                  group_mul GQ m q' = q /\ group_mul GQ q' qi = group_id GQ`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "qi"] THEN
      ASM_SMT_TAC[GROUP_DIV; GROUP_INV; group_div; GROUP_MUL_ASSOC;
                    GROUP_MUL_LINV; GROUP_MUL_RINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    MAP_EVERY ABBREV_TAC
     [`pm = ring_sum w b (\y. ring_mul w ((m:B->W) y)
                               ((ph:(B->A)->W)((l:B->B->A) y)))`;
      `pq = ring_sum w b (\y. ring_mul w ((q':B->W) y)
                               ((ph:(B->A)->W)((l:B->B->A) y)))`;
      `pv = ring_sum w b (\y. ring_mul w ((qi:B->W) y)
                               ((ph:(B->A)->W)((l:B->B->A) y)))`] THEN
    SUBGOAL_THEN
     `ring_mul (w:W ring) pm pq = pq /\ ring_mul w pq pv = ring_1 w /\
      pm IN ring_carrier w /\ pq IN ring_carrier w /\ pv IN ring_carrier w`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ph:(B->A)->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `K:((B->A)->W)->bool`)) (concl th) &&
        can (find_term ((=) `q':B->W`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPECL [`m:B->W`; `q':B->W`; `ph:(B->A)->W`] o
          check (fun th -> is_forall(concl th) &&
            length(fst(strip_forall(concl th))) = 3 &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "group_mul")) (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
        FIRST_ASSUM(MP_TAC o SPECL [`q':B->W`; `qi:B->W`; `ph:(B->A)->W`] o
          check (fun th -> is_forall(concl th) &&
            length(fst(strip_forall(concl th))) = 3 &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "group_mul")) (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `ph:(B->A)->W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "group_id")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_1")) (concl th))) THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "pm" THEN REWRITE_TAC[RING_SUM];
        EXPAND_TAC "pq" THEN REWRITE_TAC[RING_SUM];
        EXPAND_TAC "pv" THEN REWRITE_TAC[RING_SUM]];
      MP_TAC(ISPECL [`w:W ring`; `pm:W`; `pq:W`; `pv:W`] (RING_RULE
       `!r pm pq pv:W.
          pm IN ring_carrier r /\ pq IN ring_carrier r /\
          pv IN ring_carrier r /\
          ring_mul r pm pq = pq /\ ring_mul r pq pv = ring_1 r
          ==> pm = ring_1 r`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `chi = \q:B->W. RESTRICTION (K:((B->A)->W)->bool)
            (\ph:(B->A)->W. ring_sum w b (\y. ring_mul w (q y)
                                               (ph((l:B->B->A) y))))` THEN
  SUBGOAL_THEN
   `!q q'. q IN Q /\ q' IN Q /\
           (chi:(B->W)->((B->A)->W)->W) q = chi q' ==> q = q'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `K:((B->A)->W)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `ph:(B->A)->W` o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `chi:(B->W)->((B->A)->W)->W`)) THEN
    EXPAND_TAC "chi" THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (chi:(B->W)->((B->A)->W)->W) Q) = CARD(Q:(B->W)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(K:((B->A)->W)->bool) < CARD(P:((B->A)->W)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[PSUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (chi:(B->W)->((B->A)->W)->W) Q) <=
    CARD(K:((B->A)->W)->bool)`
  MP_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `CARD(P:((B->A)->W)->bool) <= CARD(Q:(B->W)->bool)` THEN
    UNDISCH_TAC `CARD(K:((B->A)->W)->bool) < CARD(P:((B->A)->W)->bool)` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC] THEN
  SUBGOAL_THEN `FINITE(K:((B->A)->W)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`w:W ring`;
    `\(f:((B->A)->W)->W) (ph:(B->A)->W). f ph`]
    FUNCTIONS_INDEPENDENT_CARD_LE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN
    EXPAND_TAC "chi" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `cf:(((B->A)->W)->W)->W` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated GP (K:((B->A)->W)->bool)`; `w:W ring`;
                 `IMAGE (chi:(B->W)->((B->A)->W)->W) Q`;
                 `cf:(((B->A)->W)->W)->W`] GROUP_CHARACTERS_INDEPENDENT) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated GP (K:((B->A)->W)->bool)) = K`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
      EXPAND_TAC "chi" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(q:B->W) IN hopf_points (r,s,w) (h:A->B,u:A->W)`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!ph. ph IN K ==> (ph:(B->A)->W) IN
              hopf_points (r,cartier_ring (r,s) (h:A->B) (d,e),w)
               ((\a. RESTRICTION (ring_carrier s)
                 (\x. ring_mul r a ((e:B->A) x))),
                (u:A->W))`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN REWRITE_TAC[RING_SUM];
      SUBGOAL_THEN
         `RESTRICTION (ring_carrier sc)
          ((u:A->W) o (\ph:B->A. ph (ring_1 s))) IN K`
        ASSUME_TAC THENL
         [UNDISCH_TAC `group_id (GP:((B->A)->W)group) IN
                       (K:((B->A)->W)->bool)` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
        BETA_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                       `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                       `l:B->B->A`;
                       `RESTRICTION (ring_carrier sc)
                          ((u:A->W) o (\ph:B->A. ph (ring_1 s)))`;
                       `q:B->W`] CARTIER_PAIRING_UNITS) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:(B->A)->W`; `y:(B->A)->W`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `hopf_conv (r,sc,w) (hc:A->B->A,u:A->W)
            (cartier_comul (r,s) (h:A->B)) x y IN (K:((B->A)->W)->bool)`
        ASSUME_TAC THENL
         [UNDISCH_TAC `!x y. x IN K /\ y IN K
                             ==> group_mul (GP:((B->A)->W)group) x y IN
                                 (K:((B->A)->W)->bool)` THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                       `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                       `l:B->B->A`; `x:(B->A)->W`; `y:(B->A)->W`; `q:B->W`]
          CARTIER_PAIRING_MUL_LEFT) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN X_GEN_TAC `q':B->W` THEN
      DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
      DISCH_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `K:((B->A)->W)->bool` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "chi" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL]]);;

let CARTIER_POINTS_CHARACTERS = prove
 (`!r s w (h:A->B) (u:A->W) d e i b l chi.
        algebraically_closed_field w /\ ring_char w = 0 /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        (!y. y IN b
             ==> l y IN group_carrier(FST(dual_module r
                                            (algebra_module (r,s) h)))) /\
        (!x. x IN ring_carrier s
             ==> x = ring_sum s b (\y. ring_mul s (h(l y x)) y)) /\
        (!q. q IN hopf_points (r,s,w) (h,u) ==> chi q IN ring_carrier w) /\
        chi(RESTRICTION (ring_carrier s) (u o e)) = ring_1 w /\
        (!q q'. q IN hopf_points (r,s,w) (h,u) /\
                q' IN hopf_points (r,s,w) (h,u)
                ==> chi(hopf_conv (r,s,w) (h,u) d q q') =
                    ring_mul w (chi q) (chi q'))
        ==> ?!ph. ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                         ((\a. RESTRICTION (ring_carrier s)
                                 (\x. ring_mul r a (e x))),u) /\
                  !q. q IN hopf_points (r,s,w) (h,u)
                      ==> ring_sum w b (\y. ring_mul w (q y) (ph(l y))) =
                          chi q`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
  ABBREV_TAC `Pd = hopf_points (r,cartier_ring (r,s) h (d,e),w)
                    ((\a. RESTRICTION (ring_carrier s)
                      (\x. ring_mul r a ((e:B->A) x))),
                     (u:A->W))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`]
    HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`]
    CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bd:(B->A)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r,s) (h:A->B) (d,e)`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul r a ((e:B->A) x))`;
                 `bd:(B->A)->bool`] FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul r a ((e:B->A) x))`;
                 `u:A->W`; `cartier_comul (r,s) (h:A->B)`;
                 `\ph:B->A. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (r,s) (h:A->B)) (i:B->B)`;
                 `bd:(B->A)->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`ph:(B->A)->W`; `ph':(B->A)->W`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `ph:(B->A)->W`; `ph':(B->A)->W`]
      CARTIER_PAIRING_SEPARATES_DUAL_POINTS) THEN
    ASM_SIMP_TAC[LE_REFL]] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s) ((u:A->W) o (e:B->A)) IN P /\
    (!q q'. q IN P /\ q' IN P
            ==> hopf_conv (r,s,w) (h:A->B,u) d q q' IN P)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `hopf_point_group (r,s,w) (h:A->B,u:A->W) (d,e,i)`
      GROUP_ID) THEN
    MP_TAC(ISPEC `hopf_point_group (r,s,w) (h:A->B,u:A->W) (d,e,i)`
      GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
  ABBREV_TAC
   `S = RESTRICTION P (chi:(B->W)->W) INSERT
        IMAGE (\ph. RESTRICTION P
                     (\q. ring_sum w b
                           (\y. ring_mul w ((q:B->W) y)
                                 ((ph:(B->A)->W)((l:B->B->A) y)))))
              Pd` THEN
  SUBGOAL_THEN
   `!g. g IN S
        ==> (!q. q IN P ==> (g:(B->W)->W) q IN ring_carrier w) /\
            g (RESTRICTION (ring_carrier s) ((u:A->W) o (e:B->A))) =
            ring_1 w /\
            (!q q'. q IN P /\ q' IN P
                    ==> g (hopf_conv (r,s,w) (h:A->B,u) d q q') =
                        ring_mul w (g q) (g q'))`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    X_GEN_TAC `ph:(B->A)->W` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[RESTRICTION; RING_SUM];
      GEN_REWRITE_TAC LAND_CONV [RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                     `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                     `l:B->B->A`; `ph:(B->A)->W`;
                     `RESTRICTION (ring_carrier s) ((u:A->W) o (e:B->A))`]
        CARTIER_PAIRING_UNITS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                     `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                     `l:B->B->A`; `ph:(B->A)->W`; `q:B->W`; `q':B->W`]
        CARTIER_PAIRING_MUL_RIGHT) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:((B->W)->W)->bool) /\ CARD S = CARD(b:B->bool) + 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; CARD_CLAUSES] THEN
    MATCH_MP_TAC(MESON[ADD1]
     `~p /\ m = n ==> (if p then m else SUC m) = n + 1`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN
      X_GEN_TAC `ph:(B->A)->W` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ph:(B->A)->W` o check (fun th ->
        is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
        is_neg(rand(snd(strip_forall(concl th)))))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `q:B->W`) THEN
      REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `CARD(Pd:((B->A)->W)->bool)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`ph:(B->A)->W`; `ph':(B->A)->W`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`;
                   `u:A->W`; `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `b:B->bool`; `l:B->B->A`; `ph:(B->A)->W`; `ph':(B->A)->W`]
      CARTIER_PAIRING_SEPARATES_DUAL_POINTS) THEN
    ASM_SIMP_TAC[LE_REFL] THEN
    X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `q:B->W`) THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`w:W ring`; `\(g:(B->W)->W) (q:B->W). g q`;
                 `S:((B->W)->W)->bool`; `P:(B->W)->bool`]
    FUNCTIONS_INDEPENDENT_CARD_LE) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n + 1 <= n)`] THEN
  X_GEN_TAC `c:((B->W)->W)->W` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hopf_point_group (r,s,w) (h:A->B,u:A->W) (d,e,i)`;
                 `w:W ring`; `S:((B->W)->W)->bool`; `c:((B->W)->W)->W`]
    GROUP_CHARACTERS_INDEPENDENT) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:(B->W)->W`; `g:(B->W)->W`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:(B->W)->W) IN EXTENSIONAL P /\ (g:(B->W)->W) IN EXTENSIONAL P`
  MP_TAC THENL
   [UNDISCH_TAC `(f:(B->W)->W) IN S` THEN UNDISCH_TAC `(g:(B->W)->W) IN S` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NOT_FORALL_THM; GSYM NOT_IMP] THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(f:(B->W)->W = g)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `P:(B->W)->bool` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Cartier duals of models. Let s be a model of a Galois module M over r in  *)
(* w, algebraically closed of characteristic 0: f is a group isomorphism     *)
(* from the points of s onto M carrying the Galois action on points to the   *)
(* action m on M. If bp: N x M -> w is bimultiplicative with bp n 1 = 1,     *)
(* separates the elements of N, has CARD N = CARD M and satisfies bp (m' t   *)
(* n) (m t x) = t(bp n x), then the Cartier dual s* is a model of (N,m'): n  *)
(* goes to the point of s* that pairs with q to bp n (f q)                   *)
(* (FLAT_GALOIS_MODULE_CARTIER_DUAL_PAIRING; it exists by                    *)
(* CARTIER_POINTS_CHARACTERS, the map is a homomorphism by                   *)
(* CARTIER_PAIRING_MUL_LEFT and equivariant by CARTIER_PAIRING_GALOIS, and   *)
(* it is onto by counting). An isomorphic copy of s, as built by             *)
(* finflat.ml's HOPF_ALGEBRA_TRANSPORT, has an isomorphic Cartier ring,      *)
(* through dual_module_map and TENSOR_RING_LIFT_DUAL_MAP                     *)
(* (CARTIER_RING_TRANSPORT), so a unipotent model at any type gives one at   *)
(* the type num->A of flat_galois_module (HOPF_MODEL_UNIPOTENT_ANY_TYPE, as  *)
(* finflat.ml's FLAT_GALOIS_MODULE_ANY_TYPE does for models).                *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_CARTIER_DUAL_PAIRING = prove
 (`!r s w (h:A->B) (u:A->W) d e i b (M:X group) m (N:Y group) m' f bp.
        algebraically_closed_field w /\ ring_char w = 0 /\
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_homomorphism(r,w) u /\
        FINITE b /\ module_basis r (algebra_module (r,s) h) b /\
        group_isomorphism (hopf_point_group (r,s,w) (h,u) (d,e,i),M) f /\
        (!t q. t IN group_carrier(galois_group(r,w) u) /\
               q IN hopf_points (r,s,w) (h,u)
               ==> f(hopf_point_action s t q) = m t (f q)) /\
        FINITE(group_carrier N) /\
        CARD(group_carrier N) = CARD(group_carrier M) /\
        (!t n. t IN group_carrier(galois_group(r,w) u) /\
               n IN group_carrier N
               ==> m' t n IN group_carrier N) /\
        (!n x. n IN group_carrier N /\ x IN group_carrier M
               ==> bp n x IN ring_carrier w) /\
        (!n. n IN group_carrier N ==> bp n (group_id M) = ring_1 w) /\
        (!n x y. n IN group_carrier N /\ x IN group_carrier M /\
                 y IN group_carrier M
                 ==> bp n (group_mul M x y) = ring_mul w (bp n x) (bp n y)) /\
        (!n n' x. n IN group_carrier N /\ n' IN group_carrier N /\
                  x IN group_carrier M
                  ==> bp (group_mul N n n') x =
                      ring_mul w (bp n x) (bp n' x)) /\
        (!n n'. n IN group_carrier N /\ n' IN group_carrier N /\
                (!x. x IN group_carrier M ==> bp n x = bp n' x)
                ==> n = n') /\
        (!t n x. t IN group_carrier(galois_group(r,w) u) /\
                 n IN group_carrier N /\ x IN group_carrier M
                 ==> bp (m' t n) (m t x) = t(bp n x))
        ==> ?f'. group_isomorphism
                  (hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
                    ((\a. RESTRICTION (ring_carrier s)
                            (\x. ring_mul r a (e x))),u)
                    (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
                     dual_module_map (algebra_module (r,s) h) i),N) f' /\
                 !t ph. t IN group_carrier(galois_group(r,w) u) /\
                        ph IN hopf_points (r,cartier_ring (r,s) h (d,e),w)
                               ((\a. RESTRICTION (ring_carrier s)
                                       (\x. ring_mul r a (e x))),u)
                        ==> f'(hopf_point_action (cartier_ring (r,s) h (d,e))
                                t ph) =
                            m' t (f' ph)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = hopf_points (r,s,w) (h:A->B,u:A->W)` THEN
  ABBREV_TAC `Pd = hopf_points (r,cartier_ring (r,s) h (d,e),w)
                    ((\a. RESTRICTION (ring_carrier s)
                      (\x. ring_mul r a ((e:B->A) x))),
                     (u:A->W))` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis r (algebra_module (r,s) (h:A->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`]
    ALGEBRA_MODULE_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `b:B->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`]
    HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`; `b:B->bool`]
    CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bd:(B->A)->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] RING_HOMOMORPHISM_CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r,s) (h:A->B) (d,e)`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul r a ((e:B->A) x))`;
                 `bd:(B->A)->bool`] FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul r a ((e:B->A) x))`;
                 `u:A->W`; `cartier_comul (r,s) (h:A->B)`;
                 `\ph:B->A. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (r,s) (h:A->B)) (i:B->B)`;
                 `bd:(B->A)->bool`] HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `cartier_ring (r,s) (h:A->B) (d,e)`; `w:W ring`;
                 `\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul r a ((e:B->A) x))`;
                 `u:A->W`; `cartier_comul (r,s) (h:A->B)`;
                 `\ph:B->A. ph (ring_1 s)`;
                 `dual_module_map (algebra_module (r,s) (h:A->B)) (i:B->B)`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism")) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!q. q IN P ==> (f:(B->W)->X) q IN group_carrier M) /\
    f(RESTRICTION (ring_carrier s) ((u:A->W) o (e:B->A))) = group_id M /\
    (!q q'. q IN P /\ q' IN P
            ==> f(hopf_conv (r,s,w) (h:A->B,u) d q q') =
                group_mul M (f q) (f q'))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism")) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s) ((u:A->W) o (e:B->A)) IN P /\
    (!q q'. q IN P /\ q' IN P
            ==> hopf_conv (r,s,w) (h:A->B,u) d q q' IN P) /\
    (!ph ph'. ph IN Pd /\ ph' IN Pd
              ==> hopf_conv (r,cartier_ring (r,s) h (d,e),w)
                   ((\a. RESTRICTION (ring_carrier s)
                           (\x. ring_mul r a ((e:B->A) x))),u)
                   (cartier_comul (r,s) h) ph ph' IN Pd)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `hopf_point_group (r,s,w) (h:A->B,u:A->W) (d,e,i)`
      GROUP_ID) THEN
    MP_TAC(ISPEC `hopf_point_group (r,s,w) (h:A->B,u:A->W) (d,e,i)`
      GROUP_MUL) THEN
    MP_TAC(ISPEC
     `hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
       ((\a. RESTRICTION (ring_carrier s)
               (\x. ring_mul r a ((e:B->A) x))),(u:A->W))
       (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
        dual_module_map (algebra_module (r,s) h) (i:B->B))`
      GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \n:Y. @ph:(B->A)->W.
          ph IN Pd /\
          !q. q IN P
              ==> ring_sum w b
                   (\y. ring_mul w ((q:B->W) y) (ph((l:B->B->A) y))) =
                  (bp:Y->X->W) n ((f:(B->W)->X) q)` THEN
  SUBGOAL_THEN
   `!n. n IN group_carrier N
        ==> (G:Y->(B->A)->W) n IN Pd /\
            !q. q IN P
                ==> ring_sum w b
                     (\y. ring_mul w ((q:B->W) y) (G n ((l:B->B->A) y))) =
                    (bp:Y->X->W) n ((f:(B->W)->X) q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:Y` THEN DISCH_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`;
                   `\q:B->W. (bp:Y->X->W) n ((f:(B->W)->X) q)`]
      CARTIER_POINTS_CHARACTERS) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[EXISTS_UNIQUE_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n ph. n IN group_carrier N /\ ph IN Pd /\
           (!q. q IN P
                ==> ring_sum w b
                     (\y. ring_mul w ((q:B->W) y) (ph((l:B->B->A) y))) =
                    (bp:Y->X->W) n ((f:(B->W)->X) q))
           ==> ph = (G:Y->(B->A)->W) n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`;
                   `u:A->W`; `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `b:B->bool`; `l:B->B->A`; `ph:(B->A)->W`;
                   `(G:Y->(B->A)->W) n`]
      CARTIER_PAIRING_SEPARATES_DUAL_POINTS) THEN
    ASM_SIMP_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n n'. n IN group_carrier N /\ n' IN group_carrier N
           ==> (G:Y->(B->A)->W) (group_mul N n n') =
               hopf_conv (r,cartier_ring (r,s) h (d,e),w)
                ((\a. RESTRICTION (ring_carrier s)
                        (\x. ring_mul r a ((e:B->A) x))),u)
                (cartier_comul (r,s) h) (G n) (G n')`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `G:Y->(B->A)->W`)) (concl th) &&
      is_eq(rand(snd(strip_forall(concl th)))))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `(G:Y->(B->A)->W) n`; `(G:Y->(B->A)->W) n'`;
                   `q:B->W`] CARTIER_PAIRING_MUL_LEFT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n n'. n IN group_carrier N /\ n' IN group_carrier N /\
           (G:Y->(B->A)->W) n = G n'
           ==> n = n'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `bp:Y->X->W`)) (concl th) &&
      is_eq(rand(snd(strip_forall(concl th)))) &&
      not(can (find_term ((=) `m':(W->W)->Y->Y`)) (concl th)) &&
      not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_mul")) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `IMAGE (f:(B->W)->X) P = group_carrier M` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      let f v = SPEC `q:B->W` (CONJUNCT2(MP (SPEC v th)
        (ASSUME (mk_comb(mk_comb(`(IN):Y->(Y->bool)->bool`, v),
                         `group_carrier(N:Y group)`))))) in
      MP_TAC(CONJ (f `n:Y`) (f `n':Y`))) THEN
    REWRITE_TAC[ASSUME `(q:B->W) IN P`;
                ASSUME `(G:Y->(B->A)->W) n = G n'`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (G:Y->(B->A)->W) (group_carrier N) = Pd` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `IMAGE (f:(B->W)->X) P = group_carrier M` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(G:Y->(B->A)->W) (group_id N) =
    group_id(hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
         ((\a. RESTRICTION (ring_carrier s)
                 (\x. ring_mul r a ((e:B->A) x))),(u:A->W))
         (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
          dual_module_map (algebra_module (r,s) h) (i:B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
       ((\a. RESTRICTION (ring_carrier s)
               (\x. ring_mul r a ((e:B->A) x))),(u:A->W))
       (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
        dual_module_map (algebra_module (r,s) h) (i:B->B))`
      GROUP_LID_EQ) THEN
    DISCH_THEN(MP_TAC o SPECL
      [`(G:Y->(B->A)->W) (group_id N)`;
       `(G:Y->(B->A)->W) (group_id N)`]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `group_id N:Y` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `G:Y->(B->A)->W`)) (concl th) &&
      is_imp(snd(strip_forall(concl th))) &&
      is_conj(rand(snd(strip_forall(concl th)))))) THEN
    REWRITE_TAC[GROUP_ID] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`group_id N:Y`; `group_id N:Y`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `G:Y->(B->A)->W`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "hopf_conv")) (concl th))) THEN
    REWRITE_TAC[GROUP_ID] THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism
     (N,hopf_point_group (r,cartier_ring (r,s) h (d,e),w)
         ((\a. RESTRICTION (ring_carrier s)
                 (\x. ring_mul r a ((e:B->A) x))),(u:A->W))
         (cartier_comul (r,s) h,(\ph. ph (ring_1 s)),
          dual_module_map (algebra_module (r,s) h) (i:B->B)))
     (G:Y->(B->A)->W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ISOMORPHISM_ALT] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:Y` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
       can (find_term ((=) `G:Y->(B->A)->W`)) (concl th) &&
       (let c = snd(strip_forall(concl th)) in
        is_imp c && is_eq(rand c) && type_of(lhand(rand c)) = `:Y`))) THEN
    ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t n. t IN group_carrier(galois_group(r,w) (u:A->W)) /\
          n IN group_carrier N
          ==> hopf_point_action (cartier_ring (r,s) h (d,e)) t
                ((G:Y->(B->A)->W) n) =
              G ((m':(W->W)->Y->Y) t n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `G:Y->(B->A)->W`)) (concl th) &&
      is_eq(rand(snd(strip_forall(concl th)))) &&
      is_conj(lhand(snd(strip_forall(concl th)))) &&
      not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "hopf_conv")) (concl th)))) THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) = `Pd:((B->A)->W)->bool` &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "hopf_points")) (lhs(concl th)))) THEN
      MATCH_MP_TAC HOPF_POINT_ACTION THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `q:B->W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`]
      HOPF_POINT_ACTION_GROUP_ACTION) THEN
    ASM_REWRITE_TAC[group_action] THEN STRIP_TAC THEN
    ABBREV_TAC
     `q' = hopf_point_action s
            (group_inv (galois_group(r,w) (u:A->W)) t) (q:B->W)` THEN
    SUBGOAL_THEN `(q':B->W) IN P /\ hopf_point_action s t q' = q`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "q'" THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPECL
       [`t:W->W`; `group_inv (galois_group(r,w) (u:A->W)) t`; `q:B->W`] o
       check (fun th -> is_forall(concl th) &&
         can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "group_mul")) (concl th) &&
         can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "hopf_point_action")) (concl th))) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_MUL_RINV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:W ring`; `h:A->B`; `u:A->W`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `b:B->bool`;
                   `l:B->B->A`; `(G:Y->(B->A)->W) n`; `q':B->W`; `t:W->W`]
      CARTIER_PAIRING_GALOIS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `t IN group_carrier(galois_group(r,w) (u:A->W))` THEN
      SIMP_TAC[IN_GALOIS_GROUP; ring_automorphism;
               RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `hopf_point_action s t (q':B->W) = q` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `g:((B->A)->W)->Y` o
    REWRITE_RULE[group_isomorphism] o
    check (fun th -> is_comb(concl th) &&
    (try fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism"
     with Failure _ -> false) &&
    can (find_term ((=) `G:Y->(B->A)->W`)) (concl th))) THEN
  EXISTS_TAC `g:((B->A)->W)->Y` THEN CONJ_TAC THENL
   [REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `G:Y->(B->A)->W` THEN
    ONCE_REWRITE_TAC[GROUP_ISOMORPHISMS_SYM] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms] o
    check (fun th -> is_comb(concl th) &&
    (try fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphisms"
     with Failure _ -> false))) THEN
  MAP_EVERY X_GEN_TAC [`t:W->W`; `ph:(B->A)->W`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:((B->A)->W)->Y) ph IN group_carrier N` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> is_comb(concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) =
             "group_homomorphism" with Failure _ -> false) &&
        can (find_term ((=) `g:((B->A)->W)->Y`)) (concl th))) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(G:Y->(B->A)->W)((g:((B->A)->W)->Y) ph) = ph` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(G:Y->(B->A)->W)((g:((B->A)->W)->Y) ph) = ph` THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
    [SYM th]) THEN
  ASM_SIMP_TAC[]);;

let CARTIER_RING_TRANSPORT = prove
 (`!r s s' (h:A->B) d e i (f:B->C) g.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        ring_isomorphisms (s,s') (f,g)
        ==> ring_isomorphism
             (cartier_ring (r,s') (f o h)
               (tensor_ring_map (r,s,s,s',s') (h,h,f o h,f o h) (f,f) o d o g,
                e o g),
              cartier_ring (r,s) h (d,e))
             (dual_module_map (algebra_module (r,s) h) f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':C ring`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`; `f:B->C`;
                 `g:C->B`] HOPF_ALGEBRA_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,s') ((f:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,s') (h:A->B,(f:B->C) o h) f /\
    algebra_isomorphism (r,s,s') (h:A->B,(f:B->C) o h) f /\
    IMAGE (f:B->C) (ring_carrier s) = ring_carrier s' /\
    (!x. x IN ring_carrier s ==> f x IN ring_carrier s')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; algebra_isomorphism; o_THM] THEN
    ASM_REWRITE_TAC[ring_isomorphism] THEN
    CONJ_TAC THENL [EXISTS_TAC `g:C->B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    EXISTS_TAC `(g:C->B) y` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hopf_cocommutative (r,s') ((f:B->C) o (h:A->B))
     (tensor_ring_map (r,s,s,s',s') (h,h,f o h,f o h) (f,f) o
      (d:B->(B#B->A)->bool) o (g:C->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_COCOMMUTATIVE_EPIMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                          `e:B->A`; `i:B->B`; `f:B->C`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                 `e:B->A`; `i:B->B`] CARTIER_RING) THEN
  MP_TAC(ISPECL [`r:A ring`; `s':C ring`; `(f:B->C) o (h:A->B)`;
                 `tensor_ring_map (r,s,s,s',s') (h,h,(f:B->C) o (h:A->B),f o h)
                    (f,f) o (d:B->(B#B->A)->bool) o (g:C->B)`;
                 `(e:B->A) o (g:C->B)`; `(f:B->C) o (i:B->B) o (g:C->B)`]
    CARTIER_RING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->B)`;
                 `algebra_module (r,s') ((f:B->C) o (h:A->B))`; `f:B->C`]
    MODULE_ISOMORPHISM_DUAL_MODULE_MAP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
                 ALGEBRA_ISOMORPHISM_IMP_MODULE_ISOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_ISOMORPHISM_GEN;
    MODULE_HOMOMORPHISM_GEN; GROUP_ISOMORPHISM]) THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM_ALT] THEN
  SUBGOAL_THEN
   `!p. dual_module_map (algebra_module (r,s) h) (f:B->C) p =
        RESTRICTION (ring_carrier s) (\x. (p:C->A) (f x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> is_comb(concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) =
             "group_homomorphism" with Failure _ -> false))) THEN
    SIMP_TAC[];
    ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> is_comb(concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) =
             "group_homomorphism" with Failure _ -> false))) THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[GROUP_ID]] THEN
  MAP_EVERY X_GEN_TAC [`p:C->A`; `q:C->A`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier(s:B ring)` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; HOPF_CONV_EXTENSIONAL] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; hopf_conv; o_THM] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s':C ring`; `s':C ring`;
                 `h:A->B`; `h:A->B`; `(f:B->C) o (h:A->B)`;
                 `(f:B->C) o (h:A->B)`; `f:B->C`; `f:B->C`;
                 `p:C->A`; `q:C->A`] TENSOR_RING_LIFT_DUAL_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(d:B->(B#B->A)->bool) x`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [hopf_algebra] o
      check (fun th -> concl th = `hopf_algebra (r,s) (h:A->B) (d,e,i)`)) THEN
    REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let HOPF_MODEL_UNIPOTENT_ANY_TYPE = prove
 (`!r w (u:A->D) (M:V group) m (s:B ring) h d e i f.
        hopf_algebra (r,s) h (d,e,i) /\ hopf_cocommutative (r,s) h d /\
        finite_algebra (r,s) h /\ flat_algebra (r,s) h /\
        ring_homomorphism(r,w) u /\
        local_ring(cartier_ring (r,s) h (d,e)) /\
        group_isomorphism (hopf_point_group (r,s,w) (h,u) (d,e,i),M) f /\
        (!g p. g IN group_carrier(galois_group(r,w) u) /\
               p IN hopf_points (r,s,w) (h,u)
               ==> f(hopf_point_action s g p) = m g (f p))
        ==> ?(s':(num->A) ring) h' d' e' i' f'.
              hopf_algebra (r,s') h' (d',e',i') /\
              hopf_cocommutative (r,s') h' d' /\
              finite_algebra (r,s') h' /\ flat_algebra (r,s') h' /\
              local_ring(cartier_ring (r,s') h' (d',e')) /\
              group_isomorphism
               (hopf_point_group (r,s',w) (h',u) (d',e',i'),M) f' /\
              !g p. g IN group_carrier(galois_group(r,w) u) /\
                    p IN hopf_points (r,s',w) (h',u)
                    ==> f'(hopf_point_action s' g p) = m g (f' p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] FINITE_ALGEBRA_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_SUBCOPY_OF_RING) THEN
  REWRITE_TAC[isomorphic_ring; ring_isomorphism; RIGHT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`s':(num->A) ring`; `c:B->num->A`; `c':(num->A)->B`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`s':(num->A) ring`; `(c:B->num->A) o (h:A->B)`;
    `tensor_ring_map (r,s,s,s',s') (h,h,(c:B->num->A) o h,c o h) (c,c) o
     (d:B->(B#B->A)->bool) o (c':(num->A)->B)`;
    `(e:B->A) o (c':(num->A)->B)`;
    `(c:B->num->A) o (i:B->B) o (c':(num->A)->B)`;
    `(f:(B->D)->V) o
     (\p. RESTRICTION (ring_carrier s) (p o (c:B->num->A)))`] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':(num->A) ring`; `h:A->B`;
                 `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                 `c:B->num->A`; `c':(num->A)->B`]
    HOPF_ALGEBRA_TRANSPORT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':(num->A) ring`; `w:D ring`;
                 `h:A->B`; `u:A->D`; `d:B->(B#B->A)->bool`; `e:B->A`;
                 `i:B->B`; `c:B->num->A`; `c':(num->A)->B`]
    HOPF_POINT_GROUP_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (h:A->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `hopf_algebra (r,s) (h:A->B) (d,e,i)` THEN
    SIMP_TAC[hopf_algebra];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,s') ((c:B->num->A) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (SUBGOAL_THEN
   `isomorphic_algebra (r,s,s') (h:A->B,(c:B->num->A) o h) /\
    IMAGE (c:B->num->A) (ring_carrier s) = ring_carrier s'`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[isomorphic_algebra; algebra_isomorphism; o_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `c:B->num->A` THEN REWRITE_TAC[ring_isomorphism] THEN
      EXISTS_TAC `c':(num->A)->B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBSET_ANTISYM THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
        EXISTS_TAC `(c':(num->A)->B) y` THEN ASM_SIMP_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s':(num->A) ring` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC) THENL
  [(MATCH_MP_TAC HOPF_COCOMMUTATIVE_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `d:B->(B#B->A)->bool`;
                        `e:B->A`; `i:B->B`; `c:B->num->A`] THEN
  ASM_REWRITE_TAC[]);
   (MATCH_MP_TAC FINITE_ALGEBRA_ISOMORPHIC THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]);
   (MATCH_MP_TAC FLAT_ALGEBRA_ISOMORPHIC THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]);
   (MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s':(num->A) ring`; `h:A->B`;
                   `d:B->(B#B->A)->bool`; `e:B->A`; `i:B->B`;
                   `c:B->num->A`; `c':(num->A)->B`] CARTIER_RING_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_LOCALITY) THEN
  ASM_REWRITE_TAC[]);
   (MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
  EXISTS_TAC `hopf_point_group (r,s,w) (h:A->B,u:A->D) (d,e,i)` THEN
  ASM_REWRITE_TAC[]);
   (REWRITE_TAC[o_THM] THEN BETA_TAC THEN
  MAP_EVERY X_GEN_TAC [`g:D->D`; `p:(num->A)->D`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (ring_carrier s)
      (hopf_point_action s' g p o (c:B->num->A)) =
    hopf_point_action s (g:D->D)
      (RESTRICTION (ring_carrier s) ((p:(num->A)->D) o c))`
  SUBST1_TAC) THENL
   [(REWRITE_TAC[hopf_point_action; FUN_EQ_THM; RESTRICTION; o_THM] THEN
    X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:B->num->A) x IN ring_carrier s'`
     (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[]);
    (FIRST_ASSUM MATCH_MP_TAC) THEN
    (ASM_REWRITE_TAC[IN_HOPF_POINTS; RESTRICTION_IN_EXTENSIONAL] THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_RESTRICTION THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
  MAP_EVERY EXISTS_TAC [`s':(num->A) ring`; `(c:B->num->A) o (h:A->B)`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS]) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM])]]);;

(* ------------------------------------------------------------------------- *)
(* A1 over Z_p. With O_c the closed unit ball of g, the integral closure of  *)
(* Z_p, and m_c the open unit ball, every point of a finite flat Hopf        *)
(* algebra over Z_p takes values in O_c, u(a) is in m_c exactly when a is in *)
(* (p) (the preimage of m_c is a prime of Z_p containing p, by               *)
(* localfield_cyclo.ml's PADIC_INTEGRAL_CLOSURE_RING_OF_NUM), and G          *)
(* preserves O_c (INTEGRAL_ELEMENT_AUTOMORPHISM of localfield_qbarp.ml) and  *)
(* so m_c. Hence the reduction kernel N of the points modulo m_c is a        *)
(* G-stable subgroup, it contains (t o q) * q^-1 for every inertia element   *)
(* t, and N is all the points only if s is local                             *)
(* (HOPF_POINTS_PADIC_REDUCTION).                                            *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_PADIC_REDUCTION = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs
        ==> ?N. N subgroup_of
                hopf_point_group (padic_integer_ring p,s,c)
                 (hs,h o padic_integer_inclusion p) (d,e,i) /\
                (!t q. t IN group_carrier
                             (galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p)) /\
                       q IN N
                       ==> hopf_point_action s t q IN N) /\
                (!t q. t IN group_carrier
                             (galois_group(padic_integer_ring p,c)
                                          (h o padic_integer_inclusion p)) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       q IN hopf_points (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p)
                       ==> group_div
                            (hopf_point_group (padic_integer_ring p,s,c)
                              (hs,h o padic_integer_inclusion p) (d,e,i))
                            (hopf_point_action s t q) q IN N) /\
                (N = hopf_points (padic_integer_ring p,s,c)
                       (hs,h o padic_integer_inclusion p)
                 ==> local_ring s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) = ring_of_num (padic_integer_ring p) p`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        concl th = `ring_monomorphism(integer_ring,padic_integer_ring p)
                                     (padic_integer_map p)`)) THEN
    REWRITE_TAC[INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  ABBREV_TAC
   `m0 = ideal_generated (padic_integer_ring p)
          {padic_integer_map p (&p)}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th =
      `ring_monomorphism(padic_integer_ring p,c:C ring) u`)) THEN
  SUBGOAL_THEN
   `(u:(num->int->bool)->C)(ring_of_num (padic_integer_ring p) p) =
    ring_of_num c p`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
  ABBREV_TAC `oc = {y | y IN ring_carrier c /\ (g:C->real) y <= &1}` THEN
  ABBREV_TAC `mc = {y | y IN ring_carrier c /\ (g:C->real) y < &1}` THEN
  SUBGOAL_THEN
   `(oc:C->bool) subring_of c /\
    maximal_ideal (subring_generated c oc) (mc:C->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oc"; "mc"] THEN
    ASM_SIMP_TAC[NONARCHIMEDEAN_UNIT_BALL_MAXIMAL_IDEAL] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`]
      NONARCHIMEDEAN_UNIT_BALL_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | integral_element (padic_integer_ring p,c)
           (u:(num->int->bool)->C) y} = oc`
  ASSUME_TAC THENL
   [EXPAND_TAC "oc" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (u:(num->int->bool)->C) (ring_carrier(padic_integer_ring p))
    SUBSET oc`
  ASSUME_TAC THENL
   [UNDISCH_THEN
     `{y | integral_element (padic_integer_ring p,c)
             (u:(num->int->bool)->C) y} = oc`
     (fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN oc <=> y IN ring_carrier c /\ (g:C->real) y <= &1`
  ASSUME_TAC THENL
   [UNDISCH_THEN `{y | y IN ring_carrier c /\ (g:C->real) y <= &1} = oc`
     (fun th -> REWRITE_TAC[GSYM th] THEN ASSUME_TAC th) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,s) (hs:(num->int->bool)->B) /\
    ring_homomorphism(s,padic_integer_ring p) (e:B->(num->int->bool))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `hopf_algebra (padic_integer_ring p,s) (hs:(num->int->bool)->B)
                   (d,e,i)` THEN
    SIMP_TAC[hopf_algebra; algebra_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`] FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!q x. q IN hopf_points (padic_integer_ring p,s,c) (hs,u) /\
          x IN ring_carrier s
          ==> (q:B->C) x IN oc`
  (LABEL_TAC "inoc") THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_THEN
     `{y | integral_element (padic_integer_ring p,c)
             (u:(num->int->bool)->C) y} = oc`
     (fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_FINITE_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `hs:(num->int->bool)->B`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,subring_generated c oc)
                     (u:(num->int->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num c p IN (mc:C->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `mc:C->bool`; `p:num`]
      PADIC_INTEGRAL_CLOSURE_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(padic_integer_ring p)
        ==> ((u:(num->int->bool)->C) a IN mc <=> a IN m0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{a | a IN ring_carrier(padic_integer_ring p) /\
           (u:(num->int->bool)->C) a IN mc} = m0`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `subring_generated c (oc:C->bool)`;
                   `u:(num->int->bool)->C`; `mc:C->bool`]
      PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `m0 SUBSET {a | a IN ring_carrier(padic_integer_ring p) /\
                     (u:(num->int->bool)->C) a IN mc}`
    MP_TAC THENL
     [UNDISCH_THEN
       `ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)} =
        m0` (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; RING_OF_NUM];
      ALL_TAC] THEN
    UNDISCH_TAC `maximal_ideal (padic_integer_ring p) m0` THEN
    REWRITE_TAC[maximal_ideal; PSUBSET] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (u:(num->int->bool)->C))
        ==> ring_homomorphism(c,c) t /\
            (!a. a IN ring_carrier(padic_integer_ring p) ==> t(u a) = u a) /\
            (!y. y IN ring_carrier c
                 ==> t y IN ring_carrier c /\
                     ((g:C->real)(t y) < &1 <=> g y < &1))`
  (LABEL_TAC "galois") THENL
   [X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_AUTOMORPHISM_UNIT_BALL THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:C->C) z IN ring_carrier c` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated c oc) (mc:C->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q x. q IN hopf_points (padic_integer_ring p,s,c) (hs,u) /\
          x IN ring_carrier s
          ==> e x IN ring_carrier(padic_integer_ring p) /\
              (u:(num->int->bool)->C)(e x) IN ring_carrier c /\
              (q:B->C) x IN ring_carrier c /\ (g:C->real)(q x) <= &1`
  (LABEL_TAC "carr") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(e:B->(num->int->bool)) x IN
                  ring_carrier(padic_integer_ring p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(q:B->C) x IN oc` MP_TAC THENL
       [USE_THEN "inoc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC
   `{q | q IN hopf_points (padic_integer_ring p,s,c) (hs,u) /\
         !x. x IN ring_carrier s
             ==> ring_sub c ((q:B->C) x)
                   ((u:(num->int->bool)->C)(e x)) IN mc}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOPF_POINTS_REDUCTION_SUBGROUP THEN
    EXISTS_TAC `oc:C->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `q:B->C`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qN"))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM] THEN
    USE_THEN "galois" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPECL [`q:B->C`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_sub c ((t:C->C)((q:B->C) x)) ((u:(num->int->bool)->C)(e x)) =
      t(ring_sub c (q x) (u(e x)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    REMOVE_THEN "qN" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "mc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `q:B->C`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hopf_point_action (s:B ring) (t:C->C) (q:B->C) IN
      hopf_points (padic_integer_ring p,s,c)
                  (hs:(num->int->bool)->B,u:(num->int->bool)->C)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                   `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                   `d:B->(B#B->(num->int->bool))->bool`;
                   `e:B->(num->int->bool)`; `i:B->B`]
      HOPF_POINT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_div (hopf_point_group (padic_integer_ring p,s,c)
                    (hs,u) (d,e,i))
                  (hopf_point_action s (t:C->C) (q:B->C)) q IN
        group_carrier (hopf_point_group (padic_integer_ring p,s,c)
                        (hs,(u:(num->int->bool)->C)) (d,e,i))`
      MP_TAC THENL
       [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[group_div] THEN BETA_TAC THEN
    MATCH_MP_TAC HOPF_POINTS_REDUCTION_CONGRUENT THEN
    EXISTS_TAC `oc:C->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[hopf_point_action; RESTRICTION; o_THM] THEN
    USE_THEN "galois" (MP_TAC o SPEC `t:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "carr" (MP_TAC o SPECL [`q:B->C`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXPAND_TAC "mc" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB];
    DISCH_THEN(LABEL_TAC "all") THEN
    SUBGOAL_THEN
     `!f x. f IN hopf_points (padic_integer_ring p,s,c) (hs,u) /\
            x IN ring_carrier s
            ==> ring_sub c ((f:B->C) x)
                  ((u:(num->int->bool)->C)(e x)) IN mc`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      REMOVE_THEN "all" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
      `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
      `d:B->(B#B->(num->int->bool))->bool`; `e:B->(num->int->bool)`;
      `i:B->B`; `b:B->bool`; `m0:(num->int->bool)->bool`; `oc:C->bool`;
      `mc:C->bool`] HOPF_POINTS_REDUCTION_LOCAL) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; PID_IMP_NOETHERIAN_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Connected models (A2). If the inertia displacements t(x) - x of a flat    *)
(* Galois module M over Z_p generate M, then for every finite flat model the *)
(* image of the reduction kernel is a subgroup of M containing them, so the  *)
(* kernel is all the points and the model is local                           *)
(* (HOPF_POINTS_PADIC_INERTIA_LOCAL); hence M has a connected model          *)
(* (FLAT_GALOIS_MODULE_PADIC_CONNECTED).                                     *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_PADIC_INERTIA_LOCAL = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i (M:V group) act f.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        group_isomorphism
         (hopf_point_group (padic_integer_ring p,s,c)
           (hs,h o padic_integer_inclusion p) (d,e,i),M) f /\
        (!t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                    (h o padic_integer_inclusion p)) /\
               q IN hopf_points (padic_integer_ring p,s,c)
                     (hs,h o padic_integer_inclusion p)
               ==> f(hopf_point_action s t q) = act t (f q)) /\
        group_carrier
         (subgroup_generated M
           {group_div M (act t x) x | t,x |
            t IN group_carrier(galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) /\
            (!y. y IN ring_carrier c /\ g y <= &1
                 ==> g(ring_sub c (t y) y) < &1) /\
            x IN group_carrier M}) =
        group_carrier M
        ==> local_ring s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`]
    HOPF_POINTS_PADIC_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:(B->C)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `P = hopf_point_group (padic_integer_ring p,s,c)
          (hs:(num->int->bool)->B,u:(num->int->bool)->C) (d,e,i)` THEN
  SUBGOAL_THEN `ring_homomorphism(padic_integer_ring p,s)
                  (hs:(num->int->bool)->B)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `hopf_algebra (padic_integer_ring p,s) (hs:(num->int->bool)->B)
                   (d,e,i)` THEN
    SIMP_TAC[hopf_algebra];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `N SUBSET hopf_points (padic_integer_ring p,s,c)
               (hs:(num->int->bool)->B,u:(num->int->bool)->C)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
    check (fun th -> is_comb(concl th) &&
      can dest_const(fst(strip_comb(concl th))) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_isomorphism")) THEN
  SUBGOAL_THEN `group_carrier M SUBSET IMAGE (f:(B->C)->V) N`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "subgroup_generated")) (concl th))) THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `P:(B->C)group` THEN ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `x:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?q. q IN hopf_points (padic_integer_ring p,s,c)
                (hs:(num->int->bool)->B,u:(num->int->bool)->C) /\
          (f:(B->C)->V) q = x`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN
     `hopf_point_action s (t:C->C) (q:B->C) IN
      hopf_points (padic_integer_ring p,s,c)
        (hs:(num->int->bool)->B,u:(num->int->bool)->C)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `group_div P (hopf_point_action s (t:C->C) (q:B->C)) q` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`P:(B->C)group`; `M:V group`; `f:(B->C)->V`]
        GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`hopf_point_action s (t:C->C) (q:B->C)`; `q:B->C`]) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `q:B->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:(B->C)->V) q IN IMAGE f N` MP_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:B->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `q:B->C = n` (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

let FLAT_GALOIS_MODULE_PADIC_CONNECTED = prove
 (`!p (c:C ring) h g (M:V group) act.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        flat_galois_module (padic_integer_ring p,c)
         (h o padic_integer_inclusion p) M act /\
        group_carrier
         (subgroup_generated M
           {group_div M (act t x) x | t,x |
            t IN group_carrier(galois_group(padic_integer_ring p,c)
                                (h o padic_integer_inclusion p)) /\
            (!y. y IN ring_carrier c /\ g y <= &1
                 ==> g(ring_sub c (t y) y) < &1) /\
            x IN group_carrier M}) =
        group_carrier M
        ==> ?(s:(num->num->int->bool)ring) hs d e i f.
              hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
              hopf_cocommutative (padic_integer_ring p,s) hs d /\
              finite_algebra (padic_integer_ring p,s) hs /\
              flat_algebra (padic_integer_ring p,s) hs /\
              local_ring s /\
              group_isomorphism
               (hopf_point_group (padic_integer_ring p,s,c)
                 (hs,h o padic_integer_inclusion p) (d,e,i),M) f /\
              !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p)) /\
                    q IN hopf_points (padic_integer_ring p,s,c)
                          (hs,h o padic_integer_inclusion p)
                    ==> f(hopf_point_action s t q) = act t (f q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))))) THEN
  REWRITE_TAC[flat_galois_module; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`s:(num->num->int->bool)ring`;
    `hs:(num->int->bool)->num->num->int->bool`;
    `d:(num->num->int->bool)->
       ((num->num->int->bool)#(num->num->int->bool)->(num->int->bool))->bool`;
    `e:(num->num->int->bool)->num->int->bool`;
    `i:(num->num->int->bool)->num->num->int->bool`;
    `f:((num->num->int->bool)->C)->V`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`s:(num->num->int->bool)ring`;
    `hs:(num->int->bool)->num->num->int->bool`;
    `d:(num->num->int->bool)->
       ((num->num->int->bool)#(num->num->int->bool)->(num->int->bool))->bool`;
    `e:(num->num->int->bool)->num->int->bool`;
    `i:(num->num->int->bool)->num->num->int->bool`;
    `f:((num->num->int->bool)->C)->V`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HOPF_POINTS_PADIC_INERTIA_LOCAL THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `hs:(num->int->bool)->num->num->int->bool`;
    `d:(num->num->int->bool)->
       ((num->num->int->bool)#(num->num->int->bool)->(num->int->bool))->bool`;
    `e:(num->num->int->bool)->num->int->bool`;
    `i:(num->num->int->bool)->num->num->int->bool`;
    `M:V group`; `act:(C->C)->V->V`;
    `f:((num->num->int->bool)->C)->V`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unipotent models (A3). Let s be a finite flat cocommutative Hopf algebra  *)
(* over Z_p whose points are killed by p, such that no point q <> 1 has      *)
(* t o q = q^n for every inertia element t, n being the exponent of t on the *)
(* p-th roots of unity in c. Both s and its dual s* have CARD b points       *)
(* (HOPF_POINTS_CARD_CHAR_0). If the reduction kernel N of s* (A1) were      *)
(* proper, CARTIER_POINTS_SUBGROUP_ANNIHILATOR would give q <> 1 with        *)
(* <N,q> = 1. For an inertia element t and a point psi of s*,                *)
(* psi / (t^-1 o psi) lies in N, so <psi, t o q> = t <t^-1 o psi, q> =       *)
(* t <psi,q> = <psi,q>^n, the last because <psi,q> is a p-th root of unity   *)
(* (CARTIER_PAIRING_POW, CARTIER_PAIRING_UNITS); hence t o q = q^n by        *)
(* CARTIER_PAIRING_SEPARATES_POINTS, a contradiction. So N is all the points *)
(* and s* is local (HOPF_POINTS_PADIC_UNIPOTENT). The same holds for every   *)
(* model of a flat Galois module M with the corresponding properties         *)
(* (FLAT_GALOIS_MODULE_PADIC_UNIPOTENT).                                     *)
(* ------------------------------------------------------------------------- *)

let HOPF_POINTS_PADIC_UNIPOTENT = prove
 (`!p (c:C ring) h g (s:B ring) hs d e i.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
        hopf_cocommutative (padic_integer_ring p,s) hs d /\
        finite_algebra (padic_integer_ring p,s) hs /\
        flat_algebra (padic_integer_ring p,s) hs /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p)
             ==> group_pow (hopf_point_group (padic_integer_ring p,s,c)
                             (hs,h o padic_integer_inclusion p) (d,e,i)) q p =
                 group_id (hopf_point_group (padic_integer_ring p,s,c)
                            (hs,h o padic_integer_inclusion p) (d,e,i))) /\
        (!q. q IN hopf_points (padic_integer_ring p,s,c)
                   (hs,h o padic_integer_inclusion p) /\
             (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p)) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                         ==> t z = ring_pow c z n)
                    ==> hopf_point_action s t q =
                        group_pow (hopf_point_group (padic_integer_ring p,s,c)
                                    (hs,h o padic_integer_inclusion p)
                                    (d,e,i)) q n)
             ==> q = group_id (hopf_point_group (padic_integer_ring p,s,c)
                                (hs,h o padic_integer_inclusion p) (d,e,i)))
        ==> local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    field_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th =
      `ring_monomorphism(padic_integer_ring p,c:C ring) u`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra] o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "hopf_algebra")) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`] FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                 `hs:(num->int->bool)->B`; `b:B->bool`]
    ALGEBRA_MODULE_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:B->B->(num->int->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_carrier s` ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (padic_integer_ring p)
                  (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) b` THEN
    REWRITE_TAC[algebra_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `hs:(num->int->bool)->B`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`; `b:B->bool`]
    CARTIER_DUAL_HOPF_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bd:(B->(num->int->bool))->bool` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `sc = cartier_ring (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B) (d,e)` THEN
  ABBREV_TAC
   `hc = \a. RESTRICTION (ring_carrier s)
              (\x. ring_mul (padic_integer_ring p) a
                    ((e:B->(num->int->bool)) x))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,sc)
      (hc:(num->int->bool)->B->(num->int->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`;
                   `hs:(num->int->bool)->B`;
                   `d:B->(B#B->(num->int->bool))->bool`;
                   `e:B->(num->int->bool)`; `i:B->B`]
      RING_HOMOMORPHISM_CARTIER_RING) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `bd:(B->(num->int->bool))->bool`]
    FINITE_FLAT_ALGEBRA_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`; `b:B->bool`]
    HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                 `c:C ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->(num->int->bool). ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`;
                 `bd:(B->(num->int->bool))->bool`]
    HOPF_POINTS_CARD_CHAR_0) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `sc:(B->(num->int->bool))ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->(num->int->bool). ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`]
    HOPF_POINTS_PADIC_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:((B->(num->int->bool))->C)->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`; `b:B->bool`;
                 `l:B->B->(num->int->bool)`;
                 `N:((B->(num->int->bool))->C)->bool`]
    CARTIER_POINTS_SUBGROUP_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->C` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~(q = RESTRICTION (ring_carrier s)
                     ((u:(num->int->bool)->C) o (e:B->(num->int->bool))))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`]
    HOPF_POINT_GROUP) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                 `c:C ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `u:(num->int->bool)->C`;
                 `cartier_comul (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)`;
                 `\ph:B->(num->int->bool). ph (ring_1 s)`;
                 `dual_module_map (algebra_module (padic_integer_ring p,s)
                    (hs:(num->int->bool)->B)) (i:B->B)`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `sc:(B->(num->int->bool))ring`;
                 `c:C ring`;
                 `hc:(num->int->bool)->B->(num->int->bool)`;
                 `u:(num->int->bool)->C`]
    HOPF_POINT_ACTION_GROUP_ACTION) THEN
  ASM_REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:B->C` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "hopf_point_action")) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "group_pow")) (concl th) &&
    length(fst(strip_forall(concl th))) = 1)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`; `b:B->bool`;
                 `l:B->B->(num->int->bool)`;
                 `hopf_point_action s (t:C->C) (q:B->C)`;
                 `group_pow (hopf_point_group (padic_integer_ring p,s,c)
                   (hs:(num->int->bool)->B,u:(num->int->bool)->C) (d,e,i))
                   (q:B->C) n`]
    CARTIER_PAIRING_SEPARATES_POINTS) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOPF_POINT_ACTION THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(dest_const(rator(lhs(concl th)))) = "group_carrier" &&
      can (find_term (fun t -> t = `s:B ring`)) (lhs(concl th)))) THEN
    MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `ps:(B->(num->int->bool))->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
                 `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
                 `d:B->(B#B->(num->int->bool))->bool`;
                 `e:B->(num->int->bool)`; `i:B->B`; `b:B->bool`;
                 `l:B->B->(num->int->bool)`;
                 `ps:(B->(num->int->bool))->C`; `q:B->C`; `n:num`]
    CARTIER_PAIRING_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `t' = group_inv (galois_group(padic_integer_ring p,c)
                     (u:(num->int->bool)->C)) (t:C->C)` THEN
  SUBGOAL_THEN
   `(t':C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (u:(num->int->bool)->C)) /\
    group_mul (galois_group(padic_integer_ring p,c) u) (t:C->C) t' =
    group_id (galois_group(padic_integer_ring p,c) u)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t'" THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV]; ALL_TAC] THEN
  ABBREV_TAC
   `fi = hopf_point_action sc (t':C->C) (ps:(B->(num->int->bool))->C)` THEN
  SUBGOAL_THEN
   `(fi:(B->(num->int->bool))->C) IN
      hopf_points (padic_integer_ring p,sc,c) (hc,u) /\
    hopf_point_action sc (t:C->C) fi = ps`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fi" THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `t':C->C`;
                                `ps:(B->(num->int->bool))->C`] o
      check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 3 &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "hopf_point_action")) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (MP_TAC o ISPECL
   [`hopf_point_group (padic_integer_ring p,sc,c)
      (hc:(num->int->bool)->B->(num->int->bool),u:(num->int->bool)->C)
      (cartier_comul (padic_integer_ring p,s) (hs:(num->int->bool)->B),
       (\ph:B->(num->int->bool). ph (ring_1 s)),
       dual_module_map (algebra_module (padic_integer_ring p,s) hs)
         (i:B->B))`;
    `ps:(B->(num->int->bool))->C`; `fi:(B->(num->int->bool))->C`])
   [GROUP_DIV;
    GROUP_RULE `!G x y:A. x IN group_carrier G /\ y IN group_carrier G
                          ==> group_mul G (group_div G x y) y = x`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `fi:(B->(num->int->bool))->C`] o
    check (fun th -> can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_div")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
    `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
    `d:B->(B#B->(num->int->bool))->bool`; `e:B->(num->int->bool)`;
    `i:B->B`; `b:B->bool`; `l:B->B->(num->int->bool)`;
    `group_div (hopf_point_group (padic_integer_ring p,sc,c)
          (hc:(num->int->bool)->B->(num->int->bool),u:(num->int->bool)->C)
          (cartier_comul (padic_integer_ring p,s) (hs:(num->int->bool)->B),
           (\ph:B->(num->int->bool). ph (ring_1 s)),
           dual_module_map (algebra_module (padic_integer_ring p,s) hs)
             (i:B->B)))
         (ps:(B->(num->int->bool))->C) fi`;
    `fi:(B->(num->int->bool))->C`; `q:B->C`]
   CARTIER_PAIRING_MUL_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN SIMP_TAC[RING_MUL_LID; RING_SUM] THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
   [UNDISCH_TAC `t IN group_carrier (galois_group (padic_integer_ring p,c)
                                      (u:(num->int->bool)->C))` THEN
    SIMP_TAC[IN_GALOIS_GROUP; ring_automorphism;
             RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
    `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
    `d:B->(B#B->(num->int->bool))->bool`; `e:B->(num->int->bool)`;
    `i:B->B`; `b:B->bool`; `l:B->B->(num->int->bool)`;
    `fi:(B->(num->int->bool))->C`; `q:B->C`; `t:C->C`]
   CARTIER_PAIRING_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_SUM] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
    `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
    `d:B->(B#B->(num->int->bool))->bool`; `e:B->(num->int->bool)`;
    `i:B->B`; `b:B->bool`; `l:B->B->(num->int->bool)`;
    `fi:(B->(num->int->bool))->C`; `q:B->C`; `p:num`]
   CARTIER_PAIRING_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:B->C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `s:B ring`; `c:C ring`;
    `hs:(num->int->bool)->B`; `u:(num->int->bool)->C`;
    `d:B->(B#B->(num->int->bool))->bool`; `e:B->(num->int->bool)`;
    `i:B->B`; `b:B->bool`; `l:B->B->(num->int->bool)`;
    `fi:(B->(num->int->bool))->C`; `q:B->C`]
   CARTIER_PAIRING_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let FLAT_GALOIS_MODULE_PADIC_UNIPOTENT = prove
 (`!p (c:C ring) h g (M:V group) act.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        flat_galois_module (padic_integer_ring p,c)
         (h o padic_integer_inclusion p) M act /\
        (!x. x IN group_carrier M ==> group_pow M x p = group_id M) /\
        (!x. x IN group_carrier M /\
             (!t n. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p)) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                         ==> t z = ring_pow c z n)
                    ==> act t x = group_pow M x n)
             ==> x = group_id M)
        ==> ?(s:(num->num->int->bool)ring) hs d e i f.
              hopf_algebra (padic_integer_ring p,s) hs (d,e,i) /\
              hopf_cocommutative (padic_integer_ring p,s) hs d /\
              finite_algebra (padic_integer_ring p,s) hs /\
              flat_algebra (padic_integer_ring p,s) hs /\
              local_ring(cartier_ring (padic_integer_ring p,s) hs (d,e)) /\
              group_isomorphism
               (hopf_point_group (padic_integer_ring p,s,c)
                 (hs,h o padic_integer_inclusion p) (d,e,i),M) f /\
              !t q. t IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (h o padic_integer_inclusion p)) /\
                    q IN hopf_points (padic_integer_ring p,s,c)
                          (hs,h o padic_integer_inclusion p)
                    ==> f(hopf_point_action s t q) = act t (f q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)))))) THEN
  REWRITE_TAC[flat_galois_module; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`s:(num->num->int->bool)ring`;
    `hs:(num->int->bool)->num->num->int->bool`;
    `d:(num->num->int->bool)->
       ((num->num->int->bool)#(num->num->int->bool)->(num->int->bool))->bool`;
    `e:(num->num->int->bool)->num->int->bool`;
    `i:(num->num->int->bool)->num->num->int->bool`;
    `f:((num->num->int->bool)->C)->V`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`s:(num->num->int->bool)ring`;
    `hs:(num->int->bool)->num->num->int->bool`;
    `d:(num->num->int->bool)->
       ((num->num->int->bool)#(num->num->int->bool)->(num->int->bool))->bool`;
    `e:(num->num->int->bool)->num->int->bool`;
    `i:(num->num->int->bool)->num->num->int->bool`;
    `f:((num->num->int->bool)->C)->V`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HOPF_POINTS_PADIC_UNIPOTENT THEN
  MAP_EVERY EXISTS_TAC
   [`c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `i:(num->num->int->bool)->num->num->int->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_INTEGER_RING_EMBEDDED) THEN
    ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `s:(num->num->int->bool)ring`;
                 `c:C ring`; `hs:(num->int->bool)->num->num->int->bool`;
                 `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  padic_integer_inclusion p`;
                 `d:(num->num->int->bool)->
                    ((num->num->int->bool)#(num->num->int->bool)->
                     (num->int->bool))->bool`;
                 `e:(num->num->int->bool)->num->int->bool`;
                 `i:(num->num->int->bool)->num->num->int->bool`]
    HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[group_monomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    rand(snd(strip_forall(concl th))) = `x = group_id(M:V group)`)) THEN
  MATCH_MP_TAC(TAUT `a /\ (m ==> b) ==> m ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `q:(num->num->int->bool)->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      let t = rand(snd(strip_forall(concl th))) in
      is_var(lhand t) && is_var(rand t))) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GROUP_ID];
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `q:(num->num->int->bool)->C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      let t = rand(snd(strip_forall(concl th))) in
      is_var(lhand t) && is_var(rand t))) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:C->C`; `n:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t:C->C`; `q:(num->num->int->bool)->C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The case split (A4). In k^2 over a field k, a vector v outside the line   *)
(* k u of u <> 0 spans k^2 with u (FREE_MODULE_2_INDEPENDENT_SPAN), and      *)
(* conjugation by any t1 in G preserves the inertia elements and their       *)
(* exponents on the p-th roots of unity (PADIC_INERTIA_CONJUGATE). Let V =   *)
(* k^2 with a k-linear action of G such that V x V is a flat Galois module   *)
(* over Z_p, and let t0 be an inertia element with exponent n0, not 1 mod p. *)
(* If no u <> 0 in V has inertia acting on it by the exponent, V x V has a   *)
(* unipotent model by A3. Otherwise fix such a u. Every such vector w is an  *)
(* inertia displacement, w = t0(x) - x for x = (n0 - 1)^-1 w. If the         *)
(* displacements t(v) - v span V, the displacements of V x V span V x V and  *)
(* A2 gives a connected model. If not, every displacement lies on the line   *)
(* k u, since a displacement off the line would span V with u; that gives    *)
(* inertia trivial on V / k u, and k u is G-stable because t1(u) has inertia *)
(* acting by the exponent too (FLAT_GALOIS_MODULE_PADIC_CASES).              *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_INDEPENDENT_SPAN = prove
 (`!(k:K ring) u v w.
        field k /\
        u IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        v IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        w IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        ~(u = group_id(FST(free_module k {i:num | i < 2}))) /\
        ~(?a. a IN ring_carrier k /\ v = SND(free_module k {i | i < 2}) a u)
        ==> ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                  w = group_mul (FST(free_module k {i | i < 2}))
                        (SND(free_module k {i | i < 2}) a u)
                        (SND(free_module k {i | i < 2}) b v)`,
  let lemma1 = prove
   (`!f u0 u1 v0 v1:A.
          field f /\ u0 IN ring_carrier f /\ u1 IN ring_carrier f /\
          v0 IN ring_carrier f /\ v1 IN ring_carrier f /\
          ~(u0 = ring_0 f) /\
          ring_mul f u0 v1 = ring_mul f u1 v0
          ==> v0 = ring_mul f (ring_div f v0 u0) u0 /\
              v1 = ring_mul f (ring_div f v0 u0) u1`,
    FIELD_TAC)
  and lemma2 = prove
   (`!f u0 u1 v0 v1:A.
          field f /\ u0 IN ring_carrier f /\ u1 IN ring_carrier f /\
          v0 IN ring_carrier f /\ v1 IN ring_carrier f /\
          ~(u1 = ring_0 f) /\
          ring_mul f u0 v1 = ring_mul f u1 v0
          ==> v0 = ring_mul f (ring_div f v1 u1) u0 /\
              v1 = ring_mul f (ring_div f v1 u1) u1`,
    FIELD_TAC)
  and lemma3 = prove
   (`!f u0 u1 v0 v1 w0 w1:A.
          field f /\ u0 IN ring_carrier f /\ u1 IN ring_carrier f /\
          v0 IN ring_carrier f /\ v1 IN ring_carrier f /\
          w0 IN ring_carrier f /\ w1 IN ring_carrier f /\
          ~(ring_mul f u0 v1 = ring_mul f u1 v0)
          ==> w0 = ring_add f
                    (ring_mul f
                      (ring_div f (ring_sub f (ring_mul f w0 v1)
                                              (ring_mul f w1 v0))
                                  (ring_sub f (ring_mul f u0 v1)
                                              (ring_mul f u1 v0))) u0)
                    (ring_mul f
                      (ring_div f (ring_sub f (ring_mul f u0 w1)
                                              (ring_mul f u1 w0))
                                  (ring_sub f (ring_mul f u0 v1)
                                              (ring_mul f u1 v0))) v0) /\
              w1 = ring_add f
                    (ring_mul f
                      (ring_div f (ring_sub f (ring_mul f w0 v1)
                                              (ring_mul f w1 v0))
                                  (ring_sub f (ring_mul f u0 v1)
                                              (ring_mul f u1 v0))) u1)
                    (ring_mul f
                      (ring_div f (ring_sub f (ring_mul f u0 w1)
                                              (ring_mul f u1 w0))
                                  (ring_sub f (ring_mul f u0 v1)
                                              (ring_mul f u1 v0))) v1)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; FREE_MODULE_OPERATIONS; IN_ELIM_THM] THEN
  REWRITE_TAC[RESTRICTION_UNIQUE_ALT; RESTRICTION; IN_ELIM_THM] THEN
  REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
  REWRITE_TAC[TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`] THEN
  REWRITE_TAC[FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  REWRITE_TAC[ARITH_EQ] THEN
  STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `EXTENSIONAL {i | i = 0 \/ i = 1} (u:num->K)`;
   ASSUME `EXTENSIONAL {i | i = 0 \/ i = 1} (v:num->K)`]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `ring_mul k ((u:num->K) 0) ((v:num->K) 1) = ring_mul k (u 1) (v 0)`
  THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
      is_exists(rand(concl th)))) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    ASM_CASES_TAC `(u:num->K) 0 = ring_0 k` THENL
     [EXISTS_TAC `ring_div k ((v:num->K) 1) ((u:num->K) 1)` THEN
      MP_TAC(ISPECL [`k:K ring`; `(u:num->K) 0`; `(u:num->K) 1`;
                     `(v:num->K) 0`; `(v:num->K) 1`] lemma2) THEN
      ASM_SMT_TAC[RING_DIV];
      EXISTS_TAC `ring_div k ((v:num->K) 0) ((u:num->K) 0)` THEN
      MP_TAC(ISPECL [`k:K ring`; `(u:num->K) 0`; `(u:num->K) 1`;
                     `(v:num->K) 0`; `(v:num->K) 1`] lemma1) THEN
      ASM_SMT_TAC[RING_DIV]];
    MAP_EVERY EXISTS_TAC
     [`ring_div k (ring_sub k (ring_mul k ((w:num->K) 0) ((v:num->K) 1))
                              (ring_mul k (w 1) (v 0)))
                  (ring_sub k (ring_mul k ((u:num->K) 0) (v 1))
                              (ring_mul k (u 1) (v 0)))`;
      `ring_div k (ring_sub k (ring_mul k ((u:num->K) 0) ((w:num->K) 1))
                              (ring_mul k (u 1) (w 0)))
                  (ring_sub k (ring_mul k (u 0) ((v:num->K) 1))
                              (ring_mul k (u 1) (v 0)))`] THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_MUL] THEN
    MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC[]]);;

let PADIC_INERTIA_CONJUGATE = prove
 (`!p (c:C ring) h g t1 t n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        t1 IN group_carrier(galois_group(padic_integer_ring p,c)
                              (h o padic_integer_inclusion p)) /\
        t IN group_carrier(galois_group(padic_integer_ring p,c)
                             (h o padic_integer_inclusion p)) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
             ==> t z = ring_pow c z n)
        ==> (!y. y IN ring_carrier c /\ g y <= &1
                 ==> g(ring_sub c
                        (group_mul (galois_group(padic_integer_ring p,c)
                                     (h o padic_integer_inclusion p))
                          (group_inv (galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p)) t1)
                          (group_mul (galois_group(padic_integer_ring p,c)
                                       (h o padic_integer_inclusion p)) t t1)
                          y) y) < &1) /\
            (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                 ==> group_mul (galois_group(padic_integer_ring p,c)
                                 (h o padic_integer_inclusion p))
                      (group_inv (galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) t1)
                      (group_mul (galois_group(padic_integer_ring p,c)
                                   (h o padic_integer_inclusion p)) t t1)
                      z = ring_pow c z n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "ring_monomorphism")) THEN
  ABBREV_TAC
   `u = (h:((num->int->bool)#(num->int->bool)->bool)->C) o
        padic_integer_inclusion p` THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                       (u:(num->int->bool)->C))
        ==> ring_homomorphism(c,c) s /\
            (!y. y IN ring_carrier c
                 ==> s y IN ring_carrier c /\
                     ((g:C->real)(s y) <= &1 <=> g y <= &1) /\
                     (g(s y) < &1 <=> g y < &1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:C->C` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (s:C->C)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier c ==> ((g:C->real)(s y) <= &1 <=> g y <= &1)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(s:C->C) z IN ring_carrier c` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_AUTOMORPHISM_UNIT_BALL THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (galois_group(padic_integer_ring p,c) u) (t1:C->C) IN
    group_carrier(galois_group(padic_integer_ring p,c)
                   (u:(num->int->bool)->C)) /\
    !y. group_inv (galois_group(padic_integer_ring p,c) u) t1 (t1 y) = y`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV] THEN
    MP_TAC(ISPECL [`galois_group(padic_integer_ring p,c)
                     (u:(num->int->bool)->C)`; `t1:C->C`] GROUP_MUL_LINV) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; FUN_EQ_THM; o_THM; I_THM];
    ALL_TAC] THEN
  ABBREV_TAC `t2 = group_inv (galois_group(padic_integer_ring p,c)
                                (u:(num->int->bool)->C)) (t1:C->C)` THEN
  REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(t1:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (u:(num->int->bool)->C))`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(t2:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                          (u:(num->int->bool)->C))`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
   (ASSUME `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                         (u:(num->int->bool)->C))`)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(t1:C->C) y IN ring_carrier c /\ (t:C->C)(t1 y) IN ring_carrier c`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub c ((t2:C->C)((t:C->C)((t1:C->C) y))) y =
      t2(ring_sub c (t(t1 y)) (t1 y))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t2:C->C`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB];
    X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t1:C->C) z IN ring_carrier c /\
                  ring_pow c (t1 z) p = ring_1 c`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t1:C->C`]
        RING_HOMOMORPHISM_POW) THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t1:C->C`]
        RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t2:C->C`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[]]);;
