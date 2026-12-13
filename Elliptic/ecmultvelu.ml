(* ========================================================================= *)
(* The size of E_0[l] at a multiplicative prime, the filtrations at a good   *)
(* ordinary prime, and Velu quotients at multiplicative primes.              *)
(*                                                                           *)
(*   E_0[l] has at least l points for odd l and exactly l for l <> q         *)
(*   (EC_ZERO_COMPONENT_TORSION_CARD_GE, EC_ZERO_COMPONENT_TORSION_CARD);    *)
(*   E_0[l] has a nonzero point for every prime l                            *)
(*   (EC_TORSION_ZERO_COMPONENT_NONZERO); the q-torsion of E_0 lies in the   *)
(*   kernel of reduction (EC_ZERO_COMPONENT_RESIDUE_TORSION)                 *)
(*   at a good prime the reduction kernel absorbs inertia                    *)
(*   (EC_REDUCTION_KERNEL_INERTIA, _RATIONAL); at a good ordinary prime p    *)
(*   the p^e-torsion of the kernel has p^e points, is stable under the       *)
(*   decomposition group, and inertia acts trivially modulo it               *)
(*   (EC_ATP_FILTRATION_GOOD), giving a proper inertia line in E[p]          *)
(*   (EC_GALOIS_ORDINARY_LINE_GOOD)                                          *)
(*   Velu on a nodal cubic: c4' = N^4 c4, c6' = N^6 c6 (EC_VELU_NODAL);      *)
(*   integral rescaling of a Galois-stable quotient by a power of p          *)
(*   (EC_VELU_RESCALE_INTEGRAL); at a multiplicative prime q <> p the        *)
(*   product of the u_Q (EC_VELU_PROD_UQ_MULTIPLICATIVE), c4 of the quotient *)
(*   (EC_VELU_C4_MULTIPLICATIVE), and the rescaled quotient stays            *)
(*   multiplicative (EC_VELU_RESCALE_MULTIPLICATIVE)                         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecmultred.ml";;
needs "Elliptic/veluq.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecmultvelu_iface = !the_interface;;
let ellport_ecmultvelu_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The size of E_0[l] at a multiplicative prime.                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Counting by classes: if every element of a finite set t has a class       *)
(* below n, and two elements of the same class differ by an element of       *)
(* z SUBSET t (x = add u y), then CARD t <= n * CARD z.                      *)
(* ------------------------------------------------------------------------- *)

let CTA_CARD_CLASSES = prove
 (`!(t:A->bool) z (add:A->A->A) (P:A->num->bool) n.
        FINITE t /\ z SUBSET t /\
        (!x. x IN t ==> ?i. i < n /\ P x i) /\
        (!x y i. x IN t /\ y IN t /\ P x i /\ P y i
                 ==> ?u. u IN z /\ x = add u y)
        ==> CARD t <= n * CARD z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cls") (LABEL_TAC "eq")))) THEN
  SUBGOAL_THEN `FINITE(z:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (\p. (add:A->A->A) (SND p) (@y. y IN t /\ P y (FST p)))
               ({i:num | i < n} CROSS (z:A->bool)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "cls" (fun th -> MP_TAC(MP (SPEC `x:A` th)
      (ASSUME `(x:A) IN t`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(@y:A. y IN t /\ P y i) IN t /\
      (P:A->num->bool) (@y:A. y IN t /\ P y i) (i:num)`
    STRIP_ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "eq" (MP_TAC o SPECL
     [`x:A`; `@y:A. y IN t /\ (P:A->num->bool) y i`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`i:num`; `u:A`] THEN ASM_REWRITE_TAC[];
    TRANS_TAC LE_TRANS `CARD({i:num | i < n} CROSS (z:A->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_LE THEN
      ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
      ASM_SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]]]);;

(* ------------------------------------------------------------------------- *)
(* Branches of shallow points: with the tangent slopes a, b (a + b = -a1,    *)
(* a b = -(a2 + 3 x0)), s^2 + a1 s - (a2 + 3 x0) = (s - a)(s - b), so a      *)
(* slope s with this in m is close to a or to b; two such slopes on the      *)
(* same side of a are close to each other.                                   *)
(* ------------------------------------------------------------------------- *)

let CTA_TANGENT_FACTOR = prove
 (`!(k:A ring) a b a1 c s.
        a IN ring_carrier k /\ b IN ring_carrier k /\
        a1 IN ring_carrier k /\ c IN ring_carrier k /\ s IN ring_carrier k /\
        ring_add k a b = ring_neg k a1 /\ ring_mul k a b = ring_neg k c
        ==> ring_mul k (ring_sub k s a) (ring_sub k s b) =
            ring_sub k (ring_add k (ring_pow k s 2) (ring_mul k a1 s)) c`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CTA_BRANCH_EQ = prove
 (`!(k:A ring) v m a b a1 c s1 s2.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a IN v /\ b IN v /\ s1 IN v /\ s2 IN v /\
        a1 IN ring_carrier k /\ c IN ring_carrier k /\
        ring_add k a b = ring_neg k a1 /\ ring_mul k a b = ring_neg k c /\
        ring_sub k (ring_add k (ring_pow k s1 2) (ring_mul k a1 s1)) c IN m /\
        ring_sub k (ring_add k (ring_pow k s2 2) (ring_mul k a1 s2)) c IN m /\
        (ring_sub k s1 a IN m <=> ring_sub k s2 a IN m)
        ==> ring_sub k s1 s2 IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ b IN ring_carrier k /\
    s1 IN ring_carrier k /\ s2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A. s IN v /\
          ring_sub k (ring_add k (ring_pow k s 2) (ring_mul k a1 s)) c IN m
          ==> ring_sub k s a IN m \/ ring_sub k s b IN m`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC ZCC_VAL_PRIME THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`] THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `a1:A`; `c:A`; `s:A`]
      CTA_TANGENT_FACTOR) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_sub k s1 a IN (m:A->bool)` THENL
   [SUBGOAL_THEN `ring_sub k s1 s2 = ring_sub k (ring_sub k s1 a)
                                                (ring_sub k s2 (a:A))`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ASM_MESON_TAC[]];
    SUBGOAL_THEN `ring_sub k s1 b IN (m:A->bool) /\ ring_sub k s2 b IN m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub k s1 s2 = ring_sub k (ring_sub k s1 b)
                                                (ring_sub k s2 (b:A))`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* An l-torsion point outside E_0 (l an odd prime): near the node, shallow,  *)
(* with an integral slope close to a tangent, and l w(X) = j w(F0) with      *)
(* 1 <= j, 2 j < l (MRE_TORSION_W and EC_NODE_SLOPE_SHALLOW).                *)
(* ------------------------------------------------------------------------- *)

let CTA_NEAR_NODE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) l R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        prime l /\ ~(l = 2) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) l /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> ?x y j. R = SOME(x,y) /\
                    ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) (SOME(x,y)) /\
                    ring_sub k x x0 IN m /\ ~(x = x0) /\
                    ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                     (ring_pow k (ring_sub k x x0) 2) IN m /\
                    ring_div k (ring_sub k y y0) (ring_sub k x x0) IN v /\
                    ring_sub k
                     (ring_add k
                       (ring_pow k (ring_div k (ring_sub k y y0)
                                     (ring_sub k x x0)) 2)
                       (ring_mul k (ring_of_int k A1)
                         (ring_div k (ring_sub k y y0) (ring_sub k x x0))))
                     (ring_add k (ring_of_int k A2)
                                 (ring_mul k (ring_of_num k 3) x0)) IN m /\
                    1 <= j /\ 2 * j < l /\
                    &l * w(ring_sub k x x0) =
                    &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
    STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THEN
  UNDISCH_TAC
   `R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6) l` THEN
  SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_zero_component]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(LABEL_TAC "tors") THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x,y))`
  ASSUME_TAC THENL
   [USE_THEN "tors" MP_TAC THEN SIMP_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `l:num`; `x:A`; `y:A`] MRE_TORSION_W) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "tors" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k x x0 IN ring_carrier k /\
      ~(ring_sub k x x0 = ring_0 (k:A ring))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER) THEN
      ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
      MRE_VAL_RULES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pow") (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "divm")))) THEN
    REMOVE_THEN "divm" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
      `ring_pow k (ring_sub k x x0) 2:A`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "pow" (MP_TAC o SPECL [`ring_sub k x x0:A`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two shallow points near the node with the same level (the same j in       *)
(* l w(X) = j w(F0)) on the same branch differ by an element of E_0          *)
(* (EC_ZERO_COMPONENT_SUB_BRANCH_EQ).                                        *)
(* ------------------------------------------------------------------------- *)

let CTA_SAME_CLASS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) a b l j x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        a IN v /\ b IN v /\
        ring_add k a b = ring_neg k (ring_of_int k A1) /\
        ring_mul k a b =
        ring_neg k (ring_add k (ring_of_int k A2)
                               (ring_mul k (ring_of_num k 3) x0)) /\
        ~(l = 0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x1,y1)) /\
        ring_sub k x1 x0 IN m /\ ~(x1 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0) IN v /\
        ring_sub k
         (ring_add k
           (ring_pow k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) 2)
           (ring_mul k (ring_of_int k A1)
             (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))))
         (ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0))
        IN m /\
        &l * w(ring_sub k x1 x0) =
        &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x2,y2)) /\
        ring_sub k x2 x0 IN m /\ ~(x2 = x0) /\
        ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0) IN v /\
        ring_sub k
         (ring_add k
           (ring_pow k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) 2)
           (ring_mul k (ring_of_int k A1)
             (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0))))
         (ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0))
        IN m /\
        &l * w(ring_sub k x2 x0) =
        &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
        (ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) a IN m
         <=>
         ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) a IN m)
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1))
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6)
                 (SOME(x2,y2))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
    STRIP_ASSUME_TAC)))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k x1 x0 IN ring_carrier k /\
    ~(ring_sub k x1 x0 = ring_0 (k:A ring)) /\
    ring_sub k x2 x0 IN ring_carrier k /\
    ~(ring_sub k x2 x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
       MATCH_MP MRE_CURVE_CARRIER o check (fun th -> rand(concl th) = t)))
     [`SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`] THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A->real)(ring_sub k x1 x0) = w(ring_sub k x2 x0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `!l a b c. ~(l = &0) /\ l * a = c /\ l * b = c ==> a = b`) THEN
    MAP_EVERY EXISTS_TAC
     [`&l:real`; `&j * (w:A->real)(ec_centre_value k (A1,A2,A3,A4,A6)
                                   (x0,y0))`] THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv") (LABEL_TAC "divm")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "divv" (MP_TAC o SPECL
     [`ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`]) THEN
    REMOVE_THEN "divm" (MP_TAC o SPECL
     [`ring_sub k x1 x0:A`; `ring_sub k x2 x0:A`]) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL; REAL_LT_REFL] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CTA_BRANCH_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`v:A->bool`; `a:A`; `b:A`; `ring_of_int k A1:A`;
      `ring_add k (ring_of_int k A2) (ring_mul k (ring_of_num k 3) x0):A`]
    THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_OF_INT] THEN RING_CARRIER_TAC;
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The classes: 0 for E_0, j on the branch of the tangent a and l - j on     *)
(* the other one; they are below l, nonzero outside E_0, and determine j     *)
(* and the branch. And (P - Q) + Q = P on a nonsingular curve.               *)
(* ------------------------------------------------------------------------- *)

let CTA_CLASS_ARITH = prove
 (`!(l:num) (j1:num) (j2:num) (b1:bool) (b2:bool).
        1 <= j1 /\ 2 * j1 < l /\ 1 <= j2 /\ 2 * j2 < l /\
        (if b1 then j1 else l - j1) = (if b2 then j2 else l - j2)
        ==> j1 = j2 /\ (b1 <=> b2)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`b1:bool`; `b2:bool`] THEN
  REWRITE_TAC[] THEN ARITH_TAC);;

let CTA_CLASS_NZ = prove
 (`!(l:num) (j:num) (b:bool) (i:num).
        (if b then j else l - j) = i
        ==> 1 <= j /\ 2 * j < l ==> ~(i = 0) /\ i < l`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  ARITH_TAC);;

let CTA_EC_SUB_ADD = prove
 (`!f a1 a2 a3 a4 a6 p q:(A#A)option.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_add(f,a1,a2,a3,a4,a6)
             (ec_add(f,a1,a2,a3,a4,a6) p (ec_neg(f,a1,a2,a3,a4,a6) q)) q =
            p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
    (q:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (ec_group(f,a1,a2,a3,a4,a6))
     (group_mul (ec_group(f,a1,a2,a3,a4,a6)) p
       (group_inv (ec_group(f,a1,a2,a3,a4,a6)) q)) (q:(A#A)option) = p`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(p:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`;
      `(q:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`] THEN
    SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
             GROUP_MUL_RID];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime q, E_0[l] has at least l points for every odd   *)
(* prime l (l = q allowed): E[l] has l^2 points, and the classes of E[l]     *)
(* modulo E_0[l] are given by l values (0 for E_0, j or l - j by the level   *)
(* X^l ~ F0^j and the branch).                                               *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_TORSION_CARD_GE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime l /\ ~(l = 2)
        ==> FINITE {R | R IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
         l /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} /\
            l <= CARD {R | R IN
            ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6)
             l /\
            ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
    ASSUME_TAC THENL
     [STRIP_ASSUME_TAC th THEN
      ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_TANGENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
      (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `l:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; GSYM ec_tors] THEN
  ABBREV_TAC
   `t = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) l` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `z = {R | R IN t /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)}` THEN
  SUBGOAL_THEN `(z:(A#A)option->bool) SUBSET t` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`t:(A#A)option->bool`; `z:(A#A)option->bool`;
    `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `\(R:(A#A)option) (i:num).
       ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R /\ i = 0 \/
       ?x y j. R = SOME(x,y) /\
               ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int k A6) (SOME(x,y)) /\
               ring_sub k x x0 IN m /\ ~(x = x0) /\
               ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
                (ring_pow k (ring_sub k x x0) 2) IN m /\
               ring_div k (ring_sub k y y0) (ring_sub k x x0) IN v /\
               ring_sub k
                (ring_add k
                  (ring_pow k (ring_div k (ring_sub k y y0)
                                (ring_sub k x x0)) 2)
                  (ring_mul k (ring_of_int k A1)
                    (ring_div k (ring_sub k y y0) (ring_sub k x x0))))
                (ring_add k (ring_of_int k A2)
                            (ring_mul k (ring_of_num k 3) (x0:A))) IN m /\
               1 <= j /\ 2 * j < (l:num) /\
               &l * (w:A->real)(ring_sub k x x0) =
               &j * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
               (if ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
                     (a:A) IN m
                then j else l - j) = i`;
    `l:num`] CTA_CARD_CLASSES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THENL
       [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                     `y0:A`; `w:A->real`; `l:num`; `R:(A#A)option`]
        CTA_NEAR_NODE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
        (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC
       `if ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
             (a:A) IN m
        then j else (l:num) - j` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`l:num`; `j:num`;
          `ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
             (a:A) IN m`;
          `if ring_sub k (ring_div k (ring_sub k y y0) (ring_sub k x x0))
                (a:A) IN m
           then j else (l:num) - j`] CTA_CLASS_NZ) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`x:A`; `y:A`; `j:num`] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`R1:(A#A)option`; `R2:(A#A)option`; `i:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC)) THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R1 /\
      ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int (k:A ring) A6) R2`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(R1:(A#A)option) IN t`; `(R2:(A#A)option) IN t`] THEN
      EXPAND_TAC "t" THEN SIMP_TAC[ec_tors; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_TAC THEN
    EXISTS_TAC
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) R2)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CTA_EC_SUB_ADD THEN
      ASM_REWRITE_TAC[]] THEN
    EXPAND_TAC "z" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "t" THEN MATCH_MP_TAC MRB_TORS_SUB THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 MP_TAC MP_TAC) THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `x1:A`
      (X_CHOOSE_THEN `y1:A` (X_CHOOSE_THEN `j1:num` STRIP_ASSUME_TAC)))) THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `x2:A`
      (X_CHOOSE_THEN `y2:A` (X_CHOOSE_THEN `j2:num` STRIP_ASSUME_TAC)))) THEN
    TRY(FIRST_ASSUM(MP_TAC o MATCH_MP CTA_CLASS_NZ) THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) THENL
     [MATCH_MP_TAC EC_ZERO_COMPONENT_SUB THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `j1:num = j2 /\
      (ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0)) a
       IN m <=>
       ring_sub k (ring_div k (ring_sub k y2 y0) (ring_sub k x2 x0)) (a:A)
       IN m)`
    MP_TAC THENL
     [MATCH_MP_TAC CTA_CLASS_ARITH THEN EXISTS_TAC `l:num` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)] THEN
    MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o check
      (fun th -> lhs(concl th) = t))) [`R1:(A#A)option`; `R2:(A#A)option`]
    THEN
    MATCH_MP_TAC CTA_SAME_CLASS THEN
    MAP_EVERY EXISTS_TAC
     [`q:num`; `x0:A`; `y0:A`; `w:A->real`; `a:A`; `b:A`; `l:num`;
      `j2:num`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[EXP_2; LE_MULT_LCANCEL]]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime q, E_0[l] has exactly l points for every odd    *)
(* prime l <> q (with EC_ZERO_COMPONENT_TORSION_CARD_LE).                    *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_TORSION_CARD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime l /\ ~(l = 2) /\ ~(l = q)
        ==> CARD {R | R IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
         l /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R} = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(q divides l)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`]
      EC_ZERO_COMPONENT_TORSION_CARD_LE);
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`]
      EC_ZERO_COMPONENT_TORSION_CARD_GE)] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A 2-torsion point outside E_0 is antipodal: it is near the node, and if   *)
(* it were shallow, 2P would be a finite point (EC_LEVEL_ADD_BRANCH_EQ with  *)
(* P1 = P2 = P).                                                             *)
(* ------------------------------------------------------------------------- *)

let CTA_TWO_ANTIPODAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) 2 /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y))
        ==> ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
            ring_sub k x x0 IN m /\
            ring_div k (ring_pow k (ring_sub k x x0) 2)
             (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
   (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "m")
    (CONJUNCTS_THEN2 (LABEL_TAC "tors") ASSUME_TAC))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x,y)) /\
    group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6)) (SOME(x,y)) 2 = NONE`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "tors" MP_TAC THEN SIMP_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k x x0 IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] MRD_NODE) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MRE_CURVE_CARRIER) THEN
  ASM_CASES_TAC `x:A = x0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO; ARITH_EQ; ring_div;
                 RING_MUL_LZERO; RING_INV] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x x0 IN ring_carrier k /\
    ~(ring_sub k x x0 = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
     (ring_pow k (ring_sub k x x0) 2) IN (m:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
      MRE_VAL_RULES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "divv")
        (LABEL_TAC "divm")))) THEN
    REMOVE_THEN "divm" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`;
      `ring_pow k (ring_sub k x x0) 2:A`]) THEN
    REMOVE_THEN "divv" (MP_TAC o SPECL
     [`ring_pow k (ring_sub k x x0) 2:A`;
      `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`]) THEN
    SUBGOAL_THEN
     `ring_pow k (ring_sub k x x0) 2 IN ring_carrier k /\
      ~(ring_pow k (ring_sub k x x0) 2 = ring_0 (k:A ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(fun th -> DISCH_THEN SUBST1_TAC THEN MP_TAC th) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x:A`; `y:A`; `x:A`; `y:A`] EC_LEVEL_ADD_BRANCH_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_div k (ring_sub k y y0) (ring_sub k x x0) IN
      ring_carrier(k:A ring)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV; RING_SUB]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_THEN `y3:A` (MP_TAC o CONJUNCT1)))
  THEN
  MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int (k:A ring) A6)`;
                 `SOME(x:A,y:A)`] GROUP_POW_2) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* E_0[2] has a nonzero point: E[2] has two distinct nonzero points; if both *)
(* are outside E_0 they are antipodal and their sum, a nonzero 2-torsion     *)
(* point, is in E_0 (EC_ZERO_COMPONENT_ADD_ANTIPODAL).                       *)
(* ------------------------------------------------------------------------- *)

let CTA_TWO_TORSION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> ?R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                      2 /\
                ~(R = NONE) /\ ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `2`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ; GSYM ec_tors] THEN
  ABBREV_TAC
   `t = ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6) 2` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?P1 P2:(A#A)option.
      P1 IN t /\ P2 IN t /\ ~(P1 = NONE) /\ ~(P2 = NONE) /\ ~(P1 = P2)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a:(A#A)option. t SUBSET {NONE,a}` STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `?P:(A#A)option. P IN t /\ ~(P = NONE)` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `P:(A#A)option` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `P:(A#A)option`;
        EXISTS_TAC `NONE:(A#A)option`] THEN
      REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`t:(A#A)option->bool`; `{NONE:(A#A)option,a}`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (P1:(A#A)option)` THENL
   [EXISTS_TAC `P1:(A#A)option` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (P2:(A#A)option)` THENL
   [EXISTS_TAC `P2:(A#A)option` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:(A#A)option. ~(P = NONE) ==> ?x y. P = SOME(x,y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
                option_INJ; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` SUBST_ALL_TAC) o
    C MATCH_MP (ASSUME `~(P1:(A#A)option = NONE)`)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A` SUBST_ALL_TAC) o
    C MATCH_MP (ASSUME `~(P2:(A#A)option = NONE)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
    ASSUME_TAC THENL
     [STRIP_ASSUME_TAC th THEN
      ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `x1:A`; `y1:A`] CTA_TWO_ANTIPODAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `x2:A`; `y2:A`] CTA_TWO_ANTIPODAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int (k:A ring) A6)
     (SOME(x1,y1)) (SOME(x2,y2))` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `t:(A#A)option->bool`; `SOME(x1:A,y1:A)`;
                   `SOME(x2:A,y2:A)`] IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "t" THEN MATCH_MP_TAC EC_TORS_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6)
       (SOME(x2,y2)) (SOME(x2,y2)) = NONE`
    ASSUME_TAC THENL
     [UNDISCH_TAC `SOME(x2:A,y2:A) IN t` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int (k:A ring) A6)`;
                     `SOME(x2:A,y2:A)`] GROUP_POW_2) THEN
      ASM_REWRITE_TAC[IN] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ec_group(k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)`;
                   `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`; `SOME(x2:A,y2:A)`]
      GROUP_MUL_RCANCEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[]];
    MATCH_MP_TAC EC_ZERO_COMPONENT_ADD_ANTIPODAL THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `x0:A`; `y0:A`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime, E_0[l] has a nonzero point for every prime     *)
(* l (CTA_TWO_TORSION for l = 2, EC_ZERO_COMPONENT_TORSION_CARD_GE for       *)
(* odd l).                                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_TORSION_ZERO_COMPONENT_NONZERO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q l v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\ prime l
        ==> ?R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                      l /\
        ~(R = NONE) /\ ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `l = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC CTA_TWO_TORSION THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`]
    EC_ZERO_COMPONENT_TORSION_CARD_GE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `z = {R | R IN
             ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int (k:A ring) A6) l /\
             ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((z:(A#A)option->bool) SUBSET {NONE})` MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`z:(A#A)option->bool`; `{NONE:(A#A)option}`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `l <= CARD(z:(A#A)option->bool)` THEN ARITH_TAC;
    EXPAND_TAC "z" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING;
                                    NOT_IN_EMPTY] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At a multiplicative prime q, the reduction is a homomorphism on E_0 into  *)
(* the nonsingular points of the reduced nodal curve, which have no          *)
(* q-torsion in characteristic q; so a q-torsion point of E_0 reduces to O.  *)
(* ------------------------------------------------------------------------- *)

let EC_ZERO_COMPONENT_RESIDUE_TORSION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
              q /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_critical_centre; ec_centre_value]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRB_REDUCED_NODE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (subring_generated k v) (m:A->bool)) = q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R /\
    group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6)) R q = NONE`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) q` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `R:(A#A)option`; `R:(A#A)option`]
    EC_ZERO_COMPONENT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM o CONJUNCT2)) THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`;
    `ring_coset (subring_generated k v) m (x0:A)`;
    `ring_coset (subring_generated k v) m (y0:A)`; `q:num`;
    `ec_vreduce k v m (R:(A#A)option)`] EC_NODE_NO_CHAR_TORSION) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_ring (subring_generated k v) (m:A->bool)`;
      `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
      `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
      `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
      `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
      `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`]
      EC_GROUP) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `R:(A#A)option`] MRB_VREDUCE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[ec_vreduce] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Good ordinary primes: the reduction kernel and the filtrations.           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1: at a good prime the reduction is a homomorphism on all points     *)
(* (EC_ZERO_COMPONENT_GOOD and EC_ZERO_COMPONENT_REDUCTION) into the reduced *)
(* curve over the residue field, which is algebraically closed of            *)
(* characteristic p and nonsingular; its kernel is the set of points that    *)
(* are O or not integral.                                                    *)
(* ------------------------------------------------------------------------- *)

let ORA_VREDUCE_GOOD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p
        ==> field k /\
            ~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) = ring_0 k) /\
            algebraically_closed_field
             (quotient_ring (subring_generated k v) m) /\
            ring_char(quotient_ring (subring_generated k v) m) = p /\
            ~(ec_disc
               (quotient_ring (subring_generated k v) m,
                ring_of_int (quotient_ring (subring_generated k v) m) A1,
                ring_of_int (quotient_ring (subring_generated k v) m) A2,
                ring_of_int (quotient_ring (subring_generated k v) m) A3,
                ring_of_int (quotient_ring (subring_generated k v) m) A4,
                ring_of_int (quotient_ring (subring_generated k v) m) A6) =
              ring_0 (quotient_ring (subring_generated k v) m)) /\
            group_homomorphism
             (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6),
              ec_group
               (quotient_ring (subring_generated k v) m,
                ring_of_int (quotient_ring (subring_generated k v) m) A1,
                ring_of_int (quotient_ring (subring_generated k v) m) A2,
                ring_of_int (quotient_ring (subring_generated k v) m) A3,
                ring_of_int (quotient_ring (subring_generated k v) m) A4,
                ring_of_int (quotient_ring (subring_generated k v) m) A6))
             (ec_vreduce k v m) /\
            (!R. ec_curve(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) R
                 ==> (ec_vreduce k v m R = NONE <=>
                      R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))` THEN
    ASM_REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_SUBRING_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!R. ec_curve(k:A ring,ring_of_int k A1,ring_of_int k A2,
                 ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) R
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_ZERO_COMPONENT_GOOD THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> concl th = `algebraically_closed_field
                                  (kb:(A->bool) ring)`)) THEN
  ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
  MP_TAC(ISPECL [`kb:(A->bool) ring`; `ring_of_int kb A1:A->bool`;
                 `ring_of_int kb A2:A->bool`; `ring_of_int kb A3:A->bool`;
                 `ring_of_int kb A4:A->bool`; `ring_of_int kb A6:A->bool`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT; GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0;
                  INT_DIVIDES_ZERO] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `R:(A#A)option`; `R:(A#A)option`]
      EC_ZERO_COMPONENT_REDUCTION) THEN
    ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN CONJ_TAC THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `R:(A#A)option`; `R:(A#A)option`]
      EC_ZERO_COMPONENT_REDUCTION) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`R1:(A#A)option`; `R2:(A#A)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `R1:(A#A)option`; `R2:(A#A)option`]
      EC_ZERO_COMPONENT_REDUCTION) THEN
    ASM_SIMP_TAC[]]);;

(* The points with trivial reduction form a subgroup, and points with the    *)
(* same reduction differ by one of them (for any homomorphism f and kernel   *)
(* predicate P).                                                             *)

let ORA_KERNEL_SUBGROUP = prove
 (`!G H (f:A->B) C P.
        group_homomorphism(G,H) f /\ group_carrier G = C /\
        (!x. C x ==> (f x = group_id H <=> P x))
        ==> {x | C x /\ P x} subgroup_of G /\
            !x y. C x /\ C y /\ f x = f y
                  ==> P(group_mul G x (group_inv G y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `group_carrier (G:A group)`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
    [ISPEC `group_carrier (G:A group)` (GSYM IN)]) THEN
  REWRITE_TAC[ISPEC `group_carrier (G:A group)` (GSYM IN)] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{x | x IN group_carrier G /\ P x} = group_kernel(G,H) (f:A->B)`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `z:A` THEN ASM_CASES_TAC `(z:A) IN group_carrier G` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (x:A) (group_inv G y) IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->B) y IN group_carrier H` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (x:A) (group_inv G y)` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV]]);;

(* An element of the inertia group is in the decomposition group and in the  *)
(* Galois group, and is a ring homomorphism of k.                            *)

let ORA_INERTIA_FACTS = prove
 (`!(k:A ring) v m p g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_lies_over k (v,m) p /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> g IN group_carrier
                  (decomposition_group(subfield_generated k {},k)
                     I m) /\
            g IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            ring_homomorphism(k,k) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integral form: at a good prime the points that are O or not integral      *)
(* form a subgroup, and                                                      *)
(* g R - R lies in it for every inertia element g and every point R.         *)
(* ------------------------------------------------------------------------- *)

let EC_REDUCTION_KERNEL_INERTIA = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p
        ==> {R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
         R /\
        (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} subgroup_of
            ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) /\
            !g R. g IN group_carrier
                        (inertia_group (subfield_generated k {},k)
                          I
                          (subring_generated k v)
                          m) /\
                  ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   R
                  ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                   (ec_map g R)
                   (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     R)
                   IN
                      {R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6)
                       R /\
                      (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    ORA_VREDUCE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> concl th = `algebraically_closed_field
                                  (kb:(A->bool) ring)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
  MP_TAC(ISPECL [`kb:(A->bool) ring`; `ring_of_int kb A1:A->bool`;
                 `ring_of_int kb A2:A->bool`; `ring_of_int kb A3:A->bool`;
                 `ring_of_int kb A4:A->bool`; `ring_of_int kb A6:A->bool`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)`;
    `ec_group(kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
              ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)`;
    `ec_vreduce (k:A ring) v m`;
    `ec_curve(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)`;
    `\R:(A#A)option. R = NONE \/ ?x y. R = SOME(x:A,y:A) /\ ~(x IN v)`]
   ORA_KERNEL_SUBGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "diff")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `g:A->A`]
    ORA_INERTIA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) (ec_map (g:A->A) R)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `ring_of_int k A1:A`;
                   `ring_of_int k A2:A`; `ring_of_int k A3:A`;
                   `ring_of_int k A4:A`; `ring_of_int k A6:A`;
                   `R:(A#A)option`] EC_CURVE_MAP) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `g:A->A`;
                 `R:(A#A)option`] EC_VREDUCE_INERTIA_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
    MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[RING_OF_INT];
    REMOVE_THEN "diff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: a rational model whose coefficients are integral at v and         *)
(* whose discriminant is a unit there, through an integral model d^i a_i     *)
(* with d prime to p.                                                        *)
(* ------------------------------------------------------------------------- *)

(* A rational that is integral at a place over p is p-integral.              *)

let ORA_RAT_PINT_V = prove
 (`!(k:A ring) h v m p a.
        field k /\ ring_homomorphism(rational_field,k) h /\ ring_char k = 0 /\
        prime p /\ valuation_lies_over k (v,m) p /\ rational a /\ h a IN v
        ==> rat_pint p a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RATIONAL_COPRIME_FRAC o check (fun th ->
    concl th = `rational a`)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:int`; `w:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[rat_pint] THEN MAP_EVERY EXISTS_TAC [`u:int`; `w:int`] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    QGA_RATIONAL_FIELD_HOMOMORPHISM_FRAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`u:int`; `w:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(h:real->A)(real_of_int u / real_of_int w) IN v` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN `(&p:int) divides u` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_of_int k u IN (m:A->bool)` MP_TAC THENL
     [SUBGOAL_THEN
       `ring_of_int k u =
        ring_mul k (ring_of_int k w)
                   (ring_div k (ring_of_int k u) (ring_of_int (k:A ring) w))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_LMUL THEN
        ASM_REWRITE_TAC[RING_OF_INT; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
        USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`u:int`; `w:int`; `&p:int`]
    (INTEGER_RULE `!a b d:int. coprime(a,b) /\ d divides a /\ d divides b
                               ==> d divides &1`)) THEN
  ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN
  ASM_MESON_TAC[PRIME_1]);;

(* p-integral coefficients have an integral model d^i a_i with d prime to   *)
(* p (EC_INTEGRAL_MODEL with the denominators prime to p).                   *)

let ORA_PINT_INTEGRAL_MODEL = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6
        ==> ?D B1 B2 B3 B4 B6.
                ~(D = &0) /\ ~(&p divides D) /\
                ec_cov(rational_field,a1,a2,a3,a4,a6)
                 (inv(real_of_int D),&0,&0,&0) =
                (rational_field,real_of_int B1,real_of_int B2,real_of_int B3,
                 real_of_int B4,real_of_int B6)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[rat_pint; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY (fun (u,w) ->
    MAP_EVERY X_GEN_TAC [u; w] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC)
   [`p1:int`,`q1:int`; `p2:int`,`q2:int`; `p3:int`,`q3:int`;
    `p4:int`,`q4:int`; `p6:int`,`q6:int`] THEN
  SUBGOAL_THEN
   `~(q1:int = &0) /\ ~(q2:int = &0) /\ ~(q3:int = &0) /\
    ~(q4:int = &0) /\ ~(q6:int = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  ABBREV_TAC `D:int = q1 * q2 * q3 * q4 * q6` THEN
  EXISTS_TAC `D:int` THEN
  MAP_EVERY EXISTS_TAC
   [`p1 * q2 * q3 * q4 * q6:int`;
    `(p2:int) * (q1 * q3 * q4 * q6) * D`;
    `(p3:int) * (q1 * q2 * q4 * q6) * D pow 2`;
    `(p4:int) * (q1 * q2 * q3 * q6) * D pow 3`;
    `(p6:int) * (q1 * q2 * q3 * q4) * D pow 5`] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "D" THEN ASM_REWRITE_TAC[INT_ENTIRE];
    EXPAND_TAC "D" THEN ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(real_of_int q1 = &0) /\ ~(real_of_int q2 = &0) /\
    ~(real_of_int q3 = &0) /\ ~(real_of_int q4 = &0) /\
    ~(real_of_int q6 = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int D = &0)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_REWRITE_TAC[int_mul_th; REAL_ENTIRE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_field`; `real_of_int p1 / real_of_int q1`;
    `real_of_int p2 / real_of_int q2`; `real_of_int p3 / real_of_int q3`;
    `real_of_int p4 / real_of_int q4`; `real_of_int p6 / real_of_int q6`;
    `inv(real_of_int D)`] EC_COV_SCALE) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 RATIONAL_FIELD_CLAUSES)] THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT; REAL_INV_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
  REWRITE_TAC[PAIR_EQ; int_mul_th; int_pow_th] THEN
  SUBGOAL_THEN `real_of_int D = real_of_int q1 * real_of_int q2 *
                real_of_int q3 * real_of_int q4 * real_of_int q6`
  SUBST1_TAC THENL [EXPAND_TAC "D" THEN REWRITE_TAC[int_mul_th]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && type_of(rand(rand(concl th))) = `:real`))) THEN
  CONV_TAC REAL_FIELD);;

(* Dividing by the square of a unit of v keeps membership in v.             *)

let ORA_VAL_SCALE = prove
 (`!(k:A ring) v m w x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        w IN v /\ ~(w IN m) /\ x IN ring_carrier k
        ==> (ring_div k x (ring_pow k w 2) IN v <=> x IN v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      concl th = `(v:A->bool) SUBSET ring_carrier k`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (w:A) 2 IN v /\ ~(ring_pow k w 2 IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW; RING_POW_2] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A`; `w:A`]
      ZCC_VAL_PRIME) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow k (w:A) 2 = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_pow k (w:A) 2 IN m)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k w 2) (ring_div k x (ring_pow k w 2)) = x:A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_DIV_LMUL THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[IN_SUBRING_MUL];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_pow k (w:A) 2`; `ring_div k x (ring_pow k (w:A) 2)`]
      ZCC_VAL_DIV) THEN
    ASM_SIMP_TAC[RING_DIV; RING_POW]]);;

(* Transport of a kernel predicate along a group isomorphism, and of the     *)
(* property that f x - x satisfies it, for maps f, f' compatible with it.    *)

let ORA_TRANSPORT = prove
 (`!G G' (j:A->B) C C' P P'.
        group_isomorphism(G,G') j /\
        group_carrier G = C /\ group_carrier G' = C' /\
        (!x. C x ==> (P x <=> P'(j x))) /\
        {y | C' y /\ P' y} subgroup_of G'
        ==> {x | C x /\ P x} subgroup_of G /\
            !f f'. (!x. C x ==> C(f x) /\ j(f x) = f'(j x)) /\
                   (!y. C' y ==> P'(group_mul G' (f' y) (group_inv G' y)))
                   ==> !x. C x ==> P(group_mul G (f x) (group_inv G x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ISPEC `group_carrier (G:A group)` (GSYM IN);
    ISPEC `group_carrier (G':B group)` (GSYM IN)]) THEN
  REWRITE_TAC[ISPEC `group_carrier (G:A group)` (GSYM IN);
              ISPEC `group_carrier (G':B group)` (GSYM IN)] THEN
  FIRST_X_ASSUM(LABEL_TAC "P" o check (fun th -> is_forall(concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G ==> (j:A->B) x IN group_carrier G'`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{x | x IN group_carrier G /\ P x} =
      {x | x IN group_carrier G /\
           (j:A->B) x IN {y | y IN group_carrier G' /\ P' y}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
      ASM_CASES_TAC `(z:A) IN group_carrier G` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `G':B group` THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`f:A->A`; `f':B->B`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->A) x IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((f:A->A) x) (group_inv G x) IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    REMOVE_THEN "P"
     (MP_TAC o SPEC `group_mul G ((f:A->A) x) (group_inv G x)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_INV;
      MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th])]);;

(* The kernel predicate at an affine point.                                  *)

let ORA_KERNEL_PRED_SOME = prove
 (`!(x:A) (y:A) v.
        (SOME(x,y) = NONE \/ ?x' y'. SOME(x,y) = SOME(x',y') /\ ~(x' IN v)) <=>
        ~(x IN v)`,
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for a rational model whose coefficients are integral at the      *)
(* place and whose discriminant is a unit there.                             *)
(* ------------------------------------------------------------------------- *)

let EC_REDUCTION_KERNEL_INERTIA_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p v m.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ valuation_lies_over k (v,m) p /\
        h a1 IN v /\ h a2 IN v /\ h a3 IN v /\ h a4 IN v /\ h a6 IN v /\
        ring_inv k (h(ec_disc(rational_field,a1,a2,a3,a4,a6))) IN v
        ==> {R | ec_curve (k,h a1,h a2,h a3,h a4,h a6) R /\
        (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} subgroup_of
            ec_group (k,h a1,h a2,h a3,h a4,h a6) /\
            !g R. g IN group_carrier
                        (inertia_group (subfield_generated k {},k)
                          I
                          (subring_generated k v)
                          m) /\
                  ec_curve (k,h a1,h a2,h a3,h a4,h a6) R
                  ==> ec_add (k,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                        (ec_neg (k,h a1,h a2,h a3,h a4,h a6) R) IN
                      {R | ec_curve (k,h a1,h a2,h a3,h a4,h a6) R /\
                      (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN
   `rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\ rat_pint p a4 /\
    rat_pint p a6`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC ORA_RAT_PINT_V THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:real->A`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] ORA_PINT_INTEGRAL_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:int` (X_CHOOSE_THEN `B1:int`
   (X_CHOOSE_THEN `B2:int` (X_CHOOSE_THEN `B3:int` (X_CHOOSE_THEN `B4:int`
   (X_CHOOSE_THEN `B6:int` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `~(real_of_int D = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:real->A)(&0) = ring_0 k` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                 `real_of_int B1`; `real_of_int B2`; `real_of_int B3`;
                 `real_of_int B4`; `real_of_int B6`; `inv(real_of_int D)`;
                 `&0:real`; `&0:real`; `&0:real`; `1`]
    EC_COV_GALOIS_EQUIVARIANT) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                 `real_of_int B1`; `real_of_int B2`; `real_of_int B3`;
                 `real_of_int B4`; `real_of_int B6`; `inv(real_of_int D)`;
                 `&0:real`; `&0:real`; `&0:real`]
    QGB_COV_SETTING) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
              RATIONAL_FIELD_CLAUSES] THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT; REAL_INV_EQ_0] THEN
  STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "eqv"))) THEN
  ABBREV_TAC `w = (h:real->A)(inv(real_of_int D))` THEN
  SUBGOAL_THEN `ring_mul k (ring_of_int k D) (w:A) = ring_1 k` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    SUBGOAL_THEN `ring_of_int k D = (h:real->A)(real_of_int D)` SUBST1_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`real_of_int D`; `inv(real_of_int D)`] o
      MATCH_MP RING_HOMOMORPHISM_MUL o check (fun th ->
        concl th = `ring_homomorphism(rational_field,k) (h:real->A)`)) THEN
    REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[REAL_MUL_RINV] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o check (fun th ->
        concl th = `ring_homomorphism(rational_field,k) (h:real->A)`)) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int k D IN (v:A->bool) /\ ~(ring_of_int k D IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A) IN v /\ ~(w IN m)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                     `ring_of_int k D:A`; `w:A`] ZCC_VAL_DIV) THEN
      ASM_SIMP_TAC[IN_SUBRING_1];
      DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul k (ring_of_int k D) (w:A) = ring_1 k`)) THEN
      REWRITE_TAC[] THEN USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                   `a4:real`; `a6:real`; `inv(real_of_int D)`; `&0:real`;
                   `&0:real`; `&0:real`; `real_of_int B1`; `real_of_int B2`;
                   `real_of_int B3`; `real_of_int B4`; `real_of_int B6`]
      EC_COV_DISC_NZ) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                    RATIONAL_FIELD_CLAUSES; QGF_DISC_INT] THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED; RATIONAL_REAL_OF_INT; REAL_INV_EQ_0] THEN
    DISCH_TAC THEN REWRITE_TAC[int_eq; int_of_num_th] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((&p:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `~(ring_of_int k (ec_disc(integer_ring,B1,B2,B3,B4,B6)) IN (m:A->bool))`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[GSYM GXA_EC_DISC_INT_EQ] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_pair(rand(concl th)) &&
      fst(dest_pair(rand(concl th))) = `k:A ring`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                   `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                   `w:A`; `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
      EC_COV_INVARIANTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                   `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th])) THEN
    SUBGOAL_THEN
     `ec_disc(k,(h:real->A) a1,h a2,h a3,h a4,h a6) IN ring_carrier k`
    MP_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `dh = ec_disc(k,(h:real->A) a1,h a2,h a3,h a4,h a6)` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow k (w:A) 12 IN v /\ ~(ring_pow k w 12 = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `(dh:A) IN m` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `dh = ring_mul k (ring_pow k w 12) (ring_div k dh (ring_pow k w 12)):A`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_LMUL THEN
        ASM_SIMP_TAC[RING_POW];
        USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 k = ring_mul k dh (ring_inv k dh):A` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
      ASM_REWRITE_TAC[];
      USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `B1:int`; `B2:int`; `B3:int`; `B4:int`;
                 `B6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_REDUCTION_KERNEL_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inB")) THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`]
    EC_GROUP_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k B1:A`; `ring_of_int k B2:A`;
                 `ring_of_int k B3:A`; `ring_of_int k B4:A`;
                 `ring_of_int k B6:A`] EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT; GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0;
                  INT_DIVIDES_ZERO] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,(h:real->A) a1,h a2,h a3,h a4,h a6)`;
    `ec_group(k:A ring,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
              ring_of_int k B4,ring_of_int k B6)`;
    `ec_cov_point (k:A ring) (w,ring_0 k,ring_0 k,ring_0 k)`;
    `ec_curve(k:A ring,(h:real->A) a1,h a2,h a3,h a4,h a6)`;
    `ec_curve(k:A ring,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
              ring_of_int k B4,ring_of_int k B6)`;
    `\R:(A#A)option. R = NONE \/ ?x y. R = SOME(x:A,y:A) /\ ~(x IN v)`;
    `\R:(A#A)option. R = NONE \/ ?x y. R = SOME(x:A,y:A) /\ ~(x IN v)`]
   ORA_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_cov_point;
                ORA_KERNEL_PRED_SOME] THEN
    REWRITE_TAC[ec_curve] THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB_RZERO] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ORA_VAL_SCALE THEN
    EXISTS_TAC `m:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "tr")) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `g:A->A`]
    ORA_INERTIA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier(galois_group(rational_field,k) (h:real->A))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S. ec_curve(k,(h:real->A) a1,h a2,h a3,h a4,h a6) S
        ==> ec_curve(k,h a1,h a2,h a3,h a4,h a6) (ec_map (g:A->A) S)`
  ASSUME_TAC THENL
   [X_GEN_TAC `S:(A#A)option` THEN DISCH_TAC THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`h:real->A`; `g:A->A`;
      `rational_field`; `k:A ring`; t] GALOIS_GROUP_FIXES))
     [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`] THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `(h:real->A) a1`;
                   `(h:real->A) a2`; `(h:real->A) a3`; `(h:real->A) a4`;
                   `(h:real->A) a6`; `S:(A#A)option`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "tr" (MP_TAC o SPECL [`ec_map (g:A->A)`; `ec_map (g:A->A)`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `S:(A#A)option` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `S:(A#A)option` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "inB" (MP_TAC o SPECL [`g:A->A`; `S:(A#A)option`]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `R:(A#A)option`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 3: the filtration at a good ordinary prime.                          *)
(* ------------------------------------------------------------------------- *)

(* If a homomorphism maps a finite subgroup with n^2 elements onto n         *)
(* elements, its kernel there has n elements.                                *)

let ORA_KERNEL_CARD = prove
 (`!G H (f:A->B) s n.
        group_homomorphism(G,H) f /\ s subgroup_of G /\ FINITE s /\
        CARD s = n * n /\ CARD(IMAGE f s) = n
        ==> CARD {x | x IN s /\ f x = group_id H} = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `CARD(s:A->bool) = 0 * 0` THEN
    ASM_SIMP_TAC[MULT_CLAUSES; CARD_EQ_0] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [subgroup_of]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`; `H:B group`; `f:A->B`]
    CARD_GROUP_KERNEL_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[group_kernel; group_image] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; EQ_MULT_RCANCEL]);;

(* An element of a finite subgroup has order at most its size.               *)

let ORA_ORDER_CARD_LE = prove
 (`!G (z:A) s.
        s subgroup_of G /\ FINITE s /\ z IN s
        ==> group_element_order G z <= CARD s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (s:A->bool)`; `z:A`]
    GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]);;

(* The Galois group over the prime field maps E[n] into itself.              *)

let ORA_GALOIS_TORS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 g n R.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        g IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) n
        ==> ec_map g R IN
            ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `g:A->A`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a good ordinary prime p (some p-torsion point is integral), the        *)
(* p^e-torsion in the kernel of reduction has p^e points, is stable under    *)
(* the decomposition group, and inertia acts trivially modulo it.            *)
(* ------------------------------------------------------------------------- *)

let EC_ATP_FILTRATION_GOOD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p /\
        (?x y. SOME(x,y) IN
         ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
          p /\ x IN v)
        ==> FINITE {R | R IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)
         (p EXP e) /\
        (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} /\
            CARD {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6)
                            (p EXP e) /\
            (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} = p EXP e /\
            (!g R. g IN group_carrier
                         (decomposition_group (subfield_generated k {},
                                               k)
                           I
                           m) /\
                   R IN {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                           ring_of_int k A3,ring_of_int k A4,
                                           ring_of_int k A6)
                                   (p EXP e) /\
                   (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}
                   ==> ec_map g R IN
                   {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)
                              (p EXP e) /\
                   (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}) /\
            (!g R. g IN group_carrier
                         (inertia_group (subfield_generated k {},k)
                           I
                           (subring_generated k v)
                           m) /\
                   R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                         (p EXP e)
                   ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                    (ec_map g R)
                    (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                      R)
                    IN
                       {R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                          ring_of_int k A3,ring_of_int k A4,
                                          ring_of_int k A6)
                                  (p EXP e) /\
                       (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))})`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC) o
    check (is_exists o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    ORA_VREDUCE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> concl th = `algebraically_closed_field
                                  (kb:(A->bool) ring)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
  MP_TAC(ISPECL [`kb:(A->bool) ring`; `ring_of_int kb A1:A->bool`;
                 `ring_of_int kb A2:A->bool`; `ring_of_int kb A3:A->bool`;
                 `ring_of_int kb A4:A->bool`; `ring_of_int kb A6:A->bool`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p EXP e`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p EXP e`] EC_TORSION_CARD) THEN
  ASM_SIMP_TAC[RING_OF_INT; DIVIDES_ZERO; EXP_EQ_0; PRIME_IMP_NZ] THEN
  REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kb:(A->bool) ring`; `ring_of_int kb A1:A->bool`;
                 `ring_of_int kb A2:A->bool`; `ring_of_int kb A3:A->bool`;
                 `ring_of_int kb A4:A->bool`; `ring_of_int kb A6:A->bool`;
                 `e:num`] EC_TORSION_CHAR) THEN
  ASM_REWRITE_TAC[RING_OF_INT; GSYM ec_tors] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ec_vreduce (k:A ring) v m)
     (ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e)) SUBSET
    ec_tors (kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
             ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6) (p EXP e)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `R:(A#A)option` THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)`;
      `ec_group(kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
                ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)`;
      `ec_vreduce (k:A ring) v m`; `R:(A#A)option`; `p EXP e`]
     GRA_HOM_TORSION) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (ec_vreduce (k:A ring) v m)
     (ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e))) /\
    CARD(IMAGE (ec_vreduce (k:A ring) v m)
     (ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e))) <= p EXP e /\
    IMAGE (ec_vreduce (k:A ring) v m)
     (ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e)) subgroup_of
    ec_group(kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
             ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `ec_tors (kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
                 ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)
                (p EXP e)` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC
       `CARD(ec_tors (kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
                      ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)
                     (p EXP e))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC
       `ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN IMAGE (ec_vreduce (k:A ring) v m)
              (ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) (p EXP e)) /\
        group_element_order
         (ec_group(kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
                   ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)) z =
        p EXP e`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `e = (0:num)` THENL
     [EXISTS_TAC `NONE:((A->bool)#(A->bool))option` THEN
      ASM_REWRITE_TAC[EXP] THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `NONE:(A#A)option` THEN
        REWRITE_TAC[ec_vreduce; ec_tors; IN_ELIM_THM; ec_curve] THEN
        MATCH_MP_TAC GROUP_POW_1 THEN ASM_REWRITE_TAC[IN; ec_curve];
        MP_TAC(ISPEC
         `ec_group(kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
                   ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)`
         GROUP_ELEMENT_ORDER_ID) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?d. e = d + (1:num)` (X_CHOOSE_THEN `d:num` SUBST_ALL_TAC)
    THENL
     [EXISTS_TAC `e - (1:num)` THEN UNDISCH_TAC `~(e = (0:num))` THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_curve(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (SOME(x0,y0)) /\
      group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) (SOME(x0,y0)) p = NONE`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `SOME(x0:A,y0) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) p` THEN
      REWRITE_TAC[ec_tors; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p EXP d`; `SOME(x0:A,y0:A)`]
      EC_MUL_SURJECTIVE) THEN
    ASM_SIMP_TAC[RING_OF_INT; EXP_EQ_0; PRIME_IMP_NZ] THEN
    DISCH_THEN(X_CHOOSE_THEN `Y:(A#A)option` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `group_pow (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) Y (p EXP (d + 1)) = NONE`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXP_ADD; EXP_1] THEN
      MP_TAC(ISPECL
       [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)`;
        `Y:(A#A)option`; `p EXP d`; `p:num`] GROUP_POW_MUL) THEN
      ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
    EXISTS_TAC `ec_vreduce (k:A ring) v m Y` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `Y:(A#A)option` THEN
      ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC FRE_ORDER_PRIMEPOW THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`Y:(A#A)option`; `p EXP d`] th) THEN
      MP_TAC(SPECL [`Y:(A#A)option`; `p EXP (d + 1)`] th)) THEN
    ASM_REWRITE_TAC[IN] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[CONJUNCT1 ec_vreduce] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `Y:(A#A)option`) THEN
      ASM_REWRITE_TAC[IN];
      FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x0:A,y0:A)` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ec_vreduce (k:A ring) v m`)) (concl th))) THEN
      ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (ec_vreduce (k:A ring) v m)
     (ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e))) = p EXP e`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`ec_group(kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
                ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)`;
      `z:((A->bool)#(A->bool))option`;
      `IMAGE (ec_vreduce (k:A ring) v m)
        (ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (p EXP e))`]
     ORA_ORDER_CARD_LE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)`;
    `ec_group(kb:(A->bool) ring,ring_of_int kb A1,ring_of_int kb A2,
              ring_of_int kb A3,ring_of_int kb A4,ring_of_int kb A6)`;
    `ec_vreduce (k:A ring) v m`;
    `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (p EXP e)`;
    `p EXP e`] ORA_KERNEL_CARD) THEN
  ASM_REWRITE_TAC[GSYM EXP_2] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    TRANS_TAC EQ_TRANS
     `CARD {x | x IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) (p EXP e) /\
                ec_vreduce (k:A ring) v m x = NONE}` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN
    ASM_CASES_TAC
     `(R:(A#A)option) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ec_vreduce (k:A ring) v m`)) (concl th))) THEN
    UNDISCH_TAC
     `(R:(A#A)option) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [valuation_lies_over]) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
      ZCA_DECOMPOSITION_V) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> b ==> a /\ c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ORA_GALOIS_TORS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ec_map; option_DISTINCT] THEN
    MAP_EVERY EXISTS_TAC [`(g:A->A) x`; `(g:A->A) y`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `R:(A#A)option`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `g:A->A`]
      ORA_INERTIA_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_curve(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) R`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(R:(A#A)option) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (p EXP e)` THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
      EC_REDUCTION_KERNEL_INERTIA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:A->A`; `R:(A#A)option`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `a ==> b /\ c ==> a /\ c`) THEN
    MP_TAC(ISPECL
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)`;
      `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (p EXP e)`;
      `ec_map (g:A->A) R`;
      `group_inv (ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)) R`] IN_SUBGROUP_MUL) THEN
    ASM_SIMP_TAC[IN_SUBGROUP_INV; ORA_GALOIS_TORS]]);;

(* ------------------------------------------------------------------------- *)
(* The good-ordinary case: a proper subgroup L of E[p] with g R - R in L     *)
(* for every inertia element g at p.                                         *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_ORDINARY_LINE_GOOD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p /\
        (?x y. SOME(x,y) IN
         ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
          p /\ x IN v)
        ==> ?L. L subgroup_of ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) /\
                L SUBSET ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                 p /\
                ~(L = ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                       p) /\
                !g R. g IN group_carrier
                            (inertia_group (subfield_generated k {},k)
                              I
                              (subring_generated k v)
                              m) /\
                      R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6)
                            p
                      ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                       (ec_map g R)
                       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                         R) IN L`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `1` o MATCH_MP EC_ATP_FILTRATION_GOOD) THEN
  REWRITE_TAC[EXP_1] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    ORA_VREDUCE_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`]
    EC_REDUCTION_KERNEL_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_CARD) THEN
  ASM_SIMP_TAC[RING_OF_INT; DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
  EXISTS_TAC
   `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int (k:A ring) A6) p /\
         (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{R | R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int (k:A ring) A6) p /\
           (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))} =
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p INTER
      {R | ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) R /\
           (R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v))}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      X_GEN_TAC `R:(A#A)option` THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
      CONV_TAC TAUT;
      MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    DISCH_THEN(MP_TAC o AP_TERM `CARD:((A#A)option->bool)->num`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(p = (0:num)) /\ ~(p = (1:num))` MP_TAC THENL
     [ASM_SMT_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
    REWRITE_TAC[EXP_2] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `(p:num) = p * p <=> p * 1 = p * p`] THEN
    REWRITE_TAC[EQ_MULT_LCANCEL] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Velu quotient of a nodal cubic.                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Geometric sums of an M+1-th root of unity other than 1.                   *)
(* ------------------------------------------------------------------------- *)

let NDV_GEOM = prove
 (`!f (x:A) M.
        field f /\ x IN ring_carrier f /\
        ring_pow f x (M + 1) = ring_1 f /\ ~(x = ring_1 f)
        ==> ring_sum f (0..M) (\k. ring_pow f x k) = ring_0 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `x:A`; `M:num`] RING_GEOM_SERIES) THEN
  ASM_SIMP_TAC[ADD1; RING_SUB_REFL; RING_1; FIELD_MUL_EQ_0; RING_SUB;
               RING_SUM; RING_SUB_EQ_0]);;

let NDV_GEOM1 = prove
 (`!f (x:A) M.
        field f /\ x IN ring_carrier f /\
        ring_pow f x (M + 1) = ring_1 f /\ ~(x = ring_1 f)
        ==> ring_sum f (1..M) (\k. ring_pow f x k) = ring_neg f (ring_1 f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NDV_GEOM) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_SUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN
  ASM_SIMP_TAC[RING_POW; ring_pow] THEN
  SUBGOAL_THEN
   `ring_sum f (1..M) (\k. ring_pow f (x:A) k) IN ring_carrier f`
  MP_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_sum f (1..M) (\k. ring_pow f (x:A) k)`,`s:A`) THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Summation by parts against the powers of a root of unity v:               *)
(* (1 - v) F_h(v) = h(0) - h(M+1) + v F_{Delta h}(v), where                  *)
(* F_h(v) = sum_{k=0}^M h(k) v^k and v^(M+1) = 1.                            *)
(* ------------------------------------------------------------------------- *)

let NDV_SHIFT = prove
 (`!f (v:A) (h:num->A) M.
        v IN ring_carrier f /\ (!k. h k IN ring_carrier f) /\
        ring_pow f v (M + 1) = ring_1 f
        ==> ring_mul f (ring_sub f (ring_1 f) v)
              (ring_sum f (0..M) (\k. ring_mul f (h k) (ring_pow f v k))) =
            ring_add f (ring_sub f (h 0) (h(M + 1)))
              (ring_mul f v
                (ring_sum f (0..M)
                  (\k. ring_mul f (ring_sub f (h(k + 1)) (h k))
                                  (ring_pow f v k))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `\k. ring_mul f ((h:num->A) k) (ring_pow f v k)`;
                 `0`; `M:num`] RING_SUM_DIFFS_ALT) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; LE_0] THEN
  SUBGOAL_THEN
   `ring_sum f (0..M)
     (\k. ring_sub f (ring_mul f (h(k + 1)) (ring_pow f v (k + 1)))
                     (ring_mul f (h k) (ring_pow f v k))) =
    ring_sub f
     (ring_mul f v
       (ring_sum f (0..M)
         (\k. ring_mul f (ring_sub f (h(k + 1)) (h k)) (ring_pow f v k))))
     (ring_mul f (ring_sub f (ring_1 f) v)
       (ring_sum f (0..M) (\k. ring_mul f ((h:num->A) k) (ring_pow f v k))))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum f (0..M)
       (\k. ring_sub f
             (ring_mul f v
               (ring_mul f (ring_sub f (h(k + 1)) (h k)) (ring_pow f v k)))
             (ring_mul f (ring_sub f (ring_1 f) v)
               (ring_mul f ((h:num->A) k) (ring_pow f v k))))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL; RING_POW];
        DISCH_THEN SUBST1_TAC] THEN
      BINOP_TAC THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; RING_SUB; RING_1; RING_MUL; RING_POW]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM ADD1; ring_pow] THEN
    SUBGOAL_THEN `ring_pow f (v:A) k IN ring_carrier f` MP_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:num->A) k IN ring_carrier f /\ h(SUC k) IN ring_carrier f`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(v:A) IN ring_carrier f` THEN
    SPEC_TAC(`ring_pow f (v:A) k`,`p:A`) THEN
    SPEC_TAC(`(h:num->A) k`,`a:A`) THEN
    SPEC_TAC(`(h:num->A) (SUC k)`,`b:A`) THEN
    SPEC_TAC(`v:A`,`v:A`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_pow; RING_MUL_RID] THEN
  SUBGOAL_THEN
   `ring_sum f (0..M)
     (\k. ring_mul f (ring_sub f (h(k + 1)) (h k)) (ring_pow f v k))
    IN ring_carrier f /\
    ring_sum f (0..M) (\k. ring_mul f ((h:num->A) k) (ring_pow f v k))
    IN ring_carrier f /\
    h 0 IN ring_carrier f /\ h(M + 1) IN ring_carrier f`
  MP_TAC THENL [ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  UNDISCH_TAC `(v:A) IN ring_carrier f` THEN
  SPEC_TAC(`ring_sum f (0..M)
     (\k. ring_mul f (ring_sub f ((h:num->A)(k + 1)) (h k))
                     (ring_pow f v k))`,
           `s1:A`) THEN
  SPEC_TAC(`ring_sum f (0..M) (\k. ring_mul f ((h:num->A) k)
                                               (ring_pow f v k))`,
           `s0:A`) THEN
  SPEC_TAC(`(h:num->A) 0`,`a:A`) THEN
  SPEC_TAC(`(h:num->A) (M + 1)`,`b:A`) THEN
  SPEC_TAC(`v:A`,`v:A`) THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

(* The same with w = 1 / (1 - v) and an explicit difference sequence h'.     *)

let NDV_SHIFT_W = prove
 (`!f (v:A) w (h:num->A) h' M.
        v IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f w (ring_sub f (ring_1 f) v) = ring_1 f /\
        ring_pow f v (M + 1) = ring_1 f /\
        (!k. h k IN ring_carrier f) /\
        (!k. ring_sub f (h(k + 1)) (h k) = h' k)
        ==> ring_sum f (0..M) (\k. ring_mul f (h k) (ring_pow f v k)) =
            ring_add f (ring_mul f w (ring_sub f (h 0) (h(M + 1))))
              (ring_mul f (ring_sub f w (ring_1 f))
                (ring_sum f (0..M) (\k. ring_mul f (h' k) (ring_pow f v k))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `v:A`; `h:num->A`; `M:num`] NDV_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum f (0..M) (\k. ring_mul f ((h':num->A) k) (ring_pow f v k))
    IN ring_carrier f /\
    ring_sum f (0..M) (\k. ring_mul f ((h:num->A) k) (ring_pow f v k))
    IN ring_carrier f /\
    h 0 IN ring_carrier f /\ h(M + 1) IN ring_carrier f`
  MP_TAC THENL [ASM_REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  UNDISCH_TAC `ring_mul f w (ring_sub f (ring_1 f) v) = ring_1 (f:A ring)` THEN
  UNDISCH_TAC `(v:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(w:A) IN ring_carrier f` THEN
  SPEC_TAC(`ring_sum f (0..M) (\k. ring_mul f ((h':num->A) k)
                                               (ring_pow f v k))`,
           `s1:A`) THEN
  SPEC_TAC(`ring_sum f (0..M) (\k. ring_mul f ((h:num->A) k)
                                               (ring_pow f v k))`,
           `s0:A`) THEN
  SPEC_TAC(`(h:num->A) 0`,`a:A`) THEN
  SPEC_TAC(`(h:num->A) (M + 1)`,`b:A`) THEN
  SPEC_TAC(`v:A`,`v:A`) THEN SPEC_TAC(`w:A`,`w:A`) THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

(* A constant sequence sums to zero against a root of unity other than 1.    *)

let NDV_SHIFT_CONST = prove
 (`!f (v:A) a M.
        field f /\ v IN ring_carrier f /\ a IN ring_carrier f /\
        ring_pow f v (M + 1) = ring_1 f /\ ~(v = ring_1 f)
        ==> ring_sum f (0..M) (\k. ring_mul f a (ring_pow f v k)) =
            ring_0 f`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; RING_POW; FINITE_NUMSEG] THEN
  MP_TAC(ISPECL [`f:A ring`; `v:A`; `M:num`] NDV_GEOM) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the generated difference chains and antidifferences.          *)
(* ------------------------------------------------------------------------- *)

let NDV_OFNUM_RING_TAC =
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1;
              RING_OF_NUM_0] THEN
  ZCC_PURE_RING_TAC;;

let NDV_CHAIN_ANTS_TAC =
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THENL
   [RING_CARRIER_TAC; NDV_OFNUM_RING_TAC];;

let NDV_CHAIN_FINISH_TAC =
  REPEAT(DISCH_THEN SUBST1_TAC) THEN NDV_OFNUM_RING_TAC;;

(* ------------------------------------------------------------------------- *)
(* Generated with sympy. With c(k) = k (N - k),                              *)
(* d = c^2 + 2c, e = c^3 + (2n^2 + 2n + 8) c^2 + 12 c (N = 2n + 1) and       *)
(* F_h(v) = sum_{k=0}^{2n} h(k) v^k: for v^N = 1, v <> 1 and                 *)
(* w = 1 / (1 - v), so that xi = v / (1 - v)^2 = w (w - 1), the difference   *)
(* chains give F_c = 2N xi, F_d = -24N xi^2 and F_e = 720N xi^3.             *)
(* ------------------------------------------------------------------------- *)

let NDV_REP_C = prove
 (`!f v w:A n.
        field f /\ v IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f w (ring_sub f (ring_1 f) v) = ring_1 f /\
        ring_pow f v (2 * n + 1) = ring_1 f /\ ~(v = ring_1 f)
        ==> ring_sum f (0..2 * n)
             (\k. ring_mul f
                   (ring_mul f (ring_of_num f k)
                     (ring_sub f (ring_of_num f (2 * n + 1))
                       (ring_of_num f k)))
                   (ring_pow f v k)) =
            ring_mul f
             (ring_mul f (ring_of_num f 2) (ring_of_num f (2 * n + 1)))
             (ring_pow f (ring_mul f w (ring_sub f w (ring_1 f))) 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_mul (f:A ring) (ring_of_num f k)
       (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))`;
    `\k:num.
      ring_sub (f:A ring) (ring_mul f (ring_of_num f 2) (ring_of_num f n))
       (ring_mul f (ring_of_num f 2) (ring_of_num f k))`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_sub (f:A ring) (ring_mul f (ring_of_num f 2) (ring_of_num f n))
       (ring_mul f (ring_of_num f 2) (ring_of_num f k))`;
    `\k:num. ring_neg (f:A ring) (ring_of_num f 2)`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `v:A`; `ring_neg (f:A ring) (ring_of_num f 2)`; `2 * n`]
    NDV_SHIFT_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  NDV_CHAIN_FINISH_TAC);;

let NDV_REP_D = prove
 (`!f v w:A n.
        field f /\ v IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f w (ring_sub f (ring_1 f) v) = ring_1 f /\
        ring_pow f v (2 * n + 1) = ring_1 f /\ ~(v = ring_1 f)
        ==> ring_sum f (0..2 * n)
             (\k. ring_mul f
                   (ring_add f
                     (ring_pow f
                       (ring_mul f (ring_of_num f k)
                         (ring_sub f (ring_of_num f (2 * n + 1))
                           (ring_of_num f k)))
                       2)
                     (ring_mul f (ring_of_num f 2)
                       (ring_mul f (ring_of_num f k)
                         (ring_sub f (ring_of_num f (2 * n + 1))
                           (ring_of_num f k)))))
                   (ring_pow f v k)) =
            ring_mul f
             (ring_neg f
               (ring_mul f (ring_of_num f 24) (ring_of_num f (2 * n + 1))))
             (ring_pow f (ring_mul f w (ring_sub f w (ring_1 f))) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_add (f:A ring)
       (ring_pow f
         (ring_mul f (ring_of_num f k)
           (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))
         2)
       (ring_mul f (ring_of_num f 2)
         (ring_mul f (ring_of_num f k)
           (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))))`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 4) (ring_pow f (ring_of_num f k) 3))
           (ring_mul f (ring_of_num f 8)
             (ring_mul f (ring_of_num f k) (ring_pow f (ring_of_num f n) 2))))
         (ring_add f
           (ring_mul f (ring_of_num f 4) (ring_pow f (ring_of_num f n) 2))
           (ring_mul f (ring_of_num f 4) (ring_of_num f n))))
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 12)
             (ring_mul f (ring_pow f (ring_of_num f k) 2) (ring_of_num f n)))
           (ring_mul f (ring_of_num f 4)
             (ring_mul f (ring_of_num f k) (ring_of_num f n))))
         (ring_mul f (ring_of_num f 4) (ring_of_num f k)))`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 4) (ring_pow f (ring_of_num f k) 3))
           (ring_mul f (ring_of_num f 8)
             (ring_mul f (ring_of_num f k) (ring_pow f (ring_of_num f n) 2))))
         (ring_add f
           (ring_mul f (ring_of_num f 4) (ring_pow f (ring_of_num f n) 2))
           (ring_mul f (ring_of_num f 4) (ring_of_num f n))))
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 12)
             (ring_mul f (ring_pow f (ring_of_num f k) 2) (ring_of_num f n)))
           (ring_mul f (ring_of_num f 4)
             (ring_mul f (ring_of_num f k) (ring_of_num f n))))
         (ring_mul f (ring_of_num f 4) (ring_of_num f k)))`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 12) (ring_pow f (ring_of_num f k) 2))
           (ring_mul f (ring_of_num f 12) (ring_of_num f k)))
         (ring_mul f (ring_of_num f 8) (ring_pow f (ring_of_num f n) 2)))
       (ring_add f
         (ring_mul f (ring_of_num f 24)
           (ring_mul f (ring_of_num f k) (ring_of_num f n)))
         (ring_mul f (ring_of_num f 16) (ring_of_num f n)))`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 12) (ring_pow f (ring_of_num f k) 2))
           (ring_mul f (ring_of_num f 12) (ring_of_num f k)))
         (ring_mul f (ring_of_num f 8) (ring_pow f (ring_of_num f n) 2)))
       (ring_add f
         (ring_mul f (ring_of_num f 24)
           (ring_mul f (ring_of_num f k) (ring_of_num f n)))
         (ring_mul f (ring_of_num f 16) (ring_of_num f n)))`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f (ring_mul f (ring_of_num f 24) (ring_of_num f k))
         (ring_of_num f 24))
       (ring_mul f (ring_of_num f 24) (ring_of_num f n))`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f (ring_mul f (ring_of_num f 24) (ring_of_num f k))
         (ring_of_num f 24))
       (ring_mul f (ring_of_num f 24) (ring_of_num f n))`;
    `\k:num. ring_of_num (f:A ring) 24`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `v:A`; `ring_of_num (f:A ring) 24`; `2 * n`]
    NDV_SHIFT_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  NDV_CHAIN_FINISH_TAC);;

let NDV_REP_E = prove
 (`!f v w:A n.
        field f /\ v IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f w (ring_sub f (ring_1 f) v) = ring_1 f /\
        ring_pow f v (2 * n + 1) = ring_1 f /\ ~(v = ring_1 f)
        ==> ring_sum f (0..2 * n)
             (\k. ring_mul f
                   (ring_add f
                     (ring_pow f
                       (ring_mul f (ring_of_num f k)
                         (ring_sub f (ring_of_num f (2 * n + 1))
                           (ring_of_num f k)))
                       3)
                     (ring_add f
                       (ring_mul f
                         (ring_add f
                           (ring_mul f (ring_of_num f 2)
                             (ring_pow f (ring_of_num f n) 2))
                           (ring_add f
                             (ring_mul f (ring_of_num f 2) (ring_of_num f n))
                             (ring_of_num f 8)))
                         (ring_pow f
                           (ring_mul f (ring_of_num f k)
                             (ring_sub f (ring_of_num f (2 * n + 1))
                               (ring_of_num f k)))
                           2))
                       (ring_mul f (ring_of_num f 12)
                         (ring_mul f (ring_of_num f k)
                           (ring_sub f (ring_of_num f (2 * n + 1))
                             (ring_of_num f k))))))
                   (ring_pow f v k)) =
            ring_mul f
             (ring_mul f (ring_of_num f 720) (ring_of_num f (2 * n + 1)))
             (ring_pow f (ring_mul f w (ring_sub f w (ring_1 f))) 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_add (f:A ring)
       (ring_pow f
         (ring_mul f (ring_of_num f k)
           (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))
         3)
       (ring_add f
         (ring_mul f
           (ring_add f
             (ring_mul f (ring_of_num f 2) (ring_pow f (ring_of_num f n) 2))
             (ring_add f (ring_mul f (ring_of_num f 2) (ring_of_num f n))
               (ring_of_num f 8)))
           (ring_pow f
             (ring_mul f (ring_of_num f k)
               (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))
             2))
         (ring_mul f (ring_of_num f 12)
           (ring_mul f (ring_of_num f k)
             (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))))`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 30)
                 (ring_mul f (ring_pow f (ring_of_num f k) 4)
                   (ring_of_num f n)))
               (ring_mul f (ring_of_num f 20)
                 (ring_mul f (ring_pow f (ring_of_num f k) 3)
                   (ring_of_num f n))))
             (ring_mul f (ring_of_num f 30) (ring_pow f (ring_of_num f k) 3)))
           (ring_add f
             (ring_mul f (ring_of_num f 16)
               (ring_mul f (ring_of_num f k) (ring_pow f (ring_of_num f n) 4)))
             (ring_mul f (ring_of_num f 32)
               (ring_mul f (ring_of_num f k)
                 (ring_pow f (ring_of_num f n) 3)))))
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 44)
                 (ring_mul f (ring_of_num f k)
                   (ring_pow f (ring_of_num f n) 2)))
               (ring_mul f (ring_of_num f 8) (ring_pow f (ring_of_num f n) 4)))
             (ring_mul f (ring_of_num f 16) (ring_pow f (ring_of_num f n) 3)))
           (ring_add f
             (ring_mul f (ring_of_num f 32) (ring_pow f (ring_of_num f n) 2))
             (ring_mul f (ring_of_num f 24) (ring_of_num f n)))))
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 6) (ring_pow f (ring_of_num f k) 5))
             (ring_mul f (ring_of_num f 40)
               (ring_mul f (ring_pow f (ring_of_num f k) 3)
                 (ring_pow f (ring_of_num f n) 2))))
           (ring_mul f (ring_of_num f 60)
             (ring_mul f (ring_pow f (ring_of_num f k) 2)
               (ring_pow f (ring_of_num f n) 2))))
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 90)
               (ring_mul f (ring_pow f (ring_of_num f k) 2) (ring_of_num f n)))
             (ring_mul f (ring_of_num f 32)
               (ring_mul f (ring_of_num f k) (ring_of_num f n))))
           (ring_mul f (ring_of_num f 24) (ring_of_num f k))))`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 30)
                 (ring_mul f (ring_pow f (ring_of_num f k) 4)
                   (ring_of_num f n)))
               (ring_mul f (ring_of_num f 20)
                 (ring_mul f (ring_pow f (ring_of_num f k) 3)
                   (ring_of_num f n))))
             (ring_mul f (ring_of_num f 30) (ring_pow f (ring_of_num f k) 3)))
           (ring_add f
             (ring_mul f (ring_of_num f 16)
               (ring_mul f (ring_of_num f k) (ring_pow f (ring_of_num f n) 4)))
             (ring_mul f (ring_of_num f 32)
               (ring_mul f (ring_of_num f k)
                 (ring_pow f (ring_of_num f n) 3)))))
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 44)
                 (ring_mul f (ring_of_num f k)
                   (ring_pow f (ring_of_num f n) 2)))
               (ring_mul f (ring_of_num f 8) (ring_pow f (ring_of_num f n) 4)))
             (ring_mul f (ring_of_num f 16) (ring_pow f (ring_of_num f n) 3)))
           (ring_add f
             (ring_mul f (ring_of_num f 32) (ring_pow f (ring_of_num f n) 2))
             (ring_mul f (ring_of_num f 24) (ring_of_num f n)))))
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 6) (ring_pow f (ring_of_num f k) 5))
             (ring_mul f (ring_of_num f 40)
               (ring_mul f (ring_pow f (ring_of_num f k) 3)
                 (ring_pow f (ring_of_num f n) 2))))
           (ring_mul f (ring_of_num f 60)
             (ring_mul f (ring_pow f (ring_of_num f k) 2)
               (ring_pow f (ring_of_num f n) 2))))
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 90)
               (ring_mul f (ring_pow f (ring_of_num f k) 2) (ring_of_num f n)))
             (ring_mul f (ring_of_num f 32)
               (ring_mul f (ring_of_num f k) (ring_of_num f n))))
           (ring_mul f (ring_of_num f 24) (ring_of_num f k))))`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 120)
               (ring_mul f (ring_pow f (ring_of_num f k) 3) (ring_of_num f n)))
             (ring_mul f (ring_of_num f 240)
               (ring_mul f (ring_pow f (ring_of_num f k) 2)
                 (ring_of_num f n))))
           (ring_mul f (ring_of_num f 30) (ring_pow f (ring_of_num f k) 2)))
         (ring_add f
           (ring_add f (ring_mul f (ring_of_num f 60) (ring_of_num f k))
             (ring_mul f (ring_of_num f 16) (ring_pow f (ring_of_num f n) 4)))
           (ring_mul f (ring_of_num f 32) (ring_pow f (ring_of_num f n) 3))))
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 30) (ring_pow f (ring_of_num f k) 4))
             (ring_mul f (ring_of_num f 60) (ring_pow f (ring_of_num f k) 3)))
           (ring_mul f (ring_of_num f 120)
             (ring_mul f (ring_pow f (ring_of_num f k) 2)
               (ring_pow f (ring_of_num f n) 2))))
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 240)
               (ring_mul f (ring_of_num f k) (ring_pow f (ring_of_num f n) 2)))
             (ring_mul f (ring_of_num f 56) (ring_pow f (ring_of_num f n) 2)))
           (ring_mul f (ring_of_num f 72) (ring_of_num f n))))`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 120)
               (ring_mul f (ring_pow f (ring_of_num f k) 3) (ring_of_num f n)))
             (ring_mul f (ring_of_num f 240)
               (ring_mul f (ring_pow f (ring_of_num f k) 2)
                 (ring_of_num f n))))
           (ring_mul f (ring_of_num f 30) (ring_pow f (ring_of_num f k) 2)))
         (ring_add f
           (ring_add f (ring_mul f (ring_of_num f 60) (ring_of_num f k))
             (ring_mul f (ring_of_num f 16) (ring_pow f (ring_of_num f n) 4)))
           (ring_mul f (ring_of_num f 32) (ring_pow f (ring_of_num f n) 3))))
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 30) (ring_pow f (ring_of_num f k) 4))
             (ring_mul f (ring_of_num f 60) (ring_pow f (ring_of_num f k) 3)))
           (ring_mul f (ring_of_num f 120)
             (ring_mul f (ring_pow f (ring_of_num f k) 2)
               (ring_pow f (ring_of_num f n) 2))))
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 240)
               (ring_mul f (ring_of_num f k) (ring_pow f (ring_of_num f n) 2)))
             (ring_mul f (ring_of_num f 56) (ring_pow f (ring_of_num f n) 2)))
           (ring_mul f (ring_of_num f 72) (ring_of_num f n))))`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 360)
             (ring_mul f (ring_pow f (ring_of_num f k) 2) (ring_of_num f n)))
           (ring_mul f (ring_of_num f 840)
             (ring_mul f (ring_of_num f k) (ring_of_num f n))))
         (ring_mul f (ring_of_num f 360) (ring_of_num f n)))
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 120) (ring_pow f (ring_of_num f k) 3))
             (ring_mul f (ring_of_num f 360) (ring_pow f (ring_of_num f k) 2)))
           (ring_mul f (ring_of_num f 240)
             (ring_mul f (ring_of_num f k) (ring_pow f (ring_of_num f n) 2))))
         (ring_add f (ring_mul f (ring_of_num f 240) (ring_of_num f k))
           (ring_mul f (ring_of_num f 360)
             (ring_pow f (ring_of_num f n) 2))))`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 360)
             (ring_mul f (ring_pow f (ring_of_num f k) 2) (ring_of_num f n)))
           (ring_mul f (ring_of_num f 840)
             (ring_mul f (ring_of_num f k) (ring_of_num f n))))
         (ring_mul f (ring_of_num f 360) (ring_of_num f n)))
       (ring_add f
         (ring_add f
           (ring_add f
             (ring_mul f (ring_of_num f 120) (ring_pow f (ring_of_num f k) 3))
             (ring_mul f (ring_of_num f 360) (ring_pow f (ring_of_num f k) 2)))
           (ring_mul f (ring_of_num f 240)
             (ring_mul f (ring_of_num f k) (ring_pow f (ring_of_num f n) 2))))
         (ring_add f (ring_mul f (ring_of_num f 240) (ring_of_num f k))
           (ring_mul f (ring_of_num f 360)
             (ring_pow f (ring_of_num f n) 2))))`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_mul f (ring_of_num f 720)
           (ring_mul f (ring_of_num f k) (ring_of_num f n)))
         (ring_mul f (ring_of_num f 1200) (ring_of_num f n)))
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 360) (ring_pow f (ring_of_num f k) 2))
           (ring_mul f (ring_of_num f 1080) (ring_of_num f k)))
         (ring_add f
           (ring_mul f (ring_of_num f 240) (ring_pow f (ring_of_num f n) 2))
           (ring_of_num f 720)))`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_sub (f:A ring)
       (ring_add f
         (ring_mul f (ring_of_num f 720)
           (ring_mul f (ring_of_num f k) (ring_of_num f n)))
         (ring_mul f (ring_of_num f 1200) (ring_of_num f n)))
       (ring_add f
         (ring_add f
           (ring_mul f (ring_of_num f 360) (ring_pow f (ring_of_num f k) 2))
           (ring_mul f (ring_of_num f 1080) (ring_of_num f k)))
         (ring_add f
           (ring_mul f (ring_of_num f 240) (ring_pow f (ring_of_num f n) 2))
           (ring_of_num f 720)))`;
    `\k:num.
      ring_sub (f:A ring) (ring_mul f (ring_of_num f 720) (ring_of_num f n))
       (ring_add f (ring_mul f (ring_of_num f 720) (ring_of_num f k))
         (ring_of_num f 1440))`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `v:A`; `w:A`;
    `\k:num.
      ring_sub (f:A ring) (ring_mul f (ring_of_num f 720) (ring_of_num f n))
       (ring_add f (ring_mul f (ring_of_num f 720) (ring_of_num f k))
         (ring_of_num f 1440))`;
    `\k:num. ring_neg (f:A ring) (ring_of_num f 720)`;
    `2 * n`] NDV_SHIFT_W)) THEN
  ANTS_TAC THENL [NDV_CHAIN_ANTS_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `v:A`; `ring_neg (f:A ring) (ring_of_num f 720)`; `2 * n`]
    NDV_SHIFT_CONST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  NDV_CHAIN_FINISH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sums 3 sum c, 15 sum d and 21 sum e over k = 0..2n, by                *)
(* antidifferences (RING_SUM_DIFFS_ALT).                                     *)
(* ------------------------------------------------------------------------- *)

let NDV_SUM_C = prove
 (`!f:A ring n.
        ring_mul f (ring_of_num f 3)
         (ring_sum f (0..2 * n)
           (\k. ring_mul f (ring_of_num f k)
                 (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))) =
        ring_mul f (ring_of_num f (2 * n + 1))
         (ring_mul f (ring_of_num f 2)
           (ring_mul f (ring_of_num f n)
             (ring_add f (ring_of_num f n) (ring_1 f))))`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (f:A ring) (0..2 * n)
     (\k. ring_sub f
       (ring_sub f
         (ring_add f
           (ring_mul f (ring_of_num f 3)
             (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 2)
               (ring_of_num f n)))
           (ring_mul f (ring_of_num f 3)
             (ring_pow f (ring_of_num f (k + 1)) 2)))
         (ring_add f
           (ring_add f (ring_pow f (ring_of_num f (k + 1)) 3)
             (ring_mul f (ring_of_num f 3)
               (ring_mul f (ring_of_num f (k + 1)) (ring_of_num f n))))
           (ring_mul f (ring_of_num f 2) (ring_of_num f (k + 1)))))
       (ring_sub f
         (ring_add f
           (ring_mul f (ring_of_num f 3)
             (ring_mul f (ring_pow f (ring_of_num f k) 2) (ring_of_num f n)))
           (ring_mul f (ring_of_num f 3) (ring_pow f (ring_of_num f k) 2)))
         (ring_add f
           (ring_add f (ring_pow f (ring_of_num f k) 3)
             (ring_mul f (ring_of_num f 3)
               (ring_mul f (ring_of_num f k) (ring_of_num f n))))
           (ring_mul f (ring_of_num f 2) (ring_of_num f k)))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum (f:A ring) (0..2 * n)
       (\k. ring_mul f (ring_of_num f 3)
         (ring_mul f (ring_of_num f k)
           (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      REWRITE_TAC[FINITE_NUMSEG; RING_OF_NUM] THEN
      REPEAT STRIP_TAC THEN RING_CARRIER_TAC;
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      DISCH_TAC THEN BETA_TAC THEN NDV_OFNUM_RING_TAC];
    MP_TAC(BETA_RULE(ISPECL
     [`f:A ring`;
      `\k.
        ring_sub (f:A ring)
         (ring_add f
           (ring_mul f (ring_of_num f 3)
             (ring_mul f (ring_pow f (ring_of_num f k) 2) (ring_of_num f n)))
           (ring_mul f (ring_of_num f 3) (ring_pow f (ring_of_num f k) 2)))
         (ring_add f
           (ring_add f (ring_pow f (ring_of_num f k) 3)
             (ring_mul f (ring_of_num f 3)
               (ring_mul f (ring_of_num f k) (ring_of_num f n))))
           (ring_mul f (ring_of_num f 2) (ring_of_num f k)))`;
      `0`; `2 * n`] RING_SUM_DIFFS_ALT)) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN RING_CARRIER_TAC;
      REWRITE_TAC[LE_0]] THEN
    DISCH_THEN SUBST1_TAC THEN NDV_OFNUM_RING_TAC]);;

let NDV_SUM_D = prove
 (`!f:A ring n.
        ring_mul f (ring_of_num f 15)
         (ring_sum f (0..2 * n)
           (\k. ring_add f
                 (ring_pow f
                   (ring_mul f (ring_of_num f k)
                     (ring_sub f (ring_of_num f (2 * n + 1))
                       (ring_of_num f k)))
                   2)
                 (ring_mul f (ring_of_num f 2)
                   (ring_mul f (ring_of_num f k)
                     (ring_sub f (ring_of_num f (2 * n + 1))
                       (ring_of_num f k)))))) =
        ring_mul f (ring_of_num f (2 * n + 1))
         (ring_mul f (ring_of_num f 8)
           (ring_mul f
             (ring_mul f (ring_of_num f n)
               (ring_add f (ring_of_num f n) (ring_1 f)))
             (ring_add f (ring_pow f (ring_of_num f n) 2)
               (ring_add f (ring_of_num f n) (ring_of_num f 3)))))`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (f:A ring) (0..2 * n)
     (\k. ring_sub f
       (ring_sub f
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 3)
                 (ring_pow f (ring_of_num f (k + 1)) 5))
               (ring_mul f (ring_of_num f 20)
                 (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 3)
                   (ring_pow f (ring_of_num f n) 2))))
             (ring_mul f (ring_of_num f 50)
               (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 3)
                 (ring_of_num f n))))
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 15)
                 (ring_pow f (ring_of_num f (k + 1)) 3))
               (ring_mul f (ring_of_num f 15)
                 (ring_pow f (ring_of_num f (k + 1)) 2)))
             (ring_mul f (ring_of_num f 10)
               (ring_mul f (ring_of_num f (k + 1))
                 (ring_pow f (ring_of_num f n) 2)))))
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 15)
                 (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 4)
                   (ring_of_num f n)))
               (ring_mul f (ring_of_num f 15)
                 (ring_pow f (ring_of_num f (k + 1)) 4)))
             (ring_mul f (ring_of_num f 30)
               (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 2)
                 (ring_pow f (ring_of_num f n) 2))))
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 15)
                 (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 2)
                   (ring_of_num f n)))
               (ring_mul f (ring_of_num f 20)
                 (ring_mul f (ring_of_num f (k + 1)) (ring_of_num f n))))
             (ring_mul f (ring_of_num f 18) (ring_of_num f (k + 1))))))
       (ring_sub f
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f (ring_of_num f k) 5))
               (ring_mul f (ring_of_num f 20)
                 (ring_mul f (ring_pow f (ring_of_num f k) 3)
                   (ring_pow f (ring_of_num f n) 2))))
             (ring_mul f (ring_of_num f 50)
               (ring_mul f (ring_pow f (ring_of_num f k) 3)
                 (ring_of_num f n))))
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 15) (ring_pow f (ring_of_num f k) 3))
               (ring_mul f (ring_of_num f 15)
                 (ring_pow f (ring_of_num f k) 2)))
             (ring_mul f (ring_of_num f 10)
               (ring_mul f (ring_of_num f k)
                 (ring_pow f (ring_of_num f n) 2)))))
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 15)
                 (ring_mul f (ring_pow f (ring_of_num f k) 4)
                   (ring_of_num f n)))
               (ring_mul f (ring_of_num f 15)
                 (ring_pow f (ring_of_num f k) 4)))
             (ring_mul f (ring_of_num f 30)
               (ring_mul f (ring_pow f (ring_of_num f k) 2)
                 (ring_pow f (ring_of_num f n) 2))))
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 15)
                 (ring_mul f (ring_pow f (ring_of_num f k) 2)
                   (ring_of_num f n)))
               (ring_mul f (ring_of_num f 20)
                 (ring_mul f (ring_of_num f k) (ring_of_num f n))))
             (ring_mul f (ring_of_num f 18) (ring_of_num f k))))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum (f:A ring) (0..2 * n)
       (\k. ring_mul f (ring_of_num f 15)
         (ring_add f
           (ring_pow f
             (ring_mul f (ring_of_num f k)
               (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))
             2)
           (ring_mul f (ring_of_num f 2)
             (ring_mul f (ring_of_num f k)
               (ring_sub f (ring_of_num f (2 * n + 1))
                 (ring_of_num f k))))))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      REWRITE_TAC[FINITE_NUMSEG; RING_OF_NUM] THEN
      REPEAT STRIP_TAC THEN RING_CARRIER_TAC;
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      DISCH_TAC THEN BETA_TAC THEN NDV_OFNUM_RING_TAC];
    MP_TAC(BETA_RULE(ISPECL
     [`f:A ring`;
      `\k.
        ring_sub (f:A ring)
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 3) (ring_pow f (ring_of_num f k) 5))
               (ring_mul f (ring_of_num f 20)
                 (ring_mul f (ring_pow f (ring_of_num f k) 3)
                   (ring_pow f (ring_of_num f n) 2))))
             (ring_mul f (ring_of_num f 50)
               (ring_mul f (ring_pow f (ring_of_num f k) 3)
                 (ring_of_num f n))))
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 15) (ring_pow f (ring_of_num f k) 3))
               (ring_mul f (ring_of_num f 15)
                 (ring_pow f (ring_of_num f k) 2)))
             (ring_mul f (ring_of_num f 10)
               (ring_mul f (ring_of_num f k)
                 (ring_pow f (ring_of_num f n) 2)))))
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 15)
                 (ring_mul f (ring_pow f (ring_of_num f k) 4)
                   (ring_of_num f n)))
               (ring_mul f (ring_of_num f 15)
                 (ring_pow f (ring_of_num f k) 4)))
             (ring_mul f (ring_of_num f 30)
               (ring_mul f (ring_pow f (ring_of_num f k) 2)
                 (ring_pow f (ring_of_num f n) 2))))
           (ring_add f
             (ring_add f
               (ring_mul f (ring_of_num f 15)
                 (ring_mul f (ring_pow f (ring_of_num f k) 2)
                   (ring_of_num f n)))
               (ring_mul f (ring_of_num f 20)
                 (ring_mul f (ring_of_num f k) (ring_of_num f n))))
             (ring_mul f (ring_of_num f 18) (ring_of_num f k))))`;
      `0`; `2 * n`] RING_SUM_DIFFS_ALT)) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN RING_CARRIER_TAC;
      REWRITE_TAC[LE_0]] THEN
    DISCH_THEN SUBST1_TAC THEN NDV_OFNUM_RING_TAC]);;

let NDV_SUM_E = prove
 (`!f:A ring n.
        ring_mul f (ring_of_num f 21)
         (ring_sum f (0..2 * n)
           (\k. ring_add f
                 (ring_pow f
                   (ring_mul f (ring_of_num f k)
                     (ring_sub f (ring_of_num f (2 * n + 1))
                       (ring_of_num f k)))
                   3)
                 (ring_add f
                   (ring_mul f
                     (ring_add f
                       (ring_mul f (ring_of_num f 2)
                         (ring_pow f (ring_of_num f n) 2))
                       (ring_add f
                         (ring_mul f (ring_of_num f 2) (ring_of_num f n))
                         (ring_of_num f 8)))
                     (ring_pow f
                       (ring_mul f (ring_of_num f k)
                         (ring_sub f (ring_of_num f (2 * n + 1))
                           (ring_of_num f k)))
                       2))
                   (ring_mul f (ring_of_num f 12)
                     (ring_mul f (ring_of_num f k)
                       (ring_sub f (ring_of_num f (2 * n + 1))
                         (ring_of_num f k))))))) =
        ring_mul f (ring_of_num f (2 * n + 1))
         (ring_mul f (ring_of_num f 4)
           (ring_mul f
             (ring_mul f (ring_of_num f n)
               (ring_add f (ring_of_num f n) (ring_1 f)))
             (ring_add f
               (ring_add f
                 (ring_add f
                   (ring_mul f (ring_of_num f 8)
                     (ring_pow f (ring_of_num f n) 4))
                   (ring_mul f (ring_of_num f 16)
                     (ring_pow f (ring_of_num f n) 3)))
                 (ring_mul f (ring_of_num f 35)
                   (ring_pow f (ring_of_num f n) 2)))
               (ring_add f (ring_mul f (ring_of_num f 27) (ring_of_num f n))
                 (ring_of_num f 54)))))`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (f:A ring) (0..2 * n)
     (\k. ring_sub f
       (ring_sub f
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 21)
                   (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 6)
                     (ring_of_num f n)))
                 (ring_mul f (ring_of_num f 21)
                   (ring_pow f (ring_of_num f (k + 1)) 6)))
               (ring_mul f (ring_of_num f 105)
                 (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 4)
                   (ring_pow f (ring_of_num f n) 2))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 56)
                   (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 3)
                     (ring_pow f (ring_of_num f n) 4)))
                 (ring_mul f (ring_of_num f 112)
                   (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 3)
                     (ring_pow f (ring_of_num f n) 3))))
               (ring_mul f (ring_of_num f 224)
                 (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 3)
                   (ring_pow f (ring_of_num f n) 2)))))
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 483)
                   (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 3)
                     (ring_of_num f n)))
                 (ring_mul f (ring_of_num f 168)
                   (ring_pow f (ring_of_num f (k + 1)) 3)))
               (ring_mul f (ring_of_num f 84)
                 (ring_pow f (ring_of_num f (k + 1)) 2)))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 28)
                   (ring_mul f (ring_of_num f (k + 1))
                     (ring_pow f (ring_of_num f n) 4)))
                 (ring_mul f (ring_of_num f 56)
                   (ring_mul f (ring_of_num f (k + 1))
                     (ring_pow f (ring_of_num f n) 3))))
               (ring_mul f (ring_of_num f 154)
                 (ring_mul f (ring_of_num f (k + 1))
                   (ring_pow f (ring_of_num f n) 2))))))
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_of_num f (k + 1)) 7))
                 (ring_mul f (ring_of_num f 42)
                   (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 5)
                     (ring_pow f (ring_of_num f n) 2))))
               (ring_mul f (ring_of_num f 105)
                 (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 5)
                   (ring_of_num f n))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 21)
                   (ring_pow f (ring_of_num f (k + 1)) 5))
                 (ring_mul f (ring_of_num f 105)
                   (ring_pow f (ring_of_num f (k + 1)) 4)))
               (ring_mul f (ring_of_num f 84)
                 (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 2)
                   (ring_pow f (ring_of_num f n) 4)))))
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 168)
                   (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 2)
                     (ring_pow f (ring_of_num f n) 3)))
                 (ring_mul f (ring_of_num f 441)
                   (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 2)
                     (ring_pow f (ring_of_num f n) 2))))
               (ring_mul f (ring_of_num f 273)
                 (ring_mul f (ring_pow f (ring_of_num f (k + 1)) 2)
                   (ring_of_num f n))))
             (ring_add f
               (ring_mul f (ring_of_num f 126)
                 (ring_mul f (ring_of_num f (k + 1)) (ring_of_num f n)))
               (ring_mul f (ring_of_num f 144) (ring_of_num f (k + 1)))))))
       (ring_sub f
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 21)
                   (ring_mul f (ring_pow f (ring_of_num f k) 6)
                     (ring_of_num f n)))
                 (ring_mul f (ring_of_num f 21)
                   (ring_pow f (ring_of_num f k) 6)))
               (ring_mul f (ring_of_num f 105)
                 (ring_mul f (ring_pow f (ring_of_num f k) 4)
                   (ring_pow f (ring_of_num f n) 2))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 56)
                   (ring_mul f (ring_pow f (ring_of_num f k) 3)
                     (ring_pow f (ring_of_num f n) 4)))
                 (ring_mul f (ring_of_num f 112)
                   (ring_mul f (ring_pow f (ring_of_num f k) 3)
                     (ring_pow f (ring_of_num f n) 3))))
               (ring_mul f (ring_of_num f 224)
                 (ring_mul f (ring_pow f (ring_of_num f k) 3)
                   (ring_pow f (ring_of_num f n) 2)))))
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 483)
                   (ring_mul f (ring_pow f (ring_of_num f k) 3)
                     (ring_of_num f n)))
                 (ring_mul f (ring_of_num f 168)
                   (ring_pow f (ring_of_num f k) 3)))
               (ring_mul f (ring_of_num f 84)
                 (ring_pow f (ring_of_num f k) 2)))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 28)
                   (ring_mul f (ring_of_num f k)
                     (ring_pow f (ring_of_num f n) 4)))
                 (ring_mul f (ring_of_num f 56)
                   (ring_mul f (ring_of_num f k)
                     (ring_pow f (ring_of_num f n) 3))))
               (ring_mul f (ring_of_num f 154)
                 (ring_mul f (ring_of_num f k)
                   (ring_pow f (ring_of_num f n) 2))))))
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_of_num f k) 7))
                 (ring_mul f (ring_of_num f 42)
                   (ring_mul f (ring_pow f (ring_of_num f k) 5)
                     (ring_pow f (ring_of_num f n) 2))))
               (ring_mul f (ring_of_num f 105)
                 (ring_mul f (ring_pow f (ring_of_num f k) 5)
                   (ring_of_num f n))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 21)
                   (ring_pow f (ring_of_num f k) 5))
                 (ring_mul f (ring_of_num f 105)
                   (ring_pow f (ring_of_num f k) 4)))
               (ring_mul f (ring_of_num f 84)
                 (ring_mul f (ring_pow f (ring_of_num f k) 2)
                   (ring_pow f (ring_of_num f n) 4)))))
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 168)
                   (ring_mul f (ring_pow f (ring_of_num f k) 2)
                     (ring_pow f (ring_of_num f n) 3)))
                 (ring_mul f (ring_of_num f 441)
                   (ring_mul f (ring_pow f (ring_of_num f k) 2)
                     (ring_pow f (ring_of_num f n) 2))))
               (ring_mul f (ring_of_num f 273)
                 (ring_mul f (ring_pow f (ring_of_num f k) 2)
                   (ring_of_num f n))))
             (ring_add f
               (ring_mul f (ring_of_num f 126)
                 (ring_mul f (ring_of_num f k) (ring_of_num f n)))
               (ring_mul f (ring_of_num f 144) (ring_of_num f k)))))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum (f:A ring) (0..2 * n)
       (\k. ring_mul f (ring_of_num f 21)
         (ring_add f
           (ring_pow f
             (ring_mul f (ring_of_num f k)
               (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))
             3)
           (ring_add f
             (ring_mul f
               (ring_add f
                 (ring_mul f (ring_of_num f 2)
                   (ring_pow f (ring_of_num f n) 2))
                 (ring_add f (ring_mul f (ring_of_num f 2) (ring_of_num f n))
                   (ring_of_num f 8)))
               (ring_pow f
                 (ring_mul f (ring_of_num f k)
                   (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))
                 2))
             (ring_mul f (ring_of_num f 12)
               (ring_mul f (ring_of_num f k)
                 (ring_sub f (ring_of_num f (2 * n + 1))
                   (ring_of_num f k)))))))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      REWRITE_TAC[FINITE_NUMSEG; RING_OF_NUM] THEN
      REPEAT STRIP_TAC THEN RING_CARRIER_TAC;
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      DISCH_TAC THEN BETA_TAC THEN NDV_OFNUM_RING_TAC];
    MP_TAC(BETA_RULE(ISPECL
     [`f:A ring`;
      `\k.
        ring_sub (f:A ring)
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 21)
                   (ring_mul f (ring_pow f (ring_of_num f k) 6)
                     (ring_of_num f n)))
                 (ring_mul f (ring_of_num f 21)
                   (ring_pow f (ring_of_num f k) 6)))
               (ring_mul f (ring_of_num f 105)
                 (ring_mul f (ring_pow f (ring_of_num f k) 4)
                   (ring_pow f (ring_of_num f n) 2))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 56)
                   (ring_mul f (ring_pow f (ring_of_num f k) 3)
                     (ring_pow f (ring_of_num f n) 4)))
                 (ring_mul f (ring_of_num f 112)
                   (ring_mul f (ring_pow f (ring_of_num f k) 3)
                     (ring_pow f (ring_of_num f n) 3))))
               (ring_mul f (ring_of_num f 224)
                 (ring_mul f (ring_pow f (ring_of_num f k) 3)
                   (ring_pow f (ring_of_num f n) 2)))))
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 483)
                   (ring_mul f (ring_pow f (ring_of_num f k) 3)
                     (ring_of_num f n)))
                 (ring_mul f (ring_of_num f 168)
                   (ring_pow f (ring_of_num f k) 3)))
               (ring_mul f (ring_of_num f 84)
                 (ring_pow f (ring_of_num f k) 2)))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 28)
                   (ring_mul f (ring_of_num f k)
                     (ring_pow f (ring_of_num f n) 4)))
                 (ring_mul f (ring_of_num f 56)
                   (ring_mul f (ring_of_num f k)
                     (ring_pow f (ring_of_num f n) 3))))
               (ring_mul f (ring_of_num f 154)
                 (ring_mul f (ring_of_num f k)
                   (ring_pow f (ring_of_num f n) 2))))))
         (ring_add f
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 3)
                   (ring_pow f (ring_of_num f k) 7))
                 (ring_mul f (ring_of_num f 42)
                   (ring_mul f (ring_pow f (ring_of_num f k) 5)
                     (ring_pow f (ring_of_num f n) 2))))
               (ring_mul f (ring_of_num f 105)
                 (ring_mul f (ring_pow f (ring_of_num f k) 5)
                   (ring_of_num f n))))
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 21)
                   (ring_pow f (ring_of_num f k) 5))
                 (ring_mul f (ring_of_num f 105)
                   (ring_pow f (ring_of_num f k) 4)))
               (ring_mul f (ring_of_num f 84)
                 (ring_mul f (ring_pow f (ring_of_num f k) 2)
                   (ring_pow f (ring_of_num f n) 4)))))
           (ring_add f
             (ring_add f
               (ring_add f
                 (ring_mul f (ring_of_num f 168)
                   (ring_mul f (ring_pow f (ring_of_num f k) 2)
                     (ring_pow f (ring_of_num f n) 3)))
                 (ring_mul f (ring_of_num f 441)
                   (ring_mul f (ring_pow f (ring_of_num f k) 2)
                     (ring_pow f (ring_of_num f n) 2))))
               (ring_mul f (ring_of_num f 273)
                 (ring_mul f (ring_pow f (ring_of_num f k) 2)
                   (ring_of_num f n))))
             (ring_add f
               (ring_mul f (ring_of_num f 126)
                 (ring_mul f (ring_of_num f k) (ring_of_num f n)))
               (ring_mul f (ring_of_num f 144) (ring_of_num f k)))))`;
      `0`; `2 * n`] RING_SUM_DIFFS_ALT)) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN RING_CARRIER_TAC;
      REWRITE_TAC[LE_0]] THEN
    DISCH_THEN SUBST1_TAC THEN NDV_OFNUM_RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Orthogonality: if u has order 2n+1 and p(0) = 0, then summing             *)
(* F_p(u^k) = sum_j p(j) u^(kj) over k = 1..2n gives - sum_j p(j).           *)
(* ------------------------------------------------------------------------- *)

let NDV_ORTHO = prove
 (`!f (u:A) n (p:num->A).
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        (!j. p j IN ring_carrier f) /\ p 0 = ring_0 f
        ==> ring_sum f (1..2 * n)
              (\k. ring_sum f (0..2 * n)
                     (\j. ring_mul f (p j) (ring_pow f (ring_pow f u k) j))) =
            ring_neg f (ring_sum f (0..2 * n) p)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_SUM_NEG; FINITE_NUMSEG] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_CASES_TAC `j = 0` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_SUM_0; RING_NEG_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_pow f (ring_pow f (u:A) k) j = ring_pow f (ring_pow f u j) k`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW_POW] THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; RING_POW; FINITE_NUMSEG] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_pow f (u:A) j`; `2 * n`] NDV_GEOM1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(p:num->A) j IN ring_carrier f` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`(p:num->A) j`,`a:A`) THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A sum over 1..2n of a sequence symmetric under k -> 2n+1-k.               *)
(* ------------------------------------------------------------------------- *)

let NDV_SYM_SUM = prove
 (`!f (g:num->A) n.
        (!k. g k IN ring_carrier f) /\
        (!k. 1 <= k /\ k <= n ==> g((2 * n + 1) - k) = g k)
        ==> ring_sum f (1..2 * n) g =
            ring_mul f (ring_of_num f 2) (ring_sum f (1..n) g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MULT_2] THEN
  MP_TAC(ISPECL [`1`; `n:num`; `n:num`] NUMSEG_ADD_SPLIT) THEN
  REWRITE_TAC[ARITH_RULE `1 <= n + 1`] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_SUM_UNION; FINITE_NUMSEG; DISJOINT_NUMSEG;
               ARITH_RULE `n < n + 1`] THEN
  SUBGOAL_THEN
   `n + 1..n + n = IMAGE (\k. (2 * n + 1) - k) (1..n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `x:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `(2 * n + 1) - x` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sum f (1..n) ((g:num->A) o (\k. (2 * n + 1) - k)) =
    ring_sum f (1..n) g`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG; o_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sum f (1..n) (g:num->A) IN ring_carrier f` MP_TAC THENL
   [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_sum f (1..n) (g:num->A)`,`s:A`) THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* xi(v) = v / (1 - v)^2 is invariant under v -> 1/v, and equals w (w - 1)   *)
(* for w = 1 / (1 - v).                                                      *)
(* ------------------------------------------------------------------------- *)

let NDV_W_XI = prove
 (`!f v:A.
        field f /\ v IN ring_carrier f /\ ~(v = ring_1 f)
        ==> ring_inv f (ring_sub f (ring_1 f) v) IN ring_carrier f /\
            ring_mul f (ring_inv f (ring_sub f (ring_1 f) v))
                       (ring_sub f (ring_1 f) v) = ring_1 f /\
            ring_mul f (ring_inv f (ring_sub f (ring_1 f) v))
              (ring_sub f (ring_inv f (ring_sub f (ring_1 f) v))
                          (ring_1 f)) =
            ring_div f v (ring_pow f (ring_sub f (ring_1 f) v) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_sub f (ring_1 f) v = ring_0 (f:A ring))` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; RING_SUB; RING_1; FIELD_MUL_LINV] THEN
  ASM_SIMP_TAC[ring_div; RING_INV_POW; RING_SUB; RING_1] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f (ring_1 f) v:A`] FIELD_MUL_LINV) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN
  SUBGOAL_THEN `ring_inv f (ring_sub f (ring_1 f) (v:A)) IN ring_carrier f`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_1]; ALL_TAC] THEN
  UNDISCH_TAC `(v:A) IN ring_carrier f` THEN
  SPEC_TAC(`ring_inv f (ring_sub f (ring_1 f) v:A)`,`w:A`) THEN
  SPEC_TAC(`v:A`,`v:A`) THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC);;

let NDV_XI_SYM_ALG = prove
 (`!f v v' a b:A.
        v IN ring_carrier f /\ v' IN ring_carrier f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ring_mul f v v' = ring_1 f /\
        ring_mul f a (ring_sub f (ring_1 f) v) = ring_1 f /\
        ring_mul f b (ring_sub f (ring_1 f) v') = ring_1 f
        ==> ring_mul f b (ring_sub f b (ring_1 f)) =
            ring_mul f a (ring_sub f a (ring_1 f))`,
  RING_TAC);;

let NDV_XI_SYM = prove
 (`!f v v':A.
        field f /\ v IN ring_carrier f /\ v' IN ring_carrier f /\
        ring_mul f v v' = ring_1 f /\ ~(v = ring_1 f)
        ==> ring_div f v' (ring_pow f (ring_sub f (ring_1 f) v') 2) =
            ring_div f v (ring_pow f (ring_sub f (ring_1 f) v) 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(v' = ring_1 (f:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul f v (ring_1 f) = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `v:A`] NDV_W_XI) THEN
  MP_TAC(ISPECL [`f:A ring`; `v':A`] NDV_W_XI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  MATCH_MP_TAC NDV_XI_SYM_ALG THEN
  MAP_EVERY EXISTS_TAC [`v:A`; `v':A`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An element of multiplicative order N makes N nonzero in the field.        *)
(* ------------------------------------------------------------------------- *)

let NDV_ORDER_NZ = prove
 (`!f (u:A) N.
        field f /\ u IN ring_carrier f /\ ~(N = 0) /\
        ring_pow f u N = ring_1 f /\
        (!k. 0 < k /\ k < N ==> ~(ring_pow f u k = ring_1 f))
        ==> ~(ring_of_num f N = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  MP_TAC(ISPEC `f:A ring` INTEGRAL_DOMAIN_CHAR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  REWRITE_TAC[divides; NOT_EXISTS_THM] THEN X_GEN_TAC `q:num` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b ==> ~c) ==> F`) THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `~(N = 0)` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN ARITH_TAC;
    UNDISCH_TAC `~(N = 0)` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `2 <= ring_char(f:A ring)` THEN
    SPEC_TAC(`ring_char(f:A ring)`,`p:num`) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    REPEAT STRIP_TAC THEN
    TRANS_TAC LTE_TRANS `2 * q` THEN
    ASM_SIMP_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FIELD_POW_CHAR_EXP_EQ_1 THEN EXISTS_TAC `1` THEN
  ASM_SIMP_TAC[RING_POW; EXP_1] THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From a representation F_p(v) = g(xi(v)) on the roots of unity v <> 1 to   *)
(* 2 sum_{k=1}^n g(xi(u^k)) = - sum_{j=0}^{2n} p(j).                         *)
(* ------------------------------------------------------------------------- *)

let NDV_REP_SUM = prove
 (`!f (u:A) n (p:num->A) g.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        (!i. p i IN ring_carrier f) /\ p 0 = ring_0 f /\
        (!x. x IN ring_carrier f ==> g x IN ring_carrier f) /\
        (!v w. v IN ring_carrier f /\ w IN ring_carrier f /\
               ring_mul f w (ring_sub f (ring_1 f) v) = ring_1 f /\
               ring_pow f v (2 * n + 1) = ring_1 f /\ ~(v = ring_1 f)
               ==> ring_sum f (0..2 * n)
                     (\k. ring_mul f (p k) (ring_pow f v k)) =
                   g(ring_mul f w (ring_sub f w (ring_1 f))))
        ==> ring_mul f (ring_of_num f 2)
              (ring_sum f (1..n)
                (\k. g(ring_div f (ring_pow f u k)
                        (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                                    2)))) =
            ring_neg f (ring_sum f (0..2 * n) p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
                       LABEL_TAC "rep" (last(CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 2 * n
        ==> ring_pow f (ring_pow f (u:A) k) (2 * n + 1) = ring_1 f /\
            ~(ring_pow f u k = ring_1 f)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`; `p:num->A`] NDV_ORTHO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (1..2 * n)
     (\k. (g:A->A) (ring_div f (ring_pow f (u:A) k)
                    (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k)) 2)))`
  THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NDV_SYM_SUM THEN CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      RING_CARRIER_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `k <= 2 * n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NDV_XI_SYM THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD;
                 ARITH_RULE `k <= n ==> k + (2 * n + 1) - k = 2 * n + 1`];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_pow f (u:A) k`] NDV_W_XI) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  CONV_TAC SYM_CONV THEN USE_THEN "rep" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* The same for g(x) = M x^j.                                                *)
(* ------------------------------------------------------------------------- *)

let NDV_REP_SUM_POW = prove
 (`!f (u:A) n (p:num->A) M j.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f)) /\
        (!i. p i IN ring_carrier f) /\ p 0 = ring_0 f /\
        M IN ring_carrier f /\
        (!v w. v IN ring_carrier f /\ w IN ring_carrier f /\
               ring_mul f w (ring_sub f (ring_1 f) v) = ring_1 f /\
               ring_pow f v (2 * n + 1) = ring_1 f /\ ~(v = ring_1 f)
               ==> ring_sum f (0..2 * n)
                     (\k. ring_mul f (p k) (ring_pow f v k)) =
                   ring_mul f M
                     (ring_pow f (ring_mul f w (ring_sub f w (ring_1 f))) j))
        ==> ring_mul f (ring_mul f (ring_of_num f 2) M)
              (ring_sum f (1..n)
                (\k. ring_pow f
                      (ring_div f (ring_pow f u k)
                        (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                                    2)) j)) =
            ring_neg f (ring_sum f (0..2 * n) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `u:A`; `n:num`; `p:num->A`;
    `\x. ring_mul f M (ring_pow f (x:A) j)`] NDV_REP_SUM)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [REPEAT STRIP_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`;
    `\k. ring_pow f
          (ring_div f (ring_pow f u k)
            (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k)) 2)) j`;
    `M:A`; `1..n`] RING_SUM_LMUL)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The power sums S_j = sum_{k=1}^n xi(u^k)^j for u of order 2n+1, with      *)
(* m = n: 12 S1 = -2 m (m + 1), 720 S2 = 8 m (m + 1) (m^2 + m + 3),          *)
(* 30240 S3 = -4 m (m + 1) (8 m^4 + 16 m^3 + 35 m^2 + 27 m + 54).            *)
(* ------------------------------------------------------------------------- *)

let NDV_S1 = prove
 (`!f (u:A) n.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f))
        ==> ring_mul f (ring_of_num f 12)
             (ring_sum f (1..n)
               (\k. ring_pow f
                     (ring_div f (ring_pow f u k)
                       (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                                   2)) 1)) =
            ring_neg f
             (ring_mul f (ring_of_num f 2)
               (ring_mul f (ring_of_num f n)
                           (ring_add f (ring_of_num f n) (ring_1 f))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `2 * n + 1`] NDV_ORDER_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `u:A`; `n:num`;
    `\k. ring_mul (f:A ring) (ring_of_num f k)
          (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))`;
    `ring_mul f (ring_of_num f 2) (ring_of_num (f:A ring) (2 * n + 1))`;
    `1`] NDV_REP_SUM_POW)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_0] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN RING_CARRIER_TAC;
      ZCC_PURE_RING_TAC;
      RING_CARRIER_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NDV_REP_C THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NDV_SUM_C) THEN
  SUBGOAL_THEN
   `ring_sum f (0..2 * n)
     (\k. ring_mul f (ring_of_num f k)
           (ring_sub f (ring_of_num f (2 * n + 1))
                       (ring_of_num (f:A ring) k))) IN ring_carrier f /\
    ring_sum f (1..n)
     (\k. ring_pow f
           (ring_div f (ring_pow f u k)
             (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k))
                         2)) 1) IN ring_carrier f`
  MP_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_sum f (0..2 * n)
             (\k. ring_mul f (ring_of_num f k)
                   (ring_sub f (ring_of_num f (2 * n + 1))
                               (ring_of_num (f:A ring) k)))`,`t:A`) THEN
  SPEC_TAC(`ring_sum f (1..n)
             (\k. ring_pow f
                   (ring_div f (ring_pow f u k)
                     (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k))
                                 2)) 1)`,`s:A`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_of_num f (2 * n + 1):A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    is_eq c && (free_in `s:A` c || free_in `t:A` c)))) THEN
  ZCC_PURE_RING_TAC);;

let NDV_S2 = prove
 (`!f (u:A) n.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f))
        ==> ring_mul f (ring_of_num f 720)
             (ring_sum f (1..n)
               (\k. ring_pow f
                     (ring_div f (ring_pow f u k)
                       (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                                   2)) 2)) =
            ring_mul f (ring_of_num f 8)
             (ring_mul f
               (ring_mul f (ring_of_num f n)
                           (ring_add f (ring_of_num f n) (ring_1 f)))
               (ring_add f (ring_pow f (ring_of_num f n) 2)
                           (ring_add f (ring_of_num f n) (ring_of_num f 3))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `2 * n + 1`] NDV_ORDER_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `u:A`; `n:num`;
    `\k. ring_add (f:A ring)
          (ring_pow f (ring_mul f (ring_of_num f k)
            (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))) 2)
          (ring_mul f (ring_of_num f 2) (ring_mul f (ring_of_num f k)
            (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))))`;
    `ring_neg f (ring_mul f (ring_of_num f 24)
      (ring_of_num (f:A ring) (2 * n + 1)))`;
    `2`] NDV_REP_SUM_POW)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_0] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN RING_CARRIER_TAC;
      ZCC_PURE_RING_TAC;
      RING_CARRIER_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NDV_REP_D THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NDV_SUM_D) THEN
  SUBGOAL_THEN
   `ring_sum f (0..2 * n)
     (\k. ring_add (f:A ring)
          (ring_pow f (ring_mul f (ring_of_num f k)
            (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))) 2)
          (ring_mul f (ring_of_num f 2) (ring_mul f (ring_of_num f k)
            (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))))
     IN ring_carrier f /\
    ring_sum f (1..n)
     (\k. ring_pow f
           (ring_div f (ring_pow f u k)
             (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k))
                         2)) 2) IN ring_carrier f`
  MP_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_sum f (0..2 * n)
     (\k. ring_add (f:A ring)
          (ring_pow f (ring_mul f (ring_of_num f k)
            (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))) 2)
          (ring_mul f (ring_of_num f 2) (ring_mul f (ring_of_num f k)
            (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))))`,
           `t:A`) THEN
  SPEC_TAC(`ring_sum f (1..n)
             (\k. ring_pow f
                   (ring_div f (ring_pow f u k)
                     (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k))
                                 2)) 2)`,`s:A`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_of_num f (2 * n + 1):A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    is_eq c && (free_in `s:A` c || free_in `t:A` c)))) THEN
  ZCC_PURE_RING_TAC);;

let NDV_S3 = prove
 (`!f (u:A) n.
        field f /\ u IN ring_carrier f /\
        ring_pow f u (2 * n + 1) = ring_1 f /\
        (!k. 0 < k /\ k < 2 * n + 1 ==> ~(ring_pow f u k = ring_1 f))
        ==> ring_mul f (ring_of_num f 30240)
             (ring_sum f (1..n)
               (\k. ring_pow f
                     (ring_div f (ring_pow f u k)
                       (ring_pow f (ring_sub f (ring_1 f) (ring_pow f u k))
                                   2)) 3)) =
            ring_neg f
             (ring_mul f (ring_of_num f 4)
               (ring_mul f
                 (ring_mul f (ring_of_num f n)
                             (ring_add f (ring_of_num f n) (ring_1 f)))
                 (ring_add f
                   (ring_mul f (ring_of_num f 8)
                               (ring_pow f (ring_of_num f n) 4))
                   (ring_add f
                     (ring_mul f (ring_of_num f 16)
                                 (ring_pow f (ring_of_num f n) 3))
                     (ring_add f
                       (ring_mul f (ring_of_num f 35)
                                   (ring_pow f (ring_of_num f n) 2))
                       (ring_add f
                         (ring_mul f (ring_of_num f 27) (ring_of_num f n))
                         (ring_of_num f 54)))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `2 * n + 1`] NDV_ORDER_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `u:A`; `n:num`;
    `\k. ring_add (f:A ring)
          (ring_pow f (ring_mul f (ring_of_num f k)
            (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))) 3)
          (ring_add f
            (ring_mul f
              (ring_add f
                (ring_mul f (ring_of_num f 2)
                  (ring_pow f (ring_of_num f n) 2))
                (ring_add f (ring_mul f (ring_of_num f 2) (ring_of_num f n))
                  (ring_of_num f 8)))
              (ring_pow f (ring_mul f (ring_of_num f k)
                (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))) 2))
            (ring_mul f (ring_of_num f 12) (ring_mul f (ring_of_num f k)
              (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k)))))`;
    `ring_mul f (ring_of_num f 720)
      (ring_of_num (f:A ring) (2 * n + 1))`;
    `3`] NDV_REP_SUM_POW)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_0] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN RING_CARRIER_TAC;
      ZCC_PURE_RING_TAC;
      RING_CARRIER_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NDV_REP_E THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NDV_SUM_E) THEN
  SUBGOAL_THEN
   `ring_sum f (0..2 * n)
     (\k. ring_add (f:A ring)
          (ring_pow f (ring_mul f (ring_of_num f k)
            (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))) 3)
          (ring_add f
            (ring_mul f
              (ring_add f
                (ring_mul f (ring_of_num f 2)
                  (ring_pow f (ring_of_num f n) 2))
                (ring_add f (ring_mul f (ring_of_num f 2) (ring_of_num f n))
                  (ring_of_num f 8)))
              (ring_pow f (ring_mul f (ring_of_num f k)
                (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))) 2))
            (ring_mul f (ring_of_num f 12) (ring_mul f (ring_of_num f k)
              (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))))))
     IN ring_carrier f /\
    ring_sum f (1..n)
     (\k. ring_pow f
           (ring_div f (ring_pow f u k)
             (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k))
                         2)) 3) IN ring_carrier f`
  MP_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_sum f (0..2 * n)
     (\k. ring_add (f:A ring)
          (ring_pow f (ring_mul f (ring_of_num f k)
            (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))) 3)
          (ring_add f
            (ring_mul f
              (ring_add f
                (ring_mul f (ring_of_num f 2)
                  (ring_pow f (ring_of_num f n) 2))
                (ring_add f (ring_mul f (ring_of_num f 2) (ring_of_num f n))
                  (ring_of_num f 8)))
              (ring_pow f (ring_mul f (ring_of_num f k)
                (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))) 2))
            (ring_mul f (ring_of_num f 12) (ring_mul f (ring_of_num f k)
              (ring_sub f (ring_of_num f (2 * n + 1)) (ring_of_num f k))))))`,
           `t:A`) THEN
  SPEC_TAC(`ring_sum f (1..n)
             (\k. ring_pow f
                   (ring_div f (ring_pow f u k)
                     (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k))
                                 2)) 3)`,`s:A`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_of_num f (2 * n + 1):A`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    is_eq c && (free_in `s:A` c || free_in `t:A` c)))) THEN
  ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* At a singular point (x0,y0), with D = b2 + 12 x0: c6 = -D^3 (c4 = D^2     *)
(* is EC_SINGULAR_C4), and at any point (x,y) of the curve, with             *)
(* X = x - x0: t_Q = 6 X^2 + D X, w_Q = x0 (6 X^2 + D X) + 10 X^3 + 2 D X^2. *)
(* ------------------------------------------------------------------------- *)

let NDV_SINGULAR_C6 = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_c6(f,a1,a2,a3,a4,a6) =
            ring_neg f
             (ring_pow f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                     (ring_mul f (ring_of_num f 12) x0)) 3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VNS_SINGULAR_POINT] THEN
  REWRITE_TAC[ec_c6; ec_b2; ec_b4; ec_b6] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NDV_TQ_WQ = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_velu_tq(f,a1,a2,a3,a4,a6) (x,y) =
            ring_add f
             (ring_mul f (ring_of_num f 6) (ring_pow f (ring_sub f x x0) 2))
             (ring_mul f
               (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                           (ring_mul f (ring_of_num f 12) x0))
               (ring_sub f x x0)) /\
            ec_velu_wq(f,a1,a2,a3,a4,a6) (x,y) =
            ring_add f
             (ring_mul f x0
               (ring_add f
                 (ring_mul f (ring_of_num f 6)
                             (ring_pow f (ring_sub f x x0) 2))
                 (ring_mul f
                   (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                               (ring_mul f (ring_of_num f 12) x0))
                   (ring_sub f x x0))))
             (ring_add f
               (ring_mul f (ring_of_num f 10)
                           (ring_pow f (ring_sub f x x0) 3))
               (ring_mul f
                 (ring_mul f (ring_of_num f 2)
                   (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                               (ring_mul f (ring_of_num f 12) x0)))
                 (ring_pow f (ring_sub f x x0) 2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VNS_SINGULAR_POINT] THEN
  REWRITE_TAC[ec_curve] THEN
  REWRITE_TAC[ec_velu_tq; ec_velu_wq; ec_velu_uq; ec_vgx; ec_vgy; ec_b2] THEN
  STRIP_TAC THEN CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* On the split nodal cubic y^2 + a1 x y = x^3 + a2 x^2, with tangent        *)
(* slopes al, be: the point with psi = v = (y - al x) / (y - be x) has       *)
(* x (1 - v)^2 = (a1^2 + 4 a2) v.                                            *)
(* ------------------------------------------------------------------------- *)

let NDV_SPLIT_X = prove
 (`!f a1 a2 al be x y:A.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y))
        ==> ring_mul f x
              (ring_pow f
                (ring_sub f (ring_1 f)
                  (ring_div f (ring_sub f y (ring_mul f al x))
                              (ring_sub f y (ring_mul f be x)))) 2) =
            ring_mul f
              (ring_add f (ring_pow f a1 2) (ring_mul f (ring_of_num f 4) a2))
              (ring_div f (ring_sub f y (ring_mul f al x))
                          (ring_sub f y (ring_mul f be x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ZCB_SPLIT_UNITS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ZCB_SPLIT_CURVE) THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f y (ring_mul f be x):A`]
    FIELD_MUL_RINV) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  SUBGOAL_THEN
   `ring_inv f (ring_sub f y (ring_mul f be x)) IN ring_carrier (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_MUL]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f (ring_sub f y (ring_mul f be x)):A`,`b:A`) THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Sums over the summing set are sums over 1..n (no discriminant needed).    *)
(* ------------------------------------------------------------------------- *)

let NDV_POW_NONE = prove
 (`!f a1 a2 a3 a4 a6 (Q:(A#A)option) n k.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1 /\
        0 < k /\ k < 2 * n + 1
        ==> ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k = NONE)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `Q:(A#A)option`;
                 `k:num`] GROUP_POW_EQ_ID) THEN
  ASM_SIMP_TAC[EC_GROUP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let NDV_SUMMING_SUM = prove
 (`!f a1 a2 a3 a4 a6 (Q:(A#A)option) n (h:A#A->A).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1
        ==> ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n) h =
            ring_sum f (1..n)
             (\k. h(ec_coords
                     (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_summing_set] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) Q i`;
                   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) Q j`]
      VLA_COORDS_INJ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NDV_POW_NONE THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
    UNDISCH_TAC
     `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) Q i =
      group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) Q j` THEN
    ASM_SIMP_TAC[GROUP_POW_EQ] THEN DISCH_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 * n + 1` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* The invariants of the quotient: b2' = b2, b4' = b4 - 10 T,                *)
(* b6' = b6 - 4 b2 T - 28 W, so c4' = c4 + 240 T and                         *)
(* c6' = c6 + 504 b2 T + 6048 W.                                             *)
(* ------------------------------------------------------------------------- *)

let NDV_QUOTIENT_C4_C6 = prove
 (`!f a1 a2 a3 a4 a6:A s.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_c4(ec_velu_quotient(f,a1,a2,a3,a4,a6) s) =
            ring_add f (ec_c4(f,a1,a2,a3,a4,a6))
              (ring_mul f (ring_of_num f 240)
                (ring_sum f s (ec_velu_tq(f,a1,a2,a3,a4,a6)))) /\
            ec_c6(ec_velu_quotient(f,a1,a2,a3,a4,a6) s) =
            ring_add f (ec_c6(f,a1,a2,a3,a4,a6))
              (ring_add f
                (ring_mul f (ring_of_num f 504)
                  (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
                    (ring_sum f s (ec_velu_tq(f,a1,a2,a3,a4,a6)))))
                (ring_mul f (ring_of_num f 6048)
                  (ring_sum f s (ec_velu_wq(f,a1,a2,a3,a4,a6)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_velu_quotient] THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A#A->bool`;
                 `ec_velu_tq(f:A ring,a1,a2,a3,a4,a6)`] RING_SUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A#A->bool`;
                 `ec_velu_wq(f:A ring,a1,a2,a3,a4,a6)`] RING_SUM) THEN
  SPEC_TAC(`ring_sum f s (ec_velu_tq(f:A ring,a1,a2,a3,a4,a6))`,`t:A`) THEN
  SPEC_TAC(`ring_sum f s (ec_velu_wq(f:A ring,a1,a2,a3,a4,a6))`,`w:A`) THEN
  REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The translation (x,y) -> (x - x0, y - y0), x from X (1 - v)^2 = D v, and  *)
(* the split coordinate of a point of a nodal cubic.                         *)
(* ------------------------------------------------------------------------- *)

let NDV_COV_TRANSLATE = prove
 (`!f x0 y0 x y:A.
        x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (ring_1 f,x0,ring_0 f,y0) (SOME(x,y)) =
            SOME(ring_sub f x x0,ring_sub f y y0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov_point; RING_POW_ONE] THEN
  ASM_SIMP_TAC[RING_DIV_1; RING_SUB; RING_MUL_LZERO; RING_SUB_RZERO]);;

let NDV_X_XI = prove
 (`!f X D v:A.
        field f /\ X IN ring_carrier f /\ D IN ring_carrier f /\
        v IN ring_carrier f /\ ~(v = ring_1 f) /\
        ring_mul f X (ring_pow f (ring_sub f (ring_1 f) v) 2) =
        ring_mul f D v
        ==> X = ring_mul f D
                  (ring_div f v (ring_pow f (ring_sub f (ring_1 f) v) 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_pow f (ring_sub f (ring_1 f) v) 2 = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_1; RING_SUB_EQ_0; ARITH_EQ] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_pow f (ring_sub f (ring_1 f) v) 2:A`]
    FIELD_MUL_RINV) THEN
  ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1] THEN
  SUBGOAL_THEN
   `ring_inv f (ring_pow f (ring_sub f (ring_1 f) v) 2) IN
    ring_carrier (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_POW; RING_SUB; RING_1];
                ALL_TAC] THEN
  UNDISCH_TAC
   `ring_mul f X (ring_pow f (ring_sub f (ring_1 f) v) 2) =
    ring_mul f D (v:A)` THEN
  SUBGOAL_THEN
   `ring_pow f (ring_sub f (ring_1 f) v) 2 IN ring_carrier (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f (ring_pow f (ring_sub f (ring_1 f) v) 2):A`,`q:A`) THEN
  SPEC_TAC(`ring_pow f (ring_sub f (ring_1 f) v) 2:A`,`p:A`) THEN
  UNDISCH_TAC `(X:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(D:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(v:A) IN ring_carrier f` THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NDV_POINT_X = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 al be x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be =
        ring_neg f (ring_add f a2 (ring_mul f (ring_of_num f 3) x0)) /\
        ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ring_mul f (ring_sub f x x0)
             (ring_pow f
               (ring_sub f (ring_1 f)
                 (ring_div f
                   (ring_sub f (ring_sub f y y0)
                               (ring_mul f al (ring_sub f x x0)))
                   (ring_sub f (ring_sub f y y0)
                               (ring_mul f be (ring_sub f x x0))))) 2) =
            ring_mul f
             (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                         (ring_mul f (ring_of_num f 12) x0))
             (ring_div f
               (ring_sub f (ring_sub f y y0)
                           (ring_mul f al (ring_sub f x x0)))
               (ring_sub f (ring_sub f y y0)
                           (ring_mul f be (ring_sub f x x0))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f /\
    (x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    REWRITE_TAC[ec_curve] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_points(f,a1,ring_add f a2 (ring_mul f (ring_of_num f 3) x0),
              ring_0 f,ring_0 f,ring_0 f)
             (SOME(ring_sub f x x0,ring_sub f (y:A) y0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_1 f:A`; `x0:A`; `ring_0 f:A`; `y0:A`; `x:A`; `y:A`]
      EC_COV_POINTS_EQ) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`] EC_SINGULAR_TRANSLATE) THEN
    ASM_SIMP_TAC[RING_1; RING_0; FIELD_NONTRIVIAL; NDV_COV_TRANSLATE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`;
                 `ring_add f a2 (ring_mul f (ring_of_num f 3) x0):A`;
                 `al:A`; `be:A`; `ring_sub f x x0:A`; `ring_sub f y y0:A`]
    NDV_SPLIT_X) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ec_b2] THEN ZCC_PURE_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A nodal cubic with split tangents: Q of order 2n+1 corresponds to a unit  *)
(* u of order 2n+1, and the multiple kQ (1 <= k <= n) has                    *)
(* x(kQ) - x0 = D xi(u^k), D = b2 + 12 x0, xi(v) = v / (1 - v)^2.            *)
(* ------------------------------------------------------------------------- *)

let NDV_NODE_PHI = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 al be (Q:(A#A)option) n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ~(al = be) /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be =
        ring_neg f (ring_add f a2 (ring_mul f (ring_of_num f 3) x0)) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1
        ==> ?u. u IN ring_carrier f /\
                ring_pow f u (2 * n + 1) = ring_1 f /\
                (!k. 0 < k /\ k < 2 * n + 1
                     ==> ~(ring_pow f u k = ring_1 f)) /\
                (!k. 1 <= k /\ k <= n
                     ==> ring_sub f
                          (FST(ec_coords
                            (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)))
                          x0 =
                         ring_mul f
                          (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                      (ring_mul f (ring_of_num f 12) x0))
                          (ring_div f (ring_pow f u k)
                            (ring_pow f (ring_sub f (ring_1 f)
                                                    (ring_pow f u k)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    REWRITE_TAC[ec_curve] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `mu = (\p:(A#A)option.
             if p = NONE then ring_1 (f:A ring)
             else ring_div f
                   (ring_sub f (SND(ec_coords p))
                               (ring_mul f (al:A) (FST(ec_coords p))))
                   (ring_sub f (SND(ec_coords p))
                               (ring_mul f (be:A) (FST(ec_coords p))))) o
          ec_cov_point f (ring_1 f,x0,ring_0 f,y0:A)` THEN
  SUBGOAL_THEN
   `group_isomorphism (ec_group(f,a1,a2,a3,a4,a6),unit_group f)
                      (mu:(A#A)option->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN MATCH_MP_TAC GROUP_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `ec_group(f,a1,ring_add f a2 (ring_mul f (ring_of_num f 3) x0),
               ring_0 f,ring_0 f,ring_0 f:A)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `ring_1 f:A`; `x0:A`; `ring_0 f:A`; `y0:A`]
        EC_COV_GROUP_ISOMORPHISM) THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `x0:A`; `y0:A`] EC_SINGULAR_TRANSLATE) THEN
      ASM_SIMP_TAC[RING_1; RING_0; FIELD_NONTRIVIAL];
      MATCH_MP_TAC ZCB_NODE_SPLIT_ISO THEN
      MAP_EVERY EXISTS_TAC [`al:A`; `be:A`] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
      REWRITE_TAC[option_DISTINCT; ec_coords]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `(mu:(A#A)option->A) Q IN group_carrier(unit_group f)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_monomorphism]) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:(A#A)option` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order (unit_group f) ((mu:(A#A)option->A) Q) =
    2 * n + 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mu:(A#A)option->A`;
                   `ec_group(f:A ring,a1,a2,a3,a4,a6)`; `unit_group(f:A ring)`;
                   `Q:(A#A)option`] GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_pow f ((mu:(A#A)option->A) Q) k = ring_1 f <=>
        (2 * n + 1) divides k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group(f:A ring)`; `(mu:(A#A)option->A) Q`;
                   `k:num`] GROUP_POW_EQ_ID) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP];
    ALL_TAC] THEN
  EXISTS_TAC `(mu:(A#A)option->A) Q` THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(mu:(A#A)option->A) Q IN group_carrier(unit_group f)` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ASM_REWRITE_TAC[DIVIDES_REFL];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k = NONE:(A#A)option)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NDV_POW_NONE THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k IN
    group_carrier(ec_group(f,a1,a2,a3,a4,a6)):(A#A)option->bool`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(mu:(A#A)option->A) (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k) =
    ring_pow f (mu Q) k`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_monomorphism]) THEN
    DISCH_THEN(MP_TAC o SPECL [`Q:(A#A)option`; `k:num`]) THEN
    ASM_REWRITE_TAC[UNIT_GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f ((mu:(A#A)option->A) Q) k IN ring_carrier f /\
                ~(ring_pow f (mu Q) k = ring_1 f)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN
      UNDISCH_TAC `(mu:(A#A)option->A) Q IN group_carrier(unit_group f)`
      THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SPEC_TAC(`ring_pow f ((mu:(A#A)option->A) Q) k`,`v:A`) THEN
  UNDISCH_TAC
   `group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k IN
    group_carrier(ec_group(f,a1,a2,a3,a4,a6)):(A#A)option->bool` THEN
  UNDISCH_TAC
   `~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k = NONE:(A#A)option)` THEN
  SPEC_TAC(`group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k:(A#A)option`,
           `p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_SIMP_TAC[EC_GROUP] THEN
  REWRITE_TAC[ISPEC `ec_points(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
  DISCH_TAC THEN X_GEN_TAC `v:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    REWRITE_TAC[ec_curve] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_mul f (ring_of_num f 12) x0)
    IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  EXPAND_TAC "mu" THEN
  ASM_SIMP_TAC[o_THM; NDV_COV_TRANSLATE; option_DISTINCT; ec_coords;
               FST; SND] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MATCH_MP_TAC NDV_X_XI THEN ASM_SIMP_TAC[RING_SUB] THEN
  MATCH_MP_TAC NDV_POINT_X THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Linearity and the final algebra: from the power sums and                  *)
(* T = D^2 S1 + 6 D^2 S2, W = x0 T + 2 D^3 S2 + 10 D^3 S3 to                 *)
(* 240 T = (N^4 - 1) c4 and 504 b2 T + 6048 W = (N^6 - 1) c6.                *)
(* ------------------------------------------------------------------------- *)

let NDV_SUM_LIN3 = prove
 (`!f (s:num->bool) (g:num->A) a b c.
        FINITE s /\ (!k. g k IN ring_carrier f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f
        ==> ring_sum f s
              (\k. ring_add f (ring_mul f a (ring_pow f (g k) 1))
                    (ring_add f (ring_mul f b (ring_pow f (g k) 2))
                                (ring_mul f c (ring_pow f (g k) 3)))) =
            ring_add f
             (ring_mul f a (ring_sum f s (\k. ring_pow f (g k) 1)))
             (ring_add f
               (ring_mul f b (ring_sum f s (\k. ring_pow f (g k) 2)))
               (ring_mul f c (ring_sum f s (\k. ring_pow f (g k) 3))))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN RING_CARRIER_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN RING_CARRIER_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL [ALL_TAC; BINOP_TAC] THEN
  TRY(AP_TERM_TAC) THEN MATCH_MP_TAC RING_SUM_LMUL THEN
  ASM_SIMP_TAC[RING_POW]);;

let NDV_FINAL_ALG = prove
 (`!f D x0 b2 s1 s2 s3 m N c4 c6 t w:A.
        D IN ring_carrier f /\ x0 IN ring_carrier f /\ b2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\
        s3 IN ring_carrier f /\ m IN ring_carrier f /\
        ring_mul f (ring_of_num f 12) s1 =
        ring_neg f
         (ring_mul f (ring_of_num f 2)
           (ring_mul f m (ring_add f m (ring_1 f)))) /\
        ring_mul f (ring_of_num f 720) s2 =
        ring_mul f (ring_of_num f 8)
         (ring_mul f (ring_mul f m (ring_add f m (ring_1 f)))
           (ring_add f (ring_pow f m 2) (ring_add f m (ring_of_num f 3)))) /\
        ring_mul f (ring_of_num f 30240) s3 =
        ring_neg f
         (ring_mul f (ring_of_num f 4)
           (ring_mul f (ring_mul f m (ring_add f m (ring_1 f)))
             (ring_add f (ring_mul f (ring_of_num f 8) (ring_pow f m 4))
               (ring_add f (ring_mul f (ring_of_num f 16) (ring_pow f m 3))
                 (ring_add f (ring_mul f (ring_of_num f 35) (ring_pow f m 2))
                   (ring_add f (ring_mul f (ring_of_num f 27) m)
                               (ring_of_num f 54))))))) /\
        N = ring_add f (ring_mul f (ring_of_num f 2) m) (ring_1 f) /\
        ring_add f b2 (ring_mul f (ring_of_num f 12) x0) = D /\
        c4 = ring_pow f D 2 /\ c6 = ring_neg f (ring_pow f D 3) /\
        t = ring_add f (ring_mul f (ring_pow f D 2) s1)
             (ring_add f
               (ring_mul f (ring_mul f (ring_of_num f 6) (ring_pow f D 2)) s2)
               (ring_mul f (ring_0 f) s3)) /\
        w = ring_add f (ring_mul f (ring_mul f x0 (ring_pow f D 2)) s1)
             (ring_add f
               (ring_mul f
                 (ring_add f
                   (ring_mul f x0
                     (ring_mul f (ring_of_num f 6) (ring_pow f D 2)))
                   (ring_mul f (ring_of_num f 2) (ring_pow f D 3))) s2)
               (ring_mul f (ring_mul f (ring_of_num f 10) (ring_pow f D 3))
                           s3))
        ==> ring_mul f (ring_of_num f 240) t =
            ring_mul f (ring_sub f (ring_pow f N 4) (ring_1 f)) c4 /\
            ring_add f (ring_mul f (ring_of_num f 504) (ring_mul f b2 t))
                       (ring_mul f (ring_of_num f 6048) w) =
            ring_mul f (ring_sub f (ring_pow f N 6) (ring_1 f)) c6`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = v)))
   [`N:A`; `c4:A`; `c6:A`; `t:A`; `w:A`] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
    (fun th -> rhs(concl th) = `D:A`)) THEN
  CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The nodal cubic with a singular point (x0,y0) and split tangents al, be:  *)
(* 240 T = (N^4 - 1) c4 and 504 b2 T + 6048 W = (N^6 - 1) c6 for the sums T  *)
(* and W of t_Q and w_Q over the summing set of Q of order N = 2n + 1.       *)
(* ------------------------------------------------------------------------- *)

let NDV_NODAL_CORE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 al be (Q:(A#A)option) n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ~(al = be) /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be =
        ring_neg f (ring_add f a2 (ring_mul f (ring_of_num f 3) x0)) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1
        ==> ring_mul f (ring_of_num f 240)
              (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                 (ec_velu_tq(f,a1,a2,a3,a4,a6))) =
            ring_mul f
             (ring_sub f (ring_pow f (ring_of_num f (2 * n + 1)) 4)
                         (ring_1 f))
             (ec_c4(f,a1,a2,a3,a4,a6)) /\
            ring_add f
             (ring_mul f (ring_of_num f 504)
               (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
                 (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                    (ec_velu_tq(f,a1,a2,a3,a4,a6)))))
             (ring_mul f (ring_of_num f 6048)
               (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                  (ec_velu_wq(f,a1,a2,a3,a4,a6)))) =
            ring_mul f
             (ring_sub f (ring_pow f (ring_of_num f (2 * n + 1)) 6)
                         (ring_1 f))
             (ec_c6(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    REWRITE_TAC[ec_curve] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NDV_NODE_PHI) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `n:num`;
                 `ec_velu_tq(f:A ring,a1,a2,a3,a4,a6)`] NDV_SUMMING_SUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `n:num`;
                 `ec_velu_wq(f:A ring,a1,a2,a3,a4,a6)`] NDV_SUMMING_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ABBREV_TAC
   `D = ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                   (ring_mul f (ring_of_num f 12) (x0:A))` THEN
  SUBGOAL_THEN `(D:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `xi = \k. ring_div f (ring_pow f u k)
               (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k))
                           2)` THEN
  SUBGOAL_THEN `!k. (xi:num->A) k IN ring_carrier f` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "xi" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN 1..n
        ==> ec_velu_tq(f,a1,a2,a3,a4,a6)
              (ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)) =
            ring_add f (ring_mul f (ring_pow f D 2) (ring_pow f (xi k) 1))
             (ring_add f
               (ring_mul f (ring_mul f (ring_of_num f 6) (ring_pow f D 2))
                           (ring_pow f (xi k) 2))
               (ring_mul f (ring_0 f) (ring_pow f (xi k) 3))) /\
            ec_velu_wq(f,a1,a2,a3,a4,a6)
              (ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k)) =
            ring_add f
             (ring_mul f (ring_mul f x0 (ring_pow f D 2))
                         (ring_pow f (xi k) 1))
             (ring_add f
               (ring_mul f
                 (ring_add f
                   (ring_mul f x0
                     (ring_mul f (ring_of_num f 6) (ring_pow f D 2)))
                   (ring_mul f (ring_of_num f 2) (ring_pow f D 3)))
                 (ring_pow f (xi k) 2))
               (ring_mul f (ring_mul f (ring_of_num f 10) (ring_pow f D 3))
                           (ring_pow f ((xi:num->A) k) 3)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `FST:A#A->A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k = NONE:(A#A)option)`
    MP_TAC THENL
     [MATCH_MP_TAC NDV_POW_NONE THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k IN
      group_carrier(ec_group(f,a1,a2,a3,a4,a6)):(A#A)option->bool`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    SPEC_TAC(`group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k:(A#A)option`,
             `p:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    ASM_SIMP_TAC[EC_GROUP] THEN
    REWRITE_TAC[ISPEC `ec_points(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
    REWRITE_TAC[ec_coords; FST] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`; `x:A`; `y:A`] NDV_TQ_WQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rhs(concl th) = `D:A` then REWRITE_TAC[th]
      else NO_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_sub f (x:A) x0`)) THEN
    SUBGOAL_THEN `(xi:num->A) k IN ring_carrier f` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(D:A) IN ring_carrier f` THEN
    UNDISCH_TAC `(x0:A) IN ring_carrier f` THEN
    EXPAND_TAC "xi" THEN BETA_TAC THEN
    SPEC_TAC(`ring_div f (ring_pow f u k)
               (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k)) 2)`,
             `z:A`) THEN
    SPEC_TAC(`D:A`,`d:A`) THEN SPEC_TAC(`x0:A`,`x0:A`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_c4(f,a1,a2,a3,a4,a6) = ring_pow f (D:A) 2 /\
    ec_c6(f,a1,a2,a3,a4,a6) = ring_neg f (ring_pow f D 3)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_SINGULAR_C4; MATCH_MP_TAC NDV_SINGULAR_C6] THEN
    EXISTS_TAC `y0:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`] NDV_S1) THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`] NDV_S2) THEN
  MP_TAC(ISPECL [`f:A ring`; `u:A`; `n:num`] NDV_S3) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!j. ring_sum f (1..n)
         (\k. ring_pow f
               (ring_div f (ring_pow f u k)
                 (ring_pow f (ring_sub f (ring_1 f) (ring_pow f (u:A) k))
                             2)) j) =
        ring_sum f (1..n) (\k. ring_pow f ((xi:num->A) k) j)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN EXPAND_TAC "xi" THEN REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `1..n`; `xi:num->A`] NDV_SUM_LIN3) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_ADD; RING_0; RING_OF_NUM] THEN
  MATCH_MP_TAC NDV_FINAL_ALG THEN
  MAP_EVERY EXISTS_TAC
   [`D:A`; `x0:A`;
    `ring_sum f (1..n) (\k. ring_pow f ((xi:num->A) k) 1)`;
    `ring_sum f (1..n) (\k. ring_pow f ((xi:num->A) k) 2)`;
    `ring_sum f (1..n) (\k. ring_pow f ((xi:num->A) k) 3)`;
    `ring_of_num f n:A`] THEN
  ASM_REWRITE_TAC[RING_SUM; RING_OF_NUM] THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
  MATCH_MP_TAC NDV_SUM_LIN3 THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Transfer along a field monomorphism h: the invariants, the image point    *)
(* and its order, and the sums of t_Q and w_Q over the summing set.          *)
(* ------------------------------------------------------------------------- *)

let NDV_INV_MAP = prove
 (`!f l (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_c4(l,h a1,h a2,h a3,h a4,h a6) =
            h(ec_c4(f,a1,a2,a3,a4,a6)) /\
            ec_c6(l,h a1,h a2,h a3,h a4,h a6) =
            h(ec_c6(f,a1,a2,a3,a4,a6)) /\
            ec_b2(l,h a1,h a2,h a3,h a4,h a6) =
            h(ec_b2(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
  REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(fun th -> W(fun (asl,w) ->
    MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE th (rand(lhs w))))) THEN
  ASM_REWRITE_TAC[]);;

let NDV_SUM_MAP_PTS = prove
 (`!f l (h:A->B) a1 a2 a3 a4 a6 (P:num->(A#A)option) (P':num->(B#B)option) n.
        ring_homomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (!k. k IN 1..n
             ==> ?x y. P k = SOME(x,y) /\ x IN ring_carrier f /\
                       y IN ring_carrier f /\ P' k = SOME(h x,h y))
        ==> ring_sum l (1..n)
              (\k. ec_velu_tq(l,h a1,h a2,h a3,h a4,h a6) (ec_coords(P' k))) =
            h(ring_sum f (1..n)
                (\k. ec_velu_tq(f,a1,a2,a3,a4,a6) (ec_coords(P k)))) /\
            ring_sum l (1..n)
              (\k. ec_velu_wq(l,h a1,h a2,h a3,h a4,h a6) (ec_coords(P' k))) =
            h(ring_sum f (1..n)
                (\k. ec_velu_wq(f,a1,a2,a3,a4,a6) (ec_coords(P k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k IN 1..n
        ==> ec_velu_tq(f,a1,a2,a3,a4,a6) (ec_coords(P k)) IN ring_carrier f /\
            ec_velu_wq(f,a1,a2,a3,a4,a6) (ec_coords(P k)) IN ring_carrier f /\
            ec_velu_tq(l,h a1,h a2,h a3,h a4,h a6) (ec_coords(P' k)) =
            h(ec_velu_tq(f,a1,a2,a3,a4,a6) (ec_coords(P k))) /\
            ec_velu_wq(l,h a1,h a2,h a3,h a4,h a6) (ec_coords(P' k)) =
            (h:A->B)(ec_velu_wq(f,a1,a2,a3,a4,a6)
                      (ec_coords((P:num->(A#A)option) k)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ec_coords] THEN
    MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `(x:A,y:A)`] VLB_VELU_Q_MAP2) THEN
    ASM_REWRITE_TAC[FST; SND] THEN SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum l (1..n)
       (\k. (h:A->B)(ec_velu_tq(f,a1,a2,a3,a4,a6)
                       (ec_coords((P:num->(A#A)option) k))))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> MP_TAC(ISPECL
     [`\k. ec_velu_tq(f,a1,a2,a3,a4,a6)
             (ec_coords((P:num->(A#A)option) k))`; `1..n`]
     (MATCH_MP RING_HOMOMORPHISM_SUM th)));
    TRANS_TAC EQ_TRANS
     `ring_sum l (1..n)
       (\k. (h:A->B)(ec_velu_wq(f,a1,a2,a3,a4,a6)
                       (ec_coords((P:num->(A#A)option) k))))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> MP_TAC(ISPECL
     [`\k. ec_velu_wq(f,a1,a2,a3,a4,a6)
             (ec_coords((P:num->(A#A)option) k))`; `1..n`]
     (MATCH_MP RING_HOMOMORPHISM_SUM th)))] THEN
  REWRITE_TAC[FINITE_NUMSEG; o_DEF] THEN
  (ANTS_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC]) THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let NDV_SUMS_MAP = prove
 (`!f l (h:A->B) a1 a2 a3 a4 a6 (Q:(A#A)option) n.
        field f /\ field l /\ ring_monomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        Q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1
        ==> ec_map h Q IN
            group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6)) /\
            group_element_order (ec_group(l,h a1,h a2,h a3,h a4,h a6))
              (ec_map h Q) = 2 * n + 1 /\
            ring_sum l
              (ec_summing_set(l,h a1,h a2,h a3,h a4,h a6) (ec_map h Q) n)
              (ec_velu_tq(l,h a1,h a2,h a3,h a4,h a6)) =
            h(ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                (ec_velu_tq(f,a1,a2,a3,a4,a6))) /\
            ring_sum l
              (ec_summing_set(l,h a1,h a2,h a3,h a4,h a6) (ec_map h Q) n)
              (ec_velu_wq(l,h a1,h a2,h a3,h a4,h a6)) =
            h(ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                (ec_velu_wq(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
    h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
    h a6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `f:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] ZCB_EC_MAP_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_map (h:A->B) Q IN
    group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6)) /\
    group_element_order (ec_group(l,h a1,h a2,h a3,h a4,h a6))
      (ec_map h Q) = 2 * n + 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_monomorphism]) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `Q:(A#A)option` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`ec_map (h:A->B)`; `ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_group(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                     `Q:(A#A)option`] GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE)
      THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `ec_map (h:A->B) Q`; `n:num`]
    NDV_SUMMING_SUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q:(A#A)option`; `n:num`] NDV_SUMMING_SUM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!k. k IN 1..n
        ==> ?x y. group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k = SOME(x,y) /\
                  x IN ring_carrier f /\ y IN ring_carrier f /\
                  group_pow (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                    (ec_map (h:A->B) Q) k = SOME(h x,h y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_monomorphism]) THEN
    DISCH_THEN(MP_TAC o SPECL [`Q:(A#A)option`; `k:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k = NONE:(A#A)option)`
    MP_TAC THENL
     [MATCH_MP_TAC NDV_POW_NONE THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k IN
      group_carrier(ec_group(f,a1,a2,a3,a4,a6)):(A#A)option->bool`
    MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    SPEC_TAC(`group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q k:(A#A)option`,
             `p:(A#A)option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    ASM_SIMP_TAC[EC_GROUP] THEN
    REWRITE_TAC[ISPEC `ec_points(f:A ring,a1,a2,a3,a4,a6)` IN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE) THEN
    REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[ec_map];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
    `a4:A`; `a6:A`;
    `\k. group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q:(A#A)option) k`;
    `\k. group_pow (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
                   (ec_map h (Q:(A#A)option)) k`;
    `n:num`] NDV_SUM_MAP_PTS)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two identities over any field, by transfer to an algebraic closure:   *)
(* there the singular point exists and the tangents split.                   *)
(* ------------------------------------------------------------------------- *)

let NDV_C4_C6_SUMS = prove
 (`!f a1 a2 a3 a4 a6:A Q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f /\
        ~(ec_c4(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1
        ==> ring_mul f (ring_of_num f 240)
              (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                 (ec_velu_tq(f,a1,a2,a3,a4,a6))) =
            ring_mul f
             (ring_sub f (ring_pow f (ring_of_num f (2 * n + 1)) 4)
                         (ring_1 f))
             (ec_c4(f,a1,a2,a3,a4,a6)) /\
            ring_add f
             (ring_mul f (ring_of_num f 504)
               (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
                 (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                    (ec_velu_tq(f,a1,a2,a3,a4,a6)))))
             (ring_mul f (ring_of_num f 6048)
               (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                  (ec_velu_wq(f,a1,a2,a3,a4,a6)))) =
            ring_mul f
             (ring_sub f (ring_pow f (ring_of_num f (2 * n + 1)) 6)
                         (ring_1 f))
             (ec_c6(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
      (ec_velu_tq(f,a1,a2,a3,a4,a6)) IN ring_carrier f /\
    ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
      (ec_velu_wq(f,a1,a2,a3,a4,a6)) IN ring_carrier f /\
    ec_c4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_c6(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b2(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_SUM; ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num) ring`
   (X_CHOOSE_THEN `h:A->A#num` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->A#num) a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
    h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
    h a6 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `f:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) = ring_0 l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`;
                   `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_c4(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`;
                   `a2:A`; `a3:A`; `a4:A`; `a6:A`] NDV_INV_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    FIND_ASSUM (fun th -> MP_TAC(RING_MONOMORPHIC_IMAGE_RULE th
      `ec_c4(f,a1,a2,a3,a4,a6) = ring_0 (f:A ring)`))
     `ring_monomorphism(f,l) (h:A->A#num)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num) ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                 `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`]
    EC_DISC_ZERO_SINGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A#num` (X_CHOOSE_THEN `y0:A#num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(x0:A#num) IN ring_carrier l /\ (y0:A#num) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) (SOME(x0,y0))` THEN
    REWRITE_TAC[ec_curve] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add l (ring_pow l ((h:A->A#num) a1) 2)
       (ring_mul l (ring_of_num l 4)
         (ring_add l (h a2) (ring_mul l (ring_of_num l 3) x0))) =
      ring_0 l)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ec_c4(l,(h:A->A#num) a1,h a2,h a3,h a4,h a6) = ring_0 l)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:(A#num) ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                   `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
                   `x0:A#num`; `y0:A#num`] EC_SINGULAR_C4) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `ring_add l (ring_pow l ((h:A->A#num) a1) 2)
       (ring_mul l (ring_of_num l 4)
         (ring_add l (h a2) (ring_mul l (ring_of_num l 3) x0))) =
      ring_0 l` THEN
    REWRITE_TAC[ec_b2] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let t = concl th in
      can (dest_binary "IN") t && free_in `l:(A#num)ring` t))) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num) ring`; `2`; `(h:A->A#num) a1`;
                 `ring_add l ((h:A->A#num) a2)
                    (ring_mul l (ring_of_num l 3) x0)`]
    ALGCLOSED_XPOW_LIN_ROOT) THEN
  ASM_SIMP_TAC[ARITH_EQ; RING_ADD; RING_MUL; RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A#num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(al = ring_neg l (ring_add l ((h:A->A#num) a1) al))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZCB_ROOTS_DISTINCT THEN
    EXISTS_TAC
     `ring_add l ((h:A->A#num) a2) (ring_mul l (ring_of_num l 3) x0)` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg l (ring_add l ((h:A->A#num) a1) al) IN ring_carrier l /\
    ring_add l al (ring_neg l (ring_add l (h a1) al)) =
    ring_neg l (h a1) /\
    ring_mul l al (ring_neg l (ring_add l (h a1) al)) =
    ring_neg l (ring_add l (h a2) (ring_mul l (ring_of_num l 3) x0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_ADD]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_add l (ring_pow l al 2) (ring_mul l ((h:A->A#num) a1) al) =
      ring_add l (h a2) (ring_mul l (ring_of_num l 3) x0)` THEN
    UNDISCH_TAC `(al:A#num) IN ring_carrier l` THEN
    UNDISCH_TAC `(x0:A#num) IN ring_carrier l` THEN
    UNDISCH_TAC `(h:A->A#num) a1 IN ring_carrier l` THEN
    UNDISCH_TAC `(h:A->A#num) a2 IN ring_carrier l` THEN
    SPEC_TAC(`(h:A->A#num) a1`,`c1:A#num`) THEN
    SPEC_TAC(`(h:A->A#num) a2`,`c2:A#num`) THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT GEN_TAC THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] NDV_INV_MAP) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `Q:(A#A)option`; `n:num`]
    NDV_SUMS_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIND_ASSUM (fun th ->
    REWRITE_TAC[RING_MONOMORPHIC_IMAGE_RULE th
     `ring_mul (f:A ring) (ring_of_num f 240)
        (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
           (ec_velu_tq(f,a1,a2,a3,a4,a6))) =
      ring_mul f
       (ring_sub f (ring_pow f (ring_of_num f (2 * n + 1)) 4) (ring_1 f))
       (ec_c4(f,a1,a2,a3,a4,a6))`;
                RING_MONOMORPHIC_IMAGE_RULE th
     `ring_add f
       (ring_mul f (ring_of_num f 504)
         (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
           (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
              (ec_velu_tq(f,a1,a2,a3,a4,a6)))))
       (ring_mul f (ring_of_num f 6048)
         (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
            (ec_velu_wq(f,a1,a2,a3,a4,a6)))) =
      ring_mul f
       (ring_sub f (ring_pow f (ring_of_num f (2 * n + 1)) 6) (ring_1 f))
       (ec_c6(f:A ring,a1,a2,a3,a4,a6))`])
   `ring_monomorphism(f,l) (h:A->A#num)` THEN
  MP_TAC(ISPECL [`l:(A#num) ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                 `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
                 `x0:A#num`; `y0:A#num`; `al:A#num`;
                 `ring_neg l (ring_add l ((h:A->A#num) a1) al)`;
                 `ec_map (h:A->A#num) Q`; `n:num`] NDV_NODAL_CORE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Delta' = 0 from c4' = N^4 c4, c6' = N^6 c6 and Delta = 0, 1728 <> 0.      *)
(* ------------------------------------------------------------------------- *)

let NDV_DISC_ALG = prove
 (`!f c4 c6 d N:A.
        field f /\ c4 IN ring_carrier f /\ c6 IN ring_carrier f /\
        d IN ring_carrier f /\ N IN ring_carrier f /\
        ~(ring_of_num f 1728 = ring_0 f) /\
        ring_mul f (ring_of_num f 1728) (ring_0 f) =
        ring_sub f (ring_pow f c4 3) (ring_pow f c6 2) /\
        ring_mul f (ring_of_num f 1728) d =
        ring_sub f (ring_pow f (ring_mul f (ring_pow f N 4) c4) 3)
                   (ring_pow f (ring_mul f (ring_pow f N 6) c6) 2)
        ==> d = ring_0 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_mul f (ring_of_num f 1728) d = ring_0 (f:A ring)`
  MP_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The Velu quotient of a nodal cubic by a point of odd order 2n + 1.        *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_NODAL = prove
 (`!f a1 a2 a3 a4 a6:A Q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f /\
        ~(ec_c4(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        Q IN group_carrier (ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) Q = 2 * n + 1
        ==> ec_c4 (ec_velu_quotient(f,a1,a2,a3,a4,a6)
                   (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)) =
            ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 4)
                       (ec_c4(f,a1,a2,a3,a4,a6)) /\
            ec_c6 (ec_velu_quotient(f,a1,a2,a3,a4,a6)
                   (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)) =
            ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 6)
                       (ec_c6(f,a1,a2,a3,a4,a6)) /\
            (~(ring_char f = 2) /\ ~(ring_char f = 3)
             ==> ec_disc (ec_velu_quotient(f,a1,a2,a3,a4,a6)
                          (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)) =
                 ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
      (ec_velu_tq(f,a1,a2,a3,a4,a6)) IN ring_carrier f /\
    ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
      (ec_velu_wq(f,a1,a2,a3,a4,a6)) IN ring_carrier f /\
    ec_c4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_c6(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b2(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_SUM; ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NDV_C4_C6_SUMS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_c4 (ec_velu_quotient(f,a1,a2,a3,a4,a6)
             (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)) =
    ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 4)
               (ec_c4(f,a1,a2,a3,a4,a6)) /\
    ec_c6 (ec_velu_quotient(f,a1,a2,a3,a4,a6)
             (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)) =
    ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 6)
               (ec_c6(f:A ring,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_summing_set(f:A ring,a1,a2,a3,a4,a6) Q n`]
      NDV_QUOTIENT_C4_C6) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ZCC_PURE_RING_TAC;
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `6`; `3`] FIELD_OF_NUM_NZ23) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_C_RELATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `ec_c4 (ec_velu_quotient(f,a1,a2,a3,a4,a6)
             (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)) =
    ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 4)
               (ec_c4(f:A ring,a1,a2,a3,a4,a6))` THEN
  UNDISCH_TAC
   `ec_c6 (ec_velu_quotient(f,a1,a2,a3,a4,a6)
             (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)) =
    ring_mul f (ring_pow f (ring_of_num f (2 * n + 1)) 6)
               (ec_c6(f:A ring,a1,a2,a3,a4,a6))` THEN
  REWRITE_TAC[ec_velu_quotient] THEN
  SUBGOAL_THEN
   `ring_sub f a4
      (ring_mul f (ring_of_num f 5)
        (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
           (ec_velu_tq(f,a1,a2,a3,a4,a6)))) IN ring_carrier f /\
    ring_sub f
      (ring_sub f a6
        (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
          (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
             (ec_velu_tq(f,a1,a2,a3,a4,a6)))))
      (ring_mul f (ring_of_num f 7)
        (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
           (ec_velu_wq(f:A ring,a1,a2,a3,a4,a6)))) IN ring_carrier f`
  MP_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SPEC_TAC(`ring_sub f a4
             (ring_mul f (ring_of_num f 5)
               (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                  (ec_velu_tq(f:A ring,a1,a2,a3,a4,a6))))`,`A4:A`) THEN
  SPEC_TAC(`ring_sub f
             (ring_sub f a6
               (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
                 (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                    (ec_velu_tq(f,a1,a2,a3,a4,a6)))))
             (ring_mul f (ring_of_num f 7)
               (ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) Q n)
                  (ec_velu_wq(f:A ring,a1,a2,a3,a4,a6))))`,`A6:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `A4:A`; `A6:A`]
    EC_C_RELATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NDV_DISC_ALG THEN
  MAP_EVERY EXISTS_TAC
   [`ec_c4(f:A ring,a1,a2,a3,a4,a6)`; `ec_c6(f:A ring,a1,a2,a3,a4,a6)`;
    `ring_of_num f (2 * n + 1):A`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Integral rescaling of a Galois-stable Velu quotient.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A rational c / d in lowest terms that is integral at a place over q has   *)
(* d prime to q.                                                             *)
(* ------------------------------------------------------------------------- *)

let VRS_PLACE_DENOM = prove
 (`!(k:A ring) h v m q c d.
        ring_monomorphism(rational_field,k) h /\
        (!n. h(real_of_int n) = ring_of_int k n) /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        prime q /\ coprime(c,d) /\ ~(d = &0) /\
        h(real_of_int c / real_of_int d) IN v
        ==> ~((&q:int) divides d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(real_of_int d = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k c =
    ring_mul k ((h:real->A)(real_of_int c / real_of_int d))
               (ring_of_int k d)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(MP_TAC o SPECL [`real_of_int c / real_of_int d`;
                               `real_of_int d`]) THEN
    REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
    ASM_SIMP_TAC[RATIONAL_DIV; RATIONAL_INTEGER; INTEGER_REAL_OF_INT;
                 REAL_DIV_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_int (k:A ring) c IN m` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  UNDISCH_TAC `coprime(c:int,d)` THEN REWRITE_TAC[INT_COPRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `&q:int`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_DIVIDES_ONE; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INT_ARITH `~(&q:int = -- &1)`] THEN
  ASM_MESON_TAC[PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* A rational that is integral at every place over every prime q <> p has    *)
(* a power of p as its denominator.                                          *)
(* ------------------------------------------------------------------------- *)

let VRS_RATIONAL_PPOW = prove
 (`!(k:A ring) h p b.
        field k /\ ring_char k = 0 /\
        ring_monomorphism(rational_field,k) h /\
        (!n. h(real_of_int n) = ring_of_int k n) /\
        prime p /\ rational b /\
        (!q v m. prime q /\ ~(q = p) /\ valuation_lies_over k (v,m) q
                 ==> h b IN v)
        ==> ?j c. b * &p pow j = real_of_int c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "int") THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `d:int`
    STRIP_ASSUME_TAC) o MATCH_MP RATIONAL_COPRIME_FRAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(real_of_int d = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides num_of_int(abs d) ==> q = p`
  MP_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `q:num = p` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `v:A->bool`; `m:A->bool`;
                   `q:num`; `c:int`; `d:int`] VRS_PLACE_DENOM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "int" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[valuation_lies_over] THEN
      REWRITE_TAC[INTEGER_RULE `(d:int) divides d`];
      ALL_TAC] THEN
    UNDISCH_TAC `q divides num_of_int(abs d)` THEN
    REWRITE_TAC[num_divides] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM PRIME_POWER_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN EXISTS_TAC `i:num` THEN
  SUBGOAL_THEN `abs(real_of_int d) = &p pow i` (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[GSYM int_abs_th] THEN
    MP_TAC(SPEC `abs d:int` INT_OF_NUM_OF_INT) THEN
    REWRITE_TAC[INT_ABS_POS] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[int_of_num_th; REAL_OF_NUM_POW];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= real_of_int d` THENL
   [EXISTS_TAC `c:int`; EXISTS_TAC `--c:int`] THEN
  ASM_REWRITE_TAC[real_abs; int_neg_th] THEN
  UNDISCH_TAC `~(real_of_int d = &0)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The points of the summing set are integral at every place over q <> p.    *)
(* ------------------------------------------------------------------------- *)

let VRS_SUMMING_INTEGRAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q q v m x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        prime q /\ ~(q = p) /\ valuation_lies_over k (v,m) q /\
        (x,y) IN ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                  Q ((p - 1) DIV 2)
        ==> x IN v /\ y IN v`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_summing_set; IN_IMAGE; IN_NUMSEG] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  ABBREV_TAC `G = ec_group (k:A ring,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)` THEN
  SUBGOAL_THEN `group_pow G (Q:(A#A)option) j IN group_carrier G /\
                ~(group_pow G Q j = group_id G) /\
                group_pow G (group_pow G Q j) p = group_id G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW; GROUP_POW_POW] THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    REWRITE_TAC[NUMBER_RULE `!j p:num. p divides j * p`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `1 <= j` THEN UNDISCH_TAC `j <= (p - 1) DIV 2` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORS_GROUP_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN `SOME(x:A,y:A) = group_pow G Q j` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_pair o lhs o concl)) THEN
    MATCH_MP_TAC VLA_SOME_COORDS THEN
    UNDISCH_TAC `~(group_pow G (Q:(A#A)option) j = group_id G)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `x:A`; `y:A`] EC_TORSION_INTEGRAL_COPRIME) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Membership of a ring expression in a subring h of r, from an assumption   *)
(* h subring_of r and the memberships of the atoms in the assumptions.       *)
(* ------------------------------------------------------------------------- *)

let rec VRS_MEM_TAC g =
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   FIRST (map (fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC)
              [IN_SUBRING_INT; IN_SUBRING_NUM; IN_SUBRING_0; IN_SUBRING_1])
   ORELSE
   FIRST (map (fun th -> MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
                         VRS_MEM_TAC)
              [IN_SUBRING_ADD; IN_SUBRING_SUB; IN_SUBRING_MUL;
               IN_SUBRING_NEG; IN_SUBRING_POW])) g;;

(* ------------------------------------------------------------------------- *)
(* Hence a4' and a6' of the quotient are integral at every place over q.     *)
(* ------------------------------------------------------------------------- *)

let VRS_QUOTIENT_INTEGRAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q q v m z4 z6.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        prime q /\ ~(q = p) /\ valuation_lies_over k (v,m) q /\
        ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
         (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           Q ((p - 1) DIV 2)) =
        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,z4,z6)
        ==> z4 IN v /\ z6 IN v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[ec_velu_quotient; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6) Q ((p - 1) DIV 2)
        ==> ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) z IN v /\
            ec_velu_wq (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) z IN (v:A->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `Q:(A#A)option`; `q:num`;
                   `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
      VRS_SUMMING_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[ec_velu_tq; ec_velu_wq; ec_velu_uq; ec_vgx; ec_vgy] THEN
    CONJ_TAC THEN VRS_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) Q ((p - 1) DIV 2))
     (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,
                  ring_of_int k A6)) IN v /\
    ring_sum k (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) Q ((p - 1) DIV 2))
     (ec_velu_wq (k,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,
                  ring_of_int k A6)) IN (v:A->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_b2] THEN CONJ_TAC THEN VRS_MEM_TAC);;

(* ------------------------------------------------------------------------- *)
(* Rescaling arithmetic: dividing by powers of u = 1 / P multiplies by       *)
(* powers of P, and P^i b is integral when b p^j is and j <= i e.            *)
(* ------------------------------------------------------------------------- *)

let VRS_SCALE_RING = prove
 (`!(k:A ring) x u.
        field k /\ x IN ring_carrier k /\ u IN ring_carrier k /\
        ~(u = ring_0 k)
        ==> ring_div k x (ring_inv k u) = ring_mul k x u /\
            !i. ring_div k x (ring_pow k (ring_inv k u) i) =
                ring_mul k x (ring_pow k u i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN ring_carrier k /\ ~(w = ring_0 k)
        ==> ring_div k x (ring_inv k w) = ring_mul (k:A ring) x w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_INV_POW] THEN GEN_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

let VRS_SCALE_RAT = prove
 (`!(k:A ring) h b p j c e i.
        field k /\ ring_monomorphism(rational_field,k) h /\
        (!n. h(real_of_int n) = ring_of_int k n) /\
        rational b /\ b * &p pow j = real_of_int c /\ j <= i * e
        ==> ring_mul k (h b) (ring_pow k (ring_pow k (ring_of_num k p) e) i) =
            ring_of_int k (c * &p pow (i * e - j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_of_int k (c * &p pow (i * e - j)) =
    (h:real->A)(b * &p pow (i * e))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `b * &p pow (i * e) = real_of_int(c * &p pow (i * e - j))`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_POW_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC `(j:num) <= i * e` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS;
                  RATIONAL_FIELD_CLAUSES] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RATIONAL_NUM; RATIONAL_POW] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(h:real->A)(&p) = ring_of_num k p` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; RING_OF_INT_OF_NUM]; ALL_TAC] THEN
  SIMP_TAC[RING_POW_POW; RING_OF_NUM] THEN AP_TERM_TAC THEN ARITH_TAC);;

let EC_VELU_RESCALE_INTEGRAL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        (!g. g IN group_carrier (galois_group (subfield_generated k {},
                                               k)
                                  I)
             ==> ec_map g Q IN
                 group_carrier
                  (subgroup_generated
                    (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6))
                    {Q}))
        ==> ?B1 B2 B3 B4 B6 e.
              ~(ec_disc(integer_ring,B1,B2,B3,B4,B6) = &0) /\
              ec_cov
               (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                 (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                   Q
                   ((p - 1) DIV 2)))
               (ring_inv k (ring_pow k (ring_of_num k p) e),ring_0 k,ring_0 k,
                ring_0 k) =
              (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,
               ring_of_int k B4,ring_of_int k B6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "gst") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `2 * (p - 1) DIV 2 + 1 = p` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:num` SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `SUC(2 * r) - 1 = 2 * r`] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(ec_disc(rational_field,real_of_int A1,real_of_int A2,real_of_int A3,
              real_of_int A4,real_of_int A6) = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RATIONAL_FIELD_OF_INT; GXA_EC_DISC_INT_EQ] THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT] THEN
    ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int A1`; `real_of_int A2`;
                 `real_of_int A3`; `real_of_int A4`; `real_of_int A6`;
                 `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_DESCENT_RATIONAL) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `b4:real` (X_CHOOSE_THEN `b6:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "quot"))))) THEN
  SUBGOAL_THEN
   `!q v m. prime q /\ ~(q = p) /\ valuation_lies_over k (v,m) q
            ==> (h:real->A) b4 IN v /\ h b6 IN v`
  (LABEL_TAC "intg") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `Q:(A#A)option`; `q:num`;
                   `v:A->bool`; `m:A->bool`; `(h:real->A) b4`;
                   `(h:real->A) b6`] VRS_QUOTIENT_INTEGRAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j c. b4 * &p pow j = real_of_int c`
   (X_CHOOSE_THEN `j4:num` (X_CHOOSE_TAC `c4:int`)) THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `h:real->A`] VRS_RATIONAL_PPOW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "intg" (MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j c. b6 * &p pow j = real_of_int c`
   (X_CHOOSE_THEN `j6:num` (X_CHOOSE_TAC `c6:int`)) THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `h:real->A`] VRS_RATIONAL_PPOW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "intg" (MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e = (j4:num) + j6` THEN
  SUBGOAL_THEN
   `ring_pow k (ring_of_num k p) e IN ring_carrier k /\
    ~(ring_pow k (ring_of_num k p) e = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM_EQ_0] THEN
    REWRITE_TAC[DIVIDES_ZERO] THEN ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_pow k (ring_of_num k p) e) IN ring_carrier k /\
    ~(ring_inv k (ring_pow k (ring_of_num k p) e) = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:real->A) b4 IN ring_carrier k /\ h b6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; IN_RATIONAL_FIELD];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`A1 * (&p:int) pow e`; `A2 * ((&p:int) pow e) pow 2`;
    `A3 * ((&p:int) pow e) pow 3`; `c4 * (&p:int) pow (4 * e - j4)`;
    `c6 * (&p:int) pow (6 * e - j6)`; `e:num`] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [USE_THEN "quot" SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `(h:real->A) b4`; `(h:real->A) b6`;
                   `ring_inv k (ring_pow k (ring_of_num k p) e):A`]
      EC_COV_SCALE) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier k
            ==> ring_div k x (ring_inv k (ring_pow k (ring_of_num k p) e)) =
                ring_mul k x (ring_pow k (ring_of_num k p) e) /\
                !i. ring_div k x
                     (ring_pow k
                       (ring_inv k (ring_pow k (ring_of_num k p) e)) i) =
                    ring_mul k x
                     (ring_pow k (ring_pow k (ring_of_num (k:A ring) p) e) i)`
    (fun th -> ASM_SIMP_TAC[th; RING_OF_INT]) THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC VRS_SCALE_RING THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `b4:real`; `p:num`; `j4:num`;
                   `c4:int`; `e:num`; `4`] VRS_SCALE_RAT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [EXPAND_TAC "e" THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `b6:real`; `p:num`; `j6:num`;
                   `c6:int`; `e:num`; `6`] VRS_SCALE_RAT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [EXPAND_TAC "e" THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_POW; RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `ec_disc:A ring#A#A#A#A#A->A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_DISC_NZ) THEN
  ASM_REWRITE_TAC[RING_OF_INT; GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0;
                  INT_DIVIDES_ZERO] THEN
  USE_THEN "quot" SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `(h:real->A) b4`; `(h:real->A) b6`;
                 `ring_inv k (ring_pow k (ring_of_num k p) e):A`;
                 `ring_0 k:A`; `ring_0 k:A`; `ring_0 k:A`]
    EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[RING_OF_INT; RING_0] THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[GXA_EC_DISC_INT_EQ] THEN
  SUBGOAL_THEN
   `ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            (h:real->A) b4,h b6) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  UNDISCH_TAC
   `ring_div k
     (ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              (h:real->A) b4,h b6))
     (ring_pow k (ring_inv k (ring_pow k (ring_of_num k p) e)) 12) =
    ring_of_int k
     (ec_disc(integer_ring,A1 * (&p:int) pow e,A2 * ((&p:int) pow e) pow 2,
              A3 * ((&p:int) pow e) pow 3,c4 * (&p:int) pow (4 * e - j4),
              c6 * (&p:int) pow (6 * e - j6)))` THEN
  ASM_REWRITE_TAC[RING_OF_INT_0] THEN
  ASM_SIMP_TAC[ring_div; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_INV; RING_POW; FIELD_INV_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Velu quotients at a multiplicative prime.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Algebra of the Velu quantities t_Q and u_Q; valuations of products;       *)
(* permutation sums.                                                         *)
(* ------------------------------------------------------------------------- *)

(* c4 of the Velu quotient: c4' = c4 + 240 T, T the sum of the t_Q.          *)

let VMU_VELU_C4 = prove
 (`!r a1 a2 a3 a4 a6:A s.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r
        ==> ec_c4(ec_velu_quotient(r,a1,a2,a3,a4,a6) s) =
            ring_add r (ec_c4(r,a1,a2,a3,a4,a6))
             (ring_mul r (ring_of_num r 240)
               (ring_sum r s (ec_velu_tq(r,a1,a2,a3,a4,a6))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_velu_quotient; ec_c4; ec_b2; ec_b4] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A#A->bool`;
                 `ec_velu_tq(r,a1,a2,a3,a4,a6:A)`] RING_SUM) THEN
  SPEC_TAC(`ring_sum r s (ec_velu_tq(r,a1,a2,a3,a4,a6:A))`,`t:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* A ring homomorphism carries t_Q to t_Q.                                   *)

let VMU_HOM_TQ = prove
 (`!r r' (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_homomorphism(r,r') h /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> h(ec_velu_tq(r,a1,a2,a3,a4,a6) (x,y)) =
            ec_velu_tq(r',h a1,h a2,h a3,h a4,h a6) (h x,h y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_velu_tq; ec_vgx; ec_vgy] THEN
  RING_HOMOMORPHISM_IMAGE_TAC
    (ASSUME `ring_homomorphism(r,r') (h:A->B)`) []);;

(* At a centre (x0,y0) where both partial derivatives vanish,                *)
(* t_Q = X (beta + 6 X) with X = x - x0 and beta = b2 + 12 x0.               *)

let VMU_TQ_CENTRE = prove
 (`!r a1 a2 a3 a4 a6 x0 y0 x y:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x0 IN ring_carrier r /\ y0 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                               (ring_mul r a1 x0)) a3 = ring_0 r /\
        ring_mul r a1 y0 =
        ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x0 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x0))) a4
        ==> ec_velu_tq(r,a1,a2,a3,a4,a6) (x,y) =
            ring_mul r (ring_sub r x x0)
             (ring_add r (ring_add r (ec_b2(r,a1,a2,a3,a4,a6))
                                     (ring_mul r (ring_of_num r 12) x0))
                         (ring_mul r (ring_of_num r 6) (ring_sub r x x0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `x0:A`; `y0:A`]
    MRA_CRIT_SOLVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[ec_velu_tq; ec_vgx; ec_vgy; ec_b2] THEN RING_TAC);;

(* At such a centre, for a point (x,y) on the curve,                         *)
(* u_Q = beta X^2 + 4 X^3 - 4 F0 with F0 = F(x0,y0).                         *)

let VMU_UQ_CENTRE = prove
 (`!r a1 a2 a3 a4 a6 x0 y0 x y:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x0 IN ring_carrier r /\ y0 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y0)
                               (ring_mul r a1 x0)) a3 = ring_0 r /\
        ring_mul r a1 y0 =
        ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x0 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x0))) a4 /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r a1 (ring_mul r x y)) (ring_mul r a3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a2 (ring_pow r x 2))
                      (ring_add r (ring_mul r a4 x) a6))
        ==> ec_velu_uq(r,a1,a2,a3,a4,a6) (x,y) =
            ring_sub r
             (ring_add r
               (ring_mul r (ring_add r (ec_b2(r,a1,a2,a3,a4,a6))
                                       (ring_mul r (ring_of_num r 12) x0))
                           (ring_pow r (ring_sub r x x0) 2))
               (ring_mul r (ring_of_num r 4) (ring_pow r (ring_sub r x x0) 3)))
             (ring_mul r (ring_of_num r 4)
               (ring_sub r
                 (ring_add r
                   (ring_add r (ring_pow r y0 2)
                               (ring_mul r a1 (ring_mul r x0 y0)))
                   (ring_mul r a3 y0))
                 (ring_add r
                   (ring_add r
                     (ring_add r (ring_pow r x0 3)
                                 (ring_mul r a2 (ring_pow r x0 2)))
                     (ring_mul r a4 x0))
                   a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `x0:A`; `y0:A`]
    MRA_CRIT_SOLVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check
    (fun th -> is_eq(concl th) && free_in `a6:A` (concl th))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[ec_velu_uq; ec_vgy; ec_b2] THEN RING_TAC);;

(* The valuation of a finite product, for an additive valuation w.           *)

let VMU_W_PRODUCT = prove
 (`!(k:A ring) (w:A->real) (f:K->A) s.
        field k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        FINITE s /\
        (!i. i IN s ==> f i IN ring_carrier k /\ ~(f i = ring_0 k))
        ==> ~(ring_product k s f = ring_0 k) /\
            w(ring_product k s f) = sum s (\i. w(f i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th)))) THEN
  SUBGOAL_THEN `(w:A->real)(ring_1 k) = &0` ASSUME_TAC THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`ring_1 k:A`; `ring_1 k:A`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; SUM_CLAUSES; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(fun ih -> DISCH_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(f:K->A) a IN ring_carrier k /\ ~(f a = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; SUM_CLAUSES; RING_PRODUCT;
               INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN]);;

(* The sum of a permutation of 1..n.                                         *)

let VMU_TRIANGLE = prove
 (`!n. &2 * sum(1..n) (\i. &i) = &n * (&n + &1)`,
  INDUCT_TAC THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; ARITH_EQ; ARITH_RULE `1 <= SUC n`] THEN
  ASM_REWRITE_TAC[REAL_ADD_LDISTRIB; GSYM REAL_OF_NUM_SUC] THEN
  CONV_TAC REAL_RING);;

let VMU_SUM_PERM = prove
 (`!n (l:num->num).
        (!j. j IN 1..n ==> l j IN 1..n) /\
        (!i j. i IN 1..n /\ j IN 1..n /\ l i = l j ==> i = j)
        ==> &2 * sum(1..n) (\j. &(l j)) = &n * (&n + &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (l:num->num) (1..n) = 1..n` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum(1..n) (\j. &((l:num->num) j)) = sum(1..n) (\i. &i)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `sum(IMAGE (l:num->num) (1..n)) (\i. &i)` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF];
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[VMU_TRIANGLE]]);;

(* ------------------------------------------------------------------------- *)
(* The multiples of Q, and the product of the u_Q when Q is in E_0.          *)
(* ------------------------------------------------------------------------- *)

(* An odd prime p is 2 ((p - 1) DIV 2) + 1.                                  *)

(* The multiples j Q, 1 <= j <= n, of a point Q of order 2n + 1: points of   *)
(* order dividing 2n + 1 that are not 2-torsion.                             *)

let VMU_MULTIPLES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 Q n j.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = 2 * n + 1 /\
        j IN 1..n
        ==> ?x y. group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6)) Q j = SOME(x,y) /\
                  SOME(x,y) IN
                  ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   (2 * n + 1) /\
                  ~(ec_add (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6)
                     (SOME(x,y)) (SOME(x,y)) = NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "id")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "mul")))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `n:num`]
    VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6)`; `Q:(A#A)option`]
    GROUP_POW_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6)) Q j IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,
             ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
     (2 * n + 1)`
  MP_TAC THENL
   [REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW] THEN
    REMOVE_THEN "id" (SUBST1_TAC o SYM) THEN REWRITE_TAC[GROUP_POW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_add (k,ring_of_int k A1,ring_of_int k A2,
              ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
       (group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)) Q j)
       (group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)) Q j) = NONE)`
  MP_TAC THENL
   [USE_THEN "mul" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
    REMOVE_THEN "id" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `(j:num) IN 1..n` THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6)) Q j`
   (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST1_TAC)) THEN
  REPEAT DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
  ASM_REWRITE_TAC[]);;

(* A torsion point of E_0 of order prime to q that is not 2-torsion has      *)
(* 2 y + a1 x + a3 a unit at v: else -R and R have the same reduction.       *)

let VMU_E0_UNIT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m n x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\ ~(q divides n) /\
        SOME(x,y) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) n /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) /\
        ~(ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6)
           (SOME(x,y)) (SOME(x,y)) = NONE)
        ==> x IN v /\ y IN v /\
            ring_add k (ring_mul k (ring_of_num k 2) y)
             (ring_add k (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3))
            IN v /\
            ~(ring_add k (ring_mul k (ring_of_num k 2) y)
               (ring_add k (ring_mul k (ring_of_int k A1) x)
                           (ring_of_int k A3)) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `n:num`; `v:A->bool`; `m:A->bool`;
                 `x:A`; `y:A`] EC_TORSION_INTEGRAL_COPRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `v SUBSET ring_carrier (k:A ring)` THEN
    UNDISCH_TAC `(x:A) IN v` THEN UNDISCH_TAC `(y:A) IN v` THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MRA_MEM_TAC; DISCH_TAC] THEN
  UNDISCH_TAC
   `~(ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
       (SOME(x,y)) (SOME(x:A,y)) = NONE)` THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC
   `SOME(x,y) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int (k:A ring) A6) n` THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) =
    SOME(x:A,y)`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THENL
   [ALL_TAC;
    MATCH_MP_TAC EC_ADD_NEG THEN ASM_REWRITE_TAC[RING_OF_INT]] THEN
  MATCH_MP_TAC MRB_VREDUCE_TORS_INJ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                        `A6:int`; `q:num`; `n:num`; `v:A->bool`;
                        `m:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
    MATCH_MP_TAC EC_TORSION_NEG THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
    ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `NONE:(A#A)option`; `SOME(x:A,y:A)`]
      MRE_ZERO_COMPONENT_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CONJUNCT1 ec_curve] THEN
      REWRITE_TAC[ec_zero_component];
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ec_neg] THEN
  SUBGOAL_THEN
   `ring_neg k (ring_add k y (ring_add k (ring_mul k (ring_of_int k A1) x)
                                         (ring_of_int k A3))) IN (v:A->bool)`
  ASSUME_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_vreduce; option_INJ; PAIR_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_neg k (ring_add k y (ring_add k (ring_mul k (ring_of_int k A1) x)
                                          (ring_of_int k A3))):A`;
    `y:A`] o last o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k
     (ring_neg k (ring_add k y (ring_add k (ring_mul k (ring_of_int k A1) x)
                                           (ring_of_int k A3)))) y =
    ring_neg k (ring_add k (ring_mul k (ring_of_num k 2) y)
                  (ring_add k (ring_mul k (ring_of_int k A1) x)
                              (ring_of_int (k:A ring) A3)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `A3:int`] RING_OF_INT) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    MRA_MEM_TAC]);;

(* VMU_PROD_E0: Q in E_0. Every u_Q is a unit, so their product is.          *)

let VMU_PROD_E0 = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
        ==> ring_product k
              (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                Q
                ((p - 1) DIV 2))
              (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)) IN v /\
             ~(ring_product k
                (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                  Q
                  ((p - 1) DIV 2))
                (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = (p - 1) DIV 2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN v /\ ~(z IN m)`]
    RING_PRODUCT_CLOSED)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_1];
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_MUL];
      MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN
      EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ec_summing_set; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `Q:(A#A)option`; `n:num`; `j:num`]
    VMU_MULTIPLES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[ec_coords; ec_velu_uq; ec_vgy] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `x:A`; `y:A`] VMU_E0_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[DIVIDES_PRIME_PRIME];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `SOME(x:A,y:A)`)) THEN
      MATCH_MP_TAC MRE_ZERO_COMPONENT_POW THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                     `A6:int`] MRE_GROUP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `(Q:(A#A)option) IN
        group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6))` THEN
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = ring_add k (ring_mul k (ring_of_num k 2) y)
         (ring_add k (ring_mul k (ring_of_int k A1) x)
                     (ring_of_int (k:A ring) A3))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `v SUBSET ring_carrier (k:A ring)` THEN
    UNDISCH_TAC `(z:A) IN v` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_neg k z) 2 = ring_mul k z (z:A)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(z:A) IN ring_carrier k` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_MUL];
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Q outside E_0: u_Q at a shallow point near the node.                      *)
(* ------------------------------------------------------------------------- *)

(* Multiples of n-torsion points are n-torsion.                              *)

let VMU_TORS_POW = prove
 (`!f a1 a2 a3 a4 a6:A n t R.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        R IN ec_tors(f,a1,a2,a3,a4,a6) n
        ==> group_pow (ec_group(f,a1,a2,a3,a4,a6)) R t IN
            ec_tors(f,a1,a2,a3,a4,a6) n`,
  REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_TORSION_POW THEN ASM_REWRITE_TAC[]);;

(* j Q - i Q = (j - i) Q and j Q + i Q = (j + i) Q.                          *)

let VMU_GROUP_SUB_ADD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 Q i j.
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) Q /\
        i <= j
        ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) Q j)
             (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6)
               (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6)) Q i)) =
            group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)) Q (j - i) /\
            ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)
             (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) Q j)
             (group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) Q i) =
            group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)) Q (j + i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(Q:(A#A)option) IN
    group_carrier(ec_group(k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)))))))))) THEN
  ASM_SIMP_TAC[GROUP_POW_SUB; GROUP_POW_ADD; group_div]);;

(* A field identity: with u = b X^2 + 4 X^3 - 4 F and z = 1 / X^2,           *)
(* u z - b = 4 X - 4 F z.                                                    *)

let VMU_DIV_ID = prove
 (`!r b xx ff z:A.
        b IN ring_carrier r /\ xx IN ring_carrier r /\ ff IN ring_carrier r /\
        z IN ring_carrier r /\ ring_mul r (ring_pow r xx 2) z = ring_1 r
        ==> ring_sub r
             (ring_mul r
               (ring_sub r (ring_add r (ring_mul r b (ring_pow r xx 2))
                                       (ring_mul r (ring_of_num r 4)
                                                   (ring_pow r xx 3)))
                           (ring_mul r (ring_of_num r 4) ff)) z) b =
            ring_sub r (ring_mul r (ring_of_num r 4) xx)
                       (ring_mul r (ring_of_num r 4) (ring_mul r ff z))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* Labels for the conjuncts of an antecedent ("" for an unlabelled one).     *)

let VMU_LABEL_TAC (names:string list) : thm_tactic =
  fun th -> EVERY (map2 (fun s c -> if s = "" then ASSUME_TAC c
                                    else LABEL_TAC s c)
                        names (CONJUNCTS th));;

(* The core of the valuation of u_Q at a shallow point: with                 *)
(* u = b X^2 + 4 X^3 - 4 F, b a unit, X in m and 2 w(X) < w(F), u / X^2 is   *)
(* a unit, so w(u) = 2 w(X).                                                 *)

let VMU_UQ_W_CORE = prove
 (`!(k:A ring) v m (w:A->real) u xx ff b.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        xx IN ring_carrier k /\ ~(xx = ring_0 k) /\ xx IN m /\
        ff IN ring_carrier k /\ ~(ff = ring_0 k) /\
        b IN v /\ ~(b IN m) /\
        &2 * w xx < w ff /\
        u = ring_sub k (ring_add k (ring_mul k b (ring_pow k xx 2))
                                   (ring_mul k (ring_of_num k 4)
                                               (ring_pow k xx 3)))
                       (ring_mul k (ring_of_num k 4) ff)
        ==> ring_div k ff (ring_pow k xx 2) IN m /\
            u IN ring_carrier k /\ ~(u = ring_0 k) /\
            w u = &2 * w xx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC ["vs"; "mx"; "mul"; "v"; "m"; ""; ""; ""; "";
                            ""; ""; ""; ""; "ueq"]) THEN
  REMOVE_THEN "ueq" (LABEL_TAC "ueq" o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(VMU_LABEL_TAC ["pow"; ""; "divv"; "divm"]) THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `v SUBSET ring_carrier (k:A ring)` THEN
    UNDISCH_TAC `(b:A) IN v` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (xx:A) 2 IN ring_carrier k /\
                ~(ring_pow k xx 2 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `w(ring_pow k (xx:A) 2) = &2 * w xx` ASSUME_TAC THENL
   [USE_THEN "pow" (MP_TAC o SPECL [`xx:A`; `2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k ff (ring_pow k (xx:A) 2) IN m` ASSUME_TAC THENL
   [USE_THEN "divm" (MP_TAC o SPECL [`ff:A`; `ring_pow k (xx:A) 2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "ueq" (SUBST1_TAC o SYM) THEN RING_CARRIER_TAC;
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `z = ring_inv k (ring_pow k (xx:A) 2)` THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier k /\
                ring_mul k (ring_pow k xx 2) z = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k (ring_div k u (ring_pow k (xx:A) 2)) b IN m`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_div] THEN USE_THEN "ueq" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A`; `xx:A`; `ff:A`; `z:A`]
      VMU_DIV_ID) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `ring_div k ff (ring_pow k (xx:A) 2) IN m` THEN
    ASM_REWRITE_TAC[ring_div] THEN DISCH_TAC THEN MRA_MEM_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = ring_div k u (ring_pow k (xx:A) 2)` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN v /\ ~(d IN m)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `d = ring_add k (ring_sub k d b) (b:A)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(d:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(b:A) IN ring_carrier k` THEN
        REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
        REPEAT DISCH_TAC THEN RING_TAC;
        MRA_MEM_TAC];
      DISCH_TAC THEN
      UNDISCH_TAC `~(b IN (m:A->bool))` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `b = ring_sub k d (ring_sub k d (b:A))`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(d:A) IN ring_carrier k` THEN
        UNDISCH_TAC `(b:A) IN ring_carrier k` THEN
        REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
        REPEAT DISCH_TAC THEN RING_TAC;
        MRA_MEM_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((d:A) IN m)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `d = ring_0 (k:A ring)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> rand(concl th) = `d:A`)) THEN
    ASM_REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_MUL_LZERO];
    ASM_REWRITE_TAC[]] THEN
  USE_THEN "divv" (MP_TAC o SPECL [`u:A`; `ring_pow k (xx:A) 2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "divm" (MP_TAC o SPECL [`u:A`; `ring_pow k (xx:A) 2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* For a shallow point (x,y) near the node: F0 / X^2 is in m, and            *)
(* w(u_Q) = 2 w(X).                                                          *)

let VMU_UQ_W = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y)) /\
        ring_sub k x x0 IN m /\ ~(x = x0) /\
        &2 * w(ring_sub k x x0) <
        w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
        ==> ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
             (ring_pow k (ring_sub k x x0) 2) IN m /\
            ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) (x,y)
            IN ring_carrier k /\
            ~(ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) (x,y) = ring_0 k) /\
            w(ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) (x,y)) =
            &2 * w(ring_sub k x x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (x,y) =
    ring_sub k
     (ring_add k
       (ring_mul k
         (ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                     (ring_mul k (ring_of_num k 12) x0))
         (ring_pow k (ring_sub k x x0) 2))
       (ring_mul k (ring_of_num k 4) (ring_pow k (ring_sub k x x0) 3)))
     (ring_mul k (ring_of_num k 4)
       (ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [ec_critical_centre]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
    REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL ZCC_INT_INVARIANTS));
                ec_centre_value] THEN
    MATCH_MP_TAC VMU_UQ_CENTRE THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
    `ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (x:A,y:A)`;
    `ring_sub k x (x0:A)`;
    `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0)`;
    `ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                (ring_mul k (ring_of_num k 12) (x0:A))`] VMU_UQ_W_CORE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_critical_centre]) THEN
  ASM_REWRITE_TAC[] THEN MRA_MEM_TAC);;

(* ------------------------------------------------------------------------- *)
(* Q outside E_0: the levels of the multiples of Q are distinct.             *)
(* ------------------------------------------------------------------------- *)

(* At a critical centre, Delta and F0 have the same valuation.               *)

let VMU_W_DISC = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real).
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x))
        ==> ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))
            IN ring_carrier k /\
            ~(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
              ring_0 k) /\
            w(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
            w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
            &0 < w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC ["";""; ""; ""; ""; ""; ""; "mul"; "v"; "m"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
      ring_0 (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    EC_CRITICAL_CENTRE_DISC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "deq"))) o CONJUNCT2) THEN
  SUBGOAL_THEN `(u0:A) IN ring_carrier k /\ ~(u0 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `v SUBSET ring_carrier (k:A ring)` THEN
      UNDISCH_TAC `(u0:A) IN v` THEN SET_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~((u0:A) IN m)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `w(u0:A) = &0` ASSUME_TAC THENL
   [USE_THEN "v" (MP_TAC o SPEC `u0:A`) THEN
    USE_THEN "m" (MP_TAC o SPEC `u0:A`) THEN
    REMOVE_THEN "v" (K ALL_TAC) THEN REMOVE_THEN "m" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "deq" (fun deq ->
    REWRITE_TAC[RING_OF_INT] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [SUBST1_TAC deq; ALL_TAC]) THENL
   [USE_THEN "mul" (MP_TAC o SPECL
     [`ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`; `u0:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REMOVE_THEN "m" (MP_TAC o SPEC
     `ec_centre_value k (A1,A2,A3,A4,A6) (x0:A,y0:A)`) THEN
    ASM_REWRITE_TAC[]]);;

(* The multiples t Q, 0 < t < p, of a p-torsion point outside E_0: shallow   *)
(* points near the node with p w(X) = l w(F0), 1 <= l, 2 l < p, and          *)
(* w(u_Q) = 2 w(X).                                                          *)

let VMU_LEVEL_FACTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) p Q t.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        prime p /\ ~(p = 2) /\
        Q IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q /\
        0 < t /\ t < p
        ==> ?x y l.
              group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) Q t = SOME(x,y) /\
              ring_sub k x x0 IN m /\ ~(x = x0) /\
              ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
               (ring_pow k (ring_sub k x x0) 2) IN m /\
              1 <= l /\ 2 * l < p /\
              &p * w(ring_sub k x x0) =
              &l * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
              ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) (x,y) IN ring_carrier k /\
              ~(ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) (x,y) = ring_0 k) /\
              w(ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) (x,y)) =
              &2 * w(ring_sub k x x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `p:num`; `Q:(A#A)option`; `t:num`]
    MRE_TORSION_SHALLOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`; `p:num`; `x:A`; `y:A`] MRE_TORSION_W) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
    MATCH_MP_TAC VMU_TORS_POW THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
    ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VMU_UQ_W THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* Two multiples i Q, j Q (0 < i < j, i + j < p) of a p-torsion point Q      *)
(* outside E_0 never have the same level: by the branch dichotomy, j Q - i Q *)
(* or j Q + i Q would be in E_0, and then so would Q.                        *)

let VMU_LEVEL_DISTINCT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 (w:A->real) p Q i j x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0,y0) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        prime p /\
        Q IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q /\
        0 < i /\ i < j /\ i + j < p /\
        group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) Q j = SOME(x1,y1) /\
        group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) Q i = SOME(x2,y2) /\
        ring_sub k x1 x0 IN m /\ ~(x1 = x0) /\
        ring_sub k x2 x0 IN m /\ ~(x2 = x0) /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x1 x0) 2) IN m /\
        ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
         (ring_pow k (ring_sub k x2 x0) 2) IN m /\
        w(ring_sub k x1 x0) = w(ring_sub k x2 x0)
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC
   [""; ""; ""; ""; ""; ""; ""; "mul"; "v"; "m"; ""; "tors"; "nz";
    ""; ""; ""; "p1"; "p2"; ""; ""; ""; ""; ""; ""; "weq"]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`]
    MRE_SETUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; "divv"; "divm"]) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) Q`
  ASSUME_TAC THENL
   [USE_THEN "tors" MP_TAC THEN SIMP_TAC[ec_tors; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) (SOME(x1,y1)) /\
    ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) (SOME(x2,y2))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "p1" (SUBST1_TAC o SYM) THEN USE_THEN "p2" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`] (ISPEC `k:A ring`
      VMU_TORS_POW)) THEN
    DISCH_THEN(fun th -> MP_TAC(SPECL [`i:num`; `Q:(A#A)option`] th) THEN
                         MP_TAC(SPECL [`j:num`; `Q:(A#A)option`] th)) THEN
    ASM_REWRITE_TAC[RING_OF_INT; GXA_EC_DISC_INT_EQ; RING_OF_INT_EQ_0;
                    INT_DIVIDES_ZERO] THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k x1 x0 IN ring_carrier k /\ ~(ring_sub k x1 x0 = ring_0 k) /\
    ring_sub k x2 x0 IN ring_carrier k /\ ~(ring_sub k x2 (x0:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (SOME(x1:A,y1:A))`;
      `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (SOME(x2:A,y2:A))`] THEN
    REWRITE_TAC[ec_curve] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_sub k x1 x0) (ring_sub k x2 x0) IN v /\
    ~(ring_div k (ring_sub k x1 x0) (ring_sub k x2 (x0:A)) IN m)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "divv" (MP_TAC o SPECL
     [`ring_sub k x1 (x0:A)`; `ring_sub k x2 (x0:A)`]) THEN
    USE_THEN "divm" (MP_TAC o SPECL
     [`ring_sub k x1 (x0:A)`; `ring_sub k x2 (x0:A)`]) THEN
    REMOVE_THEN "divv" (K ALL_TAC) THEN REMOVE_THEN "divm" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x1:A`; `y1:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `x2:A`; `y2:A`] EC_NODE_SLOPE_SHALLOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `~(p = 1) /\ 0 < (j:num) - i /\ j - i < p /\ 0 < j + i /\ j + i < p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `prime p` THEN MESON_TAC[PRIME_1]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`0 < (i:num)`; `(i:num) < j`; `(i:num) + j < p`]
    THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_sub k (ring_div k (ring_sub k y1 y0) (ring_sub k x1 x0))
     (ring_div k (ring_sub k y2 y0) (ring_sub k x2 (x0:A))) IN m`
  THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      EC_ZERO_COMPONENT_SUB_BRANCH_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    USE_THEN "p1" (SUBST1_TAC o SYM) THEN USE_THEN "p2" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `Q:(A#A)option`; `i:num`; `j:num`]
      VMU_GROUP_SUB_ADD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[LT_IMP_LE]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN DISCH_TAC THEN
    USE_THEN "nz" MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MRE_ZERO_COMPONENT_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `p:num`; `(j:num) - i`] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_LT];
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
      EC_ZERO_COMPONENT_ADD_BRANCH_NE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    USE_THEN "p1" (SUBST1_TAC o SYM) THEN USE_THEN "p2" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `Q:(A#A)option`; `i:num`; `j:num`]
      VMU_GROUP_SUB_ADD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[LT_IMP_LE]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN DISCH_TAC THEN
    USE_THEN "nz" MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MRE_ZERO_COMPONENT_COPRIME THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `p:num`; `(j:num) + i`] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_LT]]);;

(* ------------------------------------------------------------------------- *)
(* Q outside E_0: the product of the u_Q, and the first target.              *)
(* ------------------------------------------------------------------------- *)

(* The bookkeeping: if p w(u_j) = 2 l_j w(d) with the l_j a permutation of   *)
(* 1..n (p = 2n + 1), then (prod u)^(4p) / d^(p^2 - 1) is a unit.            *)

let VMU_PROD_CORE = prove
 (`!(k:A ring) v m (w:A->real) (c:num->A#A) (u:A#A->A) l n d.
        field k /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN v <=> &0 <= w x)) /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> (x IN m <=> &0 < w x)) /\
        d IN ring_carrier k /\ ~(d = ring_0 k) /\
        (!i j. i IN 1..n /\ j IN 1..n /\ c i = c j ==> i = j) /\
        (!j. j IN 1..n ==> l j IN 1..n) /\
        (!i j. i IN 1..n /\ j IN 1..n /\ l i = l j ==> i = j) /\
        (!j. j IN 1..n
             ==> u(c j) IN ring_carrier k /\ ~(u(c j) = ring_0 k) /\
                 &(2 * n + 1) * w(u(c j)) = &2 * &(l j) * w d)
        ==> ring_div k (ring_pow k (ring_product k (IMAGE c (1..n)) u)
                                   (4 * (2 * n + 1)))
                       (ring_pow k d ((2 * n + 1) EXP 2 - 1)) IN v /\
            ~(ring_div k (ring_pow k (ring_product k (IMAGE c (1..n)) u)
                                     (4 * (2 * n + 1)))
                         (ring_pow k d ((2 * n + 1) EXP 2 - 1)) IN m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC ["fld"; "mul"; "v"; "m"; ""; ""; "cinj"; "lran";
                            "linj"; "uc"]) THEN
  MP_TAC(ISPECL [`n:num`; `l:num->num`] VMU_SUM_PERM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REMOVE_THEN "lran" (K ALL_TAC) THEN REMOVE_THEN "linj" (K ALL_TAC) THEN
  REMOVE_THEN "cinj" (fun th -> MP_TAC(MATCH_MP
   (ISPECL [`c:num->A#A`; `\a:A#A. (w:A->real)((u:A#A->A) a)`; `1..n`]
      SUM_IMAGE) th)) THEN
  REWRITE_TAC[o_DEF] THEN BETA_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(VMU_LABEL_TAC ["pow"; ""; "divv"; "divm"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `u:A#A->A`;
                 `IMAGE (c:num->A#A) (1..n)`] VMU_W_PRODUCT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "uc" (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = ring_product (k:A ring) (IMAGE (c:num->A#A) (1..n)) (u:A#A->A)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(P:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN `&(2 * n + 1) * w(P:A) = w(d:A) * (&n * (&n + &1))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    TRANS_TAC EQ_TRANS `sum(1..n) (\j. (&2 * w(d:A)) * &((l:num->num) j))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN REMOVE_THEN "uc" (MP_TAC o SPEC `j:num`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[SUM_LMUL] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        can (find_term ((=) `l:num->num`)) (concl th))) THEN
      CONV_TAC REAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(4 * (2 * n + 1)) * w(P:A) = &((2 * n + 1) EXP 2 - 1) * w(d:A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&((2 * n + 1) EXP 2 - 1) = &((2 * n + 1) EXP 2) - &1`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
      REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; EXP_EQ_0] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `&(2 * n + 1) * w(P:A) = w(d:A) * (&n * (&n + &1))` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_POW] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k P (4 * (2 * n + 1)) IN ring_carrier k /\
    ~(ring_pow k P (4 * (2 * n + 1)) = ring_0 k) /\
    ring_pow k d ((2 * n + 1) EXP 2 - 1) IN ring_carrier k /\
    ~(ring_pow k d ((2 * n + 1) EXP 2 - 1) = ring_0 (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  USE_THEN "divv" (MP_TAC o SPECL
   [`ring_pow k P (4 * (2 * n + 1)):A`;
    `ring_pow k d ((2 * n + 1) EXP 2 - 1):A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "divm" (MP_TAC o SPECL
   [`ring_pow k P (4 * (2 * n + 1)):A`;
    `ring_pow k d ((2 * n + 1) EXP 2 - 1):A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "pow" (fun th ->
    MP_TAC(SPECL [`P:A`; `4 * (2 * (n:num) + 1)`] th) THEN
    MP_TAC(SPECL [`d:A`; `(2 * n + 1) EXP 2 - 1`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* VMU_PROD_NOT_E0: Q outside E_0. The levels of Q, ..., nQ are distinct     *)
(* and in 1..n, so they are 1..n.                                            *)

let VMU_PROD_NOT_E0 = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
        ==> ring_div k
              (ring_pow k
                (ring_product k
                  (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6)
                    Q
                    ((p - 1) DIV 2))
                  (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)))
                (4 * p))
                  (ring_pow k (ring_of_int k
                                (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                    (p EXP 2 - 1)) IN v /\
                 ~(ring_div k
                    (ring_pow k
                      (ring_product k
                        (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6)
                          Q
                          ((p - 1) DIV 2))
                        (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6)))
                      (4 * p))
                    (ring_pow k (ring_of_int k
                                  (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                      (p EXP 2 - 1)) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = (p - 1) DIV 2` THEN DISCH_THEN SUBST_ALL_TAC THEN
  (* the critical centre and the valuation *)
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` (fun th ->
    SUBGOAL_THEN `ec_critical_centre k (v,m) (A1,A2,A3,A4,A6) (x0:A,y0:A)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_critical_centre; ec_centre_value] THEN SMT_TAC[th];
      ALL_TAC]))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (VMU_LABEL_TAC ["mul"; "v"; "m"; ""]))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`; `y0:A`;
                 `w:A->real`] VMU_W_DISC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* Q is (2n+1)-torsion *)
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) Q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(Q:(A#A)option) IN
      group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:(A#A)option) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (2 * n + 1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6)`; `Q:(A#A)option`]
      GROUP_POW_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the levels *)
  SUBGOAL_THEN
   `!j. j IN 1..n
        ==> ?x y l.
              group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)) Q j = SOME(x,y) /\
              ring_sub k x x0 IN m /\ ~(x = x0) /\
              ring_div k (ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0))
               (ring_pow k (ring_sub k x x0) 2) IN m /\
              1 <= l /\ 2 * l < 2 * n + 1 /\
              &(2 * n + 1) * w(ring_sub k x x0) =
              &l * w(ec_centre_value k (A1,A2,A3,A4,A6) (x0,y0)) /\
              ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) (x,y) IN ring_carrier k /\
              ~(ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) (x,y) = ring_0 k) /\
              w(ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) (x,y)) =
              &2 * w(ring_sub k x (x0:A))`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `w:A->real`; `2 * (n:num) + 1`; `Q:(A#A)option`;
                   `j:num`] VMU_LEVEL_FACTS) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(j:num) IN 1..n` THEN REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:num->A` (X_CHOOSE_THEN `ys:num->A`
   (X_CHOOSE_THEN `l:num->num` (LABEL_TAC "pts")))) THEN
  (* distinct levels *)
  SUBGOAL_THEN
   `!a b. a IN 1..n /\ b IN 1..n /\ a < b ==> ~((l:num->num) a = l b)`
  (LABEL_TAC "dist") THENL
   [MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pts" (MP_TAC o SPEC `b:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `w:A->real`; `2 * (n:num) + 1`; `Q:(A#A)option`;
                   `a:num`; `b:num`; `(xs:num->A) b`; `(ys:num->A) b`;
                   `(xs:num->A) a`; `(ys:num->A) a`] VMU_LEVEL_DISTINCT) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MAP_EVERY UNDISCH_TAC [`(a:num) IN 1..n`; `(b:num) IN 1..n`] THEN
        REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC) THEN
    SUBGOAL_THEN
     `&(2 * n + 1) * w(ring_sub k ((xs:num->A) b) x0) =
      &(2 * n + 1) * w(ring_sub k ((xs:num->A) a) x0)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_EQ_MUL_LCANCEL; REAL_OF_NUM_EQ;
                  ARITH_RULE `~(2 * (n:num) + 1 = 0)`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN 1..n /\ j IN 1..n /\ (l:num->num) i = l j ==> i = j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM LE_ANTISYM; GSYM NOT_LT] THEN CONJ_TAC THEN
    DISCH_TAC THENL
     [REMOVE_THEN "dist" (MP_TAC o SPECL [`j:num`; `i:num`]);
      REMOVE_THEN "dist" (MP_TAC o SPECL [`i:num`; `j:num`])] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the bookkeeping *)
  REWRITE_TAC[ec_summing_set] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`;
    `\j. ec_coords(group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int (k:A ring) A6)) Q j)`;
    `ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int (k:A ring) A6)`;
    `l:num->num`; `n:num`;
    `ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)):A`]
   VMU_PROD_CORE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `Q:(A#A)option`; `n:num`]
      VLA_EC_CYCLIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT; GXA_EC_DISC_INT_EQ];
      DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS)] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pts" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pts" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    UNDISCH_TAC
     `ec_coords(group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int (k:A ring) A6)) Q i) =
      ec_coords(group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int (k:A ring) A6)) Q j)` THEN
    ASM_REWRITE_TAC[ec_coords; option_INJ];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    UNDISCH_TAC `(j:num) IN 1..n` THEN REWRITE_TAC[IN_NUMSEG] THEN
    MAP_EVERY UNDISCH_TAC
     [`1 <= (l:num->num) j`; `2 * (l:num->num) j < 2 * n + 1`] THEN
    ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[ec_coords] THEN
    MATCH_MP_TAC(REAL_RING
     `!a b c:real. a * b = c ==> a * (&2 * b) = &2 * c`) THEN
    ASM_REWRITE_TAC[]]);;

(* The first target.                                                         *)

let EC_VELU_PROD_UQ_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p
        ==> (ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
             ==> ring_product k
              (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                Q
                ((p - 1) DIV 2))
              (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)) IN v /\
             ~(ring_product k
                (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                 ring_of_int k A3,ring_of_int k A4,
                                 ring_of_int k A6)
                  Q
                  ((p - 1) DIV 2))
                (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)) IN m)) /\
            (~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
             ==> ring_div k
              (ring_pow k
                (ring_product k
                  (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6)
                    Q
                    ((p - 1) DIV 2))
                  (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)))
                (4 * p))
                  (ring_pow k (ring_of_int k
                                (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                    (p EXP 2 - 1)) IN v /\
                 ~(ring_div k
                    (ring_pow k
                      (ring_product k
                        (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6)
                          Q
                          ((p - 1) DIV 2))
                        (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6)))
                      (4 * p))
                    (ring_pow k (ring_of_int k
                                  (ec_disc(integer_ring,A1,A2,A3,A4,A6)))
                      (p EXP 2 - 1)) IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC VMU_PROD_E0; MATCH_MP_TAC VMU_PROD_NOT_E0] THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Q in E_0: reduction of the sum of the t_Q to the residue field.           *)
(* ------------------------------------------------------------------------- *)

(* The reduction v -> v/m in terms of the operations of k.                   *)

let VMU_RES_HOM = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!x y. x IN v /\ y IN v
                   ==> ring_coset (subring_generated k v) m (ring_add k x y) =
                       ring_add (quotient_ring (subring_generated k v) m)
                        (ring_coset (subring_generated k v) m x)
                        (ring_coset (subring_generated k v) m y)) /\
            (!x y. x IN v /\ y IN v
                   ==> ring_coset (subring_generated k v) m (ring_mul k x y) =
                       ring_mul (quotient_ring (subring_generated k v) m)
                        (ring_coset (subring_generated k v) m x)
                        (ring_coset (subring_generated k v) m y)) /\
            (!x n. x IN v
                   ==> ring_coset (subring_generated k v) m (ring_pow k x n) =
                       ring_pow (quotient_ring (subring_generated k v) m)
                        (ring_coset (subring_generated k v) m x) n) /\
            (!n. ring_coset (subring_generated k v) m (ring_of_num k n) =
                 ring_of_num (quotient_ring (subring_generated k v) m) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let hth = CONJUNCT1(CONJUNCT2 th) in
    MAP_EVERY (fun lem -> MP_TAC(MATCH_MP lem hth))
     [RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_POW;
      RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_ADD]) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
                  RING_OF_NUM_SUBRING_GENERATED] THEN
  SIMP_TAC[]);;

(* Reduction of t_Q at a point with coordinates in v.                        *)

let VMU_RES_TQ = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ y IN v
        ==> ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) (x,y) IN v /\
            ring_coset (subring_generated k v) m
             (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) (x,y)) =
            ec_velu_tq
             (quotient_ring (subring_generated k v) m,
              ring_of_int (quotient_ring (subring_generated k v) m) A1,
              ring_of_int (quotient_ring (subring_generated k v) m) A2,
              ring_of_int (quotient_ring (subring_generated k v) m) A3,
              ring_of_int (quotient_ring (subring_generated k v) m) A4,
              ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (ring_coset (subring_generated k v) m x,
              ring_coset (subring_generated k v) m y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_velu_tq; ec_vgx; ec_vgy] THEN MRA_MEM_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) v`;
    `quotient_ring (subring_generated (k:A ring) v) m`;
    `ring_coset (subring_generated (k:A ring) v) m`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `x:A`; `y:A`] VMU_HOM_TQ) THEN
  ASM_SIMP_TAC[IN_SUBRING_INT] THEN
  REWRITE_TAC[ec_velu_tq; ec_vgx; ec_vgy; RING_SUB_SUBRING_GENERATED;
              RING_POW_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
              CONJUNCT2 SUBRING_GENERATED] THEN
  SIMP_TAC[]);;

(* Reduction of the sum of the t_Q over a set of points with coordinates in  *)
(* v on which reduction is injective.                                        *)

let VMU_RES_SUM = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 s.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        FINITE s /\ (!p. p IN s ==> FST p IN v /\ SND p IN v) /\
        (!p p'. p IN s /\ p' IN s /\
                ring_coset (subring_generated k v) m (FST p) =
                ring_coset (subring_generated k v) m (FST p') /\
                ring_coset (subring_generated k v) m (SND p) =
                ring_coset (subring_generated k v) m (SND p')
                ==> p = p')
        ==> ring_sum k s
             (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)) IN v /\
            ring_coset (subring_generated k v) m
             (ring_sum k s
               (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6))) =
            ring_sum (quotient_ring (subring_generated k v) m)
             (IMAGE (\p. ring_coset (subring_generated k v) m (FST p),
                         ring_coset (subring_generated k v) m (SND p)) s)
             (ec_velu_tq
               (quotient_ring (subring_generated k v) m,
                ring_of_int (quotient_ring (subring_generated k v) m) A1,
                ring_of_int (quotient_ring (subring_generated k v) m) A2,
                ring_of_int (quotient_ring (subring_generated k v) m) A3,
                ring_of_int (quotient_ring (subring_generated k v) m) A4,
                ring_of_int (quotient_ring (subring_generated k v) m) A6))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; "crd"; "inj"]) THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `\p. ring_coset (subring_generated k v) (m:A->bool) (FST p),
         ring_coset (subring_generated k v) (m:A->bool) (SND p)`;
    `ec_velu_tq
      (quotient_ring (subring_generated k v) (m:A->bool),
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1,
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2,
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3,
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4,
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6)`;
    `s:A#A->bool`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN REMOVE_THEN "inj" MATCH_ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!p. p IN s
        ==> ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) p IN v /\
            ring_coset (subring_generated k v) m
             (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p) =
            ec_velu_tq
             (quotient_ring (subring_generated k v) m,
              ring_of_int (quotient_ring (subring_generated k v) m) A1,
              ring_of_int (quotient_ring (subring_generated k v) m) A2,
              ring_of_int (quotient_ring (subring_generated k v) m) A3,
              ring_of_int (quotient_ring (subring_generated k v) m) A4,
              ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (ring_coset (subring_generated k v) m (FST p),
              ring_coset (subring_generated k v) (m:A->bool) (SND p))`
  (LABEL_TAC "tq") THENL
   [REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    MATCH_MP_TAC VMU_RES_TQ THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "crd" (MP_TAC o SPEC `(x:A,y:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN v`]
      RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k s
     (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,
                  ring_of_int k A6)) =
    ring_sum (subring_generated k v) s
     (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,
                  ring_of_int (k:A ring) A6))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o ISPECL
   [`ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                 ring_of_int k A3,ring_of_int k A4,
                 ring_of_int (k:A ring) A6)`; `s:A#A->bool`] o
   MATCH_MP RING_HOMOMORPHISM_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Q in E_0: the reduced summing set and the order of the reduction of Q.    *)
(* ------------------------------------------------------------------------- *)

let VMU_RES_SUMMING = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
        ==> FINITE (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) Q ((p - 1) DIV 2)) /\
            (!P. P IN ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) Q ((p - 1) DIV 2)
                 ==> FST P IN v /\ SND P IN v) /\
            (!P P'. P IN ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                         ring_of_int k A3,ring_of_int k A4,
                                         ring_of_int k A6) Q ((p - 1) DIV 2) /\
                    P' IN ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                          ring_of_int k A3,ring_of_int k A4,
                                          ring_of_int k A6) Q
                           ((p - 1) DIV 2) /\
                    ring_coset (subring_generated k v) m (FST P) =
                    ring_coset (subring_generated k v) m (FST P') /\
                    ring_coset (subring_generated k v) m (SND P) =
                    ring_coset (subring_generated k v) m (SND P')
                    ==> P = P') /\
            ec_summing_set
             (quotient_ring (subring_generated k v) m,
              ring_of_int (quotient_ring (subring_generated k v) m) A1,
              ring_of_int (quotient_ring (subring_generated k v) m) A2,
              ring_of_int (quotient_ring (subring_generated k v) m) A3,
              ring_of_int (quotient_ring (subring_generated k v) m) A4,
              ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (ec_vreduce k v m Q) ((p - 1) DIV 2) =
            IMAGE (\P. ring_coset (subring_generated k v) m (FST P),
                       ring_coset (subring_generated k v) m (SND P))
                  (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) Q ((p - 1) DIV 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = (p - 1) DIV 2` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(q divides 2 * n + 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) Q`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(Q:(A#A)option) IN
      group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN 1..n
        ==> ?x y. group_pow (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int (k:A ring) A6)) Q j =
                  SOME(x:A,y:A) /\
                  x IN v /\ y IN v /\
                  SOME(x,y) IN
                  ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   (2 * n + 1) /\
                  ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y))`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `Q:(A#A)option`; `n:num`; `j:num`]
      VMU_MULTIPLES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x:A,y:A))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
      MATCH_MP_TAC MRE_ZERO_COMPONENT_POW THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `2 * (n:num) + 1`; `v:A->bool`;
                   `m:A->bool`; `x:A`; `y:A`] EC_TORSION_INTEGRAL_COPRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:num->A` (X_CHOOSE_THEN `ys:num->A`
   (LABEL_TAC "pts"))) THEN
  REWRITE_TAC[ec_summing_set] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[ec_coords];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pts" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[ec_coords] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `SOME((xs:num->A) i,(ys:num->A) i) = SOME(xs j,ys j)`
    MP_TAC THENL
     [MATCH_MP_TAC MRB_VREDUCE_TORS_INJ THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
        `q:num`; `2 * (n:num) + 1`; `v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[ec_vreduce];
      REWRITE_TAC[option_INJ]];
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `!s (f:K->L) g. (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`)
    THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `Q:(A#A)option`] MRB_VREDUCE_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2(SPEC `j:num` th))]) THEN
    USE_THEN "pts" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[ec_coords; ec_vreduce]]);;

let VMU_RES_ORDER = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
        ==> ec_vreduce k v m Q IN
            group_carrier
             (ec_group
               (quotient_ring (subring_generated k v) m,
                ring_of_int (quotient_ring (subring_generated k v) m) A1,
                ring_of_int (quotient_ring (subring_generated k v) m) A2,
                ring_of_int (quotient_ring (subring_generated k v) m) A3,
                ring_of_int (quotient_ring (subring_generated k v) m) A4,
                ring_of_int (quotient_ring (subring_generated k v) m) A6)) /\
            group_element_order
             (ec_group
               (quotient_ring (subring_generated k v) m,
                ring_of_int (quotient_ring (subring_generated k v) m) A1,
                ring_of_int (quotient_ring (subring_generated k v) m) A2,
                ring_of_int (quotient_ring (subring_generated k v) m) A3,
                ring_of_int (quotient_ring (subring_generated k v) m) A4,
                ring_of_int (quotient_ring (subring_generated k v) m) A6))
             (ec_vreduce k v m Q) = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(q divides p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; ""; ""; ""; "car"; "id"; ""; ""]) THEN
  SUBGOAL_THEN
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) Q`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(Q:(A#A)option) IN
      group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,
                         ring_of_int (k:A ring) A6)) Q p = NONE`
  ASSUME_TAC THENL
   [USE_THEN "id" (SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> is_eq(concl th) && rand(concl th) = `p:num`)) THEN
    MATCH_MP_TAC GROUP_POW_ELEMENT_ORDER THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Q:(A#A)option = NONE)` ASSUME_TAC THENL
   [USE_THEN "id" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`ec_group (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6)`; `Q:(A#A)option`]
      GROUP_ELEMENT_ORDER_EQ_1) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  REMOVE_THEN "car" (K ALL_TAC) THEN REMOVE_THEN "id" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `Q:(A#A)option`; `Q:(A#A)option`]
    EC_ZERO_COMPONENT_REDUCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       MP_TAC(last(CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(?x y. Q = SOME(x:A,y:A) /\ ~(x IN v))`
  (fun th -> REWRITE_TAC[th]) THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `x:A`; `y:A`] EC_TORSION_INTEGRAL_COPRIME) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
      ASM_REWRITE_TAC[ec_tors; IN_ELIM_THM];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INT] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN] THEN
  MP_TAC(ISPECL
   [`ec_group
      (quotient_ring (subring_generated k v) (m:A->bool),
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1,
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2,
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3,
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4,
       ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6)`;
    `ec_vreduce k v m (Q:(A#A)option)`; `p:num`]
    GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `Q:(A#A)option`] MRB_VREDUCE_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2(SPEC `p:num` th))]) THEN
  ASM_REWRITE_TAC[ec_vreduce]);;

(* ------------------------------------------------------------------------- *)
(* c4 of the quotient is a unit (the second target).                         *)
(* ------------------------------------------------------------------------- *)

(* An integer reduces to 0 in the residue field iff q divides it.            *)

let VMU_RES_INT = prove
 (`!(k:A ring) v m q.
        prime q /\ valuation_lies_over k (v,m) q
        ==> !z. ring_of_int (quotient_ring (subring_generated k v) m) z =
                ring_0 (quotient_ring (subring_generated k v) m) <=>
                (&q:int) divides z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    SUBST1_TAC(SYM(SPEC `z:int` (el 2 cs))) THEN
    MP_TAC(SPEC `ring_of_int k z:A` (el 4 cs))) THEN
  ASM_SIMP_TAC[IN_SUBRING_INT]);;

(* p is a unit at a place over q <> p.                                       *)

let VMU_NUM_UNIT = prove
 (`!(k:A ring) v m q p.
        prime q /\ valuation_lies_over k (v,m) q /\ prime p /\ ~(p = q)
        ==> ring_of_num k p IN v /\ ~(ring_of_num k p IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_NUM; GSYM RING_OF_INT_OF_NUM; GSYM num_divides] THEN
  ASM_MESON_TAC[DIVIDES_PRIME_PRIME]);;

(* VMU_C4_E0: Q in E_0. The reduction of c4' is c4 of the Velu quotient of   *)
(* the nodal reduced curve, which is p^4 times its c4 (EC_VELU_NODAL).       *)

let VMU_C4_E0 = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
        ==> ec_c4
             (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
               (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                 Q
                 ((p - 1) DIV 2))) IN v /\
            ~(ec_c4
               (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                 (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                   Q
                   ((p - 1) DIV 2))) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] VMU_RES_HOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VMU_RES_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `p:num`]
    VMU_NUM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] VMU_RES_SUMMING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] VMU_RES_ORDER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  (* the nodal Velu quotient of the reduced curve *)
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`;
    `ec_vreduce k v m (Q:(A#A)option)`; `(p - 1) DIV 2`] EC_VELU_NODAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT; GXA_EC_DISC_INT_EQ; ZCC_INT_INVARIANTS];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`;
    `IMAGE (\P. ring_coset (subring_generated k v) m (FST P),
                ring_coset (subring_generated k v) m (SND P))
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int (k:A ring) A6)
             Q ((p - 1) DIV 2))`] VMU_VELU_C4) THEN
  REWRITE_TAC[RING_OF_INT; ZCC_INT_INVARIANTS] THEN
  DISCH_THEN SUBST1_TAC THEN
  (* the sum of the t_Q and its reduction *)
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `A1:int`; `A2:int`;
                 `A3:int`; `A4:int`; `A6:int`;
                 `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int (k:A ring) A6)
                   Q ((p - 1) DIV 2)`] VMU_RES_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* c4' over k *)
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,
                     ring_of_int (k:A ring) A6)
      Q ((p - 1) DIV 2)`] VMU_VELU_C4) THEN
  REWRITE_TAC[RING_OF_INT; ZCC_INT_INVARIANTS] THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `T0 = ring_sum k
          (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
            Q ((p - 1) DIV 2))
          (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,
                       ring_of_int (k:A ring) A6))` THEN
  ABBREV_TAC
   `T1 = ring_sum (quotient_ring (subring_generated k v) (m:A->bool))
          (IMAGE (\P. ring_coset (subring_generated k v) m (FST P),
                      ring_coset (subring_generated k v) m (SND P))
            (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int (k:A ring) A6)
              Q ((p - 1) DIV 2)))
          (ec_velu_tq
            (quotient_ring (subring_generated k v) m,
             ring_of_int (quotient_ring (subring_generated k v) m) A1,
             ring_of_int (quotient_ring (subring_generated k v) m) A2,
             ring_of_int (quotient_ring (subring_generated k v) m) A3,
             ring_of_int (quotient_ring (subring_generated k v) m) A4,
             ring_of_int (quotient_ring (subring_generated k v) m) A6))` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)) IN v /\
    ~(ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)) IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  ABBREV_TAC `C = ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)):A` THEN
  SUBGOAL_THEN
   `ring_add k C (ring_mul k (ring_of_num k 240) T0) IN v /\
    ring_mul k (ring_pow k (ring_of_num k p) 4) C IN v /\
    ~(ring_mul k (ring_pow k (ring_of_num k p) 4) (C:A) IN m)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [MRA_MEM_TAC; MRA_MEM_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k p IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MRA_VAL_POW_M THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `4`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k C (ring_mul k (ring_of_num k 240) T0))
               (ring_mul k (ring_pow k (ring_of_num k p) 4) (C:A)) IN m`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_add k C (ring_mul k (ring_of_num k 240) T0):A`;
      `ring_mul k (ring_pow k (ring_of_num k p) 4) (C:A)`] o
     check (fun th -> is_forall(concl th) &&
                      can (find_term ((=) `ring_sub (k:A ring)`))
                          (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    EXPAND_TAC "C" THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_POW; IN_SUBRING_NUM;
                 IN_SUBRING_INT];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  UNDISCH_TAC
   `~(ring_mul k (ring_pow k (ring_of_num k p) 4) (C:A) IN m)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k (ring_of_num k p) 4) (C:A) =
    ring_sub k (ring_add k C (ring_mul k (ring_of_num k 240) T0))
     (ring_sub k (ring_add k C (ring_mul k (ring_of_num k 240) T0))
                 (ring_mul k (ring_pow k (ring_of_num k p) 4) C))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(C:A) IN ring_carrier k /\ (T0:A) IN ring_carrier k`
    MP_TAC THENL
     [EXPAND_TAC "C" THEN EXPAND_TAC "T0" THEN
      REWRITE_TAC[RING_OF_INT; RING_SUM];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    STRIP_TAC THEN RING_TAC;
    MRA_MEM_TAC]);;

(* x = (x + y) - y.                                                          *)

(* VMU_C4_NOT_E0: Q outside E_0. Every t_Q = X (beta + 6 X) is in m, so      *)
(* c4' = c4 + 240 T is a unit.                                               *)

let VMU_C4_NOT_E0 = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        ~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
        ==> ec_c4
             (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
               (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                 Q
                 ((p - 1) DIV 2))) IN v /\
            ~(ec_c4
               (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                 (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                   Q
                   ((p - 1) DIV 2))) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n = (p - 1) DIV 2` THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `(Q:(A#A)option) IN
    ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) (2 * n + 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ec_group (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int (k:A ring) A6)`; `Q:(A#A)option`]
      GROUP_POW_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] MRE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(Q:(A#A)option) IN
      group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`]
    EC_CRITICAL_CENTRE_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
    `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
    `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                     ring_of_int k A3,ring_of_int k A4,
                     ring_of_int (k:A ring) A6)
      Q n`] VMU_VELU_C4) THEN
  REWRITE_TAC[RING_OF_INT; ZCC_INT_INVARIANTS] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum k
     (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
       Q n)
     (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int (k:A ring) A6)) IN m`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN m`]
      RING_SUM_CLOSED)) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_summing_set; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `Q:(A#A)option`; `n:num`; `j:num`]
      VMU_MULTIPLES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x:A,y:A))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> rand(concl th) = `SOME(x:A,y:A)`)) THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
                    (Q:(A#A)option)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC MRE_ZERO_COMPONENT_COPRIME THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `2 * (n:num) + 1`; `j:num`] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `0 < (j:num) /\ j < 2 * n + 1 /\ ~(2 * n + 1 = 1)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(j:num) IN 1..n` THEN REWRITE_TAC[IN_NUMSEG] THEN
        ARITH_TAC;
        ASM_SIMP_TAC[PRIME_COPRIME_LT]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) (SOME(x:A,y:A))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `SOME(x:A,y:A) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                 ring_of_int k A4,ring_of_int k A6) (2 * n + 1)` THEN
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
                   `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `x0:A`;
                   `y0:A`; `x:A`; `y:A`] EC_ZERO_COMPONENT_NODE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[ec_coords] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `x0:A`; `y0:A`; `x:A`; `y:A`]
      VMU_TQ_CENTRE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT] THEN
      MAP_EVERY UNDISCH_TAC
       [`v SUBSET ring_carrier (k:A ring)`; `(x0:A) IN v`; `(y0:A) IN v`] THEN
      SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ZCC_INT_INVARIANTS] THEN MRA_MEM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)) IN v /\
    ~(ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)) IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  CONJ_TAC THENL [MRA_MEM_TAC; DISCH_TAC] THEN
  UNDISCH_TAC
   `~(ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)) IN (m:A->bool))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)):A`;
    `ring_mul k (ring_of_num k 240)
      (ring_sum k
        (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
          Q n)
        (ec_velu_tq (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int (k:A ring) A6)))`]
    DLB_RING_SUB) THEN
  ANTS_TAC THENL
   [SIMP_TAC[RING_OF_INT; RING_MUL; RING_OF_NUM; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MRA_MEM_TAC);;

(* The second target.                                                        *)

let EC_VELU_C4_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p
        ==> ec_c4
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q
             ((p - 1) DIV 2))) IN v /\
            ~(ec_c4
               (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                 (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6)
                   Q
                   ((p - 1) DIV 2))) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (Q:(A#A)option)`
  THENL [MATCH_MP_TAC VMU_C4_E0; MATCH_MP_TAC VMU_C4_NOT_E0] THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant of the quotient is in m, and the rescaled integral       *)
(* model is multiplicative (the third target).                               *)
(* ------------------------------------------------------------------------- *)

(* The Velu quotient keeps a1, a2, a3.                                       *)

let VMU_QUOTIENT_TUPLE = prove
 (`!f a1 a2 a3 a4 a6:A s.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ?b4 b6. ec_velu_quotient(f,a1,a2,a3,a4,a6) s =
                    (f,a1,a2,a3,b4,b6) /\
                    b4 IN ring_carrier f /\ b6 IN ring_carrier f`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub f a4
      (ring_mul f (ring_of_num f 5)
         (ring_sum f s (ec_velu_tq(f,a1,a2,a3,a4,a6:A))))`;
    `ring_sub f
      (ring_sub f a6
        (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
           (ring_sum f s (ec_velu_tq(f,a1,a2,a3,a4,a6)))))
      (ring_mul f (ring_of_num f 7)
         (ring_sum f s (ec_velu_wq(f,a1,a2,a3,a4,a6:A))))`] THEN
  REWRITE_TAC[ec_velu_quotient; ec_b2] THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A#A->bool`;
                 `ec_velu_tq(f,a1,a2,a3,a4,a6:A)`] RING_SUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A#A->bool`;
                 `ec_velu_wq(f,a1,a2,a3,a4,a6:A)`] RING_SUM) THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THEN RING_CARRIER_TAC);;

(* z / (1/x)^n = z x^n in a field.                                           *)

let VMU_DIV_INV_POW = prove
 (`!f z x:A n.
        field f /\ z IN ring_carrier f /\ x IN ring_carrier f /\
        ~(x = ring_0 f)
        ==> ring_div f z (ring_pow f (ring_inv f x) n) =
            ring_mul f z (ring_pow f x n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_INV_POW; ring_div] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_INV_INV THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

(* VMU_DISC_M: at a multiplicative prime q <> p the discriminant of the      *)
(* quotient is in m: Delta' (prod u)^4 = Delta^p, and w(prod u) is 0 (Q in   *)
(* E_0) or (p^2 - 1) w(Delta) / 4p (Q outside E_0).                          *)

let VMU_DISC_M = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p
        ==> ec_disc
             (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
               (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6)
                 Q
                 ((p - 1) DIV 2))) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] EC_VELU_PROD_UQ_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "prod")] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] MRE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(VMU_LABEL_TAC [""; ""; ""; ""; ""; ""; "g1"; "g2"; "g3"; "g4"])
  THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["g1"; "g2"; "g3"; "g4"] THEN
  MP_TAC(SPEC `p:num` SSC_ODD_PRIME) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_DISC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `Q:(A#A)option`; `(p - 1) DIV 2`]
    EC_VELU_QUOTIENT_DISC_NZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`;
                 `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int (k:A ring) A6)
                   Q ((p - 1) DIV 2)`]
    (ISPEC `k:A ring` VMU_QUOTIENT_TUPLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b4:A` (X_CHOOSE_THEN `b6:A`
    (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ] THEN
  SUBGOAL_THEN
   `ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
    IN ring_carrier k /\
    ring_product k
     (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6)
       Q ((p - 1) DIV 2))
     (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,
                  ring_of_int (k:A ring) A6)) IN ring_carrier k /\
    ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) IN ring_carrier k /\
    ~(ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) = ring_0 k) /\
    ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)) IN m`
  MP_TAC THENL
   [REWRITE_TAC[RING_PRODUCT; RING_OF_INT] THEN
    ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0] THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `A2:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `A3:int`] RING_OF_INT) THEN
    REPEAT DISCH_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `P = ring_product k
         (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6)
           Q ((p - 1) DIV 2))
         (ec_velu_uq (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int (k:A ring) A6))` THEN
  ABBREV_TAC
   `D = ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                b4,b6):A` THEN
  ABBREV_TAC `DE = ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)):A` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(P = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul k D (ring_pow k P 4) = ring_pow k (DE:A) p` THEN
    ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_RZERO; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (VMU_LABEL_TAC ["mul"; "v"; "m"; ""]))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(VMU_LABEL_TAC ["pow"; ""; "divv"; "divm"]) THEN
  SUBGOAL_THEN `w(D:A) + &4 * w(P:A) = &p * w(DE:A)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul k D (ring_pow k P 4) = ring_pow k (DE:A) p` THEN
    DISCH_THEN(MP_TAC o AP_TERM `w:A->real`) THEN
    USE_THEN "mul" (MP_TAC o SPECL [`D:A`; `ring_pow k (P:A) 4`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "pow" (fun th ->
      MP_TAC(SPECL [`P:A`; `4`] th) THEN MP_TAC(SPECL [`DE:A`; `p:num`] th))
    THEN ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < w(DE:A) /\ &0 < &p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "m" (MP_TAC o SPEC `DE:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN ASM_SIMP_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  USE_THEN "m" (MP_TAC o SPEC `D:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&0 < &p * w(D:A)` MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[REAL_LT_MUL_EQ]] THEN
  ASM_CASES_TAC `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (Q:(A#A)option)`
  THENL
   [REMOVE_THEN "prod" (MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `w(P:A) = &0` ASSUME_TAC THENL
     [USE_THEN "v" (MP_TAC o SPEC `P:A`) THEN
      USE_THEN "m" (MP_TAC o SPEC `P:A`) THEN
      REMOVE_THEN "v" (K ALL_TAC) THEN REMOVE_THEN "m" (K ALL_TAC) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `w(D:A) = &p * w(DE:A)` SUBST1_TAC THENL
     [UNDISCH_TAC `w(D:A) + &4 * w(P:A) = &p * w(DE:A)` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_MUL]];
    REMOVE_THEN "prod" (MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow k (P:A) (4 * p) IN ring_carrier k /\
      ~(ring_pow k P (4 * p) = ring_0 k) /\
      ring_pow k (DE:A) (p EXP 2 - 1) IN ring_carrier k /\
      ~(ring_pow k DE (p EXP 2 - 1) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN `&(4 * p) * w(P:A) = &(p EXP 2 - 1) * w(DE:A)`
    ASSUME_TAC THENL
     [REMOVE_THEN "pow" (fun th ->
        MP_TAC(SPECL [`P:A`; `4 * (p:num)`] th) THEN
        MP_TAC(SPECL [`DE:A`; `(p:num) EXP 2 - 1`] th)) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      USE_THEN "divv" (MP_TAC o SPECL
       [`ring_pow k (P:A) (4 * p)`; `ring_pow k (DE:A) (p EXP 2 - 1)`]) THEN
      USE_THEN "divm" (MP_TAC o SPECL
       [`ring_pow k (P:A) (4 * p)`; `ring_pow k (DE:A) (p EXP 2 - 1)`]) THEN
      REMOVE_THEN "divv" (K ALL_TAC) THEN REMOVE_THEN "divm" (K ALL_TAC) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&((p:num) EXP 2 - 1) = &p pow 2 - &1` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN `1 <= (p:num) EXP 2` ASSUME_TAC THENL
       [REWRITE_TAC[ARITH_RULE `1 <= (n:num) <=> ~(n = 0)`; EXP_EQ_0] THEN
        ASM_SIMP_TAC[PRIME_IMP_NZ];
        ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; REAL_OF_NUM_POW]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&p * w(D:A) = w(DE:A)` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`&(4 * p) * w(P:A) = (&p pow 2 - &1) * w(DE:A)`;
        `w(D:A) + &4 * w(P:A) = &p * w(DE:A)`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN CONV_TAC REAL_RING;
      ASM_REWRITE_TAC[]]]);;

(* The third target.                                                         *)

let EC_VELU_RESCALE_MULTIPLICATIVE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q B1 B2 B3 B4 B6 e.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6)) /\
        group_element_order (ec_group (k,ring_of_int k A1,ring_of_int k A2,
                                       ring_of_int k A3,ring_of_int k A4,
                                       ring_of_int k A6))
         Q = p /\
        ec_cov
         (ec_velu_quotient (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
           (ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
             Q
             ((p - 1) DIV 2)))
          (ring_inv k (ring_pow k (ring_of_num k p) e),ring_0 k,ring_0 k,
           ring_0 k) =
        (k,ring_of_int k B1,ring_of_int k B2,ring_of_int k B3,ring_of_int k B4,
         ring_of_int k B6)
        ==> (&q:int) divides ec_disc(integer_ring,B1,B2,B3,B4,B6) /\
            ~((&q:int) divides ec_c4(integer_ring,B1,B2,B3,B4,B6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] EC_VELU_C4_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] VMU_DISC_M) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(VMU_LABEL_TAC [""; ""; "intm"]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `p:num`]
    VMU_NUM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`;
                 `ec_summing_set (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int (k:A ring) A6)
                   Q ((p - 1) DIV 2)`]
    (ISPEC `k:A ring` VMU_QUOTIENT_TUPLE)) THEN
  REWRITE_TAC[RING_OF_INT] THEN
  DISCH_THEN(X_CHOOSE_THEN `b4:A` (X_CHOOSE_THEN `b6:A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `P = ring_pow k (ring_of_num k p) e:A` THEN
  SUBGOAL_THEN `(P:A) IN v /\ ~(P IN m)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k p IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MRA_VAL_POW_M THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `e:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:A) IN ring_carrier k /\ ~(P = ring_0 k) /\
    ec_c4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
    IN ring_carrier k /\
    ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
    IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `v SUBSET ring_carrier (k:A ring)` THEN
      UNDISCH_TAC `(P:A) IN v` THEN SET_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~((P:A) IN m)` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `v SUBSET ring_carrier (k:A ring)` THEN
      UNDISCH_TAC
       `ec_c4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
        IN (v:A->bool)` THEN SET_TAC[];
      MAP_EVERY UNDISCH_TAC
       [`v SUBSET ring_carrier (k:A ring)`; `m SUBSET (v:A->bool)`;
        `ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,b4,b6)
         IN (m:A->bool)`] THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `b4:A`; `b6:A`;
                 `ring_inv k (P:A)`; `ring_0 k:A`; `ring_0 k:A`;
                 `ring_0 k:A`] EC_COV_INVARIANTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_OF_INT; RING_INV; RING_0; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ZCC_INT_INVARIANTS; GXA_EC_DISC_INT_EQ] THEN
  ASM_SIMP_TAC[VMU_DIV_INV_POW] THEN STRIP_TAC THEN
  REMOVE_THEN "intm" (fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [MRA_MEM_TAC; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~((P:A) IN m)` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MRA_VAL_POW_M THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `4`] THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecmultvelu_iface;;
type_invention_error := ellport_ecmultvelu_tie;;
