(* ========================================================================= *)
(* The zero component E_0 at a place of Q-bar, and the nodal cubic           *)
(* (multiplicative reduction).                                               *)
(*                                                                           *)
(* For an integral model (A1,...,A6) and a valuation ring v of Q-bar with    *)
(* maximal ideal m, ec_zero_component k (v,m) A R says that R is O, or not   *)
(* v-integral, or v-integral with a nonsingular reduction.                   *)
(*                                                                           *)
(*   E_0 is a subgroup (EC_ZERO_COMPONENT_SUB) on which the reduction is a   *)
(*   homomorphism into the nonsingular points of the reduced curve, with     *)
(*   kernel the non-integral points (EC_ZERO_COMPONENT_REDUCTION); inertia   *)
(*   acts trivially on reductions (EC_VREDUCE_INERTIA_ALL); E_0 is           *)
(*   everything at good primes (EC_ZERO_COMPONENT_GOOD) and is preserved     *)
(*   by the decomposition group (EC_ZERO_COMPONENT_DECOMPOSITION)            *)
(*   the nodal cubic: normal form y^2 = x^3 + c x^2 (EC_NODE_NORMAL_FORM),   *)
(*   its nonsingular points are the multiplicative group (EC_NODE_UNITS),    *)
(*   no p-torsion in characteristic p (EC_NODE_NO_CHAR_TORSION), at most     *)
(*   n points of n-torsion (EC_NODE_TORSION_CARD_LE)                         *)
(*   at a multiplicative prime, an inertia-fixed critical centre lifting     *)
(*   the node (EC_CRITICAL_CENTRE_EXISTS), and E_0 is the set of points      *)
(*   not congruent to it (EC_ZERO_COMPONENT_NODE)                            *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgalq2.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_eczero_iface = !the_interface;;
let ellport_eczero_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definition: the zero component at a place of Q-bar.                       *)
(* ------------------------------------------------------------------------- *)

let ec_zero_component = new_definition
 `ec_zero_component (k:A ring) (v:A->bool,m:A->bool)
                    (A1:int,A2:int,A3:int,A4:int,A6:int) R <=>
        R = NONE \/
        ?x y. R = SOME(x,y) /\
              (~(x IN v) \/
               x IN v /\ y IN v /\
               ec_points
                (quotient_ring (subring_generated k v) m,
                 ring_of_int (quotient_ring (subring_generated k v) m) A1,
                 ring_of_int (quotient_ring (subring_generated k v) m) A2,
                 ring_of_int (quotient_ring (subring_generated k v) m) A3,
                 ring_of_int (quotient_ring (subring_generated k v) m) A4,
                 ring_of_int (quotient_ring (subring_generated k v) m) A6)
                (SOME(ring_coset (subring_generated k v) m x,
                      ring_coset (subring_generated k v) m y)))`;;

(* ------------------------------------------------------------------------- *)
(* E_0 is a subgroup, and the reduction is a homomorphism on it.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* ZCA part 1: reduction of sums over a number field when the reductions are *)
(* nonsingular points (any discriminant).                                    *)
(* ------------------------------------------------------------------------- *)

(* A P-integral point whose reduction is a nonsingular point of the reduced  *)
(* curve does not have both partial derivatives in P.                        *)

let ZCA_NS_PMULT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pint k P x /\ nf_pint k P y /\
        ec_points(nf_residue_field k P,
                  nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                  nf_residue k P a4,nf_residue k P a6)
                 (SOME(nf_residue k P x,nf_residue k P y)) /\
        nf_pmult k P 1 (ring_add k (ring_mul k (ring_of_num k 2) y)
                                   (ring_add k (ring_mul k a1 x) a3))
        ==> ~nf_pmult k P 1
              (ring_sub k (ring_mul k a1 y)
                (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                  (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))
                              a4)))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC
   `ec_points(nf_residue_field k P,
              nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
              nf_residue k P a4,nf_residue k P (a6:A))
             (SOME(nf_residue k P x,nf_residue k P (y:A)))` THEN
  REWRITE_TAC[ec_points] THEN
  NFR_RESIDUE_FOLD_TAC
   [`ring_add k (ring_mul k (ring_of_num k 2) y)
                (ring_add k (ring_mul k a1 x) (a3:A))`;
    `ring_mul k a1 (y:A)`;
    `ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))
                            (a4:A))`] THEN
  NFR_RESIDUE_EQ_TAC THEN ASM_REWRITE_TAC[]);;

(* The sum of two P-integral points, the first with a nonsingular            *)
(* reduction, reduces to the sum of the reductions                           *)
(* (NFR_EC_REDUCE_ADD_INTEGRAL without the discriminant hypothesis).         *)

let ZCA_REDUCE_ADD_INTEGRAL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x1 y1 x2 y2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        nf_pint k P x1 /\ nf_pint k P y1 /\ nf_pint k P x2 /\ nf_pint k P y2 /\
        ec_points(nf_residue_field k P,
                  nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                  nf_residue k P a4,nf_residue k P a6)
                 (SOME(nf_residue k P x1,nf_residue k P y1))
        ==> nf_ec_reduce k P
              (ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2))) =
            ec_add(nf_residue_field k P,
                   nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
                   nf_residue k P a4,nf_residue k P a6)
                  (SOME(nf_residue k P x1,nf_residue k P y1))
                  (SOME(nf_residue k P x2,nf_residue k P y2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(nf_residue_field k (P:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; NF_RESIDUE_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x1:A`; `y1:A`] NFR_EC_REDUCE_CURVE_POINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x2:A`; `y2:A`] NFR_EC_REDUCE_CURVE_POINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `nf_residue k P (a1:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a2:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a3:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a4:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a6:A) IN ring_carrier(nf_residue_field k P)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NF_RESIDUE]; ALL_TAC] THEN
  ASM_CASES_TAC
   `nf_pmult k P 1 (ring_sub k x1 (x2:A)) /\
    nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                      (ring_add k (ring_mul k a1 x2) (a3:A))))`
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ec_add(nf_residue_field k P,
             nf_residue k P a1,nf_residue k P a2,nf_residue k P a3,
             nf_residue k P a4,nf_residue k P a6)
            (SOME(nf_residue k P x1,nf_residue k P y1))
            (SOME(nf_residue k P x2,nf_residue k P (y2:A))) = NONE`
    SUBST1_TAC THENL
     [REWRITE_TAC[EC_ADD_EQ_NONE] THEN
      NFR_RESIDUE_FOLD_TAC
       [`ring_add k y1 (ring_add k y2
           (ring_add k (ring_mul k a1 x2) (a3:A)))`] THEN
      NFR_RESIDUE_EQ_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `x1:A = x2 /\
      ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
      ring_0 k`
    THENL
     [SUBGOAL_THEN
       `ec_add(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2:A)) = NONE`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; REWRITE_TAC[nf_ec_reduce]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`]
      NFR_EC_SLOPE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~nf_pint k P (l:A)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                     `a4:A`; `a6:A`; `x1:A`; `y1:A`]
        ZCA_NS_PMULT) THEN
      ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `ring_add k (ring_mul k (ring_of_num k 2) y1)
                     (ring_add k (ring_mul k a1 x1) a3) =
          ring_add k
           (ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)))
           (ring_add k (ring_mul k l (ring_sub k x1 x2))
                       (ring_mul k a1 (ring_sub k x1 (x2:A))))`
        SUBST1_TAC THENL [RING_TAC; NFR_PMULT_TAC `1`];
        SUBGOAL_THEN
         `ring_sub k (ring_mul k a1 y1)
           (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
             (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x1))
                         a4)) =
          ring_neg k
           (ring_add k
             (ring_mul k l
               (ring_add k y1
                 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3))))
             (ring_mul k (ring_sub k x1 x2)
               (ring_add k x2
                 (ring_add k (ring_mul k (ring_of_num k 2) x1) (a2:A)))))`
        SUBST1_TAC THENL [RING_TAC; NFR_PMULT_TAC `1`]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `l:A`; `a1:A`;
                   `ring_add k a2 (ring_add k x1 (x2:A))`]
      NFR_PINT_QUADRATIC_NONINT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NFR_PINT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[nf_ec_reduce];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(x1:A = x2 /\
      ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
      ring_0 k)`
  ASSUME_TAC THENL
   [STRIP_TAC THEN
    UNDISCH_TAC
     `~(nf_pmult k P 1 (ring_sub k x1 (x2:A)) /\
        nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                          (ring_add k (ring_mul k a1 x2) (a3:A)))))` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; NF_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
                 `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
                 `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
                 `nf_residue k P (x1:A)`; `nf_residue k P (y1:A)`;
                 `nf_residue k P (x2:A)`; `nf_residue k P (y2:A)`]
    EC_ADD_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [NFR_RESIDUE_FOLD_TAC
     [`ring_add k y1 (ring_add k y2
         (ring_add k (ring_mul k a1 x2) (a3:A)))`] THEN
    NFR_RESIDUE_EQ_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l':A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
                 `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
                 `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
                 `nf_residue k P (x1:A)`; `nf_residue k P (y1:A)`;
                 `nf_residue k P (x2:A)`; `nf_residue k P (y2:A)`;
                 `l':A->bool`]
    NFR_EC_SLOPE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`; `l:A`]
    NFR_EC_SLOPE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_pint k P (l:A) /\ nf_residue k P l = l'`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `nf_pmult k P 1 (ring_sub k x1 (x2:A))` THENL
     [SUBGOAL_THEN
       `~nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                          (ring_add k (ring_mul k a1 x2) (a3:A))))`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `~(nf_pmult k P 1 (ring_sub k x1 (x2:A)) /\
            nf_pmult k P 1 (ring_add k y1 (ring_add k y2
                              (ring_add k (ring_mul k a1 x2) (a3:A)))))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC NFR_RESIDUE_SLOPE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_add k y1 (ring_add k y2
           (ring_add k (ring_mul k a1 x2) (a3:A)))`;
        `ring_sub k
          (ring_add k (ring_pow k x1 2)
            (ring_add k (ring_mul k x1 x2)
              (ring_add k (ring_pow k x2 2)
                (ring_add k (ring_mul k a2 (ring_add k x1 x2)) a4))))
          (ring_mul k a1 (y1:A))`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NFR_PINT_TAC THEN
      NFR_RESIDUE_TAC[] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~nf_pmult k P 1 (ring_sub k x2 (x1:A))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `x1:A`; `x2:A`]
          NFR_PMULT_SUB_SYM) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC NFR_RESIDUE_SLOPE THEN
      MAP_EVERY EXISTS_TAC
       [`ring_sub k x2 (x1:A)`; `ring_sub k y2 (y1:A)`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY NFR_PINT_TAC THEN
      NFR_RESIDUE_TAC[] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `l':A->bool`)) THEN
  W(fun (asl,w) ->
    let xy = rand(lhand w) in
    let x3 = lhand(rand xy) and y3 = rand(rand xy) in
    SUBGOAL_THEN (mk_conj(mk_comb(`nf_pint (k:A ring) P`,x3),
                          mk_comb(`nf_pint (k:A ring) P`,y3)))
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NFR_PINT_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[NFR_EC_REDUCE_SOME; option_INJ; PAIR_EQ] THEN
  NFR_RESIDUE_TAC[] THEN REWRITE_TAC[]);;

(* Two points outside E_1, one of them with a nonsingular reduction.         *)

let ZCA_REDUCE_ADD_NONFILT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) Q1 /\ ec_curve(k,a1,a2,a3,a4,a6) Q2 /\
        ~nf_ec_filt k P 1 Q1 /\ ~nf_ec_filt k P 1 Q2 /\
        (ec_points(nf_residue_field k P,nf_residue k P a1,nf_residue k P a2,
                   nf_residue k P a3,nf_residue k P a4,nf_residue k P a6)
                  (nf_ec_reduce k P Q1) \/
         ec_points(nf_residue_field k P,nf_residue k P a1,nf_residue k P a2,
                   nf_residue k P a3,nf_residue k P a4,nf_residue k P a6)
                  (nf_ec_reduce k P Q2))
        ==> nf_ec_reduce k P (ec_add(k,a1,a2,a3,a4,a6) Q1 Q2) =
            ec_add(nf_residue_field k P,nf_residue k P a1,nf_residue k P a2,
                   nf_residue k P a3,nf_residue k P a4,nf_residue k P a6)
                  (nf_ec_reduce k P Q1) (nf_ec_reduce k P Q2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?x1 y1 x2 y2. Q1 = SOME(x1:A,y1:A) /\ Q2 = SOME(x2:A,y2:A)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `Q1:(A#A)option` (cases "option")) THEN
    MP_TAC(ISPEC `Q2:(A#A)option` (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN ASM_MESON_TAC[nf_ec_filt];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:(A#A)option`))) THEN
  SUBGOAL_THEN
   `nf_pint k P (x1:A) /\ nf_pint k P (y1:A) /\
    nf_pint k P (x2:A) /\ nf_pint k P (y2:A)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                   `a6:A`; `SOME(x1:A,y1:A)`]
      NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                   `a6:A`; `SOME(x2:A,y2:A)`]
      NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
    ASM_REWRITE_TAC[nf_ec_reduce] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `field(nf_residue_field k (P:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NF_RESIDUE_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x1:A`; `y1:A`] NFR_EC_REDUCE_CURVE_POINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x2:A`; `y2:A`] NFR_EC_REDUCE_CURVE_POINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `nf_residue k P (a1:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a2:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a3:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a4:A) IN ring_carrier(nf_residue_field k P) /\
    nf_residue k P (a6:A) IN ring_carrier(nf_residue_field k P)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NF_RESIDUE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  ASM_SIMP_TAC[NFR_EC_REDUCE_SOME] THEN STRIP_TAC THENL
   [MATCH_MP_TAC ZCA_REDUCE_ADD_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x1:A,y1:A)`; `SOME(x2:A,y2:A)`] EC_ADD_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
                 `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
                 `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
                 `SOME(nf_residue k P (x1:A),nf_residue k P (y1:A))`;
                 `SOME(nf_residue k P (x2:A),nf_residue k P (y2:A))`]
    EC_ADD_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC ZCA_REDUCE_ADD_INTEGRAL THEN ASM_REWRITE_TAC[]);;

(* A point of E_1 plus a point outside E_1 with a nonsingular reduction.     *)

let ZCA_REDUCE_ADD_FILT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve(k,a1,a2,a3,a4,a6) Q1 /\ ec_curve(k,a1,a2,a3,a4,a6) Q2 /\
        nf_ec_filt k P 1 Q1 /\ ~nf_ec_filt k P 1 Q2 /\
        ec_points(nf_residue_field k P,nf_residue k P a1,nf_residue k P a2,
                  nf_residue k P a3,nf_residue k P a4,nf_residue k P a6)
                 (nf_ec_reduce k P Q2)
        ==> nf_ec_reduce k P (ec_add(k,a1,a2,a3,a4,a6) Q1 Q2) =
            nf_ec_reduce k P Q2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `Q1:(A#A)option`; `Q2:(A#A)option`] NFR_EC_ADD_SUB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `R = ec_add(k,a1,a2,a3,a4,a6) Q1 (Q2:(A#A)option)` THEN
  SUBGOAL_THEN
   `ec_curve(k,a1,a2,a3,a4,a6) R /\
    ec_curve(k,a1,a2,a3,a4,a6) (ec_neg(k,a1,a2,a3,a4,a6) Q1) /\
    ec_curve(k,a1,a2,a3,a4,a6) (ec_neg(k,a1,a2,a3,a4,a6) (Q2:(A#A)option))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[EC_CURVE_ADD; EC_CURVE_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `~nf_ec_filt k P 1 (R:(A#A)option)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~nf_ec_filt k P 1 (Q2:(A#A)option)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `Q2:(A#A)option`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                   `a6:A`; `1`; `R:(A#A)option`;
                   `ec_neg(k:A ring,a1,a2,a3,a4,a6) Q1`]
      NF_EC_FILT_ADD_GENERAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                   `a6:A`; `Q1:(A#A)option`] GWD_EC_FILT_NEG_IFF) THEN
    ASM_SIMP_TAC[LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~nf_ec_filt k P 1 (ec_neg(k,a1,a2,a3,a4,a6) (Q2:(A#A)option))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                   `a6:A`; `Q2:(A#A)option`] GWD_EC_FILT_NEG_IFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_points(nf_residue_field k P,nf_residue k P a1,nf_residue k P a2,
              nf_residue k P a3,nf_residue k P a4,nf_residue k P (a6:A))
             (nf_ec_reduce k P (ec_neg(k,a1,a2,a3,a4,a6) Q2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                   `a6:A`; `Q2:(A#A)option`] NF_EC_REDUCE_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EC_POINTS_NEG THEN ASM_SIMP_TAC[NF_RESIDUE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `R:(A#A)option`;
                 `ec_neg(k:A ring,a1,a2,a3,a4,a6) Q2`]
    ZCA_REDUCE_ADD_NONFILT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `Q1:(A#A)option`] NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `Q2:(A#A)option`] NF_EC_REDUCE_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `R:(A#A)option`] NF_EC_REDUCE_CURVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `Q2:(A#A)option`] NF_EC_REDUCE_CURVE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`nf_residue_field k (P:A->bool)`; `nf_residue k P (a1:A)`;
                 `nf_residue k P (a2:A)`; `nf_residue k P (a3:A)`;
                 `nf_residue k P (a4:A)`; `nf_residue k P (a6:A)`;
                 `nf_ec_reduce k P (R:(A#A)option)`;
                 `nf_ec_reduce k P (Q2:(A#A)option)`]
    EC_ADD_NEG_EQ_NONE) THEN
  ASM_SIMP_TAC[NF_RESIDUE]);;

(* Reduction commutes with addition of points with nonsingular reductions.   *)

let ZCA_NF_REDUCE_ADD = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve (k,a1,a2,a3,a4,a6) Q1 /\ ec_curve (k,a1,a2,a3,a4,a6) Q2 /\
        ec_points (nf_residue_field k P,nf_residue k P a1,nf_residue k P a2,
                   nf_residue k P a3,nf_residue k P a4,nf_residue k P a6)
                  (nf_ec_reduce k P Q1) /\
        ec_points (nf_residue_field k P,nf_residue k P a1,nf_residue k P a2,
                   nf_residue k P a3,nf_residue k P a4,nf_residue k P a6)
                  (nf_ec_reduce k P Q2)
        ==> nf_ec_reduce k P (ec_add (k,a1,a2,a3,a4,a6) Q1 Q2) =
            ec_add (nf_residue_field k P,nf_residue k P a1,nf_residue k P a2,
                    nf_residue k P a3,nf_residue k P a4,nf_residue k P a6)
                   (nf_ec_reduce k P Q1) (nf_ec_reduce k P Q2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,a1,a2,a3,a4,a6)
     (ec_add(k,a1,a2,a3,a4,a6) Q1 (Q2:(A#A)option))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_CURVE_ADD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `ec_add(k,a1,a2,a3,a4,a6) Q1 (Q2:(A#A)option)`]
    NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `Q2:(A#A)option`] NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `Q1:(A#A)option`] NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `nf_ec_filt k P 1 (Q1:(A#A)option)` THEN
  ASM_CASES_TAC `nf_ec_filt k P 1 (Q2:(A#A)option)` THENL
   [SUBGOAL_THEN
     `nf_ec_filt k P 1 (ec_add(k,a1,a2,a3,a4,a6) Q1 (Q2:(A#A)option))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                     `a4:A`; `a6:A`; `1`; `Q1:(A#A)option`;
                     `Q2:(A#A)option`] NF_EC_FILT_ADD_GENERAL) THEN
      ASM_SIMP_TAC[LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `nf_ec_reduce k P Q1 = NONE /\ nf_ec_reduce k P Q2 = NONE /\
      nf_ec_reduce k P
       (ec_add(k,a1,a2,a3,a4,a6) Q1 (Q2:(A#A)option)) = NONE`
    (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[ec_add]];
    SUBGOAL_THEN `nf_ec_reduce k P (Q1:(A#A)option) = NONE` SUBST1_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN MATCH_MP_TAC ZCA_REDUCE_ADD_FILT THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `nf_ec_reduce k P (Q2:(A#A)option) = NONE` SUBST1_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `Q1:(A#A)option`; `Q2:(A#A)option`] EC_ADD_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ZCA_REDUCE_ADD_FILT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ZCA_REDUCE_ADD_NONFILT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ZCA part 2: the transfer between a place of Q-bar and a number field.     *)
(* ------------------------------------------------------------------------- *)

(* A ring monomorphism preserves and reflects nonsingular points.            *)

let ZCA_EC_POINTS_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> (ec_points(k',h a1,h a2,h a3,h a4,h a6) (SOME(h x,h y)) <=>
             ec_points(k,a1,a2,a3,a4,a6) (SOME(x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `(h:A->B) x IN ring_carrier k' /\ h y IN ring_carrier k'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[ec_points; ec_curve] THEN ASM_REWRITE_TAC[] THEN
  FIND_ASSUM (fun th -> MP_TAC(RING_MONOMORPHIC_IMAGE_RULE th
   `ring_add k (ring_pow k y 2)
      (ring_add k (ring_mul k a1 (ring_mul k x y)) (ring_mul k a3 y)) =
    ring_add k (ring_pow k x 3)
      (ring_add k (ring_mul k a2 (ring_pow k x 2))
                  (ring_add k (ring_mul k a4 x) (a6:A))) /\
    ~(ring_add k (ring_mul k (ring_of_num k 2) y)
                 (ring_add k (ring_mul k a1 x) a3) = ring_0 k /\
      ring_mul k a1 y =
      ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                 (ring_add k (ring_mul k (ring_of_num k 2)
                                         (ring_mul k a2 x)) a4))`))
   `ring_monomorphism(k,k') (h:A->B)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* Negation over a subfield is negation over k.                              *)

let ZCA_EC_NEG_SUBFIELD = prove
 (`!(k:A ring) e a1 a2 a3 a4 a6 p.
        ec_neg(subfield_generated k e,a1,a2,a3,a4,a6) p =
        ec_neg(k,a1,a2,a3,a4,a6) p`,
  REPLICATE_TAC 7 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg;
              CONJUNCT2 SUBFIELD_GENERATED]);;

(* The coordinates of finitely many points lie in a finite Galois subfield   *)
(* e, where membership in v is P-integrality at P = m INTER O_e and the      *)
(* residue field at P embeds into that of v (EC_VREDUCE_NUMBER_FIELD for an  *)
(* arbitrary finite set).                                                    *)

let ZCA_SETUP = prove
 (`!(k:A ring) q v m s.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q /\
        FINITE s /\ s SUBSET ring_carrier k
        ==> ?e i. s SUBSET e /\ e subfield_of k /\
                  ring_carrier(subfield_generated k e) = e /\
                  number_field(subfield_generated k e) /\
                  prime_ideal (ring_of_integers(subfield_generated k e))
                   (m INTER ring_carrier(ring_of_integers
                                           (subfield_generated k e))) /\
                  ~(m INTER ring_carrier(ring_of_integers
                                           (subfield_generated k e)) =
                    {ring_0 k}) /\
                  (!x. x IN e
                       ==> (x IN v <=>
                            nf_pint (subfield_generated k e)
                             (m INTER ring_carrier(ring_of_integers
                                                    (subfield_generated k e)))
                             x)) /\
                  ring_monomorphism
                   (nf_residue_field (subfield_generated k e)
                     (m INTER ring_carrier(ring_of_integers
                                             (subfield_generated k e))),
                    quotient_ring (subring_generated k v) m) i /\
                  (!x. x IN e /\ x IN v
                       ==> i(nf_residue (subfield_generated k e)
                              (m INTER ring_carrier(ring_of_integers
                                                    (subfield_generated k e)))
                              x) =
                           ring_coset (subring_generated k v) m x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `s:A->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    GFA_EMBED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:(A->bool)->(A->bool)` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`e:A->bool`; `i:(A->bool)->(A->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`;
                 `e:A->bool`] QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GFA_PINT THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* The same for the coordinates of a finite set of points on an integral     *)
(* model, which become points over the number field.                         *)

let ZCA_TRANSFER = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m ps.
        field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\ FINITE ps /\
        (!R. R IN ps
             ==> ec_curve(k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) R)
        ==> ?e i. e subfield_of k /\
                  ring_carrier(subfield_generated k e) = e /\
                  number_field(subfield_generated k e) /\
                  prime_ideal (ring_of_integers(subfield_generated k e))
                   (m INTER ring_carrier(ring_of_integers
                                           (subfield_generated k e))) /\
                  ~(m INTER ring_carrier(ring_of_integers
                                           (subfield_generated k e)) =
                    {ring_0 k}) /\
                  (!x. x IN e
                       ==> (x IN v <=>
                            nf_pint (subfield_generated k e)
                             (m INTER ring_carrier(ring_of_integers
                                                    (subfield_generated k e)))
                             x)) /\
                  ring_monomorphism
                   (nf_residue_field (subfield_generated k e)
                     (m INTER ring_carrier(ring_of_integers
                                             (subfield_generated k e))),
                    quotient_ring (subring_generated k v) m) i /\
                  (!x. x IN e /\ x IN v
                       ==> i(nf_residue (subfield_generated k e)
                              (m INTER ring_carrier(ring_of_integers
                                                    (subfield_generated k e)))
                              x) =
                           ring_coset (subring_generated k v) m x) /\
                  (!R. R IN ps
                       ==> ec_curve(subfield_generated k e,ring_of_int k A1,
                                    ring_of_int k A2,ring_of_int k A3,
                                    ring_of_int k A4,ring_of_int k A6) R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y:A. SOME(x,y) IN ps ==> x IN ring_carrier k /\ y IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SOME(x:A,y:A)`) THEN
    ASM_SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `IMAGE FST {z:A#A | SOME z IN ps} UNION
                  IMAGE SND {z:A#A | SOME z IN ps}`] ZCA_SETUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `FINITE {z:A#A | SOME z IN ps}` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[option_INJ];
        ASM_SIMP_TAC[FINITE_IMAGE]];
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  FORALL_PAIR_THM] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:A->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:(A->bool)->(A->bool)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `e:A->bool`] GXA_SUBFIELD_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 ec_curve] THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC
   `IMAGE FST {z:A#A | SOME z IN ps} UNION IMAGE SND {z:A#A | SOME z IN ps}
    SUBSET e` THEN
  REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[]);;

(* The transfer to a number field e containing the coordinates: for points   *)
(* over K = subfield_generated k e, the reduction over v is the image of the *)
(* reduction at P = m INTER O_K under the residue-field embedding i. Hence   *)
(* E_0 is the set of points with nonsingular reductions, reduction commutes  *)
(* with negation and with addition of points in E_0 (ZCA_NF_REDUCE_ADD).     *)

let ZCA_CORE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m e K P r (i:(A->bool)->(A->bool)).
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        e subfield_of k /\ subfield_generated k e = K /\
        ring_carrier K = e /\ number_field K /\
        m INTER ring_carrier(ring_of_integers K) = P /\
        prime_ideal (ring_of_integers K) P /\ ~(P = {ring_0 k}) /\
        (!x. x IN e ==> (x IN v <=> nf_pint K P x)) /\
        quotient_ring (subring_generated k v) m = r /\
        ring_monomorphism (nf_residue_field K P,r) i /\
        (!x. x IN e /\ x IN v
             ==> i(nf_residue K P x) =
                 ring_coset (subring_generated k v) m x)
        ==> (!R. ec_curve (K,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) R
                 ==> ec_curve (K,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                      (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) R) /\
                     ec_curve (r,ring_of_int r A1,ring_of_int r A2,
                               ring_of_int r A3,ring_of_int r A4,
                               ring_of_int r A6) (ec_vreduce k v m R) /\
                     (ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R <=>
                      ec_points (r,ring_of_int r A1,ring_of_int r A2,
                                 ring_of_int r A3,ring_of_int r A4,
                                 ring_of_int r A6) (ec_vreduce k v m R)) /\
                     (ec_vreduce k v m R = NONE <=>
                      R = NONE \/ ?x y. R = SOME(x,y) /\ ~(x IN v)) /\
                     ec_vreduce k v m
                      (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) R) =
                     ec_neg (r,ring_of_int r A1,ring_of_int r A2,
                             ring_of_int r A3,ring_of_int r A4,
                             ring_of_int r A6) (ec_vreduce k v m R)) /\
            (!R1 R2.
                ec_curve (K,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) R1 /\
                ec_curve (K,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) R2
                ==> ec_curve (K,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6)
                     (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) R1 R2) /\
                    (ec_points (r,ring_of_int r A1,ring_of_int r A2,
                                ring_of_int r A3,ring_of_int r A4,
                                ring_of_int r A6) (ec_vreduce k v m R1) /\
                     ec_points (r,ring_of_int r A1,ring_of_int r A2,
                                ring_of_int r A3,ring_of_int r A4,
                                ring_of_int r A6) (ec_vreduce k v m R2)
                     ==> ec_vreduce k v m
                          (ec_add (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) R1 R2) =
                         ec_add (r,ring_of_int r A1,ring_of_int r A2,
                                 ring_of_int r A3,ring_of_int r A4,
                                 ring_of_int r A6)
                          (ec_vreduce k v m R1) (ec_vreduce k v m R2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `K:A ring`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `r:(A->bool)ring`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `e:A->bool`] GXA_SUBFIELD_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. ring_of_int k z IN (v:A->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
     (SUBST1_TAC o SYM)
    THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_SMT_TAC[valuation_subring];
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `z:int`]
        RING_OF_INT) THEN
      REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. ring_of_int k z IN (e:A->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN
    UNDISCH_TAC `ring_carrier(subfield_generated k e) = (e:A->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. nf_pint (subfield_generated k e) P (ring_of_int k z:A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) =
    ring_of_int (k:A ring) (ec_disc(integer_ring,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_disc(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) =
      ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
                CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                RING_SUB_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `field(nf_residue_field (subfield_generated k e) (P:A->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`]
      NF_RESIDUE_FIELD) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism] o
    check (fun th -> can (term_match [] `ring_monomorphism(a,b) (f:C->D)`)
                         (concl th))) THEN
  SUBGOAL_THEN
   `(!z. nf_residue (subfield_generated k e) P (ring_of_int k z:A) IN
         ring_carrier(nf_residue_field (subfield_generated k e) P)) /\
    (!z. i(nf_residue (subfield_generated k e) P (ring_of_int k z:A)) =
         ring_of_int (quotient_ring (subring_generated k v) m) z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                     `ring_of_int k z:A`] NF_RESIDUE) THEN
      ASM_SIMP_TAC[CONJUNCT2 SUBFIELD_GENERATED];
      GEN_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                     `quotient_ring (subring_generated k v) (m:A->bool)`;
                     `ring_coset (subring_generated k v) (m:A->bool)`]
        RING_HOMOMORPHISM_RING_OF_INT) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; MAXIMAL_IMP_RING_IDEAL;
                   RING_OF_INT_SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. ec_curve (subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) Q
        ==> ec_curve
             (nf_residue_field (subfield_generated k e) P,
              nf_residue (subfield_generated k e) P (ring_of_int k A1),
              nf_residue (subfield_generated k e) P (ring_of_int k A2),
              nf_residue (subfield_generated k e) P (ring_of_int k A3),
              nf_residue (subfield_generated k e) P (ring_of_int k A4),
              nf_residue (subfield_generated k e) P
                (ring_of_int (k:A ring) A6))
             (nf_ec_reduce (subfield_generated k e) P Q)`
  (LABEL_TAC "nfc") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `Q:(A#A)option`]
      NF_EC_REDUCE_CURVE) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S. ec_curve
         (nf_residue_field (subfield_generated k e) P,
          nf_residue (subfield_generated k e) P (ring_of_int k A1),
          nf_residue (subfield_generated k e) P (ring_of_int k A2),
          nf_residue (subfield_generated k e) P (ring_of_int k A3),
          nf_residue (subfield_generated k e) P (ring_of_int k A4),
          nf_residue (subfield_generated k e) P (ring_of_int (k:A ring) A6))
         S
        ==> ec_curve
             (quotient_ring (subring_generated k v) m,
              ring_of_int (quotient_ring (subring_generated k v) m) A1,
              ring_of_int (quotient_ring (subring_generated k v) m) A2,
              ring_of_int (quotient_ring (subring_generated k v) m) A3,
              ring_of_int (quotient_ring (subring_generated k v) m) A4,
              ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (ec_map i S) /\
            ec_map i
             (ec_neg
               (nf_residue_field (subfield_generated k e) P,
                nf_residue (subfield_generated k e) P (ring_of_int k A1),
                nf_residue (subfield_generated k e) P (ring_of_int k A2),
                nf_residue (subfield_generated k e) P (ring_of_int k A3),
                nf_residue (subfield_generated k e) P (ring_of_int k A4),
                nf_residue (subfield_generated k e) P
                  (ring_of_int (k:A ring) A6)) S) =
            ec_neg
             (quotient_ring (subring_generated k v) m,
              ring_of_int (quotient_ring (subring_generated k v) m) A1,
              ring_of_int (quotient_ring (subring_generated k v) m) A2,
              ring_of_int (quotient_ring (subring_generated k v) m) A3,
              ring_of_int (quotient_ring (subring_generated k v) m) A4,
              ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (ec_map i S) /\
            (ec_points
              (quotient_ring (subring_generated k v) m,
               ring_of_int (quotient_ring (subring_generated k v) m) A1,
               ring_of_int (quotient_ring (subring_generated k v) m) A2,
               ring_of_int (quotient_ring (subring_generated k v) m) A3,
               ring_of_int (quotient_ring (subring_generated k v) m) A4,
               ring_of_int (quotient_ring (subring_generated k v) m) A6)
              (ec_map i S) <=>
             ec_points
              (nf_residue_field (subfield_generated k e) P,
               nf_residue (subfield_generated k e) P (ring_of_int k A1),
               nf_residue (subfield_generated k e) P (ring_of_int k A2),
               nf_residue (subfield_generated k e) P (ring_of_int k A3),
               nf_residue (subfield_generated k e) P (ring_of_int k A4),
               nf_residue (subfield_generated k e) P
                 (ring_of_int (k:A ring) A6)) S)`
  (LABEL_TAC "smap") THENL
   [GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`nf_residue_field (subfield_generated k e) (P:A->bool)`;
        `quotient_ring (subring_generated k v) (m:A->bool)`;
        `i:(A->bool)->(A->bool)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A1:A)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A2:A)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A3:A)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A4:A)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A6:A)`;
        `S:((A->bool)#(A->bool))option`] EC_CURVE_MAP) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`nf_residue_field (subfield_generated k e) (P:A->bool)`;
        `quotient_ring (subring_generated k v) (m:A->bool)`;
        `i:(A->bool)->(A->bool)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A1:A)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A2:A)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A3:A)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A4:A)`;
        `nf_residue (subfield_generated k e) P (ring_of_int k A6:A)`;
        `S:((A->bool)#(A->bool))option`] EC_NEG_MAP) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `ec_curve
         (nf_residue_field (subfield_generated k e) P,
          nf_residue (subfield_generated k e) P (ring_of_int k A1),
          nf_residue (subfield_generated k e) P (ring_of_int k A2),
          nf_residue (subfield_generated k e) P (ring_of_int k A3),
          nf_residue (subfield_generated k e) P (ring_of_int k A4),
          nf_residue (subfield_generated k e) P (ring_of_int (k:A ring) A6))
         S` THEN
      SPEC_TAC(`S:((A->bool)#(A->bool))option`,
               `S:((A->bool)#(A->bool))option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map;
                  CONJUNCT1 ec_points] THEN
      MAP_EVERY X_GEN_TAC [`u:A->bool`; `w:A->bool`] THEN
      REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o
        check (fun th -> is_forall(concl th) &&
                         is_eq(snd(strip_forall(concl th))) &&
                         is_comb(lhs(snd(strip_forall(concl th)))) &&
                         rator(lhs(snd(strip_forall(concl th)))) =
                         `i:(A->bool)->(A->bool)`)) THEN
      MATCH_MP_TAC ZCA_EC_POINTS_MAP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!S1 S2.
      ec_curve
       (nf_residue_field (subfield_generated k e) P,
        nf_residue (subfield_generated k e) P (ring_of_int k A1),
        nf_residue (subfield_generated k e) P (ring_of_int k A2),
        nf_residue (subfield_generated k e) P (ring_of_int k A3),
        nf_residue (subfield_generated k e) P (ring_of_int k A4),
        nf_residue (subfield_generated k e) P (ring_of_int (k:A ring) A6))
       S1 /\
      ec_curve
       (nf_residue_field (subfield_generated k e) P,
        nf_residue (subfield_generated k e) P (ring_of_int k A1),
        nf_residue (subfield_generated k e) P (ring_of_int k A2),
        nf_residue (subfield_generated k e) P (ring_of_int k A3),
        nf_residue (subfield_generated k e) P (ring_of_int k A4),
        nf_residue (subfield_generated k e) P (ring_of_int (k:A ring) A6))
       S2
      ==> ec_map i
           (ec_add
             (nf_residue_field (subfield_generated k e) P,
              nf_residue (subfield_generated k e) P (ring_of_int k A1),
              nf_residue (subfield_generated k e) P (ring_of_int k A2),
              nf_residue (subfield_generated k e) P (ring_of_int k A3),
              nf_residue (subfield_generated k e) P (ring_of_int k A4),
              nf_residue (subfield_generated k e) P
                (ring_of_int (k:A ring) A6))
             S1 S2) =
          ec_add
           (quotient_ring (subring_generated k v) m,
            ring_of_int (quotient_ring (subring_generated k v) m) A1,
            ring_of_int (quotient_ring (subring_generated k v) m) A2,
            ring_of_int (quotient_ring (subring_generated k v) m) A3,
            ring_of_int (quotient_ring (subring_generated k v) m) A4,
            ring_of_int (quotient_ring (subring_generated k v) m) A6)
           (ec_map i S1) (ec_map i S2)`
  (LABEL_TAC "amap") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`nf_residue_field (subfield_generated k e) (P:A->bool)`;
      `quotient_ring (subring_generated k v) (m:A->bool)`;
      `i:(A->bool)->(A->bool)`;
      `nf_residue (subfield_generated k e) P (ring_of_int k A1:A)`;
      `nf_residue (subfield_generated k e) P (ring_of_int k A2:A)`;
      `nf_residue (subfield_generated k e) P (ring_of_int k A3:A)`;
      `nf_residue (subfield_generated k e) P (ring_of_int k A4:A)`;
      `nf_residue (subfield_generated k e) P (ring_of_int k A6:A)`;
      `S1:((A->bool)#(A->bool))option`; `S2:((A->bool)#(A->bool))option`]
      EC_ADD_MAP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. ec_curve (subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,ring_of_int (k:A ring) A6)
                 R
        ==> ec_vreduce k v m R =
            ec_map i (nf_ec_reduce (subfield_generated k e) P R)`
  (LABEL_TAC "vred") THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_vreduce;
                nf_ec_reduce; ec_map] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN e /\ (y:A) IN e` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `((x:A) IN v <=> nf_pint (subfield_generated k e) P x) /\
      ((y:A) IN v <=> nf_pint (subfield_generated k e) P y)`
    (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[ec_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. ec_curve (subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   (SOME(x:A,y))
          ==> (x IN v <=> y IN v)`
  (LABEL_TAC "vsym") THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN e /\ (y:A) IN e` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `x:A`; `y:A`]
      NF_EC_FILT_POINT_GENERAL) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ec_curve (subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
                ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int (k:A ring) A6) R)`
    ASSUME_TAC THENL
     [SUBST1_TAC(SYM(ISPECL [`k:A ring`; `e:A->bool`; `ring_of_int k A1:A`;
        `ring_of_int k A2:A`; `ring_of_int k A3:A`; `ring_of_int k A4:A`;
        `ring_of_int k A6:A`; `R:(A#A)option`] ZCA_EC_NEG_SUBFIELD)) THEN
      MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p /\ q) /\ r ==> p /\ q /\ r`) THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ec_curve (subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
                  ring_of_int k A3,ring_of_int k A4,ring_of_int (k:A ring) A6)
                 R` THEN
      SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_zero_component;
                  ec_vreduce; option_DISTINCT; option_INJ; PAIR_EQ;
                  CONJUNCT1 ec_points] THEN
      REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
      USE_THEN "vsym" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_CASES_TAC `(x:A) IN v` THEN
      ASM_REWRITE_TAC[CONJUNCT1 ec_points; option_DISTINCT];
      ALL_TAC] THEN
    USE_THEN "vred" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBST1_TAC(SYM(ISPECL [`k:A ring`; `e:A->bool`; `ring_of_int k A1:A`;
      `ring_of_int k A2:A`; `ring_of_int k A3:A`; `ring_of_int k A4:A`;
      `ring_of_int k A6:A`; `R:(A#A)option`] ZCA_EC_NEG_SUBFIELD)) THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                   `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `R:(A#A)option`]
      NF_EC_REDUCE_NEG) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "smap" (MP_TAC o SPEC
      `nf_ec_reduce (subfield_generated k e) P (R:(A#A)option)`) THEN
    ANTS_TAC THENL
     [USE_THEN "nfc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R1:(A#A)option`; `R2:(A#A)option`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve (subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
              ring_of_int k A3,ring_of_int k A4,ring_of_int (k:A ring) A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R1 R2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) R1 R2 =
      ec_add (subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
              ring_of_int k A3,ring_of_int k A4,ring_of_int (k:A ring) A6)
             R1 R2`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_points
     (nf_residue_field (subfield_generated k e) P,
      nf_residue (subfield_generated k e) P (ring_of_int k A1),
      nf_residue (subfield_generated k e) P (ring_of_int k A2),
      nf_residue (subfield_generated k e) P (ring_of_int k A3),
      nf_residue (subfield_generated k e) P (ring_of_int k A4),
      nf_residue (subfield_generated k e) P (ring_of_int (k:A ring) A6))
     (nf_ec_reduce (subfield_generated k e) P R1) /\
    ec_points
     (nf_residue_field (subfield_generated k e) P,
      nf_residue (subfield_generated k e) P (ring_of_int k A1),
      nf_residue (subfield_generated k e) P (ring_of_int k A2),
      nf_residue (subfield_generated k e) P (ring_of_int k A3),
      nf_residue (subfield_generated k e) P (ring_of_int k A4),
      nf_residue (subfield_generated k e) P (ring_of_int (k:A ring) A6))
     (nf_ec_reduce (subfield_generated k e) P R2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `ec_points
         (quotient_ring (subring_generated k v) m,
          ring_of_int (quotient_ring (subring_generated k v) m) A1,
          ring_of_int (quotient_ring (subring_generated k v) m) A2,
          ring_of_int (quotient_ring (subring_generated k v) m) A3,
          ring_of_int (quotient_ring (subring_generated k v) m) A4,
          ring_of_int (quotient_ring (subring_generated k v) m) A6)
         (ec_vreduce k v (m:A->bool) R1)`;
      UNDISCH_TAC
       `ec_points
         (quotient_ring (subring_generated k v) m,
          ring_of_int (quotient_ring (subring_generated k v) m) A1,
          ring_of_int (quotient_ring (subring_generated k v) m) A2,
          ring_of_int (quotient_ring (subring_generated k v) m) A3,
          ring_of_int (quotient_ring (subring_generated k v) m) A4,
          ring_of_int (quotient_ring (subring_generated k v) m) A6)
         (ec_vreduce k v (m:A->bool) R2)`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
              ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) =
      ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) = ring_0 (k:A ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "vred" (fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `R1:(A#A)option`; `R2:(A#A)option`]
    ZCA_NF_REDUCE_ADD) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_add (subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
            ring_of_int k A3,ring_of_int k A4,ring_of_int (k:A ring) A6)
           R1 R2 =
    ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6) R1 R2`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "amap" MATCH_MP_TAC THEN
  CONJ_TAC THEN USE_THEN "nfc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ZCA part 3: the decomposition and inertia groups at the place.            *)
(* ------------------------------------------------------------------------- *)

(* An element of the decomposition group at m stabilizes v and m.            *)

let ZCA_DECOMPOSITION_V = prove
 (`!(k:A ring) v m g.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m)
        ==> g IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            ring_homomorphism(k,k) g /\
            IMAGE g v = v /\ IMAGE g m = m /\
            (!z. z IN ring_carrier k ==> g z IN ring_carrier k) /\
            (!z. g z IN v <=> z IN v) /\
            (!z. g z IN m <=> z IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:A->A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (g:A->A) m = m` ASSUME_TAC THENL
   [UNDISCH_TAC
     `g IN group_carrier
            (decomposition_group(subfield_generated k {},k)
               (I:A->A) m)` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PERMUTES_INJECTIVE) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:A` THEN UNDISCH_TAC `IMAGE (g:A->A) v = v`;
    X_GEN_TAC `z:A` THEN UNDISCH_TAC `IMAGE (g:A->A) m = m`] THEN
  UNDISCH_TAC `!x y. (g:A->A) x = g y <=> x = y` THEN SET_TAC[]);;

(* An element of the inertia group is in the decomposition group and acts    *)
(* trivially modulo m on v (QBAR_INERTIA_GROUP_VALUATION).                   *)

let ZCA_INERTIA_GROUP = prove
 (`!(k:A ring) v m g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> g IN group_carrier
                  (decomposition_group(subfield_generated k {},k)
                     I m) /\
            !a. a IN v ==> ring_sub k (g a) a IN m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 4 DISCH_TAC THEN
  SUBGOAL_THEN
   `algebraic_extension(subfield_generated k {},k) (I:A->A)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_DECOMPOSITION_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_VALUATION) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

(* An element of the decomposition group induces a monomorphism of the       *)
(* residue field.                                                            *)

let ZCA_RESIDUE_MAP = prove
 (`!(k:A ring) v m g.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m)
        ==> ?gb. ring_monomorphism
                  (quotient_ring (subring_generated k v) m,
                   quotient_ring (subring_generated k v) m) gb /\
                 !z. z IN v
                     ==> gb(ring_coset (subring_generated k v) m z) =
                         ring_coset (subring_generated k v) m (g z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                 `subring_generated k (v:A->bool)`; `g:A->A`;
                 `m:A->bool`; `m:A->bool`]
    QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ; SUBSET_REFL] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `gb:(A->bool)->(A->bool)` THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; FIELD_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* ZCA part 4: the targets.                                                  *)
(* ------------------------------------------------------------------------- *)

(* E_0 is a subgroup (Silverman VII.2.1).                                    *)

let EC_ZERO_COMPONENT_SUB = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m R1 R2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R1 /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R2 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R1 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R2
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6)
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R1
               (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) R2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `{R1:(A#A)option,R2}`] ZCA_TRANSFER) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` (X_CHOOSE_THEN
    `i:(A->bool)->(A->bool)` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`;
                 `subfield_generated k (e:A->bool)`;
                 `m INTER ring_carrier(ring_of_integers
                    (subfield_generated k (e:A->bool)))`;
                 `quotient_ring (subring_generated k v) (m:A->bool)`;
                 `i:(A->bool)->(A->bool)`] ZCA_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R1
       (ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) R2)` (CONJUNCT1 th)) THEN
    MP_TAC(SPECL
     [`R1:(A#A)option`;
      `ec_neg (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int (k:A ring) A6) R2`]
     (CONJUNCT2 th)) THEN
    MP_TAC(SPEC `R2:(A#A)option` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `R1:(A#A)option` (CONJUNCT1 th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC EC_POINTS_NEG THEN ASM_REWRITE_TAC[RING_OF_INT];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over] o
    check (fun th -> can (term_match []
      `valuation_lies_over (k:A ring) (v,m) q`) (concl th))) THEN
  MATCH_MP_TAC EC_POINTS_ADD THEN
  ASM_SIMP_TAC[RING_OF_INT; FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL] THEN
  MATCH_MP_TAC EC_POINTS_NEG THEN ASM_REWRITE_TAC[RING_OF_INT]);;

(* The reduction is a homomorphism on E_0 into the nonsingular points, with  *)
(* kernel the non-integral points.                                           *)

let EC_ZERO_COMPONENT_REDUCTION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m R1 R2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R1 /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R2 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R1 /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R2
        ==> ec_points
             (quotient_ring (subring_generated k v) m,
              ring_of_int (quotient_ring (subring_generated k v) m) A1,
              ring_of_int (quotient_ring (subring_generated k v) m) A2,
              ring_of_int (quotient_ring (subring_generated k v) m) A3,
              ring_of_int (quotient_ring (subring_generated k v) m) A4,
              ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (ec_vreduce k v m R1) /\
            ec_vreduce k v m
             (ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) R1 R2) =
            ec_add
             (quotient_ring (subring_generated k v) m,
              ring_of_int (quotient_ring (subring_generated k v) m) A1,
              ring_of_int (quotient_ring (subring_generated k v) m) A2,
              ring_of_int (quotient_ring (subring_generated k v) m) A3,
              ring_of_int (quotient_ring (subring_generated k v) m) A4,
              ring_of_int (quotient_ring (subring_generated k v) m) A6)
             (ec_vreduce k v m R1) (ec_vreduce k v m R2) /\
            (ec_vreduce k v m R1 = NONE <=>
             R1 = NONE \/ ?x y. R1 = SOME(x,y) /\ ~(x IN v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `{R1:(A#A)option,R2}`] ZCA_TRANSFER) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` (X_CHOOSE_THEN
    `i:(A->bool)->(A->bool)` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`;
                 `subfield_generated k (e:A->bool)`;
                 `m INTER ring_carrier(ring_of_integers
                    (subfield_generated k (e:A->bool)))`;
                 `quotient_ring (subring_generated k v) (m:A->bool)`;
                 `i:(A->bool)->(A->bool)`] ZCA_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`R1:(A#A)option`; `R2:(A#A)option`] (CONJUNCT2 th)) THEN
    MP_TAC(SPEC `R2:(A#A)option` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `R1:(A#A)option` (CONJUNCT1 th))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

(* Inertia acts trivially on reductions, at every place and on every point.  *)

let EC_VREDUCE_INERTIA_ALL = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R
        ==> ec_vreduce k v m (ec_map g R) = ec_vreduce k v m R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R` THEN
  SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_vreduce] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_curve] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`; `(g:A->A) x`]
    GFD_VCOSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `y:A`; `(g:A->A) y`]
    GFD_VCOSET) THEN
  ASM_SIMP_TAC[]);;

(* At a good prime every point is in E_0.                                    *)

let EC_ZERO_COMPONENT_GOOD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6))` THEN
    ASM_REWRITE_TAC[INT_DIVIDES_0];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`;
                 `{R:(A#A)option}`] ZCA_TRANSFER) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` (X_CHOOSE_THEN
    `i:(A->bool)->(A->bool)` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`;
                 `subfield_generated k (e:A->bool)`;
                 `m INTER ring_carrier(ring_of_integers
                    (subfield_generated k (e:A->bool)))`;
                 `quotient_ring (subring_generated k v) (m:A->bool)`;
                 `i:(A->bool)->(A->bool)`] ZCA_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `R:(A#A)option` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over] o
    check (fun th -> can (term_match []
      `valuation_lies_over (k:A ring) (v,m) q`) (concl th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (subring_generated k v) (m:A->bool)) = q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`;
    `ec_vreduce k v m (R:(A#A)option)`] EC_POINTS_NONSINGULAR) THEN
  ASM_REWRITE_TAC[RING_OF_INT; ec_nonsingular; GXA_EC_DISC_INT_EQ;
                  RING_OF_INT_EQ_0]);;

(* The decomposition group preserves E_0.                                    *)

let EC_ZERO_COMPONENT_DECOMPOSITION = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m g R.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ valuation_lies_over k (v,m) q /\
        g IN group_carrier
              (decomposition_group(subfield_generated k {},k) I m) /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) R /\
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) R
        ==> ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (ec_map g R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gb:(A->bool)->(A->bool)` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring (k:A ring) v`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  UNDISCH_TAC `ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (R:(A#A)option)` THEN
  UNDISCH_TAC
   `ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int (k:A ring) A6) R` THEN
  SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map;
              ec_zero_component; option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_curve] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!b:A. b IN v
          ==> ring_coset (subring_generated k v) m b IN
              ring_carrier(quotient_ring (subring_generated k v) m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated k (v:A->bool)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`;
    `quotient_ring (subring_generated k v) (m:A->bool)`;
    `gb:(A->bool)->(A->bool)`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A1`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A2`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A3`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A4`;
    `ring_of_int (quotient_ring (subring_generated k v) (m:A->bool)) A6`;
    `ring_coset (subring_generated k v) m (x:A)`;
    `ring_coset (subring_generated k v) m (y:A)`] ZCA_EC_POINTS_MAP) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_monomorphism] o
    check (fun th -> rand(concl th) = `gb:(A->bool)->(A->bool)`)) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  ASM_SIMP_TAC[RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The nodal cubic.                                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The split node: nonsingular points, the addition identity (over the       *)
(* three points of a line y = l x + nu, the products of y - al x and of      *)
(* y - be x are both nu^3), the kernel, preimages, and the isomorphism with  *)
(* the unit group.                                                           *)
(* ------------------------------------------------------------------------- *)

let ZCB_NODE_POINTS = prove
 (`!f a1 a2 x y:A.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        ec_curve(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y))
        ==> (ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y)) <=>
             ~(x = ring_0 f /\ y = ring_0 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ec_points] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ec_curve]) THEN
  SUBGOAL_THEN `x = ring_0 f ==> y = ring_0 (f:A ring)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `ring_pow f y 2 = ring_0 (f:A ring)` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   ARITH_EQ]];
    ALL_TAC] THEN
  AP_TERM_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow f x 3 = ring_0 (f:A ring)` MP_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   ARITH_EQ]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_TAC]);;
let ZCB_DIV_MUL_EQ = prove
 (`!f a b c d e g:A.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ c IN ring_carrier f /\
        d IN ring_carrier f /\ e IN ring_carrier f /\ g IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(d = ring_0 f) /\ ~(g = ring_0 f) /\
        ring_mul f a (ring_mul f d g) = ring_mul f b (ring_mul f c e)
        ==> ring_div f a b = ring_mul f (ring_div f c d) (ring_div f e g)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;
let ZCB_SPLIT_ADD_ID = prove
 (`!f a1 a2 al be x1 y1 x2 y2 x3 y3 l:A.
        al IN ring_carrier f /\ be IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ l IN ring_carrier f /\
        a1 = ring_neg f (ring_add f al be) /\
        a2 = ring_neg f (ring_mul f al be) /\
        y2 = ring_add f y1 (ring_mul f l (ring_sub f x2 x1)) /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f x1 x2)) /\
        y3 = ring_sub f
              (ring_neg f
                (ring_add f
                  (ring_mul f (ring_add f l a1)
                    (ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                                (ring_add f a2 (ring_add f x1 x2))))
                  (ring_sub f y1 (ring_mul f l x1))))
              (ring_0 f) /\
        ring_0 f =
        ring_sub f
         (ring_add f (ring_pow f y1 2)
           (ring_add f (ring_mul f a1 (ring_mul f x1 y1))
                       (ring_mul f (ring_0 f) y1)))
         (ring_add f (ring_pow f x1 3)
           (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                       (ring_mul f (ring_0 f) x1))) /\
        ring_0 f =
        ring_sub f
         (ring_add f (ring_mul f l (ring_add f y1 y2))
           (ring_add f
             (ring_mul f a1 (ring_add f y1 (ring_mul f l x2)))
             (ring_mul f (ring_0 f) l)))
         (ring_add f
           (ring_add f (ring_pow f x1 2)
             (ring_add f (ring_mul f x1 x2) (ring_pow f x2 2)))
           (ring_mul f a2 (ring_add f x1 x2)))
        ==> ring_mul f (ring_sub f y3 (ring_mul f al x3))
             (ring_mul f (ring_sub f y1 (ring_mul f be x1))
                         (ring_sub f y2 (ring_mul f be x2))) =
            ring_mul f (ring_sub f y3 (ring_mul f be x3))
             (ring_mul f (ring_sub f y1 (ring_mul f al x1))
                         (ring_sub f y2 (ring_mul f al x2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;
let ZCB_SPLIT_ZERO1 = prove
 (`!f a1 a2 al be x y:A.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        ec_curve(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y))
        ==> (ring_sub f y (ring_mul f be x) = ring_0 f <=>
             x = ring_0 f /\ y = ring_0 f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow f x 3 = ring_0 (f:A ring)` ASSUME_TAC THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `x = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                    ARITH_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_sub f y (ring_mul f be (ring_0 f)) = ring_0 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN RING_TAC]);;

let ZCB_SPLIT_ZERO = prove
 (`!f a1 a2 al be x y:A.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        ec_curve(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y))
        ==> (ring_sub f y (ring_mul f al x) = ring_0 f <=>
             x = ring_0 f /\ y = ring_0 f) /\
            (ring_sub f y (ring_mul f be x) = ring_0 f <=>
             x = ring_0 f /\ y = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC ZCB_SPLIT_ZERO1 THENL
   [MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `be:A`];
    MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `al:A`]] THEN
  ASM_SMT_TAC[RING_ADD_SYM; RING_MUL_SYM]);;

let ZCB_SPLIT_UNITS = prove
 (`!f a1 a2 al be x y:A.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y))
        ==> x IN ring_carrier f /\ y IN ring_carrier f /\
            ~(ring_sub f y (ring_mul f al x) = ring_0 f) /\
            ~(ring_sub f y (ring_mul f be x) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x:A,y))`
  ASSUME_TAC THENL [ASM_MESON_TAC[EC_POINTS_IMP_CURVE]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x:A`; `y:A`]
    ZCB_SPLIT_ZERO) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `x:A`; `y:A`]
    ZCB_NODE_POINTS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;
let ZCB_SPLIT_NEG_ID = prove
 (`!f a1 al be x y y':A.
        field f /\ a1 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\ y' IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_add f y
         (ring_add f y' (ring_add f (ring_mul f a1 x) (ring_0 f))) =
        ring_0 f /\
        ~(ring_sub f y (ring_mul f al x) = ring_0 f) /\
        ~(ring_sub f y (ring_mul f be x) = ring_0 f)
        ==> ring_mul f
             (ring_div f (ring_sub f y (ring_mul f al x))
                         (ring_sub f y (ring_mul f be x)))
             (ring_div f (ring_sub f y' (ring_mul f al x))
                         (ring_sub f y' (ring_mul f be x))) =
            ring_1 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub f y' (ring_mul f al x) =
    ring_neg f (ring_sub f y (ring_mul f be x)) /\
    ring_sub f y' (ring_mul f be x) =
    ring_neg f (ring_sub f y (ring_mul f al (x:A)))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f y (ring_mul f al x) IN ring_carrier f /\
    ring_sub f y (ring_mul f be x) IN ring_carrier (f:A ring)`
  MP_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(ring_sub f y (ring_mul f be x) = ring_0 (f:A ring))` THEN
  UNDISCH_TAC `~(ring_sub f y (ring_mul f al x) = ring_0 (f:A ring))` THEN
  SPEC_TAC(`ring_sub f y (ring_mul f al x):A`,`u:A`) THEN
  SPEC_TAC(`ring_sub f y (ring_mul f be x):A`,`v:A`) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REPEAT STRIP_TAC THEN FIELD_TAC);;
let ZCB_SPLIT_HOM_GEN = prove
 (`!f a1 a2 al be x1 y1 x2 y2 x3 y3:A.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x1,y1)) /\
        ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x2,y2)) /\
        ~(x1 = x2 /\
          ring_add f y1
           (ring_add f y2 (ring_add f (ring_mul f a1 x2) (ring_0 f))) =
          ring_0 f) /\
        ec_add(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x1,y1))
              (SOME(x2,y2)) = SOME(x3,y3)
        ==> ring_div f (ring_sub f y3 (ring_mul f al x3))
                       (ring_sub f y3 (ring_mul f be x3)) =
            ring_mul f
             (ring_div f (ring_sub f y1 (ring_mul f al x1))
                         (ring_sub f y1 (ring_mul f be x1)))
             (ring_div f (ring_sub f y2 (ring_mul f al x2))
                         (ring_sub f y2 (ring_mul f be x2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x3:A,y3))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC EC_POINTS_ADD THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MAP_EVERY (fun (x,y) ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; x; y]
      ZCB_SPLIT_UNITS))
   [`x1:A`,`y1:A`; `x2:A`,`y2:A`; `x3:A`,`y3:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ZCB_DIV_MUL_EQ THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `ring_0 f:A`; `ring_0 f:A`;
                 `ring_0 f:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    EC_ADD_PARAM) THEN
  ASM_SIMP_TAC[RING_0; EC_POINTS_IMP_CURVE] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC ZCB_SPLIT_ADD_ID THEN
  MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `l:A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [UNDISCH_TAC `ring_add f al be = ring_neg f (a1:A)`;
    UNDISCH_TAC `ring_mul f al be = ring_neg f (a2:A)`] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_NEG_NEG]);;
let ZCB_SPLIT_HOM = prove
 (`!f a1 a2 al be (psi:(A#A)option->A).
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        psi NONE = ring_1 f /\
        (!x y. x IN ring_carrier f /\ y IN ring_carrier f
               ==> psi(SOME(x,y)) =
                   ring_div f (ring_sub f y (ring_mul f al x))
                              (ring_sub f y (ring_mul f be x)))
        ==> !p q. ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) p /\
                  ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) q
                  ==> psi(ec_add(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) p q) =
                      ring_mul f (psi p) (psi q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y))
          ==> (psi:(A#A)option->A)(SOME(x,y)) IN ring_carrier f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x:A`; `y:A`]
      ZCB_SPLIT_UNITS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_DIV; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add)] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_1] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
  MAP_EVERY (fun (x,y) ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; x; y]
      ZCB_SPLIT_UNITS))
   [`x1:A`,`y1:A`; `x2:A`,`y2:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `x1:A = x2 /\
    ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) (ring_0 f))) =
    ring_0 f` THENL
   [SUBGOAL_THEN
     `ec_add(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x1,y1)) (SOME(x2,y2)) =
      NONE:(A#A)option`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ZCB_SPLIT_NEG_ID THEN EXISTS_TAC `a1:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `ec_add(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x1:A,y1)) (SOME(x2,y2))`
   (cases "option")) THEN
  ASM_REWRITE_TAC[EC_ADD_EQ_NONE; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x3:A` (X_CHOOSE_TAC `y3:A`)) THEN
  SUBGOAL_THEN
   `ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x3:A,y3))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC EC_POINTS_ADD THEN
    ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x3:A`; `y3:A`]
    ZCB_SPLIT_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC ZCB_SPLIT_HOM_GEN THEN EXISTS_TAC `a1:A` THEN
  EXISTS_TAC `a2:A` THEN ASM_REWRITE_TAC[]);;
let ZCB_SPLIT_CURVE = prove
 (`!f a1 a2 al be x y:A.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2
        ==> (ec_curve(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y)) <=>
             x IN ring_carrier f /\ y IN ring_carrier f /\
             ring_mul f (ring_sub f y (ring_mul f al x))
                        (ring_sub f y (ring_mul f be x)) =
             ring_pow f x 3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_curve] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
  EXISTS_TAC `f:A ring` THEN EXISTS_TAC `ring_1 f:A` THEN
  ASM_REWRITE_TAC[RING_1] THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THENL
   [ASM_MESON_TAC[FIELD_NONTRIVIAL];
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC]);;

let ZCB_SPLIT_KER = prove
 (`!f a1 a2 al be (psi:(A#A)option->A) p.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ~(al = be) /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        (!x y. x IN ring_carrier f /\ y IN ring_carrier f
               ==> psi(SOME(x,y)) =
                   ring_div f (ring_sub f y (ring_mul f al x))
                              (ring_sub f y (ring_mul f be x))) /\
        ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) p /\
        psi p = ring_1 f
        ==> p = NONE`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x:A`; `y:A`]
    ZCB_SPLIT_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x:A`; `y:A`]
    ZCB_SPLIT_CURVE) THEN
  ASM_SIMP_TAC[EC_POINTS_IMP_CURVE] THEN DISCH_TAC THEN
  UNDISCH_TAC `(psi:(A#A)option->A)(SOME(x,y)) = ring_1 f` THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub f y (ring_mul f al x) = ring_sub f y (ring_mul f be (x:A))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM
      `\z. ring_mul f z (ring_sub f y (ring_mul f be (x:A)))`) THEN
    ASM_SIMP_TAC[FIELD_DIV_RMUL; RING_SUB; RING_MUL; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `ring_mul f (ring_sub f al be) x = ring_0 (f:A ring)`
    MP_TAC THENL
     [UNDISCH_TAC
       `ring_sub f y (ring_mul f al x) = ring_sub f y (ring_mul f be (x:A))`
      THEN REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_SUB; RING_SUB_EQ_0]];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_mul f (ring_sub f y (ring_mul f al (ring_0 f)))
               (ring_sub f y (ring_mul f be (ring_0 f))) =
    ring_pow f (ring_0 (f:A ring)) 3` THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUB; RING_MUL; RING_0; RING_POW_ZERO; ARITH_EQ]);;
let ZCB_SPLIT_PREIMAGE_ID = prove
 (`!f t w d al be x y:A.
        t IN ring_carrier f /\ w IN ring_carrier f /\ d IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_mul f (ring_sub f t (ring_1 f)) w = ring_1 f /\
        ring_sub f be al = d /\
        ring_mul f t (ring_mul f (ring_pow f d 2) (ring_pow f w 2)) = x /\
        ring_add f (ring_mul f t (ring_mul f (ring_pow f d 3)
                                             (ring_pow f w 3)))
                   (ring_mul f be x) = y
        ==> ring_sub f y (ring_mul f be x) =
            ring_mul f t (ring_mul f (ring_pow f d 3) (ring_pow f w 3)) /\
            ring_sub f y (ring_mul f al x) =
            ring_mul f t (ring_sub f y (ring_mul f be x)) /\
            ring_mul f (ring_sub f y (ring_mul f al x))
                       (ring_sub f y (ring_mul f be x)) =
            ring_pow f x 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let ZCB_SPLIT_PREIMAGE = prove
 (`!f a1 a2 al be t:A.
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ~(al = be) /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        t IN ring_carrier f /\ ~(t = ring_0 f) /\ ~(t = ring_1 f)
        ==> ?x y. ec_points(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y)) /\
                  ring_div f (ring_sub f y (ring_mul f al x))
                             (ring_sub f y (ring_mul f be x)) = t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier f /\
          ring_mul f (ring_sub f t (ring_1 f)) w = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv f (ring_sub f t (ring_1 f)):A` THEN
    ASM_SIMP_TAC[RING_INV; RING_SUB; RING_1] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w = ring_0 (f:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul f (ring_sub f t (ring_1 f)) w = ring_1 (f:A ring)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB; RING_1] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d:A. d IN ring_carrier f /\ ~(d = ring_0 f) /\ ring_sub f be al = d`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_sub f be al:A` THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `x = ring_mul f t (ring_mul f (ring_pow f d 2) (ring_pow f w 2)):A` THEN
  ABBREV_TAC
   `y = ring_add f (ring_mul f t (ring_mul f (ring_pow f d 3)
                                             (ring_pow f w 3)))
                   (ring_mul f be x):A` THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["y"; "x"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f y (ring_mul f be x) =
    ring_mul f t (ring_mul f (ring_pow f d 3) (ring_pow f w 3)) /\
    ring_sub f y (ring_mul f al x) =
    ring_mul f t (ring_sub f y (ring_mul f be x)) /\
    ring_mul f (ring_sub f y (ring_mul f al x))
               (ring_sub f y (ring_mul f be x)) =
    ring_pow f (x:A) 3`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC ZCB_SPLIT_PREIMAGE_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ec_curve(f,a1,a2,ring_0 f,ring_0 f,ring_0 f) (SOME(x:A,y))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x:A`;
                     `y:A`] ZCB_SPLIT_CURVE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `x:A`; `y:A`]
      ZCB_NODE_POINTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN EXPAND_TAC "x" THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_MUL; ARITH_EQ];
    UNDISCH_TAC
     `ring_sub f y (ring_mul f al x) =
      ring_mul f t (ring_sub f y (ring_mul f be (x:A)))` THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC FIELD_DIV_MUL_CANCEL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 INTEGRAL_DOMAIN_POW_EQ_0; RING_POW; RING_MUL; ARITH_EQ]]);;
let ZCB_NODE_SPLIT_ISO = prove
 (`!f a1 a2 al be (psi:(A#A)option->A).
        field f /\ a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\ ~(al = be) /\
        ring_add f al be = ring_neg f a1 /\
        ring_mul f al be = ring_neg f a2 /\
        psi NONE = ring_1 f /\
        (!x y. x IN ring_carrier f /\ y IN ring_carrier f
               ==> psi(SOME(x,y)) =
                   ring_div f (ring_sub f y (ring_mul f al x))
                              (ring_sub f y (ring_mul f be x)))
        ==> group_isomorphism
             (ec_group(f,a1,a2,ring_0 f,ring_0 f,ring_0 f),unit_group f)
             psi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISM_ALT] THEN
  ASM_SIMP_TAC[EC_GROUP; RING_0; UNIT_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[ISPEC `ec_points(f:A ring,a1,a2,ring_0 f,ring_0 f,ring_0 f)`
                IN] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `p:(A#A)option`
       (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
      SPEC_TAC(`p:(A#A)option`,`p:(A#A)option`) THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
      ASM_REWRITE_TAC[RING_UNIT_1] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x:A`;
                     `y:A`] ZCB_SPLIT_UNITS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_DIV; RING_SUB; RING_MUL;
                   FIELD_DIV_EQ_0];
      DISCH_TAC THEN
      SUBGOAL_THEN `(t:A) IN ring_carrier f /\ ~(t = ring_0 f)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
      ASM_CASES_TAC `t = ring_1 (f:A ring)` THENL
       [EXISTS_TAC `NONE:(A#A)option` THEN ASM_REWRITE_TAC[ec_points];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `t:A`]
        ZCB_SPLIT_PREIMAGE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `SOME(x:A,y:A)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`; `x:A`;
                     `y:A`] ZCB_SPLIT_UNITS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC ZCB_SPLIT_HOM THEN
    MAP_EVERY EXISTS_TAC [`al:A`; `be:A`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MATCH_MP_TAC ZCB_SPLIT_KER THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `a1:A`; `a2:A`; `al:A`; `be:A`;
                          `psi:(A#A)option->A`] THEN
    ASM_REWRITE_TAC[]]);;
let EC_NODE_UNITS = prove
 (`!f d:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> group_isomorphism
             (ec_group(f,ring_0 f,ring_mul f d d,ring_0 f,ring_0 f,ring_0 f),
              unit_group f)
             (\p. if p = NONE then ring_1 f
                  else ring_div f
                        (ring_sub f (SND(ec_coords p))
                                    (ring_mul f d (FST(ec_coords p))))
                        (ring_add f (SND(ec_coords p))
                                    (ring_mul f d (FST(ec_coords p)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ZCB_NODE_SPLIT_ISO THEN
  MAP_EVERY EXISTS_TAC [`d:A`; `ring_neg f d:A`] THEN
  ASM_SIMP_TAC[RING_0; RING_MUL; RING_NEG; RING_ADD_RNEG; RING_NEG_0;
               RING_MUL_RNEG] THEN
  REWRITE_TAC[option_DISTINCT; ec_coords] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul f (ring_of_num f 2) d = ring_0 (f:A ring)`
    MP_TAC THENL
     [UNDISCH_TAC `d = ring_neg f (d:A)` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   RING_OF_NUM]];
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The normal form y^2 = x^3 + c x^2 in characteristic 0.                    *)
(* ------------------------------------------------------------------------- *)

let ZCB_SING_ID = prove
 (`!f a1 a2 a3 a4 a6 z x0 y0:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier f /\ x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        ring_pow f z 2 = ec_c4(f,a1,a2,a3,a4,a6) /\
        ring_mul f z (ec_c4(f,a1,a2,a3,a4,a6)) =
        ring_neg f (ec_c6(f,a1,a2,a3,a4,a6)) /\
        ring_mul f (ring_of_num f 12) x0 =
        ring_sub f z (ec_b2(f,a1,a2,a3,a4,a6)) /\
        ring_mul f (ring_of_num f 2) y0 =
        ring_neg f (ring_add f (ring_mul f a1 x0) a3)
        ==> ring_mul f (ring_of_num f 1728)
             (ring_add f (ring_pow f y0 2)
               (ring_add f (ring_mul f a1 (ring_mul f x0 y0))
                           (ring_mul f a3 y0))) =
            ring_mul f (ring_of_num f 1728)
             (ring_add f (ring_pow f x0 3)
               (ring_add f (ring_mul f a2 (ring_pow f x0 2))
                           (ring_add f (ring_mul f a4 x0) a6))) /\
            ring_mul f (ring_of_num f 48) (ring_mul f a1 y0) =
            ring_mul f (ring_of_num f 48)
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
                (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))
                            a4))`,
  REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;
let ZCB_SING_EXISTS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ~(ring_char f divides 2) /\ ~(ring_char f divides 3) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f /\
        ~(ec_c4(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ?x0 y0. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
                    ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_c4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_c6(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_c4; ec_c6] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num f 2 = ring_0 (f:A ring)) /\
    ~(ring_of_num f 12 = ring_0 f) /\ ~(ring_of_num f 48 = ring_0 f) /\
    ~(ring_of_num f 1728 = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN REPEAT CONJ_TAC THEN
    NOT_RING_CHAR_DIVIDES_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow f (ec_c4(f:A ring,a1,a2,a3,a4,a6)) 3 =
    ring_pow f (ec_c6(f,a1,a2,a3,a4,a6)) 2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_C_RELATION) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW];
    ALL_TAC] THEN
  UNDISCH_TAC `ec_disc(f,a1,a2,a3,a4,a6) = ring_0 (f:A ring)` THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `?z:A. z IN ring_carrier f /\
          ring_mul f z (ec_c4(f,a1,a2,a3,a4,a6)) =
          ring_neg f (ec_c6(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `ring_div f (ring_neg f (ec_c6(f,a1,a2,a3,a4,a6)))
                 (ec_c4(f,a1,a2,a3,a4,a6)):A` THEN
    ASM_SIMP_TAC[RING_DIV; RING_NEG; FIELD_DIV_RMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f z 2 = ec_c4(f:A ring,a1,a2,a3,a4,a6)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`f:A ring`; `ring_pow f (ec_c4(f,a1,a2,a3,a4,a6)) 2:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x0:A. x0 IN ring_carrier f /\
           ring_mul f (ring_of_num f 12) x0 =
           ring_sub f z (ec_b2(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `ring_div f (ring_sub f z (ec_b2(f,a1,a2,a3,a4,a6)))
                 (ring_of_num f 12):A` THEN
    CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MATCH_MP_TAC FIELD_DIV_LMUL THEN ASM_SIMP_TAC[RING_OF_NUM] THEN
      RING_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y0:A. y0 IN ring_carrier f /\
           ring_mul f (ring_of_num f 2) y0 =
           ring_neg f (ring_add f (ring_mul f a1 x0) a3)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `ring_div f (ring_neg f (ring_add f (ring_mul f a1 x0) a3))
                 (ring_of_num f 2):A` THEN
    CONJ_TAC THENL
     [RING_CARRIER_TAC;
      MATCH_MP_TAC FIELD_DIV_LMUL THEN ASM_SIMP_TAC[RING_OF_NUM] THEN
      RING_CARRIER_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `z:A`; `x0:A`; `y0:A`] ZCB_SING_ID) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN
  REWRITE_TAC[ec_points; ec_curve] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ r ==> p /\ ~(p /\ ~(q /\ r))`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_of_num f 1728:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    UNDISCH_TAC
     `ring_mul f (ring_of_num f 2) y0 =
      ring_neg f (ring_add f (ring_mul f a1 x0) (a3:A))` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_of_num f 48:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM] THEN
    CONJ_TAC THEN RING_CARRIER_TAC]);;
let ZCB_C4_ZERO = prove
 (`!f:A ring.
        ec_c4(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_0 f) = ring_0 f`,
  REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN RING_TAC);;

let EC_NODE_NORMAL_FORM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ring_char f = 0 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f /\
        ~(ec_c4(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ?c u r s t. c IN ring_carrier f /\ ~(c = ring_0 f) /\
                        u IN ring_carrier f /\ r IN ring_carrier f /\
                        s IN ring_carrier f /\ t IN ring_carrier f /\
                        ~(u = ring_0 f) /\
                        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) =
                        (f,ring_0 f,c,ring_0 f,ring_0 f,ring_0 f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num f 2 = ring_0 (f:A ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_c4(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ZCB_SING_EXISTS) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg f (ring_div f a1 (ring_of_num f 2)) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] EC_COV_TWO_TORSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
    UNDISCH_TAC `~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0))` THEN
    ASM_REWRITE_TAC[ec_points] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `b = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_1 f:A`; `x0:A`;
                   `ring_neg f (ring_div f a1 (ring_of_num f 2)):A`;
                   `y0:A`; `x0:A`; `y0:A`] EC_COV_POINTS_EQ) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
    REWRITE_TAC[ec_points; ec_curve] THEN ASM_SIMP_TAC[RING_0] THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ~(p /\ ~q) ==> r`) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    CONJ_TAC THENL [RING_TAC; DISCH_THEN(MP_TAC o CONJUNCT2) THEN RING_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`a:A`; `ring_1 f:A`; `x0:A`;
    `ring_neg f (ring_div f a1 (ring_of_num f 2)):A`; `y0:A`] THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_1 f:A`; `x0:A`;
                 `ring_neg f (ring_div f a1 (ring_of_num f 2)):A`;
                 `y0:A`] EC_COV_INVARIANTS) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ZCB_C4_ZERO; ring_div; RING_POW_ONE; RING_INV_1] THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Torsion through an embedding into the units of an algebraic closure.      *)
(* ------------------------------------------------------------------------- *)

let ZCB_EC_MAP_POINTS = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 p.
        ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_points(k,a1,a2,a3,a4,a6) p
        ==> ec_points(k',h a1,h a2,h a3,h a4,h a6) (ec_map h p)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[ec_map; CONJUNCT1 ec_points] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
  ASM_SIMP_TAC[EC_POINTS_IMP_CURVE; ec_map] THEN DISCH_TAC THEN
  UNDISCH_TAC `ec_points(k,a1,a2,a3,a4,a6) (SOME(x:A,y:A))` THEN
  ASM_REWRITE_TAC[ec_points] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_add k (ring_mul k (ring_of_num k 2) y)
                 (ring_add k (ring_mul k a1 x) a3) = ring_0 k /\
      ring_mul k a1 y =
      ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                 (ring_add k (ring_mul k (ring_of_num k 2)
                                         (ring_mul k a2 x)) (a4:A)))` THEN
  FIND_ASSUM (fun th -> MP_TAC(RING_MONOMORPHIC_IMAGE_RULE th
   `ring_add k (ring_mul k (ring_of_num k 2) y)
                (ring_add k (ring_mul k a1 x) a3) = ring_0 k /\
    ring_mul k a1 y =
    ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
               (ring_add k (ring_mul k (ring_of_num k 2)
                                       (ring_mul k a2 x)) (a4:A))`))
   `ring_monomorphism(k,k') (h:A->B)` THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let ZCB_EC_MAP_MONO = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        field k /\ field k' /\ ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> group_monomorphism(ec_group(k,a1,a2,a3,a4,a6),
                               ec_group(k',h a1,h a2,h a3,h a4,h a6))
                              (ec_map h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k' /\ h a2 IN ring_carrier k' /\
    h a3 IN ring_carrier k' /\ h a4 IN ring_carrier k' /\
    h a6 IN ring_carrier k'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[group_monomorphism; group_homomorphism; EC_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ec_map] THEN REWRITE_TAC[IN] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ZCB_EC_MAP_POINTS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_NEG_MAP THEN
    ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_ADD_MAP THEN
    ASM_SIMP_TAC[EC_POINTS_IMP_CURVE];
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map;
                option_DISTINCT; option_INJ; PAIR_EQ] THEN
    REWRITE_TAC[ec_points; ec_curve] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    SMT_TAC[]]);;
let ZCB_ROOTS_DISTINCT = prove
 (`!l a c al:B.
        field l /\ a IN ring_carrier l /\ c IN ring_carrier l /\
        al IN ring_carrier l /\
        ring_add l (ring_pow l al 2) (ring_mul l a al) = c /\
        ~(ring_add l (ring_pow l a 2) (ring_mul l (ring_of_num l 4) c) =
          ring_0 l)
        ==> ~(al = ring_neg l (ring_add l a al))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(ring_add l (ring_pow l a 2) (ring_mul l (ring_of_num l 4) c) =
      ring_0 (l:B ring))` THEN
  REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let ZCB_NODE_TRANSLATE = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f)
        ==> ?c (t:(A#A)option->(A#A)option).
                c IN ring_carrier f /\
                ~(ring_add f (ring_pow f a1 2)
                             (ring_mul f (ring_of_num f 4) c) = ring_0 f) /\
                group_monomorphism
                 (ec_group(f,a1,a2,a3,a4,a6),
                  ec_group(f,a1,c,ring_0 f,ring_0 f,ring_0 f)) t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_add f a2 (ring_mul f (ring_of_num f 3) x0):A`;
    `ec_cov_point f (ring_1 f,x0,ring_0 f,y0:A)`] THEN
  REPEAT CONJ_TAC THENL
   [RING_CARRIER_TAC;
    UNDISCH_TAC
     `~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                   (ring_mul f (ring_of_num f 12) x0) =
        ring_0 (f:A ring))` THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ec_b2] THEN RING_TAC;
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_MONOMORPHISM THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_1 f:A`; `x0:A`; `ring_0 f:A`; `y0:A`]
      EC_COV_GROUP_ISOMORPHISM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x0:A`; `y0:A`] EC_SINGULAR_TRANSLATE) THEN
    ASM_SIMP_TAC[RING_1; RING_0; FIELD_NONTRIVIAL]]);;
let ZCB_NODE0_MONO = prove
 (`!f a1 c:A.
        field f /\ a1 IN ring_carrier f /\ c IN ring_carrier f /\
        ~(ring_add f (ring_pow f a1 2) (ring_mul f (ring_of_num f 4) c) =
          ring_0 f)
        ==> ?(l:(A#num)ring) (mu:(A#A)option->A#num).
                field l /\ ring_char l = ring_char f /\
                group_monomorphism
                 (ec_group(f,a1,c,ring_0 f,ring_0 f,ring_0 f),unit_group l)
                 mu`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `f:A ring`
   (INST_TYPE [`:A#num`,`:B`] ALGEBRAIC_CLOSURE_EXISTS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INFINITE_CROSS_UNIV; num_INFINITE] THEN
    REWRITE_TAC[le_c; IN_UNIV] THEN EXISTS_TAC `\x:A. (x,0)` THEN
    SIMP_TAC[PAIR_EQ];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`l:(A#num)ring`; `h:A->A#num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `(h:A->A#num) a1 IN ring_carrier l /\ h c IN ring_carrier l /\
    h(ring_0 f) = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `2:num`; `(h:A->A#num) a1`;
                 `(h:A->A#num) c`] ALGCLOSED_XPOW_LIN_ROOT) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A#num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(al = ring_neg l (ring_add l ((h:A->A#num) a1) al))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ZCB_ROOTS_DISTINCT THEN EXISTS_TAC `(h:A->A#num) c` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(ring_add f (ring_pow f a1 2) (ring_mul f (ring_of_num f 4) c) =
        ring_0 (f:A ring))` THEN
    FIND_ASSUM (fun th -> MP_TAC(RING_MONOMORPHIC_IMAGE_RULE th
      `ring_add f (ring_pow f a1 2) (ring_mul f (ring_of_num f 4) c) =
       ring_0 (f:A ring)`))
     `ring_monomorphism(f,l) (h:A->A#num)` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `l:(A#num)ring` THEN
  EXISTS_TAC
   `(\p. if p = NONE then ring_1 l
         else ring_div l
               (ring_sub l (SND(ec_coords p))
                           (ring_mul l al (FST(ec_coords p))))
               (ring_sub l (SND(ec_coords p))
                           (ring_mul l (ring_neg l (ring_add l
                                         ((h:A->A#num) a1) al))
                                       (FST(ec_coords p))))) o
    ec_map (h:A->A#num)` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `ec_group(l,(h:A->A#num) a1,h c,ring_0 l,ring_0 l,ring_0 l)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:(A#num)ring`; `h:A->A#num`; `a1:A`;
                   `c:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`]
      ZCB_EC_MAP_MONO) THEN
    ASM_SIMP_TAC[RING_0];
    MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_MONOMORPHISM THEN
    MATCH_MP_TAC ZCB_NODE_SPLIT_ISO THEN
    MAP_EVERY EXISTS_TAC
     [`al:A#num`; `ring_neg l (ring_add l ((h:A->A#num) a1) al)`] THEN
    ASM_SIMP_TAC[RING_NEG; RING_ADD] THEN
    REWRITE_TAC[option_DISTINCT; ec_coords] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && not(free_in `al:A#num` (concl th))))) THEN
    CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC]);;
let ZCB_NODE_MONO = prove
 (`!f a1 a2 a3 a4 a6 x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f)
        ==> ?(l:(A#num)ring) (mu:(A#A)option->A#num).
                field l /\ ring_char l = ring_char f /\
                group_monomorphism(ec_group(f,a1,a2,a3,a4,a6),unit_group l)
                                  mu`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] ZCB_NODE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN
    `t:(A#A)option->(A#A)option` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `c:A`] ZCB_NODE0_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring` (X_CHOOSE_THEN
    `mu:(A#A)option->A#num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`l:(A#num)ring`;
    `(mu:(A#A)option->A#num) o (t:(A#A)option->(A#A)option)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `ec_group(f:A ring,a1,c,ring_0 f,ring_0 f,ring_0 f)` THEN
  ASM_REWRITE_TAC[]);;

let ZCB_MONO_UNITS_POW = prove
 (`!G (l:B ring) (mu:A->B) R n.
        group_monomorphism(G,unit_group l) mu /\ R IN group_carrier G
        ==> mu R IN ring_carrier l /\
            (ring_pow l (mu R) n = ring_1 l <=>
             group_pow G R n = group_id G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_MONOMORPHISM_ALT_EQ] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`R:A`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 UNIT_GROUP))] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW]);;

let EC_NODE_NO_CHAR_TORSION = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 p R:(A#A)option.
        field f /\ prime p /\ ring_char f = p /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f) /\
        R IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) R p = NONE
        ==> R = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] ZCB_NODE_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring` (X_CHOOSE_THEN
    `mu:(A#A)option->A#num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE:(A#A)option`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `l:(A#num)ring`;
                 `mu:(A#A)option->A#num`; `R:(A#A)option`; `p:num`]
    ZCB_MONO_UNITS_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
    [GROUP_MONOMORPHISM_ALT_EQ]) THEN
  DISCH_THEN(MP_TAC o SPEC `R:(A#A)option`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[UNIT_GROUP] THEN
  MATCH_MP_TAC FIELD_POW_CHAR_EXP_EQ_1 THEN EXISTS_TAC `1:num` THEN
  ASM_REWRITE_TAC[EXP_1]);;

let EC_NODE_TORSION_CARD_LE = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 x0 y0 (n:num).
        field f /\ ~(n = 0) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~ec_points(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
        ~(ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                     (ring_mul f (ring_of_num f 12) x0) = ring_0 f)
        ==> FINITE {R | R IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                        group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n = NONE} /\
            CARD {R | R IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                      group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n = NONE} <=
            n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] ZCB_NODE_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num)ring` (X_CHOOSE_THEN
    `mu:(A#A)option->A#num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `group_id(ec_group(f,a1,a2,a3,a4,a6)) = NONE:(A#A)option`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num)ring`; `n:num`] ROOTS_OF_UNITY_BOUND) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LE_1] THEN
  ABBREV_TAC
   `u = {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 (l:(A#num)ring)}`
  THEN STRIP_TAC THEN
  ABBREV_TAC
   `s = {R | R IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) R n = NONE:(A#A)option}`
  THEN
  SUBGOAL_THEN `IMAGE (mu:(A#A)option->A#num) s SUBSET u` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "u"] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `l:(A#num)ring`;
                   `mu:(A#A)option->A#num`; `R:(A#A)option`; `n:num`]
      ZCB_MONO_UNITS_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN s /\ y IN s /\ (mu:(A#A)option->A#num) x = mu y ==> x = y`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_monomorphism]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(s:(A#A)option->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`mu:(A#A)option->A#num`; `s:(A#A)option->bool`]
      FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`mu:(A#A)option->A#num`; `s:(A#A)option->bool`]
    CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC LE_TRANS `CARD(u:(A#num)->bool)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The critical centre at a multiplicative prime.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* ZCC part 1. Critical points of a Weierstrass cubic                        *)
(* F = y^2 + a1 xy + a3 y - (x^3 + a2 x^2 + a4 x + a6) over any ring: at     *)
(* F_y = 2y + a1 x + a3 = 0 and F_x = a1 y - (3x^2 + 2 a2 x + a4) = 0,       *)
(* with t = b2 + 12x, 6x^2 + b2 x + b4 = 0, t^2 = c4, 864 F = t c4 + c6 and  *)
(* 1728 F (t c4 - 432 F) = 1728 Delta.                                       *)
(* ------------------------------------------------------------------------- *)

let ZCC_CRIT_ALG = prove
 (`!r a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                               (ring_mul r a1 x)) a3 = ring_0 r /\
        ring_mul r a1 y =
        ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x))) a4
        ==> ring_add r
             (ring_add r (ring_mul r (ring_of_num r 6) (ring_pow r x 2))
                         (ring_mul r (ec_b2(r,a1,a2,a3,a4,a6)) x))
             (ec_b4(r,a1,a2,a3,a4,a6)) = ring_0 r /\
            ring_pow r (ring_add r (ec_b2(r,a1,a2,a3,a4,a6))
                                   (ring_mul r (ring_of_num r 12) x)) 2 =
            ec_c4(r,a1,a2,a3,a4,a6) /\
            ring_mul r (ring_of_num r 864)
             (ring_sub r
               (ring_add r
                 (ring_add r (ring_pow r y 2) (ring_mul r a1 (ring_mul r x y)))
                 (ring_mul r a3 y))
               (ring_add r
                 (ring_add r
                   (ring_add r (ring_pow r x 3)
                               (ring_mul r a2 (ring_pow r x 2)))
                   (ring_mul r a4 x))
                 a6)) =
            ring_add r
             (ring_mul r (ring_add r (ec_b2(r,a1,a2,a3,a4,a6))
                                     (ring_mul r (ring_of_num r 12) x))
                         (ec_c4(r,a1,a2,a3,a4,a6)))
             (ec_c6(r,a1,a2,a3,a4,a6)) /\
            ring_mul r (ring_of_num r 1728)
             (ring_mul r
               (ring_sub r
                 (ring_add r
                   (ring_add r (ring_pow r y 2)
                               (ring_mul r a1 (ring_mul r x y)))
                   (ring_mul r a3 y))
                 (ring_add r
                   (ring_add r
                     (ring_add r (ring_pow r x 3)
                                 (ring_mul r a2 (ring_pow r x 2)))
                     (ring_mul r a4 x))
                   a6))
               (ring_sub r
                 (ring_mul r (ring_add r (ec_b2(r,a1,a2,a3,a4,a6))
                                         (ring_mul r (ring_of_num r 12) x))
                             (ec_c4(r,a1,a2,a3,a4,a6)))
                 (ring_mul r (ring_of_num r 432)
                   (ring_sub r
                     (ring_add r
                       (ring_add r (ring_pow r y 2)
                                   (ring_mul r a1 (ring_mul r x y)))
                       (ring_mul r a3 y))
                     (ring_add r
                       (ring_add r
                         (ring_add r (ring_pow r x 3)
                                     (ring_mul r a2 (ring_pow r x 2)))
                         (ring_mul r a4 x))
                       a6))))) =
            ring_mul r (ring_of_num r 1728) (ec_disc(r,a1,a2,a3,a4,a6))`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; ec_c4; ec_c6; ec_disc] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

(* RING_TAC with no equational assumptions (RING_TAC uses them all).         *)

let ZCC_PURE_RING_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN RING_TAC;;

let ZCC_POW_SUB_EQ_0 = prove
 (`!f x y:A n.
        integral_domain f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_pow f (ring_sub f x y) n = ring_0 f
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_sub f x y:A`; `n:num`]
    INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]);;

(* On a cubic with a singular point (x0,y0) (F = F_x = F_y = 0 there, in     *)
(* the forms above), the points outside ec_points are those over x0: by      *)
(* (x - x0) F_x + (y - y0) F_y - 2F = -(x - x0)^3 + ... a second singular    *)
(* point has x = x0, and F(x0,y) = (y - y0)^2 + F(x0,y0).                    *)

let ZCC_NODE_FIELD = prove
 (`!f a1 a2 a3 a4 a6 x0 y0 x y:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x0 IN ring_carrier f /\ y0 IN ring_carrier f /\
        ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                               (ring_mul f a1 x0)) a3 = ring_0 f /\
        ring_mul f a1 y0 =
        ring_add f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
                     (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0))) a4 /\
        ring_sub f
         (ring_add f
           (ring_add f (ring_pow f y0 2) (ring_mul f a1 (ring_mul f x0 y0)))
           (ring_mul f a3 y0))
         (ring_add f
           (ring_add f
             (ring_add f (ring_pow f x0 3) (ring_mul f a2 (ring_pow f x0 2)))
             (ring_mul f a4 x0))
           a6) = ring_0 f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> (~ec_points(f,a1,a2,a3,a4,a6) (SOME(x,y)) <=> x = x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ec_points] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `x:A`; `x0:A`; `3`] ZCC_POW_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sub (f:A ring)
       (ring_sub f
         (ring_sub f
           (ring_sub f
             (ring_sub f
               (ring_mul f (ring_of_num f 2)
                 (ring_sub f
                   (ring_add f (ring_pow f y 2)
                     (ring_add f (ring_mul f a1 (ring_mul f x y))
                                 (ring_mul f a3 y)))
                   (ring_add f (ring_pow f x 3)
                     (ring_add f (ring_mul f a2 (ring_pow f x 2))
                                 (ring_add f (ring_mul f a4 x) a6)))))
               (ring_mul f (ring_sub f x x0)
                 (ring_sub f (ring_mul f a1 y)
                   (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x 2))
                     (ring_add f (ring_mul f (ring_of_num f 2)
                                             (ring_mul f a2 x)) a4)))))
             (ring_mul f (ring_sub f y y0)
               (ring_add f (ring_mul f (ring_of_num f 2) y)
                           (ring_add f (ring_mul f a1 x) a3))))
           (ring_mul f (ring_of_num f 2)
             (ring_sub f
               (ring_add f
                 (ring_add f (ring_pow f y0 2)
                             (ring_mul f a1 (ring_mul f x0 y0)))
                 (ring_mul f a3 y0))
               (ring_add f
                 (ring_add f
                   (ring_add f (ring_pow f x0 3)
                               (ring_mul f a2 (ring_pow f x0 2)))
                   (ring_mul f a4 x0))
                 a6))))
         (ring_mul f (ring_sub f x x0)
           (ring_sub f (ring_mul f a1 y0)
             (ring_add f
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x0 2))
                           (ring_mul f (ring_of_num f 2) (ring_mul f a2 x0)))
               a4))))
       (ring_mul f (ring_sub f y y0)
         (ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                                 (ring_mul f a1 x0)) a3))` THEN
    CONJ_TAC THENL
     [ZCC_PURE_RING_TAC; ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `y:A`; `y0:A`; `2`] ZCC_POW_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sub (f:A ring)
         (ring_sub f
           (ring_sub f
             (ring_add f (ring_pow f y 2)
               (ring_add f (ring_mul f a1 (ring_mul f x0 y))
                           (ring_mul f a3 y)))
             (ring_add f (ring_pow f x0 3)
               (ring_add f (ring_mul f a2 (ring_pow f x0 2))
                           (ring_add f (ring_mul f a4 x0) a6))))
           (ring_sub f
             (ring_add f
               (ring_add f (ring_pow f y0 2)
                           (ring_mul f a1 (ring_mul f x0 y0)))
               (ring_mul f a3 y0))
             (ring_add f
               (ring_add f
                 (ring_add f (ring_pow f x0 3)
                             (ring_mul f a2 (ring_pow f x0 2)))
                 (ring_mul f a4 x0))
               a6)))
         (ring_mul f (ring_sub f y y0)
           (ring_add f (ring_add f (ring_mul f (ring_of_num f 2) y0)
                                   (ring_mul f a1 x0)) a3))` THEN
      CONJ_TAC THENL
       [ZCC_PURE_RING_TAC; ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC];
      DISCH_THEN SUBST_ALL_TAC THEN CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_add (f:A ring)
           (ring_add f (ring_mul f (ring_of_num f 2) y0)
                       (ring_mul f a1 x0)) a3` THEN
        CONJ_TAC THENL [ZCC_PURE_RING_TAC; ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC]]]);;

(* A ring homomorphism carries critical points to critical points of the     *)
(* image cubic, and the value of F to the value of the image F.              *)

let ZCC_HOM_CRIT = prove
 (`!r r' (h:A->B) a1 a2 a3 a4 x y.
        ring_homomorphism(r,r') h /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                               (ring_mul r a1 x)) a3 = ring_0 r /\
        ring_mul r a1 y =
        ring_add r
         (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 2))
                     (ring_mul r (ring_of_num r 2) (ring_mul r a2 x))) a4
        ==> ring_add r' (ring_add r' (ring_mul r' (ring_of_num r' 2) (h y))
                                     (ring_mul r' (h a1) (h x))) (h a3) =
            ring_0 r' /\
            ring_mul r' (h a1) (h y) =
            ring_add r'
             (ring_add r'
               (ring_mul r' (ring_of_num r' 3) (ring_pow r' (h x) 2))
               (ring_mul r' (ring_of_num r' 2) (ring_mul r' (h a2) (h x))))
             (h a4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE
    (ASSUME `ring_homomorphism(r,r') (h:A->B)`)
    `ring_add r (ring_add r (ring_mul r (ring_of_num r 2) y)
                            (ring_mul r a1 x)) (a3:A)`) THEN
  MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE
    (ASSUME `ring_homomorphism(r,r') (h:A->B)`)
    `ring_mul r a1 (y:A)`) THEN
  MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE
    (ASSUME `ring_homomorphism(r,r') (h:A->B)`)
    `ring_add r
      (ring_add r (ring_mul r (ring_of_num r 3) (ring_pow r x 2))
                  (ring_mul r (ring_of_num r 2) (ring_mul r a2 x)))
      (a4:A)`) THEN
  MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE
    (ASSUME `ring_homomorphism(r,r') (h:A->B)`) `ring_0 r:A`) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let ZCC_HOM_F = prove
 (`!r r' (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_homomorphism(r,r') h /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> h(ring_sub r
               (ring_add r
                 (ring_add r (ring_pow r y 2) (ring_mul r a1 (ring_mul r x y)))
                 (ring_mul r a3 y))
               (ring_add r
                 (ring_add r
                   (ring_add r (ring_pow r x 3)
                               (ring_mul r a2 (ring_pow r x 2)))
                   (ring_mul r a4 x))
                 a6)) =
            ring_sub r'
             (ring_add r'
               (ring_add r' (ring_pow r' (h y) 2)
                            (ring_mul r' (h a1) (ring_mul r' (h x) (h y))))
               (ring_mul r' (h a3) (h y)))
             (ring_add r'
               (ring_add r'
                 (ring_add r' (ring_pow r' (h x) 3)
                              (ring_mul r' (h a2) (ring_pow r' (h x) 2)))
                 (ring_mul r' (h a4) (h x)))
               (h a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

(* ------------------------------------------------------------------------- *)
(* ZCC part 2. A valuation subring v of a field k with maximal ideal m: the  *)
(* basic facts, the ideal laws, primality, division by units, integrality    *)
(* of roots of monic quadratics, and the images of integer invariants.       *)
(* ------------------------------------------------------------------------- *)

let ZCC_VAL_FACTS = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> field k /\ v subring_of k /\
            ring_ideal (subring_generated k v) m /\
            ring_carrier(subring_generated k v) = v /\
            m SUBSET v /\ v SUBSET ring_carrier k /\
            ring_0 k IN m /\ ~(ring_1 k IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[SUBRING_OF_IMP_SUBSET; IN_ELIM_THM; RING_INV_1;
               IN_SUBRING_0; IN_SUBRING_1; FIELD_NONTRIVIAL] THEN
  SET_TAC[]);;

let ZCC_VAL_IDEAL = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> (!x y. x IN m /\ y IN m ==> ring_add k x y IN m) /\
            (!x y. x IN m /\ y IN m ==> ring_sub k x y IN m) /\
            (!x. x IN m ==> ring_neg k x IN m) /\
            (!x y. x IN v /\ y IN m ==> ring_mul k x y IN m) /\
            (!x y. x IN m /\ y IN v ==> ring_mul k x y IN m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ZCC_VAL_FACTS) THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`;
                   `x:A`; `y:A`] IN_RING_IDEAL_ADD);
    MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`;
                   `x:A`; `y:A`] IN_RING_IDEAL_SUB);
    MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`;
                   `x:A`] IN_RING_IDEAL_NEG);
    MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`;
                   `x:A`; `y:A`] IN_RING_IDEAL_LMUL);
    MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`;
                   `x:A`; `y:A`] IN_RING_IDEAL_RMUL)] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED]);;

let ZCC_VAL_PRIME = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ y IN v /\ ring_mul k x y IN m
        ==> x IN m \/ y IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime_ideal] o
    MATCH_MP MAXIMAL_IMP_PRIME_IDEAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]);;

let ZCC_VAL_UNIT = prove
 (`!(k:A ring) v m x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ ~(x IN m)
        ==> ~(x = ring_0 k) /\ ring_inv k x IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC
   `~((x:A) IN {x | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))})` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; DE_MORGAN_THM]);;

let ZCC_VAL_DIV = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ ~(x IN m) /\ y IN ring_carrier k /\ ring_mul k x y IN v
        ==> y IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k x IN ring_carrier k:A->bool` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `y = ring_mul k (ring_inv k x) (ring_mul k x y:A)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`] FIELD_MUL_LINV) THEN
    ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC;
    ASM_SIMP_TAC[IN_SUBRING_MUL]]);;

let ZCC_VAL_MONIC = prove
 (`!(k:A ring) v m b c w.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        b IN v /\ c IN v /\ w IN ring_carrier k /\
        ring_add k (ring_pow k w 2) (ring_add k (ring_mul k b w) c) =
        ring_0 k
        ==> w IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A`]
    VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TAUT `p \/ ~q <=> q ==> p`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `w = ring_0 k:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `u = ring_inv k (w:A)` THEN
  SUBGOAL_THEN `(u:A) IN v` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k /\ c IN ring_carrier k /\
                u IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_1 k = ring_neg k (ring_mul k u (ring_add k b (ring_mul k c u))):A`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_mul k w u = ring_1 k:A` THEN
    UNDISCH_TAC
     `ring_add k (ring_pow k w 2) (ring_add k (ring_mul k b w) c) =
      ring_0 k:A` THEN
    ZCC_PURE_RING_TAC;
    USE_THEN "id" (MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
    USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]]);;

(* Integer invariants: the image of b2 and c4 of an integral model.          *)

let ZCC_INT_INVARIANTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6.
        ec_b2(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) =
        ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)) /\
        ec_c4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) =
        ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[ec_b2; ec_c4; ec_b4] THEN
  RING_HOMOMORPHISM_IMAGE_TAC
   (ISPEC `k:A ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT)
   [INTEGER_RING; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* ZCC part 3. Over a field of characteristic 0, each square root t of c4    *)
(* gives a critical point (x,y) with b2 + 12x = t (x = (t - b2)/12,          *)
(* y = -(a1 x + a3)/2), at which 864 F = t c4 + c6 and                       *)
(* F (t c4 - 432 F) = Delta.                                                 *)
(* ------------------------------------------------------------------------- *)

let ZCC_CANCEL_NUM = prove
 (`!(k:A ring) n z.
        field k /\ ring_char k = 0 /\ ~(n = 0) /\ z IN ring_carrier k /\
        ring_mul k (ring_of_num k n) z = ring_0 k
        ==> z = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k n:A`; `z:A`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM; RING_OF_NUM_EQ_0;
               DIVIDES_ZERO]);;

let ZCC_CANCEL_NUM_EQ = prove
 (`!(k:A ring) n z w.
        field k /\ ring_char k = 0 /\ ~(n = 0) /\
        z IN ring_carrier k /\ w IN ring_carrier k /\
        ring_mul k (ring_of_num k n) z = ring_mul k (ring_of_num k n) w
        ==> z = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `ring_sub k z w:A`] ZCC_CANCEL_NUM) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC
   `ring_mul k (ring_of_num k n) z = ring_mul k (ring_of_num k n) (w:A)` THEN
  ZCC_PURE_RING_TAC);;

let ZCC_FIELD_SOLVE = prove
 (`!(k:A ring) a b.
        field k /\ a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier k
        ==> ?x. x IN ring_carrier k /\ ring_mul k a x = b`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_mul k (ring_inv k a) b:A` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_ASSOC; FIELD_MUL_RINV;
               RING_MUL_LID]);;

let ZCC_CRIT_POINT = prove
 (`!k a1 a2 a3 a4 a6 t:A.
        field k /\ ring_char k = 0 /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        t IN ring_carrier k /\ ring_pow k t 2 = ec_c4(k,a1,a2,a3,a4,a6)
        ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                  ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                             (ring_mul k (ring_of_num k 12) x) = t /\
                  ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                         (ring_mul k a1 x)) a3 = ring_0 k /\
                  ring_mul k a1 y =
                  ring_add k
                   (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                     (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))) a4 /\
                  ring_add k
                   (ring_add k (ring_mul k (ring_of_num k 6) (ring_pow k x 2))
                               (ring_mul k (ec_b2(k,a1,a2,a3,a4,a6)) x))
                   (ec_b4(k,a1,a2,a3,a4,a6)) = ring_0 k /\
                  ring_mul k (ring_of_num k 864)
                   (ring_sub k
                     (ring_add k
                       (ring_add k (ring_pow k y 2)
                                   (ring_mul k a1 (ring_mul k x y)))
                       (ring_mul k a3 y))
                     (ring_add k
                       (ring_add k
                         (ring_add k (ring_pow k x 3)
                                     (ring_mul k a2 (ring_pow k x 2)))
                         (ring_mul k a4 x))
                       a6)) =
                  ring_add k (ring_mul k t (ec_c4(k,a1,a2,a3,a4,a6)))
                             (ec_c6(k,a1,a2,a3,a4,a6)) /\
                  ring_mul k
                   (ring_sub k
                     (ring_add k
                       (ring_add k (ring_pow k y 2)
                                   (ring_mul k a1 (ring_mul k x y)))
                       (ring_mul k a3 y))
                     (ring_add k
                       (ring_add k
                         (ring_add k (ring_pow k x 3)
                                     (ring_mul k a2 (ring_pow k x 2)))
                         (ring_mul k a4 x))
                       a6))
                   (ring_sub k (ring_mul k t (ec_c4(k,a1,a2,a3,a4,a6)))
                     (ring_mul k (ring_of_num k 432)
                       (ring_sub k
                         (ring_add k
                           (ring_add k (ring_pow k y 2)
                                       (ring_mul k a1 (ring_mul k x y)))
                           (ring_mul k a3 y))
                         (ring_add k
                           (ring_add k
                             (ring_add k (ring_pow k x 3)
                                         (ring_mul k a2 (ring_pow k x 2)))
                             (ring_mul k a4 x))
                           a6)))) =
                  ec_disc(k,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_b2(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_b4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_c6(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; ec_c4; ec_c6; ec_disc] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0) ==> ~(ring_of_num k n = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 12:A`;
                 `ring_sub k t (ec_b2(k,a1,a2,a3,a4,a6)):A`]
    ZCC_FIELD_SOLVE) THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_SUB; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_num k 2:A`;
                 `ring_neg k (ring_add k (ring_mul k a1 x) a3):A`]
    ZCC_FIELD_SOLVE) THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_NEG; RING_ADD; RING_MUL; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN
  SUBGOAL_THEN
   `ring_add k (ec_b2(k,a1,a2,a3,a4,a6)) (ring_mul k (ring_of_num k 12) x) =
    t:A`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul k (ring_of_num k 12) x =
      ring_sub k t (ec_b2(k,a1,a2,a3,a4,a6)):A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                           (ring_mul k a1 x)) a3 = ring_0 k:A`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul k (ring_of_num k 2) y =
      ring_neg k (ring_add k (ring_mul k a1 x) a3):A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k a1 y =
    ring_add k
     (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
       (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))) (a4:A)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k a1 y IN ring_carrier k /\
      ring_add k
       (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
         (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))) (a4:A) IN
      ring_carrier k`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ZCC_CANCEL_NUM_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `48`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    UNDISCH_TAC
     `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                             (ring_mul k a1 x)) a3 = ring_0 k:A` THEN
    UNDISCH_TAC
     `ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                 (ring_mul k (ring_of_num k 12) x) = t:A` THEN
    UNDISCH_TAC `ring_pow k t 2 = ec_c4(k,a1,a2,a3,a4,a6):A` THEN
    REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] ZCC_CRIT_ALG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ZCC_CANCEL_NUM_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `1728`] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* ZCC part 4. The two cases at a critical point (x,y) with b2 + 12x = t     *)
(* for a unit t: if 6 is a unit, x and y are integral; if 6 is in m and x is *)
(* integral, so is y, and F(x,y) is in m (from F (t c4 - 432 F) = Delta).    *)
(* ------------------------------------------------------------------------- *)

(* Membership in v of ring expressions in elements of v.                     *)

let ZCC_VIN_TAC =
  let thms = [IN_SUBRING_ADD; IN_SUBRING_SUB; IN_SUBRING_MUL; IN_SUBRING_NEG;
              IN_SUBRING_POW; IN_SUBRING_NUM; IN_SUBRING_INT; IN_SUBRING_0;
              IN_SUBRING_1] in
  REPEAT(FIRST_ASSUM ACCEPT_TAC ORELSE
         (FIRST(map MATCH_MP_TAC thms) THEN REPEAT CONJ_TAC));;

let ZCC_VAL_NOTIN_MUL = prove
 (`!(k:A ring) v m x y.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN v /\ y IN v /\ ~(x IN m) /\ ~(y IN m)
        ==> ~(ring_mul k x y IN m)`,
  MESON_TAC[ZCC_VAL_PRIME]);;

let ZCC_CASE_A = prove
 (`!k v m a1 a2 a3 a4 a6 t x y:A.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 6 IN m) /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\ t IN v /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                   (ring_mul k (ring_of_num k 12) x) = t /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                               (ring_mul k a1 x)) a3 = ring_0 k
        ==> x IN v /\ y IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
    t IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2 IN (m:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k 6 IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_of_num k 6 = ring_mul k (ring_of_num k 3) (ring_of_num k 2):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 12 IN (m:A->bool))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num k 12 = ring_mul k (ring_of_num k 6) (ring_of_num k 2):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_b2(k,a1,a2,a3,a4,a6) IN (v:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2] THEN ZCC_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_DIV THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `ring_of_num k 12:A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ZCC_VIN_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_num k 12) x =
      ring_sub k t (ec_b2(k,a1,a2,a3,a4,a6)):A`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ec_b2(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring)`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                   (ring_mul k (ring_of_num k 12) x) = t:A` THEN
      ZCC_PURE_RING_TAC;
      ZCC_VIN_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ZCC_VAL_DIV THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `ring_of_num k 2:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ZCC_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_of_num k 2) y =
    ring_neg k (ring_add k (ring_mul k a1 x) a3):A`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                             (ring_mul k a1 x)) a3 = ring_0 k:A` THEN
    ZCC_PURE_RING_TAC;
    ZCC_VIN_TAC]);;

let ZCC_CASE_B = prove
 (`!k v m a1 a2 a3 a4 a6 t x y:A.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_of_num k 6 IN m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        t IN v /\ ~(t IN m) /\
        ~(ec_c4(k,a1,a2,a3,a4,a6) IN m) /\ ec_disc(k,a1,a2,a3,a4,a6) IN m /\
        x IN v /\ y IN ring_carrier k /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                               (ring_mul k a1 x)) a3 = ring_0 k /\
        ring_mul k a1 y =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x 2))
                     (ring_mul k (ring_of_num k 2) (ring_mul k a2 x))) a4 /\
        ring_mul k
         (ring_sub k
           (ring_add k
             (ring_add k (ring_pow k y 2) (ring_mul k a1 (ring_mul k x y)))
             (ring_mul k a3 y))
           (ring_add k
             (ring_add k
               (ring_add k (ring_pow k x 3) (ring_mul k a2 (ring_pow k x 2)))
               (ring_mul k a4 x))
             a6))
         (ring_sub k (ring_mul k t (ec_c4(k,a1,a2,a3,a4,a6)))
           (ring_mul k (ring_of_num k 432)
             (ring_sub k
               (ring_add k
                 (ring_add k (ring_pow k y 2)
                             (ring_mul k a1 (ring_mul k x y)))
                 (ring_mul k a3 y))
               (ring_add k
                 (ring_add k
                   (ring_add k (ring_pow k x 3)
                               (ring_mul k a2 (ring_pow k x 2)))
                   (ring_mul k a4 x))
                 a6)))) =
        ec_disc(k,a1,a2,a3,a4,a6)
        ==> y IN v /\
            ring_sub k
             (ring_add k
               (ring_add k (ring_pow k y 2) (ring_mul k a1 (ring_mul k x y)))
               (ring_mul k a3 y))
             (ring_add k
               (ring_add k
                 (ring_add k (ring_pow k x 3) (ring_mul k a2 (ring_pow k x 2)))
                 (ring_mul k a4 x))
               a6) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
    x IN ring_carrier k /\ t IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN v` ASSUME_TAC THENL
   [ASM_CASES_TAC `ring_of_num k 2 IN (m:A->bool)` THENL
     [MATCH_MP_TAC ZCC_VAL_DIV THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `a1:A`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ZCC_VIN_TAC] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~(ec_c4(k,a1,a2,a3,a4,a6) IN (m:A->bool))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ec_c4(k,a1,a2,a3,a4,a6) =
        ring_add k (ring_mul k a1 (ring_pow k a1 3))
         (ring_mul k (ring_of_num k 2)
           (ring_sub k
             (ring_add k (ring_mul k (ring_of_num k 4)
                                     (ring_mul k (ring_pow k a1 2) a2))
                         (ring_mul k (ring_of_num k 8) (ring_pow k a2 2)))
             (ring_mul k (ring_of_num k 12) (ec_b4(k,a1,a2,a3,a4,a6))))):A`
      SUBST1_TAC THENL
       [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN ZCC_PURE_RING_TAC; ALL_TAC] THEN
      USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN CONJ_TAC THEN
      USE_THEN "id" (MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[ec_b4] THEN ZCC_VIN_TAC;
      MATCH_MP_TAC ZCC_VAL_DIV THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `ring_of_num k 2:A`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ZCC_VIN_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul k (ring_of_num k 2) y =
        ring_neg k (ring_add k (ring_mul k a1 x) a3):A`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y)
                                 (ring_mul k a1 x)) a3 = ring_0 k:A` THEN
        ZCC_PURE_RING_TAC;
        ZCC_VIN_TAC]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = ring_sub k
         (ring_add k
           (ring_add k (ring_pow k y 2) (ring_mul k a1 (ring_mul k x y)))
           (ring_mul k a3 y))
         (ring_add k
           (ring_add k
             (ring_add k (ring_pow k x 3) (ring_mul k a2 (ring_pow k x 2)))
             (ring_mul k a4 x))
           (a6:A))` THEN
  SUBGOAL_THEN `(f:A) IN v` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ZCC_VIN_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ec_c4(k,a1,a2,a3,a4,a6) IN (v:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN ZCC_VIN_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k t (ec_c4(k,a1,a2,a3,a4,a6)))
               (ring_mul k (ring_of_num k 432) f) IN (m:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f:A`;
                   `ring_sub k (ring_mul k t (ec_c4(k,a1,a2,a3,a4,a6)))
                               (ring_mul k (ring_of_num k 432) f):A`]
      ZCC_VAL_PRIME) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ZCC_VIN_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k (ring_of_num k 432) f IN (m:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(f:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_of_num k 432) f =
      ring_mul k (ring_mul k (ring_of_num k 72) f) (ring_of_num k 6):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k t (ec_c4(k,a1,a2,a3,a4,a6)) IN (m:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k t (ec_c4(k,a1,a2,a3,a4,a6)) =
      ring_add k
       (ring_sub k (ring_mul k t (ec_c4(k,a1,a2,a3,a4,a6)))
                   (ring_mul k (ring_of_num k 432) f))
       (ring_mul k (ring_of_num k 432) f):A`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(f:A) IN ring_carrier k /\
        ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ZCC_PURE_RING_TAC];
      USE_THEN "id" (MATCH_MP_TAC o el 0 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `t:A`;
                   `ec_c4(k,a1,a2,a3,a4,a6):A`] ZCC_VAL_PRIME) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ZCC part 5. The critical centre over a valuation subring: if Delta is in  *)
(* m, c4 is not, and s^2 = c4, one of the critical points for t = s, -s is   *)
(* integral with F(x0,y0) in m. If 6 is a unit both are integral and         *)
(* F1 F2 = -Delta/432; if 6 is in m, the w = 6x are the roots of             *)
(* w^2 + b2 w + 6 b4 with w1 - w2 = s, so one of them is a unit and the      *)
(* other x = b4/w is integral.                                               *)
(* ------------------------------------------------------------------------- *)

let ZCC_SIDE_TAC =
  REPEAT CONJ_TAC THEN
  TRY(FIRST [ZCC_VIN_TAC THEN NO_TAC; RING_CARRIER_TAC THEN NO_TAC]);;

let ZCC_VAL_SIX = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ~(ring_of_num k 6 IN m)
        ==> ~(ring_of_num k 2 IN m) /\ ~(ring_of_num k 12 IN m) /\
            ~(ring_of_num k 432 IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN `~(ring_of_num k 2 IN (m:A->bool))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num k 6 IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_of_num k 6 = ring_mul k (ring_of_num k 3) (ring_of_num k 2):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
    USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 12 IN (m:A->bool))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num k 12 = ring_mul k (ring_of_num k 6) (ring_of_num k 2):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 72 IN (m:A->bool))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num k 72 = ring_mul k (ring_of_num k 6) (ring_of_num k 12):A`
    SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_of_num k 432 = ring_mul k (ring_of_num k 6) (ring_of_num k 72):A`
  SUBST1_TAC THENL [ZCC_PURE_RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ZCC_VAL_NOTIN_MUL THEN EXISTS_TAC `v:A->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ZCC_VIN_TAC);;

let ZCC_CENTRE_CORE = prove
 (`!k v m a1 a2 a3 a4 a6 s:A.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        s IN ring_carrier k /\ ring_pow k s 2 = ec_c4(k,a1,a2,a3,a4,a6) /\
        ec_disc(k,a1,a2,a3,a4,a6) IN m /\ ~(ec_c4(k,a1,a2,a3,a4,a6) IN m)
        ==> ?x0 y0.
              x0 IN v /\ y0 IN v /\
              ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                                     (ring_mul k a1 x0)) a3 = ring_0 k /\
              ring_mul k a1 y0 =
              ring_add k
               (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                           (ring_mul k (ring_of_num k 2)
                              (ring_mul k a2 x0)))
               a4 /\
              ~(ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                           (ring_mul k (ring_of_num k 12) x0) IN m) /\
              ring_sub k
               (ring_add k
                 (ring_add k (ring_pow k y0 2)
                   (ring_mul k a1 (ring_mul k x0 y0)))
                 (ring_mul k a3 y0))
               (ring_add k
                 (ring_add k
                   (ring_add k (ring_pow k x0 3)
                     (ring_mul k a2 (ring_pow k x0 2)))
                   (ring_mul k a4 x0))
                 a6) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_b2(k,a1,a2,a3,a4,a6) IN v /\ ec_b4(k,a1,a2,a3,a4,a6) IN v /\
    ec_c4(k,a1,a2,a3,a4,a6) IN v /\ ec_c6(k,a1,a2,a3,a4,a6) IN v /\
    ec_disc(k,a1,a2,a3,a4,a6) IN (v:A->bool)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; ec_c4; ec_c6; ec_disc] THEN
    REPEAT CONJ_TAC THEN ZCC_VIN_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_b2(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_b4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_c4(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_c6(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_MONIC THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:A->bool`; `ring_0 k:A`;
      `ring_neg k (ec_c4(k,a1,a2,a3,a4,a6)):A`] THEN
    ASM_REWRITE_TAC[] THEN ZCC_SIDE_TAC THEN ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((s:A) IN m)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ec_c4(k,a1,a2,a3,a4,a6) IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ec_c4(k,a1,a2,a3,a4,a6) = ring_mul k s s:A`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_pow k s 2 = ec_c4(k,a1,a2,a3,a4,a6):A` THEN
      ZCC_PURE_RING_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg k s IN v /\ ~(ring_neg k s IN m) /\
    ring_neg k s IN ring_carrier k /\
    ring_pow k (ring_neg k s) 2 = ec_c4(k,a1,a2,a3,a4,a6):A`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ZCC_VIN_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~((s:A) IN m)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `s = ring_neg k (ring_neg k s):A` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_NEG_NEG];
        USE_THEN "id" (MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
        ASM_REWRITE_TAC[]];
      RING_CARRIER_TAC;
      UNDISCH_TAC `ring_pow k s 2 = ec_c4(k,a1,a2,a3,a4,a6):A` THEN
      ZCC_PURE_RING_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `s:A`] ZCC_CRIT_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_neg k s:A`] ZCC_CRIT_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:A` (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC)) THEN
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
  ABBREV_TAC
   `f2 = ring_sub k
          (ring_add k
            (ring_add k (ring_pow k y2 2) (ring_mul k a1 (ring_mul k x2 y2)))
            (ring_mul k a3 y2))
          (ring_add k
            (ring_add k
              (ring_add k (ring_pow k x2 3) (ring_mul k a2 (ring_pow k x2 2)))
              (ring_mul k a4 x2))
            (a6:A))` THEN
  ASM_CASES_TAC `ring_of_num k 6 IN (m:A->bool)` THENL
   [SUBGOAL_THEN
     `ring_mul k (ring_of_num k 6) x1 IN v /\
      ring_mul k (ring_of_num k 6) x2 IN (v:A->bool)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ZCC_VAL_MONIC THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `m:A->bool`; `ec_b2(k,a1,a2,a3,a4,a6):A`;
        `ring_mul k (ring_of_num k 6) (ec_b4(k,a1,a2,a3,a4,a6)):A`] THEN
      ASM_REWRITE_TAC[] THEN ZCC_SIDE_TAC THENL
       [UNDISCH_TAC
         `ring_add k
           (ring_add k (ring_mul k (ring_of_num k 6) (ring_pow k x1 2))
                       (ring_mul k (ec_b2(k,a1,a2,a3,a4,a6)) x1))
           (ec_b4(k,a1,a2,a3,a4,a6)) = ring_0 k:A`;
        UNDISCH_TAC
         `ring_add k
           (ring_add k (ring_mul k (ring_of_num k 6) (ring_pow k x2 2))
                       (ring_mul k (ec_b2(k,a1,a2,a3,a4,a6)) x2))
           (ec_b4(k,a1,a2,a3,a4,a6)) = ring_0 k:A`] THEN
      ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (ring_mul k (ring_of_num k 6) x1) x2 =
      ec_b4(k,a1,a2,a3,a4,a6) /\
      ring_mul k (ring_mul k (ring_of_num k 6) x2) x1 =
      ec_b4(k,a1,a2,a3,a4,a6) /\
      ring_sub k (ring_mul k (ring_of_num k 6) x1)
                 (ring_mul k (ring_of_num k 6) x2) = s:A`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC ZCC_CANCEL_NUM_EQ THENL
       [MAP_EVERY EXISTS_TAC [`k:A ring`; `24`];
        MAP_EVERY EXISTS_TAC [`k:A ring`; `24`];
        MAP_EVERY EXISTS_TAC [`k:A ring`; `2`]] THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN ZCC_SIDE_TAC THEN
      UNDISCH_TAC
       `ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                   (ring_mul k (ring_of_num k 12) x1) = s:A` THEN
      UNDISCH_TAC
       `ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                   (ring_mul k (ring_of_num k 12) x2) = ring_neg k s:A` THEN
      UNDISCH_TAC `ring_pow k s 2 = ec_c4(k,a1,a2,a3,a4,a6):A` THEN
      REWRITE_TAC[ec_c4] THEN ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `ring_mul k (ring_of_num k 6) x1 IN (m:A->bool)` THENL
     [SUBGOAL_THEN `~(ring_mul k (ring_of_num k 6) x2 IN (m:A->bool))`
      ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((s:A) IN m)` THEN REWRITE_TAC[] THEN
        UNDISCH_TAC
         `ring_sub k (ring_mul k (ring_of_num k 6) x1)
                     (ring_mul k (ring_of_num k 6) x2) = s:A` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "id" (MATCH_MP_TAC o el 1 o CONJUNCTS) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(x1:A) IN v` ASSUME_TAC THENL
       [MATCH_MP_TAC ZCC_VAL_DIV THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `m:A->bool`; `ring_mul k (ring_of_num k 6) x2:A`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `s:A`; `x1:A`; `y1:A`]
        ZCC_CASE_B) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(x2:A) IN v` ASSUME_TAC THENL
       [MATCH_MP_TAC ZCC_VAL_DIV THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `m:A->bool`; `ring_mul k (ring_of_num k 6) x1:A`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `ring_neg k s:A`; `x2:A`; `y2:A`]
        ZCC_CASE_B) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`x2:A`; `y2:A`] THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_SIX) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `s:A`; `x1:A`; `y1:A`]
      ZCC_CASE_A) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `ring_neg k s:A`; `x2:A`; `y2:A`]
      ZCC_CASE_A) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(f1:A) IN v /\ (f2:A) IN v` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "f1" THEN EXPAND_TAC "f2" THEN CONJ_TAC THEN ZCC_VIN_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(f1:A) IN ring_carrier k /\ (f2:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(f1:A) IN m` THENL
     [MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k s (ec_c4(k,a1,a2,a3,a4,a6)))
                 (ring_mul k (ring_of_num k 432) f1) IN (m:A->bool)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `f1:A`;
                     `ring_sub k (ring_mul k s (ec_c4(k,a1,a2,a3,a4,a6)))
                                 (ring_mul k (ring_of_num k 432) f1):A`]
        ZCC_VAL_PRIME) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ZCC_VIN_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (ring_of_num k 432) f2 IN (m:A->bool)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k (ring_of_num k 432) f2 =
        ring_neg k
         (ring_sub k (ring_mul k s (ec_c4(k,a1,a2,a3,a4,a6)))
                     (ring_mul k (ring_of_num k 432) f1)):A`
      SUBST1_TAC THENL
       [MATCH_MP_TAC ZCC_CANCEL_NUM_EQ THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `2`] THEN
        ASM_REWRITE_TAC[ARITH_EQ] THEN ZCC_SIDE_TAC THEN
        UNDISCH_TAC
         `ring_mul k (ring_of_num k 864) f1 =
          ring_add k (ring_mul k s (ec_c4(k,a1,a2,a3,a4,a6)))
                     (ec_c6(k,a1,a2,a3,a4,a6)):A` THEN
        UNDISCH_TAC
         `ring_mul k (ring_of_num k 864) f2 =
          ring_add k (ring_mul k (ring_neg k s) (ec_c4(k,a1,a2,a3,a4,a6)))
                     (ec_c6(k,a1,a2,a3,a4,a6)):A` THEN
        ZCC_PURE_RING_TAC;
        USE_THEN "id" (MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                   `ring_of_num k 432:A`; `f2:A`] ZCC_VAL_PRIME) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ZCC_VIN_TAC; DISCH_TAC] THEN
    MAP_EVERY EXISTS_TAC [`x2:A`; `y2:A`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ZCC part 6. The centre is fixed by every ring endomorphism g of k that    *)
(* fixes the coefficients and acts trivially modulo m on v: g x0 is a root   *)
(* of 6X^2 + b2 X + b4, and the other root differs from x0 by -(b2+12x0)/6,  *)
(* a unit. Then EC_CRITICAL_CENTRE_EXISTS.                                   *)
(* ------------------------------------------------------------------------- *)

let ZCC_CENTRE_FIXED = prove
 (`!k v m a1 a2 a3 a4 a6 (g:A->A) x0 y0.
        ring_char k = 0 /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        ring_homomorphism(k,k) g /\
        (!a. a IN v ==> ring_sub k (g a) a IN m) /\
        a1 IN v /\ a2 IN v /\ a3 IN v /\ a4 IN v /\ a6 IN v /\
        g a1 = a1 /\ g a2 = a2 /\ g a3 = a3 /\ g a4 = a4 /\
        x0 IN v /\ y0 IN v /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k a1 x0)) a3 = ring_0 k /\
        ring_mul k a1 y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2) (ring_mul k a2 x0))) a4 /\
        ~(ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                     (ring_mul k (ring_of_num k 12) x0) IN m)
        ==> g x0 = x0 /\ g y0 = y0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
    x0 IN ring_carrier k /\ y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) x0 IN ring_carrier k /\ g y0 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `x0:A`; `y0:A`] ZCC_HOM_CRIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`] ZCC_CRIT_ALG) THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `(g:A->A) x0`; `(g:A->A) y0`] ZCC_CRIT_ALG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ec_b2(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring) /\
                ec_b4(k,a1,a2,a3,a4,a6) IN ring_carrier (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                   (ring_mul k (ring_of_num k 12) x0) IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_add k (ring_mul k (ring_of_num k 6) (ring_add k ((g:A->A) x0) x0))
                 (ec_b2(k,a1,a2,a3,a4,a6)) = ring_0 k:A`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_sub k ((g:A->A) x0) x0`;
                     `ring_add k (ring_mul k (ring_of_num k 6)
                                    (ring_add k ((g:A->A) x0) x0))
                                 (ec_b2(k,a1,a2,a3,a4,a6))`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ZCC_SIDE_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `p /\ ~q ==> (p <=> q \/ r) ==> r`) THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
      UNDISCH_TAC
       `ring_add k
         (ring_add k
           (ring_mul k (ring_of_num k 6) (ring_pow k ((g:A->A) x0) 2))
           (ring_mul k (ec_b2(k,a1,a2,a3,a4,a6)) ((g:A->A) x0)))
         (ec_b4(k,a1,a2,a3,a4,a6)) = ring_0 k:A` THEN
      UNDISCH_TAC
       `ring_add k
         (ring_add k (ring_mul k (ring_of_num k 6) (ring_pow k x0 2))
                     (ring_mul k (ec_b2(k,a1,a2,a3,a4,a6)) x0))
         (ec_b4(k,a1,a2,a3,a4,a6)) = ring_0 k:A` THEN
      ZCC_PURE_RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k (ec_b2(k,a1,a2,a3,a4,a6))
                 (ring_mul k (ring_of_num k 12) x0) =
      ring_mul k (ring_of_num k 6)
                 (ring_neg k (ring_sub k ((g:A->A) x0) x0)):A`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_add k (ring_mul k (ring_of_num k 6) (ring_add k ((g:A->A) x0) x0))
                   (ec_b2(k,a1,a2,a3,a4,a6)) = ring_0 k:A` THEN
      ZCC_PURE_RING_TAC;
      USE_THEN "id" (MATCH_MP_TAC o el 3 o CONJUNCTS) THEN
      CONJ_TAC THENL [ZCC_VIN_TAC; ALL_TAC] THEN
      USE_THEN "id" (MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    MATCH_MP_TAC ZCC_CANCEL_NUM_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `2`] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    UNDISCH_TAC
     `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                             (ring_mul k a1 x0)) a3 = ring_0 k:A` THEN
    UNDISCH_TAC
     `ring_add k (ring_add k (ring_mul k (ring_of_num k 2) ((g:A->A) y0))
                             (ring_mul k a1 ((g:A->A) x0)))
                 a3 = ring_0 k:A` THEN
    ASM_REWRITE_TAC[] THEN ZCC_PURE_RING_TAC]);;

let EC_CRITICAL_CENTRE_EXISTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q
        ==> ?x0 y0.
              x0 IN v /\ y0 IN v /\
              ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                                     (ring_mul k (ring_of_int k A1) x0))
                         (ring_of_int k A3) = ring_0 k /\
              ring_mul k (ring_of_int k A1) y0 =
              ring_add k
               (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                           (ring_mul k (ring_of_num k 2)
                              (ring_mul k (ring_of_int k A2) x0)))
               (ring_of_int k A4) /\
              ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                         (ring_mul k (ring_of_num k 12) x0) IN v /\
              ~(ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                           (ring_mul k (ring_of_num k 12) x0) IN m) /\
              ring_sub k
               (ring_add k
                 (ring_add k (ring_pow k y0 2)
                   (ring_mul k (ring_of_int k A1) (ring_mul k x0 y0)))
                 (ring_mul k (ring_of_int k A3) y0))
               (ring_add k
                 (ring_add k
                   (ring_add k (ring_pow k x0 3)
                     (ring_mul k (ring_of_int k A2) (ring_pow k x0 2)))
                   (ring_mul k (ring_of_int k A4) x0))
                 (ring_of_int k A6)) IN m /\
              (!g. g IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m)
                   ==> g x0 = x0 /\ g y0 = y0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
    ring_of_int k A3 IN v /\ ring_of_int k A4 IN v /\
    ring_of_int (k:A ring) A6 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `2`;
                 `ec_c4(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6):A`]
    ALGCLOSED_POW_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
    RING_CARRIER_TAC;
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `s:A`] ZCC_CENTRE_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GXA_EC_DISC_INT_EQ; ZCC_INT_INVARIANTS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(SPEC_ALL ZCC_INT_INVARIANTS))] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_b2] THEN ZCC_VIN_TAC; ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    GFD_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (g:A->A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC ZCC_CENTRE_FIXED THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
    (ASSUME `ring_homomorphism(k,k) (g:A->A)`)]);;

(* ------------------------------------------------------------------------- *)
(* ZCC part 7. The residue field of v: the coset map is a ring homomorphism  *)
(* from subring_generated k v onto a field, with kernel m. Then E_0 is the   *)
(* complement of the integral points that reduce to the node, by             *)
(* ZCC_NODE_FIELD over the residue field.                                    *)
(* ------------------------------------------------------------------------- *)

let ZCC_RES_FACTS = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> field (quotient_ring (subring_generated k v) m) /\
            ring_homomorphism
             (subring_generated k v,quotient_ring (subring_generated k v) m)
             (ring_coset (subring_generated k v) m) /\
            (!n. ring_coset (subring_generated k v) m (ring_of_int k n) =
                 ring_of_int (quotient_ring (subring_generated k v) m) n) /\
            (!z. z IN v
                 ==> ring_coset (subring_generated k v) m z IN
                     ring_carrier(quotient_ring (subring_generated k v) m)) /\
            (!z. z IN v
                 ==> (ring_coset (subring_generated k v) m z =
                      ring_0(quotient_ring (subring_generated k v) m) <=>
                      z IN m)) /\
            (!z w. z IN v /\ w IN v
                   ==> (ring_coset (subring_generated k v) m z =
                        ring_coset (subring_generated k v) m w <=>
                        ring_sub k z w IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; QUOTIENT_RING_0] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism
       (subring_generated k v,quotient_ring (subring_generated k v) m)
       (ring_coset (subring_generated (k:A ring) v) m)`)) THEN
    REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated (k:A ring) v` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`;
                   `z:A`; `w:A`] RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED]]);;

let ZCC_ZERO_COMPONENT_SOME = prove
 (`!(k:A ring) v m A1 A2 A3 A4 A6 x y.
        ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) <=>
        ~(x IN v) \/
        x IN v /\ y IN v /\
        ec_points
         (quotient_ring (subring_generated k v) m,
          ring_of_int (quotient_ring (subring_generated k v) m) A1,
          ring_of_int (quotient_ring (subring_generated k v) m) A2,
          ring_of_int (quotient_ring (subring_generated k v) m) A3,
          ring_of_int (quotient_ring (subring_generated k v) m) A4,
          ring_of_int (quotient_ring (subring_generated k v) m) A6)
         (SOME(ring_coset (subring_generated k v) m x,
               ring_coset (subring_generated k v) m y))`,
  REWRITE_TAC[ec_zero_component; option_DISTINCT; option_INJ; PAIR_EQ] THEN
  MESON_TAC[]);;

let EC_ZERO_COMPONENT_NODE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m x0 y0 x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ valuation_lies_over k (v,m) q /\
        x0 IN v /\ y0 IN v /\
        ring_add k (ring_add k (ring_mul k (ring_of_num k 2) y0)
                               (ring_mul k (ring_of_int k A1) x0))
                   (ring_of_int k A3) = ring_0 k /\
        ring_mul k (ring_of_int k A1) y0 =
        ring_add k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x0 2))
                     (ring_mul k (ring_of_num k 2)
                        (ring_mul k (ring_of_int k A2) x0)))
         (ring_of_int k A4) /\
        ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                   (ring_mul k (ring_of_num k 12) x0) IN v /\
        ~(ring_add k (ring_of_int k (ec_b2(integer_ring,A1,A2,A3,A4,A6)))
                     (ring_mul k (ring_of_num k 12) x0) IN m) /\
        ring_sub k
         (ring_add k
           (ring_add k (ring_pow k y0 2)
             (ring_mul k (ring_of_int k A1) (ring_mul k x0 y0)))
           (ring_mul k (ring_of_int k A3) y0))
         (ring_add k
           (ring_add k
             (ring_add k (ring_pow k x0 3)
               (ring_mul k (ring_of_int k A2) (ring_pow k x0 2)))
             (ring_mul k (ring_of_int k A4) x0))
           (ring_of_int k A6)) IN m /\
        ec_curve (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) (SOME(x,y))
        ==> (~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) (SOME(x,y)) <=>
             ring_sub k x x0 IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
    ring_of_int k A3 IN v /\ ring_of_int k A4 IN v /\
    ring_of_int (k:A ring) A6 IN v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_INT]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  STRIP_TAC THEN REWRITE_TAC[ZCC_ZERO_COMPONENT_SOME] THEN
  ASM_CASES_TAC `(x:A) IN v` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x0:A`; `x:A`]
      GFD_VCOSET) THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(y:A) IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC ZCC_VAL_MONIC THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:A->bool`;
      `ring_add k (ring_mul k (ring_of_int k A1) x) (ring_of_int k A3):A`;
      `ring_neg k
        (ring_add k (ring_pow k x 3)
          (ring_add k (ring_mul k (ring_of_int k A2) (ring_pow k x 2))
            (ring_add k (ring_mul k (ring_of_int k A4) x)
                        (ring_of_int k A6)))):A`] THEN
    ASM_REWRITE_TAC[] THEN ZCC_SIDE_TAC THEN
    UNDISCH_TAC
     `ring_add k (ring_pow k y 2)
       (ring_add k (ring_mul k (ring_of_int k A1) (ring_mul k x y))
                   (ring_mul k (ring_of_int k A3) y)) =
      ring_add k (ring_pow k x 3)
       (ring_add k (ring_mul k (ring_of_int k A2) (ring_pow k x 2))
         (ring_add k (ring_mul k (ring_of_int k A4) x)
                     (ring_of_int k A6))):A` THEN
    ZCC_PURE_RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rint") (CONJUNCTS_THEN2 (LABEL_TAC "rcar")
     (CONJUNCTS_THEN2 (LABEL_TAC "rzero") (LABEL_TAC "req")))))) THEN
  ABBREV_TAC `kk = quotient_ring (subring_generated k v) (m:A->bool)` THEN
  ABBREV_TAC `rho = ring_coset (subring_generated k v) (m:A->bool)` THEN
  USE_THEN "req" (MP_TAC o SPECL [`x:A`; `x0:A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `ring_add kk
     (ring_add kk (ring_mul kk (ring_of_num kk 2) (rho y0))
                  (ring_mul kk (ring_of_int kk A1) (rho x0)))
     (ring_of_int kk A3) = ring_0 (kk:(A->bool)ring) /\
    ring_mul kk (ring_of_int kk A1) (rho y0) =
    ring_add kk
     (ring_add kk (ring_mul kk (ring_of_num kk 3) (ring_pow kk (rho x0) 2))
       (ring_mul kk (ring_of_num kk 2)
         (ring_mul kk (ring_of_int kk A2) ((rho:A->A->bool) x0))))
     (ring_of_int kk A4)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) v`; `kk:(A->bool)ring`;
      `rho:A->A->bool`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
      `ring_of_int k A3:A`; `ring_of_int k A4:A`; `x0:A`; `y0:A`]
     ZCC_HOM_CRIT) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED;
                    RING_OF_NUM_SUBRING_GENERATED;
                    RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kk
     (ring_add kk
       (ring_add kk (ring_pow kk ((rho:A->A->bool) y0) 2)
         (ring_mul kk (ring_of_int kk A1) (ring_mul kk (rho x0) (rho y0))))
       (ring_mul kk (ring_of_int kk A3) (rho y0)))
     (ring_add kk
       (ring_add kk
         (ring_add kk (ring_pow kk (rho x0) 3)
           (ring_mul kk (ring_of_int kk A2) (ring_pow kk (rho x0) 2)))
         (ring_mul kk (ring_of_int kk A4) (rho x0)))
       (ring_of_int kk A6)) = ring_0 (kk:(A->bool)ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) v`; `kk:(A->bool)ring`;
      `rho:A->A->bool`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
      `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
      `x0:A`; `y0:A`] ZCC_HOM_F) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
                    RING_POW_SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "rzero" (MP_TAC o SPEC
     `ring_sub k
       (ring_add k
         (ring_add k (ring_pow k y0 2)
           (ring_mul k (ring_of_int k A1) (ring_mul k x0 y0)))
         (ring_mul k (ring_of_int k A3) y0))
       (ring_add k
         (ring_add k
           (ring_add k (ring_pow k x0 3)
             (ring_mul k (ring_of_int k A2) (ring_pow k x0 2)))
           (ring_mul k (ring_of_int k A4) x0))
         (ring_of_int k A6)):A`) THEN
    ANTS_TAC THENL
     [ZCC_VIN_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
                   ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(kk,ring_of_int kk A1,ring_of_int kk A2,ring_of_int kk A3,
             ring_of_int kk A4,ring_of_int kk A6)
            (SOME((rho:A->A->bool) x,rho y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) v`; `kk:(A->bool)ring`;
      `rho:A->A->bool`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
      `ring_of_int k A3:A`; `ring_of_int k A4:A`; `ring_of_int k A6:A`;
      `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[ec_map] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ec_curve; CONJUNCT2 SUBRING_GENERATED;
                RING_POW_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ZCC_NODE_FIELD THEN
  EXISTS_TAC `(rho:A->A->bool) y0` THEN
  ASM_SIMP_TAC[RING_OF_INT]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_eczero_iface;;
type_invention_error := ellport_eczero_tie;;
