(* ========================================================================= *)
(* Velu quotients.                                                           *)
(*                                                                           *)
(* For a point q of odd order 2n + 1, the summing set ec_summing_set is the  *)
(* coordinates of q, 2q, ..., nq, and the quotient ec_velu_quotient is built *)
(* from the Velu quantities t_Q, u_Q, w_Q (ec_velu_tq, ec_velu_uq,           *)
(* ec_velu_wq) summed over it.                                               *)
(*                                                                           *)
(*   ec_velu_quotient is Velu's curve E/<q> of velu.ml                       *)
(*   (EC_VELU_QUOTIENT_SUMMING_SET), and the Velu map (ec_velu_xs,           *)
(*   ec_velu_ys) lands on it (EC_VELU_MAP_SUMMING_SET)                       *)
(*   the discriminant: Delta(E/<q>) (prod u_Q)^4 = Delta^(2n+1) over any     *)
(*   field (EC_VELU_QUOTIENT_DISC), hence nonzero                            *)
(*   (EC_VELU_QUOTIENT_DISC_NZ)                                              *)
(*   descent: for a Galois-stable <q> over Q the quotient is defined over    *)
(*   Q (EC_VELU_DESCENT_RATIONAL)                                            *)
(*   the cofixed-line statements: if the Galois action is trivial on E[p]/N, *)
(*   it acts on N by the determinant (EC_COFIXED_DET_ACTION), and then p     *)
(*   divides #E(F_l) at good primes l <> p (EC_COFIXED_PRIME_DIVIDES_CARD)   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgalq.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_veluq_iface = !the_interface;;
let ellport_veluq_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions.                                                              *)
(* ------------------------------------------------------------------------- *)

let ec_velu_tq = define
 `ec_velu_tq(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x:A,y:A) =
        ring_sub f (ring_mul f (ring_of_num f 2)
                               (ec_vgx(f,a1,a2,a3,a4,a6) (x,y)))
                   (ring_mul f a1 (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)))`;;

let ec_velu_uq = define
 `ec_velu_uq(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x:A,y:A) =
        ring_pow f (ec_vgy(f,a1,a2,a3,a4,a6) (x,y)) 2`;;

let ec_velu_wq = define
 `ec_velu_wq(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x:A,y:A) =
        ring_add f (ec_velu_uq(f,a1,a2,a3,a4,a6) (x,y))
                   (ring_mul f x (ec_velu_tq(f,a1,a2,a3,a4,a6) (x,y)))`;;

let ec_velu_quotient = define
 `ec_velu_quotient(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (s:A#A->bool) =
        (f,a1,a2,a3,
         ring_sub f a4
          (ring_mul f (ring_of_num f 5)
             (ring_sum f s (ec_velu_tq(f,a1,a2,a3,a4,a6)))),
         ring_sub f
          (ring_sub f a6
            (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6))
               (ring_sum f s (ec_velu_tq(f,a1,a2,a3,a4,a6)))))
          (ring_mul f (ring_of_num f 7)
             (ring_sum f s (ec_velu_wq(f,a1,a2,a3,a4,a6)))))`;;

let ec_summing_set = define
 `ec_summing_set(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (q:(A#A)option) n =
        IMAGE (\k. ec_coords(group_pow (ec_group(f,a1,a2,a3,a4,a6)) q k))
              (1..n)`;;

let ec_velu_xs = define
 `ec_velu_xs(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (s:A#A->bool) (x:A) =
        ring_add f x
         (ring_sum f s
           (\p. ring_add f
                 (ring_div f (ec_velu_tq(f,a1,a2,a3,a4,a6) p)
                             (ring_sub f x (FST p)))
                 (ring_div f (ec_velu_uq(f,a1,a2,a3,a4,a6) p)
                             (ring_pow f (ring_sub f x (FST p)) 2))))`;;

let ec_velu_ys = define
 `ec_velu_ys(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (s:A#A->bool) (x:A) (y:A) =
        ring_sub f y
         (ring_sum f s
           (\p. ring_add f
                 (ring_add f
                   (ring_div f
                     (ring_mul f (ec_velu_uq(f,a1,a2,a3,a4,a6) p)
                       (ring_add f (ring_mul f (ring_of_num f 2) y)
                                   (ring_add f (ring_mul f a1 x) a3)))
                     (ring_pow f (ring_sub f x (FST p)) 3))
                   (ring_div f
                     (ring_mul f (ec_velu_tq(f,a1,a2,a3,a4,a6) p)
                       (ring_sub f
                         (ring_add f (ring_mul f a1 (ring_sub f x (FST p))) y)
                         (SND p)))
                     (ring_pow f (ring_sub f x (FST p)) 2)))
                 (ring_div f
                   (ring_sub f
                     (ring_mul f a1 (ec_velu_uq(f,a1,a2,a3,a4,a6) p))
                     (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) p)
                                 (ec_vgy(f,a1,a2,a3,a4,a6) p)))
                   (ring_pow f (ring_sub f x (FST p)) 2))))`;;

(* ------------------------------------------------------------------------- *)
(* ec_velu_quotient against velu.ml, veluiso.ml and kohel.ml.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Linear arithmetic over the num-valued assumptions only (ASM_ARITH_TAC     *)
(* fails when group facts are among the assumptions).                        *)
(* ------------------------------------------------------------------------- *)

let VLA_IS_ARITH t =
  let t' = if is_neg t then dest_neg t else t in
  try (is_eq t' && type_of(lhs t') = `:num`) ||
      (let op,args = strip_comb t' in
       length args = 2 && type_of(hd args) = `:num` &&
       mem (fst(dest_const op)) ["<"; "<="; ">"; ">="])
  with Failure _ -> false;;

let VLA_ARITH_TAC : tactic =
  fun (asl,w) ->
    (MAP_EVERY (fun (_,th) -> MP_TAC th)
       (filter (fun (_,th) -> VLA_IS_ARITH(concl th)) asl) THEN
     ARITH_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* A cyclic group of odd order 2n+1 minus the identity is {x^k : 1 <= k <=  *)
(* n} together with the inverses, disjointly.                               *)
(* ------------------------------------------------------------------------- *)

let VLA_CYCLIC_PAIRS = prove
 (`!G (x:A) n.
        x IN group_carrier G /\ group_element_order G x = 2 * n + 1
        ==> group_carrier(subgroup_generated G {x}) DELETE group_id G =
            IMAGE (group_pow G x) (1..n) UNION
            IMAGE (\k. group_inv G (group_pow G x k)) (1..n) /\
            DISJOINT (IMAGE (group_pow G x) (1..n))
                     (IMAGE (\k. group_inv G (group_pow G x k)) (1..n)) /\
            (!i j. i IN 1..n /\ j IN 1..n /\
                   group_pow G x i = group_pow G x j ==> i = j) /\
            (!i j. i IN 1..n /\ j IN 1..n /\
                   group_inv G (group_pow G x i) =
                   group_inv G (group_pow G x j) ==> i = j) /\
            (!k. k IN 1..n ==> ~(group_pow G x k = group_id G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {x:A}) =
    {group_pow G x k | k | k < 2 * n + 1}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(strip_comb(lhs(concl th))) = `group_element_order:A group->A->num`))
    THEN MATCH_MP_TAC FINITE_CYCLIC_SUBGROUP_EXPLICIT THEN
    ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k <= 2 * n + 1
        ==> group_inv G (group_pow G (x:A) k) =
            group_pow G x ((2 * n + 1) - k)`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_LINV_EQ; GROUP_POW] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `k <= 2 * n + 1 ==> k + (2 * n + 1) - k =
                                                 2 * n + 1`] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(strip_comb(lhs(concl th))) = `group_element_order:A group->A->num`))
    THEN ASM_SIMP_TAC[GROUP_POW_ELEMENT_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 0 < k /\ k < 2 * n + 1 ==> ~(group_pow G (x:A) k = group_id G)`
  (LABEL_TAC "nz") THENL
   [ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN VLA_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < 2 * n + 1 /\ j < 2 * n + 1 /\
          group_pow G (x:A) i = group_pow G x j ==> i = j`
  (LABEL_TAC "inj") THENL
   [ASM_SIMP_TAC[GROUP_POW_EQ] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 * n + 1` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN 1..n /\ j IN 1..n /\
          group_inv G (group_pow G x i) = group_inv G (group_pow G x j)
          ==> group_pow G (x:A) ((2 * n + 1) - i) =
              group_pow G x ((2 * n + 1) - j)`
  (LABEL_TAC "inv2") THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inv" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [VLA_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "inv" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [VLA_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\k. group_inv G (group_pow G x k)) (1..n) =
    IMAGE (\k. group_pow G (x:A) ((2 * n + 1) - k)) (1..n)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!k:num. k IN s ==> (f:num->A) k = g k) ==> IMAGE f s = IMAGE g s`) THEN
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inv" MATCH_MP_TAC THEN VLA_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A` THEN
    REWRITE_TAC[IN_DELETE; IN_UNION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      ASM_CASES_TAC `k:num = 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
        REWRITE_TAC[GROUP_POW_0];
        ALL_TAC] THEN
      ASM_CASES_TAC `k:num <= n` THENL
       [DISJ1_TAC THEN EXISTS_TAC `k:num` THEN REWRITE_TAC[] THEN
        VLA_ARITH_TAC;
        DISJ2_TAC THEN EXISTS_TAC `(2 * n + 1) - k` THEN
        CONJ_TAC THENL [AP_TERM_TAC THEN VLA_ARITH_TAC; VLA_ARITH_TAC]];
      DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC))
      THEN FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
      CONJ_TAC THENL
       [EXISTS_TAC `k:num` THEN REWRITE_TAC[] THEN VLA_ARITH_TAC;
        USE_THEN "nz" MATCH_MP_TAC THEN VLA_ARITH_TAC;
        EXISTS_TAC `(2 * n + 1) - k` THEN REWRITE_TAC[] THEN VLA_ARITH_TAC;
        USE_THEN "nz" MATCH_MP_TAC THEN VLA_ARITH_TAC]];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY;
                IN_NUMSEG] THEN
    X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN `i = (2 * n + 1) - j` MP_TAC THENL
     [USE_THEN "inj" MATCH_MP_TAC THEN
      CONJ_TAC THENL [VLA_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [VLA_ARITH_TAC; ASM_REWRITE_TAC[]];
      VLA_ARITH_TAC];
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN VLA_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(2 * n + 1) - i = (2 * n + 1) - j` MP_TAC THENL
     [USE_THEN "inj" MATCH_MP_TAC THEN
      USE_THEN "inv2" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `(i:num) IN 1..n` THEN UNDISCH_TAC `(j:num) IN 1..n` THEN
      REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC;
      UNDISCH_TAC `(i:num) IN 1..n` THEN UNDISCH_TAC `(j:num) IN 1..n` THEN
      REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC];
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    USE_THEN "nz" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [VLA_ARITH_TAC; ASM_REWRITE_TAC[]]]);;
(* ------------------------------------------------------------------------- *)
(* The cyclic subgroup <q> of E for q of order 2n+1, and Velu-type sums      *)
(* over <q> - {O} as sums over the summing set of pair sums h(P) + h(-P).    *)
(* ------------------------------------------------------------------------- *)

let VLA_COORDS_INJ = prove
 (`!p q:(A#A)option.
        ~(p = NONE) /\ ~(q = NONE) ==> (ec_coords p = ec_coords q <=> p = q)`,
  REWRITE_TAC[FORALL_OPTION_THM; option_DISTINCT; ec_coords; option_INJ]);;

let VLA_SOME_COORDS = prove
 (`!p:(A#A)option. ~(p = NONE) ==> SOME(ec_coords p) = p`,
  REWRITE_TAC[FORALL_OPTION_THM; option_DISTINCT; ec_coords]);;

let VLA_NEG_NONE = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        ~(p = NONE) ==> ~(ec_neg(f,a1,a2,a3,a4,a6) p = NONE)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT; ec_neg]);;

let VLA_EC_CYCLIC = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1
        ==> group_carrier
              (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})
            subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
            FINITE(group_carrier
                    (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})) /\
            group_carrier
              (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})
            DELETE NONE =
            IMAGE (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q) (1..n) UNION
            IMAGE (\k. ec_neg(f,a1,a2,a3,a4,a6)
                         (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q k))
                  (1..n) /\
            DISJOINT
             (IMAGE (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q) (1..n))
             (IMAGE (\k. ec_neg(f,a1,a2,a3,a4,a6)
                           (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q k))
                    (1..n)) /\
            (!i j. i IN 1..n /\ j IN 1..n /\
                   group_pow (ec_group(f,a1,a2,a3,a4,a6)) q i =
                   group_pow (ec_group(f,a1,a2,a3,a4,a6)) q j
                   ==> i = j) /\
            (!i j. i IN 1..n /\ j IN 1..n /\
                   ec_neg(f,a1,a2,a3,a4,a6)
                     (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q i) =
                   ec_neg(f,a1,a2,a3,a4,a6)
                     (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q j)
                   ==> i = j) /\
            (!k. k IN 1..n
                 ==> group_pow (ec_group(f,a1,a2,a3,a4,a6)) q k IN
                     group_carrier
                      (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}) /\
                     ec_neg(f,a1,a2,a3,a4,a6)
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q k) IN
                     group_carrier
                      (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}) /\
                     ec_curve(f,a1,a2,a3,a4,a6)
                      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q k) /\
                     ~(group_pow (ec_group(f,a1,a2,a3,a4,a6)) q k = NONE))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `q:(A#A)option`;
                 `n:num`] VLA_CYCLIC_PAIRS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_EC_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "ecg" th THEN REWRITE_TAC[th]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `q:(A#A)option`]
      FINITE_CYCLIC_SUBGROUP_ORDER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (ec_group(f,a1,a2,a3,a4,a6)) q k IN
    group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
                    {q:(A#A)option})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_POW THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_SING];
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ecg" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [GSYM(CONJUNCT1(CONJUNCT2(
        CONJUNCT2 th)))]) THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `q:(A#A)option`;
                   `k:num`] GROUP_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ecg" (fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[IN];
    ASM_SIMP_TAC[]]);;

let VLA_SUM_PAIRS = prove
 (`!f a1 a2 a3 a4 a6:A q n (h:(A#A)option->A).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1 /\
        (!p. p IN group_carrier
                   (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}) /\
             ~(p = NONE)
             ==> h p IN ring_carrier f)
        ==> ring_sum f
              (group_carrier
                 (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})
               DELETE NONE) h =
            ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
              (\p. ring_add f (h(SOME p))
                              (h(ec_neg(f,a1,a2,a3,a4,a6) (SOME p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["sg"; "fin"; "split"; "disj"; "inj1"; "inj2"; "pts"] (CONJUNCTS th))) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum f (1..n)
     (\k. ring_add f
           (h(group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q k))
           (h(ec_neg(f,a1,a2,a3,a4,a6)
                (group_pow (ec_group(f,a1,a2,a3,a4,a6)) q k))))` THEN
  CONJ_TAC THENL
   [USE_THEN "split" SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
    ANTS_TAC THENL
     [USE_THEN "disj" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
      lhand o lhand o snd) THEN
    ANTS_TAC THENL [USE_THEN "inj1" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o
      rand o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN USE_THEN "inj2" ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC RING_SUM_ADD THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "pts" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VLA_NEG_NONE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_summing_set] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN USE_THEN "inj1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "pts" (fun th ->
      MP_TAC(SPEC `i:num` th) THEN MP_TAC(SPEC `j:num` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q i`;
                   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q j`]
      VLA_COORDS_INJ) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  REMOVE_THEN "pts" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q k`
    VLA_SOME_COORDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The summing set and the quotient curve ec_velu_quotient.                  *)
(* ------------------------------------------------------------------------- *)

let VLA_SUMMING_SET_FACTS = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1
        ==> FINITE(ec_summing_set(f,a1,a2,a3,a4,a6) q n) /\
            !p. p IN ec_summing_set(f,a1,a2,a3,a4,a6) q n
                ==> SOME p IN
                    group_carrier
                     (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}) /\
                    ec_curve(f,a1,a2,a3,a4,a6) (SOME p) /\
                    FST p IN ring_carrier f /\ SND p IN ring_carrier f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN DISCH_TAC THEN
  REWRITE_TAC[ec_summing_set; FORALL_IN_IMAGE] THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[VLA_SOME_COORDS] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q k`]
    VIN_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]));;

let EC_VELU_QUOTIENT_SUMMING_SET = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1
        ==> ec_velu_quotient(f,a1,a2,a3,a4,a6)
              (ec_summing_set(f,a1,a2,a3,a4,a6) q n) =
            ec_velu(f,a1,a2,a3,a4,a6)
              (group_carrier
                 (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_SUMMING_SET_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sfacts"))] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `group_carrier(subgroup_generated
                   (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q})`] VIN_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gc" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!p. p IN group_carrier(subgroup_generated
                (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q}) /\ ~(p = NONE)
        ==> FST(ec_coords p) IN ring_carrier f /\
            SND(ec_coords p) IN ring_carrier f /\
            ec_vgx(f,a1,a2,a3,a4,a6) (ec_coords p) IN ring_carrier f /\
            ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords p) IN ring_carrier f`
  (LABEL_TAC "gcar") THENL
   [X_GEN_TAC `p:(A#A)option` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `p:(A#A)option`] VIN_COORDS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "gc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `FST(ec_coords(p:(A#A)option))`;
                   `SND(ec_coords(p:(A#A)option))`] VTR_VG_CARRIER) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_t(f,a1,a2,a3,a4,a6)
      (group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})) =
    ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (ec_velu_tq(f:A ring,a1,a2,a3,a4,a6))`
  (LABEL_TAC "tsum") THENL
   [REWRITE_TAC[ec_velu_t] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `n:num`;
                   `\p. ec_vgx(f:A ring,a1,a2,a3,a4,a6) (ec_coords p)`]
      VLA_SUM_PAIRS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "gcar" (MP_TAC o SPEC `p:(A#A)option`) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `(x:A,y:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]] THEN
    STRIP_TAC THEN
    REWRITE_TAC[ec_coords; ec_neg; ec_vgx; ec_vgy; ec_velu_tq] THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_w(f,a1,a2,a3,a4,a6)
      (group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})) =
    ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (ec_velu_wq(f:A ring,a1,a2,a3,a4,a6))`
  (LABEL_TAC "wsum") THENL
   [REMOVE_THEN "tsum" (K ALL_TAC) THEN REWRITE_TAC[ec_velu_w] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `n:num`;
                   `\p. ring_sub f
                         (ring_mul f (FST(ec_coords p))
                            (ec_vgx(f:A ring,a1,a2,a3,a4,a6) (ec_coords p)))
                         (ring_mul f (SND(ec_coords p))
                            (ec_vgy(f,a1,a2,a3,a4,a6) (ec_coords p)))`]
      VLA_SUM_PAIRS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "gcar" (MP_TAC o SPEC `p:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `(x:A,y:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND]] THEN
    STRIP_TAC THEN
    REWRITE_TAC[ec_coords; ec_neg; ec_vgx; ec_vgy; ec_velu_wq; ec_velu_uq;
                ec_velu_tq] THEN
    RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu_quotient; ec_velu; ec_velu_a4; ec_velu_a6; PAIR_EQ] THEN
  REMOVE_THEN "tsum" SUBST1_TAC THEN REMOVE_THEN "wsum" SUBST1_TAC THEN
  REWRITE_TAC[ec_b2] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_summing_set(f:A ring,a1,a2,a3,a4,a6) q n`;
                 `ec_velu_tq(f:A ring,a1,a2,a3,a4,a6)`] RING_SUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_summing_set(f:A ring,a1,a2,a3,a4,a6) q n`;
                 `ec_velu_wq(f:A ring,a1,a2,a3,a4,a6)`] RING_SUM) THEN
  SPEC_TAC(`ring_sum f (ec_summing_set(f:A ring,a1,a2,a3,a4,a6) q n)
                       (ec_velu_tq(f,a1,a2,a3,a4,a6))`, `t:A`) THEN
  SPEC_TAC(`ring_sum f (ec_summing_set(f:A ring,a1,a2,a3,a4,a6) q n)
                       (ec_velu_wq(f,a1,a2,a3,a4,a6))`, `w:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;
(* ------------------------------------------------------------------------- *)
(* Pointwise: the pair sums of x(P + Q) - x(Q) and y(P + Q) - y(Q) over {Q,  *)
(* -Q} are the summands of ec_velu_xs and ec_velu_ys (VTR_ORBIT_2).          *)
(* ------------------------------------------------------------------------- *)

let VLA_DIV_SPLIT2 = prove
 (`!f t u d:A.
        field f /\ t IN ring_carrier f /\ u IN ring_carrier f /\
        d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> ring_div f (ring_add f (ring_mul f t d) u) (ring_pow f d 2) =
            ring_add f (ring_div f t d) (ring_div f u (ring_pow f d 2))`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let VLA_DIV_SPLIT3 = prove
 (`!f u m t k w d:A.
        field f /\ u IN ring_carrier f /\ m IN ring_carrier f /\
        t IN ring_carrier f /\ k IN ring_carrier f /\ w IN ring_carrier f /\
        d IN ring_carrier f /\ ~(d = ring_0 f)
        ==> ring_div f
             (ring_add f (ring_mul f u m)
               (ring_add f (ring_mul f (ring_mul f t k) d) (ring_mul f w d)))
             (ring_pow f d 3) =
            ring_add f
             (ring_add f (ring_div f (ring_mul f u m) (ring_pow f d 3))
                         (ring_div f (ring_mul f t k) (ring_pow f d 2)))
             (ring_div f w (ring_pow f d 2))`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let VLA_ORBIT_XY = prove
 (`!f a1 a2 a3 a4 a6 x y xp yp:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(xp,yp)) /\ ~(x = xp)
        ==> ring_add f
             (ring_sub f
               (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y))
                                (SOME(xp,yp))))) xp)
             (ring_sub f
               (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y))
                                (ec_neg(f,a1,a2,a3,a4,a6) (SOME(xp,yp))))))
               (FST(ec_coords(ec_neg(f,a1,a2,a3,a4,a6) (SOME(xp,yp)))))) =
            ring_add f
             (ring_div f (ec_velu_tq(f,a1,a2,a3,a4,a6) (xp,yp))
                         (ring_sub f x xp))
             (ring_div f (ec_velu_uq(f,a1,a2,a3,a4,a6) (xp,yp))
                         (ring_pow f (ring_sub f x xp) 2)) /\
            ring_add f
             (ring_sub f
               (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y))
                                (SOME(xp,yp))))) yp)
             (ring_sub f
               (SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y))
                                (ec_neg(f,a1,a2,a3,a4,a6) (SOME(xp,yp))))))
               (SND(ec_coords(ec_neg(f,a1,a2,a3,a4,a6) (SOME(xp,yp)))))) =
            ring_neg f
             (ring_add f
               (ring_add f
                 (ring_div f
                   (ring_mul f (ec_velu_uq(f,a1,a2,a3,a4,a6) (xp,yp))
                     (ring_add f (ring_mul f (ring_of_num f 2) y)
                                 (ring_add f (ring_mul f a1 x) a3)))
                   (ring_pow f (ring_sub f x xp) 3))
                 (ring_div f
                   (ring_mul f (ec_velu_tq(f,a1,a2,a3,a4,a6) (xp,yp))
                     (ring_sub f
                       (ring_add f (ring_mul f a1 (ring_sub f x xp)) y)
                       yp))
                   (ring_pow f (ring_sub f x xp) 2)))
               (ring_div f
                 (ring_sub f
                   (ring_mul f a1 (ec_velu_uq(f,a1,a2,a3,a4,a6) (xp,yp)))
                   (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (xp,yp))
                               (ec_vgy(f,a1,a2,a3,a4,a6) (xp,yp))))
                 (ring_pow f (ring_sub f x xp) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier f /\ y IN ring_carrier f /\
    xp IN ring_carrier f /\ yp IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  REWRITE_TAC[ec_neg] THEN
  ABBREV_TAC
   `yq = ring_neg f (ring_add f yp (ring_add f (ring_mul f a1 xp) (a3:A)))`
  THEN
  ASM_REWRITE_TAC[ec_add] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ec_coords; FST; SND] THEN
  ABBREV_TAC `l = ring_div f (ring_sub f yp y) (ring_sub f xp (x:A))` THEN
  ABBREV_TAC `l' = ring_div f (ring_sub f yq y) (ring_sub f xp (x:A))` THEN
  ABBREV_TAC `X1 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f x (xp:A)))` THEN
  ABBREV_TAC
   `X2 = ring_sub f (ring_add f (ring_pow f l' 2) (ring_mul f a1 l'))
                    (ring_add f a2 (ring_add f x (xp:A)))` THEN
  ABBREV_TAC `Y1 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) X1)
                                      (ring_sub f y (ring_mul f l x))))
              (a3:A)` THEN
  ABBREV_TAC `Y2 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l' a1) X2)
                                      (ring_sub f y (ring_mul f l' x))))
              (a3:A)` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
   `xp:A`; `yp:A`; `yq:A`; `x:A`; `y:A`; `ring_sub f x (xp:A)`;
   `l:A`; `l':A`; `X1:A`; `Y1:A`; `X2:A`; `Y2:A`;
   `ring_add f (ec_vgx(f,a1,a2,a3,a4,a6) (xp,yp))
               (ec_vgx(f:A ring,a1,a2,a3,a4,a6) (xp,yq))`;
   `ring_pow f (ec_vgy(f:A ring,a1,a2,a3,a4,a6) (xp,yp)) 2`;
   `ring_sub f (ring_mul f a1
                 (ring_pow f (ec_vgy(f:A ring,a1,a2,a3,a4,a6) (xp,yp)) 2))
             (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (xp,yp))
                         (ec_vgy(f,a1,a2,a3,a4,a6) (xp,yp)))`]
   VTR_ORBIT_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  EXPAND_TAC "yq" THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[ec_velu_uq] THEN
  SUBGOAL_THEN
   `ec_velu_tq(f,a1,a2,a3,a4,a6) (xp,yp) =
    ring_add f (ec_vgx(f,a1,a2,a3,a4,a6) (xp,yp))
     (ec_vgx(f:A ring,a1,a2,a3,a4,a6)
       (xp,ring_neg f (ring_add f yp (ring_add f (ring_mul f a1 xp) a3))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_velu_tq; ec_vgx; ec_vgy] THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub f (ring_add f (ring_mul f a1 (ring_sub f x xp)) y) yp =
    ring_add f (ring_mul f a1 (ring_sub f x xp)) (ring_sub f y (yp:A))`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub f x xp = ring_0 (f:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `xp:A`; `yp:A`] VTR_VG_CARRIER) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `xp:A`;
                 `ring_neg f (ring_add f yp (ring_add f (ring_mul f a1 xp)
                                                    (a3:A)))`]
         VTR_VG_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VLA_DIV_SPLIT2; AP_TERM_TAC THEN MATCH_MP_TAC VLA_DIV_SPLIT3]
  THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;
(* ------------------------------------------------------------------------- *)
(* The Velu map at points outside <q>.                                       *)
(* ------------------------------------------------------------------------- *)

let VLA_NEG_FST = prove
 (`!f a1 a2 a3 a4 a6 p:(A#A)option.
        FST(ec_coords(ec_neg(f,a1,a2,a3,a4,a6) p)) = FST(ec_coords p)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; ec_coords]);;

let VLA_SUBGROUP_X = prove
 (`!f a1 a2 a3 a4 a6:A q n r.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1 /\
        r IN group_carrier
              (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}) /\
        ~(r = NONE)
        ==> ?p. p IN ec_summing_set(f,a1,a2,a3,a4,a6) q n /\
                FST(ec_coords r) = FST p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `r:(A#A)option` o
    GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_DELETE; IN_UNION; IN_IMAGE] THEN
  REWRITE_TAC[ec_summing_set; EXISTS_IN_IMAGE] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[VLA_NEG_FST]);;

let VLA_ADD_COORDS = prove
 (`!f a1 a2 a3 a4 a6:A g p r.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p IN g) /\ r IN g /\ ~(r = NONE)
        ==> FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p r)) IN ring_carrier f /\
            SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) p r)) IN ring_carrier f /\
            FST(ec_coords r) IN ring_carrier f /\
            SND(ec_coords r) IN ring_carrier f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `p:(A#A)option`; `r:(A#A)option`]
    VMA_ADD_NOT_IN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `r:(A#A)option`] VIN_COORDS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_add(f:A ring,a1,a2,a3,a4,a6) p r`] VIN_COORDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[]);;

let EC_VELU_MAP_SUMMING_SET = prove
 (`!f a1 a2 a3 a4 a6:A q n x y.
        algebraically_closed_field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        (!p. p IN ec_summing_set(f,a1,a2,a3,a4,a6) q n ==> ~(x = FST p))
        ==> ec_curve
             (ec_velu_quotient(f,a1,a2,a3,a4,a6)
                (ec_summing_set(f,a1,a2,a3,a4,a6) q n))
             (SOME(ec_velu_xs(f,a1,a2,a3,a4,a6)
                     (ec_summing_set(f,a1,a2,a3,a4,a6) q n) x,
                   ec_velu_ys(f,a1,a2,a3,a4,a6)
                     (ec_summing_set(f,a1,a2,a3,a4,a6) q n) x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "xhyp") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f:A ring,a1,a2,a3,a4,a6) (SOME(x,y))` THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] EC_VELU_QUOTIENT_SUMMING_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_SUMMING_SET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sfacts")) THEN
  SUBGOAL_THEN
   `~(SOME(x:A,y:A) IN
      group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `n:num`; `SOME(x:A,y:A)`]
      VLA_SUBGROUP_X) THEN
    ASM_REWRITE_TAC[option_DISTINCT; ec_coords; FST] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A#A` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "xhyp" (MP_TAC o SPEC `p:A#A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `group_carrier(subgroup_generated
                    (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q})`;
                 `SOME(x:A,y:A)`] VELU_MAP_CURVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ec_velu_map] THEN
  SUBGOAL_THEN
   `!r. r IN group_carrier(subgroup_generated
                (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q}) /\ ~(r = NONE)
        ==> FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) r)) IN
            ring_carrier f /\
            SND(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME(x,y)) r)) IN
            ring_carrier f /\
            FST(ec_coords r) IN ring_carrier f /\
            SND(ec_coords r) IN ring_carrier f`
  (LABEL_TAC "acar") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC VLA_ADD_COORDS THEN
    EXISTS_TAC `group_carrier(subgroup_generated
                  (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q})` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_px(f,a1,a2,a3,a4,a6)
      (group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
      (SOME(x,y)) =
    ec_velu_xs(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (x:A)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_velu_px; ec_velu_xs; ec_coords; FST] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `n:num`;
                   `\r. ring_sub f
                         (FST(ec_coords(ec_add(f:A ring,a1,a2,a3,a4,a6)
                                          (SOME(x,y)) r)))
                         (FST(ec_coords r))`]
      VLA_SUM_PAIRS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(A#A)option` THEN STRIP_TAC THEN
      USE_THEN "acar" (MP_TAC o SPEC `r:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`] THEN DISCH_TAC THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
    USE_THEN "xhyp" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST] THEN DISCH_TAC] THEN
    REWRITE_TAC[FST; SND; ec_coords] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `xp:A`; `yp:A`] VLA_ORBIT_XY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_py(f,a1,a2,a3,a4,a6)
      (group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q}))
      (SOME(x,y)) =
    ec_velu_ys(f,a1,a2,a3,a4,a6) (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (x:A) y`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_velu_py; ec_velu_ys; ec_coords; SND] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `q:(A#A)option`; `n:num`;
                   `\r. ring_sub f
                         (SND(ec_coords(ec_add(f:A ring,a1,a2,a3,a4,a6)
                                          (SOME(x,y)) r)))
                         (SND(ec_coords r))`]
      VLA_SUM_PAIRS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `r:(A#A)option` THEN STRIP_TAC THEN
      USE_THEN "acar" (MP_TAC o SPEC `r:(A#A)option`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[] THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [ring_sub] THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_NEG o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`] THEN DISCH_TAC THEN
      USE_THEN "sfacts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
      REWRITE_TAC[FST; SND; ec_velu_tq; ec_velu_uq; ec_vgx; ec_vgy] THEN
      RING_CARRIER_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`xp:A`; `yp:A`] THEN DISCH_TAC THEN
    USE_THEN "sfacts" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[FST; SND] THEN STRIP_TAC] THEN
    USE_THEN "xhyp" (MP_TAC o SPEC `(xp:A,yp:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FST] THEN DISCH_TAC] THEN
    REWRITE_TAC[FST; SND; ec_coords] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`; `xp:A`; `yp:A`] VLA_ORBIT_XY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th])];
    ALL_TAC] THEN
  REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* E/S is nonsingular, and over Q-bar a Galois-stable <q> gives E/S over Q.  *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_QUOTIENT_DISC_NZ = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1
        ==> ~(ec_disc(ec_velu_quotient(f,a1,a2,a3,a4,a6)
                        (ec_summing_set(f,a1,a2,a3,a4,a6) q n)) =
              ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] EC_VELU_QUOTIENT_SUMMING_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MATCH_MP_TAC VELU_NONSINGULAR THEN ASM_REWRITE_TAC[]);;

let EC_VELU_DESCENT_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 q n.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        q IN group_carrier(ec_group(k,h a1,h a2,h a3,h a4,h a6)) /\
        group_element_order (ec_group(k,h a1,h a2,h a3,h a4,h a6)) q =
        2 * n + 1 /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> ec_map g q IN
                 group_carrier
                  (subgroup_generated (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                     {q}))
        ==> ?b4 b6. rational b4 /\ rational b6 /\
                    ec_velu_quotient(k,h a1,h a2,h a3,h a4,h a6)
                      (ec_summing_set(k,h a1,h a2,h a3,h a4,h a6) q n) =
                    (k,h a1,h a2,h a3,h b4,h b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "gst") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "img" o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                 `a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    GRA_CURVE_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                 `q:(A#A)option`; `n:num`] EC_VELU_QUOTIENT_SUMMING_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier k /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
             ==> g z = z)
        ==> ?b. rational b /\ (h:real->A) b = z`
  (LABEL_TAC "fix") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_FIXED_FIELD] THEN
    USE_THEN "img" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> g(ec_velu_a4(k,h a1,h a2,h a3,h a4,h a6)
               (group_carrier(subgroup_generated
                 (ec_group(k,h a1,h a2,h a3,h a4,h a6)) {q}))) =
            ec_velu_a4(k,h a1,h a2,h a3,h a4,h a6)
               (group_carrier(subgroup_generated
                 (ec_group(k,h a1,h a2,h a3,h a4,h a6)) {q})) /\
            g(ec_velu_a6(k,h a1,h a2,h a3,h a4,h a6)
               (group_carrier(subgroup_generated
                 (ec_group(k,h a1,h a2,h a3,h a4,h a6)) {q}))) =
            ec_velu_a6(k,(h:real->A) a1,h a2,h a3,h a4,h a6)
               (group_carrier(subgroup_generated
                 (ec_group(k,h a1,h a2,h a3,h a4,h a6)) {q}))`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!c. rational c ==> (g:A->A)((h:real->A) c) = h c`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`I:A->A`; `g:A->A`;
                     `subfield_generated (k:A ring) {}`; `k:A ring`;
                     `(h:real->A) c`] GALOIS_GROUP_FIXES) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "img" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_automorphism k (g:A->A)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (g:A->A)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_automorphism (ec_group(k,(h:real->A) a1,h a2,h a3,h a4,h a6))
                         (ec_map (g:A->A))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC TMC_EC_MAP_AUTOMORPHISM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN group_carrier(subgroup_generated
                (ec_group(k,h a1,h a2,h a3,h a4,h a6)) {q})
          ==> ec_map (g:A->A) p IN
              group_carrier(subgroup_generated
                (ec_group(k,(h:real->A) a1,h a2,h a3,h a4,h a6)) {q})`
    ASSUME_TAC THENL
     [X_GEN_TAC `p:(A#A)option` THEN
      MP_TAC(ISPECL [`ec_group(k:A ring,(h:real->A) a1,h a2,h a3,h a4,h a6)`;
                     `q:(A#A)option`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])]
      THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM) THEN
      REWRITE_TAC[group_endomorphism] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "gst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                   `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                   `g:A->A`;
                   `group_carrier(subgroup_generated
                      (ec_group(k:A ring,(h:real->A) a1,h a2,h a3,h a4,h a6))
                      {q})`]
      TMD_VELU_CORE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu; PAIR_EQ] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                 `group_carrier(subgroup_generated
                    (ec_group(k:A ring,(h:real->A) a1,h a2,h a3,h a4,h a6))
                    {q})`]
    VMD_VELU_COEFFS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `?b4. rational b4 /\
         (h:real->A) b4 =
         ec_velu_a4(k,h a1,h a2,h a3,h a4,h a6)
           (group_carrier(subgroup_generated
              (ec_group(k,h a1,h a2,h a3,h a4,h a6)) {q}))`
  (X_CHOOSE_THEN `b4:real` STRIP_ASSUME_TAC) THENL
   [USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "inv" (MP_TAC o SPEC `g:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?b6. rational b6 /\
         (h:real->A) b6 =
         ec_velu_a6(k,h a1,h a2,h a3,h a4,h a6)
           (group_carrier(subgroup_generated
              (ec_group(k,h a1,h a2,h a3,h a4,h a6)) {q}))`
  (X_CHOOSE_THEN `b6:real` STRIP_ASSUME_TAC) THENL
   [USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "inv" (MP_TAC o SPEC `g:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b4:real`; `b6:real`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Velu's discriminant formula, over any field.                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* VLB part 1: polynomial lemmas. A monic polynomial of degree 2m + 1 with   *)
(* a root e and double roots (root of Q and of Q') at m other points is      *)
(* (X - e) prod (X - c)^2.                                                   *)
(* ------------------------------------------------------------------------- *)

let VLB_POLY_EVAL = prove
 (`!(f:A ring) x.
        x IN ring_carrier f
        ==> (!p q. p IN ring_carrier(poly_ring f (:1)) /\
                   q IN ring_carrier(poly_ring f (:1))
                   ==> poly_eval f (ring_add (poly_ring f (:1)) p q) x =
                       ring_add f (poly_eval f p x) (poly_eval f q x) /\
                       poly_eval f (ring_sub (poly_ring f (:1)) p q) x =
                       ring_sub f (poly_eval f p x) (poly_eval f q x) /\
                       poly_eval f (ring_mul (poly_ring f (:1)) p q) x =
                       ring_mul f (poly_eval f p x) (poly_eval f q x)) /\
            (!p n. p IN ring_carrier(poly_ring f (:1))
                   ==> poly_eval f (ring_pow (poly_ring f (:1)) p n) x =
                       ring_pow f (poly_eval f p x) n) /\
            (!c. c IN ring_carrier f ==> poly_eval f (poly_const f c) x = c) /\
            poly_eval f (poly_var f one) x = x /\
            poly_eval f (ring_1(poly_ring f (:1))) x = ring_1 f /\
            poly_eval f (ring_0(poly_ring f (:1))) x = ring_0 f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `(:1)`; `x:A`] RING_HOMOMORPHISM_POLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[POLY_EVAL_CONST; POLY_EVAL_VAR] THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(MP_TAC o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_0) THEN
  SIMP_TAC[]);;

let VLB_DOUBLE_ROOT = prove
 (`!(f:A ring) c Q.
        field f /\ c IN ring_carrier f /\
        Q IN ring_carrier(poly_ring f (:1)) /\
        poly_eval f Q c = ring_0 f /\
        poly_eval f (poly_deriv f Q) c = ring_0 f
        ==> ring_divides (poly_ring f (:1))
              (ring_pow (poly_ring f (:1))
                 (poly_sub f (poly_var f one) (poly_const f c)) 2) Q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_eval f (poly_sub f (poly_var f one) (poly_const f c)) c =
    ring_0 (f:A ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; RING_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `c:A`] KPC_LIN) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `c:A`; `Q:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_ROOT) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:(1->num)->A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `l = poly_sub f (poly_var f one) (poly_const f (c:A))` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `poly_eval f q0 (c:A) = ring_0 f` ASSUME_TAC THENL
   [UNDISCH_TAC
     `poly_eval f (poly_deriv f (ring_mul (poly_ring f (:1)) l q0)) (c:A) =
      ring_0 f` THEN
    ASM_SIMP_TAC[KPD_DERIV_RULES; VLB_POLY_EVAL; POLY_DERIV_IN_CARRIER;
                 RING_MUL; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_MUL_LID; POLY_EVAL;
                 RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `c:A`; `q0:(1->num)->A`]
    POLY_DIVIDES_X_MINUS_ROOT) THEN
  ASM_REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:(1->num)->A` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL] THEN EXISTS_TAC `q1:(1->num)->A` THEN
  ASM_SIMP_TAC[RING_POW_2; RING_MUL_ASSOC]);;

let VLB_RING_MUL_SWAP = prove
 (`!r a b c:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_mul r a (ring_mul r b c) = ring_mul r (ring_mul r b a) c`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VLB_SQUARES_DIVIDE = prove
 (`!(f:A ring) s Q.
        field f /\ FINITE s /\ s SUBSET ring_carrier f /\
        Q IN ring_carrier(poly_ring f (:1)) /\
        (!c. c IN s ==> poly_eval f Q c = ring_0 f /\
                        poly_eval f (poly_deriv f Q) c = ring_0 f)
        ==> ring_divides (poly_ring f (:1))
              (ring_pow (poly_ring f (:1))
                 (ring_product (poly_ring f (:1)) s
                    (\c. poly_sub f (poly_var f one) (poly_const f c)))
                 2)
              Q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_POLY_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_UFD) THEN
  SUBGOAL_THEN
   `!c. c IN s
        ==> poly_sub f (poly_var f one) (poly_const f c) IN
            ring_carrier(poly_ring f (:1)) /\
            ring_prime (poly_ring f (:1))
              (poly_sub f (poly_var f one) (poly_const f (c:A)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; RING_PRIME_X_MINUS_A];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`poly_ring (f:A ring) (:1)`;
    `\c. poly_sub f (poly_var f one) (poly_const f (c:A))`;
    `s:A->bool`; `2`] RING_PRODUCT_POW)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`;
    `\c. ring_pow (poly_ring f (:1))
           (poly_sub f (poly_var f one) (poly_const f (c:A))) 2`;
    `s:A->bool`; `Q:(1->num)->A`] RING_COPRIME_PRODUCT_DIVIDES) THEN
  ASM_SIMP_TAC[RING_POW] THEN ANTS_TAC THENL
   [REWRITE_TAC[pairwise] THEN
    MAP_EVERY X_GEN_TAC [`c1:A`; `c2:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(c1:A) IN ring_carrier f /\ (c2:A) IN ring_carrier f`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ASSOCIATES_X_MINUS_A];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN MATCH_MP_TAC VLB_DOUBLE_ROOT THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[SUBSET]);;

let VLB_POLY_ROOTS_SQUARES = prove
 (`!(f:A ring) e s Q.
        field f /\ FINITE s /\ s SUBSET ring_carrier f /\
        e IN ring_carrier f /\ ~(e IN s) /\
        Q IN ring_carrier(poly_ring f (:1)) /\
        poly_deg f Q = 2 * CARD s + 1 /\
        coeff (2 * CARD s + 1) Q = ring_1 f /\
        poly_eval f Q e = ring_0 f /\
        (!c. c IN s ==> poly_eval f Q c = ring_0 f /\
                        poly_eval f (poly_deriv f Q) c = ring_0 f)
        ==> Q = ring_mul (poly_ring f (:1))
                  (poly_sub f (poly_var f one) (poly_const f e))
                  (ring_pow (poly_ring f (:1))
                    (ring_product (poly_ring f (:1)) s
                       (\c. poly_sub f (poly_var f one) (poly_const f c)))
                    2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_POLY_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_UFD) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A->bool`; `Q:(1->num)->A`]
    VLB_SQUARES_DIVIDE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A->bool`] RING_PRODUCT_X_MINUS_A) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `p0 = ring_product (poly_ring f (:1)) s
           (\c. poly_sub f (poly_var f one) (poly_const f (c:A)))` THEN
  MP_TAC(ISPECL [`f:A ring`; `e:A`] POLY_X_MINUS_A_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `l = poly_sub f (poly_var f one) (poly_const f (e:A))` THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q2:(1->num)->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_coprime (poly_ring (f:A ring) (:1))
      (ring_pow (poly_ring f (:1)) p0 2,l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_COPRIME_LPOW THEN ASM_SIMP_TAC[] THEN
    ONCE_REWRITE_TAC[RING_COPRIME_SYM] THEN EXPAND_TAC "p0" THEN
    MATCH_MP_TAC RING_COPRIME_PRODUCT THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `l:(1->num)->A`;
                   `poly_sub f (poly_var f one) (poly_const f (c:A))`;
                   `1`; `1`] PID_COPRIME_PRIME_POWERS) THEN
    EXPAND_TAC "l" THEN
    ASM_SIMP_TAC[RING_ASSOCIATES_X_MINUS_A; RING_POW_1; RING_PRIME_X_MINUS_A;
                 POLY_X_MINUS_A_IN_CARRIER] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                 `ring_pow (poly_ring (f:A ring) (:1)) p0 2`;
                 `q2:(1->num)->A`; `l:(1->num)->A`]
    RING_COPRIME_DIVPROD_LEFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o lhs o concl)) THEN
    EXPAND_TAC "l" THEN MATCH_MP_TAC POLY_DIVIDES_X_MINUS_ROOT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `q3:(1->num)->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_divides (poly_ring f (:1))
      (ring_mul (poly_ring f (:1)) l (ring_pow (poly_ring f (:1)) p0 2))
      (Q:(1->num)->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_divides] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    EXISTS_TAC `q3:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC VLB_RING_MUL_SWAP THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl))) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MONIC_DIVIDES_EQ THEN
  EXISTS_TAC `f:A ring` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[POLY_RING_CLAUSES] THEN MATCH_MP_TAC MONIC_POLY_MUL THEN
    EXPAND_TAC "l" THEN
    ASM_SIMP_TAC[MONIC_X_MINUS_A; RING_POLYNOMIAL_X_MINUS_A] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POLYNOMIAL]) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_POW; MONIC_POLY_POW];
    CONJ_TAC THENL [ASM_REWRITE_TAC[monic]; ALL_TAC] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN EXPAND_TAC "l" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POLYNOMIAL]) THEN
    ASM_SIMP_TAC[POLY_DEG_MUL_X_MINUS_A; RING_POLYNOMIAL_POW;
                 POLY_DEG_POW_MONIC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_SMT_TAC[MONIC_IMP_NONZERO; MONIC_POLY_POW; RING_POLYNOMIAL_POW;
                    INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
      ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* VLB part 2: algebra on a Weierstrass curve. The translation by a          *)
(* 2-torsion point T = (e,s): (x(P + T) - e)(x(P) - e) = g^x(T). The         *)
(* discriminant from 2-torsion: Delta = B^2((b2 + 12e)^2 - 64B) for          *)
(* B = g^x(T); Delta = a1^4 B^2 in characteristic 2; Delta = -16 B1 B2 B3    *)
(* and u = 4 (x - e1)(x - e2)(x - e3) with three 2-torsion points            *)
(* otherwise; Delta = a3^4 and u = a3^2 in characteristic 2 when a1 = 0.     *)
(* ------------------------------------------------------------------------- *)

let VLB_KEEP_EQS_TAC (tms:term list) : tactic =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && not(exists (aconv (concl th)) tms))));;

let VLB_HALF = prove
 (`!r h x:A.
        h IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r (ring_of_num r 2) h = ring_1 r
        ==> x = ring_mul r h (ring_mul r (ring_of_num r 2) x) /\
            x = ring_mul r (ring_pow r h 2) (ring_mul r (ring_of_num r 4) x)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VLB_TRANSLATE = prove
 (`!f a1 a2 a3 a4 a6 e s x0 y0:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ ~(x0 = e)
        ==> ~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) (SOME(e,s)) = NONE) /\
            ring_mul f
              (ring_sub f
                (FST(ec_coords
                  (ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) (SOME(e,s))))) e)
              (ring_sub f x0 e) =
            ec_vgx(f,a1,a2,a3,a4,a6) (e,s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier f /\ (s:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  REWRITE_TAC[ec_add] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ec_coords; option_DISTINCT] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `e:A`; `s:A`; `x0:A`; `y0:A`;
                 `ring_div f (ring_sub f s y0) (ring_sub f e (x0:A))`]
    VTR_CHORD_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`ring_sub f (ring_add f
       (ring_pow f (ring_div f (ring_sub f s y0) (ring_sub f e (x0:A))) 2)
       (ring_mul f a1 (ring_div f (ring_sub f s y0) (ring_sub f e x0))))
      (ring_add f a2 (ring_add f x0 e))`;
    `ring_sub f (ring_neg f (ring_add f
       (ring_mul f (ring_add f
          (ring_div f (ring_sub f s y0) (ring_sub f e (x0:A))) a1)
          (ring_sub f (ring_add f
             (ring_pow f (ring_div f (ring_sub f s y0) (ring_sub f e x0)) 2)
             (ring_mul f a1 (ring_div f (ring_sub f s y0) (ring_sub f e x0))))
            (ring_add f a2 (ring_add f x0 e))))
       (ring_sub f y0 (ring_mul f
          (ring_div f (ring_sub f s y0) (ring_sub f e x0)) x0)))) a3`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  MATCH_MP_TAC RING_ADD_RZERO THEN REWRITE_TAC[ec_vgx] THEN
  RING_CARRIER_TAC);;

let VLB_DISC_TWO_TORSION = prove
 (`!f a1 a2 a3 a4 a6 e s:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f
        ==> ec_disc(f,a1,a2,a3,a4,a6) =
            ring_mul f (ring_pow f (ec_vgx(f,a1,a2,a3,a4,a6) (e,s)) 2)
             (ring_sub f
               (ring_pow f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                       (ring_mul f (ring_of_num f 12) e)) 2)
               (ring_mul f (ring_of_num f 64)
                           (ec_vgx(f,a1,a2,a3,a4,a6) (e,s))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve; ec_vgy] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `a3 = ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) s)
                                (ring_mul f a1 (e:A)))`
  SUBST_ALL_TAC THENL
   [UNDISCH_TAC
     `ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) s)
                             (ring_add f (ring_mul f a1 e) a3)) =
      ring_0 (f:A ring)` THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `a6 = ring_sub f
          (ring_add f (ring_pow f s 2)
            (ring_add f (ring_mul f a1 (ring_mul f e s))
              (ring_mul f (ring_neg f (ring_add f
                 (ring_mul f (ring_of_num f 2) s) (ring_mul f a1 e))) s)))
          (ring_add f (ring_pow f e 3)
            (ring_add f (ring_mul f a2 (ring_pow f e 2))
                        (ring_mul f a4 (e:A))))`
  SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; ec_vgx] THEN
  RING_TAC);;

let VLB_VIETA3 = prove
 (`!(f:A ring) b c d e1 e2 e3.
        integral_domain f /\
        b IN ring_carrier f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        e1 IN ring_carrier f /\ e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3) /\
        ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f e1 3))
          (ring_add f (ring_mul f b (ring_pow f e1 2))
                      (ring_add f (ring_mul f c e1) d)) = ring_0 f /\
        ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f e2 3))
          (ring_add f (ring_mul f b (ring_pow f e2 2))
                      (ring_add f (ring_mul f c e2) d)) = ring_0 f /\
        ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f e3 3))
          (ring_add f (ring_mul f b (ring_pow f e3 2))
                      (ring_add f (ring_mul f c e3) d)) = ring_0 f
        ==> b = ring_neg f (ring_mul f (ring_of_num f 4)
                             (ring_add f e1 (ring_add f e2 e3))) /\
            c = ring_mul f (ring_of_num f 4)
                 (ring_add f (ring_mul f e1 e2)
                   (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3))) /\
            d = ring_neg f (ring_mul f (ring_of_num f 4)
                             (ring_mul f e1 (ring_mul f e2 e3)))`,
  INTEGRAL_DOMAIN_TAC);;

let VLB_VELU_UQ_CUBIC = prove
 (`!f a1 a2 a3 a4 a6 x y:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> ec_velu_uq(f,a1,a2,a3,a4,a6) (x,y) =
            ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f x 3))
             (ring_add f
               (ring_mul f (ec_b2(f,a1,a2,a3,a4,a6)) (ring_pow f x 2))
               (ring_add f
                 (ring_mul f (ring_mul f (ring_of_num f 2)
                                         (ec_b4(f,a1,a2,a3,a4,a6))) x)
                 (ec_b6(f,a1,a2,a3,a4,a6))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_curve; ec_velu_uq; ec_vgy; ec_b2; ec_b4; ec_b6] THEN
  STRIP_TAC THEN UNDISCH_TAC
   `ring_add f (ring_pow f y 2)
      (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
    ring_add f (ring_pow f x 3)
      (ring_add f (ring_mul f a2 (ring_pow f x 2))
                  (ring_add f (ring_mul f a4 x) (a6:A)))` THEN
  RING_TAC);;

let VLB_DISC_THREE_TORSION = prove
 (`!f a1 a2 a3 a4 a6 e1 s1 e2 s2 e3 s3:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e1,s1)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e1,s1) = ring_0 f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e2,s2)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e2,s2) = ring_0 f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e3,s3)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e3,s3) = ring_0 f /\
        ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)
        ==> ec_disc(f,a1,a2,a3,a4,a6) =
            ring_neg f (ring_mul f (ring_of_num f 16)
              (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (e1,s1))
                (ring_mul f (ec_vgx(f,a1,a2,a3,a4,a6) (e2,s2))
                            (ec_vgx(f,a1,a2,a3,a4,a6) (e3,s3))))) /\
            !x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
                  ==> ec_velu_uq(f,a1,a2,a3,a4,a6) (x,y) =
                      ring_mul f (ring_of_num f 4)
                       (ring_mul f (ring_sub f x e1)
                         (ring_mul f (ring_sub f x e2) (ring_sub f x e3)))`,
  let v2 = `ec_b2(f,a1,a2,a3,a4,a6) =
            ring_neg f (ring_mul f (ring_of_num f 4)
                                   (ring_add f e1 (ring_add f e2 (e3:A))))`
  and v4 = `ring_mul f (ring_of_num f 2) (ec_b4(f,a1,a2,a3,a4,a6)) =
            ring_mul f (ring_of_num f 4)
             (ring_add f (ring_mul f e1 e2)
               (ring_add f (ring_mul f e1 e3) (ring_mul f e2 (e3:A))))`
  and v6 = `ec_b6(f,a1,a2,a3,a4,a6) =
            ring_neg f (ring_mul f (ring_of_num f 4)
                                   (ring_mul f e1 (ring_mul f e2 (e3:A))))`
  and hh = `ring_mul f (ring_of_num f 2) h = ring_1 (f:A ring)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier f /\ (s1:A) IN ring_carrier f /\
    (e2:A) IN ring_carrier f /\ (s2:A) IN ring_carrier f /\
    (e3:A) IN ring_carrier f /\ (s3:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?h:A. h IN ring_carrier f /\ ring_mul f (ring_of_num f 2) h = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_inv f (ring_of_num f 2):A` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_OF_NUM];
    ALL_TAC] THEN
  MAP_EVERY (fun (e,s) ->
    MP_TAC(REWRITE_RULE[ec_velu_uq]
     (ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
              e; s] VLB_VELU_UQ_CUBIC)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ] THEN DISCH_THEN(ASSUME_TAC o SYM))
   [`e1:A`,`s1:A`; `e2:A`,`s2:A`; `e3:A`,`s3:A`] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_b2(f,a1,a2,a3,a4,a6):A`;
    `ring_mul f (ring_of_num f 2) (ec_b4(f,a1,a2,a3,a4,a6)):A`;
    `ec_b6(f,a1,a2,a3,a4,a6):A`;
    `e1:A`; `e2:A`; `e3:A`] VLB_VIETA3) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC;
    STRIP_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `x:A`; `y:A`] VLB_VELU_UQ_CUBIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
     [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    VLB_KEEP_EQS_TAC [] THEN RING_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_of_num f 4) a2 =
    ring_sub f (ring_neg f (ring_mul f (ring_of_num f 4)
                                   (ring_add f e1 (ring_add f e2 e3))))
               (ring_pow f a1 (2:num)) /\
    ring_mul f (ring_of_num f 4) a4 =
    ring_sub f (ring_mul f (ring_of_num f 4)
                 (ring_add f (ring_mul f e1 e2)
                   (ring_add f (ring_mul f e1 e3) (ring_mul f e2 e3))))
               (ring_mul f (ring_of_num f 2) (ring_mul f a1 a3)) /\
    ring_mul f (ring_of_num f 4) a6 =
    ring_sub f (ring_neg f (ring_mul f (ring_of_num f 4)
                                   (ring_mul f e1 (ring_mul f e2 e3))))
               (ring_pow f a3 2) /\
    ring_mul f (ring_of_num f 2) s1 =
    ring_neg f (ring_add f (ring_mul f a1 e1) a3) /\
    ring_mul f (ring_of_num f 2) s2 =
    ring_neg f (ring_add f (ring_mul f a1 e2) a3) /\
    ring_mul f (ring_of_num f 2) s3 =
    ring_neg f (ring_add f (ring_mul f a1 e3) (a3:A))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [VLB_KEEP_EQS_TAC [v2] THEN UNDISCH_TAC v2 THEN REWRITE_TAC[ec_b2];
      VLB_KEEP_EQS_TAC [v4] THEN UNDISCH_TAC v4 THEN REWRITE_TAC[ec_b4];
      VLB_KEEP_EQS_TAC [v6] THEN UNDISCH_TAC v6 THEN REWRITE_TAC[ec_b6];
      UNDISCH_TAC `ec_vgy(f:A ring,a1,a2,a3,a4,a6) (e1,s1) = ring_0 f` THEN
      VLB_KEEP_EQS_TAC [] THEN REWRITE_TAC[ec_vgy];
      UNDISCH_TAC `ec_vgy(f:A ring,a1,a2,a3,a4,a6) (e2,s2) = ring_0 f` THEN
      VLB_KEEP_EQS_TAC [] THEN REWRITE_TAC[ec_vgy];
      UNDISCH_TAC `ec_vgy(f:A ring,a1,a2,a3,a4,a6) (e3,s3) = ring_0 f` THEN
      VLB_KEEP_EQS_TAC [] THEN REWRITE_TAC[ec_vgy]] THEN
    RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun v ->
    MP_TAC(ISPECL [`f:A ring`; `h:A`; v] VLB_HALF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o CONJUNCT2))
   [`a2:A`; `a4:A`; `a6:A`] THEN
  MAP_EVERY (fun v ->
    MP_TAC(ISPECL [`f:A ring`; `h:A`; v] VLB_HALF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1))
   [`s1:A`; `s2:A`; `s3:A`] THEN
  VLB_KEEP_EQS_TAC [hh] THEN
  REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; ec_vgx] THEN
  RING_TAC);;

let VLB_DISC_CHAR2 = prove
 (`!f a1 a2 a3 a4 a6 e s:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f
        ==> ec_disc(f,a1,a2,a3,a4,a6) =
            ring_mul f (ring_pow f a1 4)
                       (ring_pow f (ec_vgx(f,a1,a2,a3,a4,a6) (e,s)) 2) /\
            !x y. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y))
                  ==> ec_velu_uq(f,a1,a2,a3,a4,a6) (x,y) =
                      ring_mul f (ring_pow f a1 2)
                                 (ring_pow f (ring_sub f x e) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier f /\ (s:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `e:A`; `s:A`] VLB_DISC_TWO_TORSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sub f
        (ring_pow f (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                                (ring_mul f (ring_of_num f 12) e)) 2)
        (ring_mul f (ring_of_num f 64) (ec_vgx(f,a1,a2,a3,a4,a6) (e,s))) =
      ring_add f (ring_pow f a1 4)
       (ring_mul f (ring_of_num f 2)
         (ring_sub f
           (ring_add f
             (ring_mul f (ring_of_num f 4)
               (ring_mul f (ring_pow f a1 2)
                 (ring_add f a2 (ring_mul f (ring_of_num f 3) e))))
             (ring_mul f (ring_of_num f 8)
               (ring_pow f (ring_add f a2 (ring_mul f (ring_of_num f 3) e))
                  2)))
           (ring_mul f (ring_of_num f 32)
             (ec_vgx(f,a1,a2,a3,a4,a6) (e:A,s)))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_b2; ec_vgx] THEN VLB_KEEP_EQS_TAC [] THEN RING_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN VLB_KEEP_EQS_TAC [] THEN
    REWRITE_TAC[ec_vgx] THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f /\ (y:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_uq(f,a1,a2,a3,a4,a6) (x,y) =
    ring_add f (ring_mul f (ring_pow f a1 2) (ring_pow f (ring_sub f x e) 2))
     (ring_mul f (ring_of_num f 2)
       (ring_add f
         (ring_mul f (ring_of_num f 2) (ring_pow f (ring_sub f y s) 2))
         (ring_mul f (ring_of_num f 2)
           (ring_mul f a1 (ring_mul f (ring_sub f x e)
                                      (ring_sub f y (s:A)))))))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 (f:A ring)` THEN
    REWRITE_TAC[ec_velu_uq; ec_vgy] THEN VLB_KEEP_EQS_TAC [] THEN RING_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN VLB_KEEP_EQS_TAC [] THEN RING_TAC);;

let VLB_DISC_CHAR2_SS = prove
 (`!f a1 a2 a3 a4 a6:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_of_num f 2 = ring_0 f /\ a1 = ring_0 f
        ==> ec_disc(f,a1,a2,a3,a4,a6) = ring_pow f a3 4 /\
            !x y. x IN ring_carrier f /\ y IN ring_carrier f
                  ==> ec_velu_uq(f,a1,a2,a3,a4,a6) (x,y) = ring_pow f a3 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ec_disc(f,ring_0 f,a2,a3,a4,a6:A) =
      ring_add f (ring_pow f a3 4)
       (ring_mul f (ring_of_num f 2)
         (ring_sub f
           (ring_add f
             (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_pow f a2 2) (ring_pow f a4 2)))
             (ring_add f
               (ring_mul f (ring_of_num f 36)
                  (ring_mul f a2 (ring_mul f (ring_pow f a3 2) a4)))
               (ring_mul f (ring_of_num f 144)
                  (ring_mul f a2 (ring_mul f a4 a6)))))
           (ring_add f
             (ring_mul f (ring_of_num f 8)
                (ring_mul f (ring_pow f a2 3) (ring_pow f a3 2)))
             (ring_add f
               (ring_mul f (ring_of_num f 32)
                  (ring_mul f (ring_pow f a2 3) a6))
               (ring_add f (ring_mul f (ring_of_num f 14) (ring_pow f a3 4))
                 (ring_add f
                   (ring_mul f (ring_of_num f 108)
                      (ring_mul f (ring_pow f a3 2) a6))
                   (ring_add f
                     (ring_mul f (ring_of_num f 32) (ring_pow f a4 3))
                     (ring_mul f (ring_of_num f 216)
                        (ring_pow f a6 2)))))))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      VLB_KEEP_EQS_TAC [] THEN RING_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN VLB_KEEP_EQS_TAC [] THEN RING_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_velu_uq(f,ring_0 f,a2,a3,a4,a6) (x,y) =
      ring_add f (ring_pow f a3 2)
       (ring_mul f (ring_of_num f 2)
         (ring_add f (ring_mul f (ring_of_num f 2) (ring_pow f y 2))
                     (ring_mul f (ring_of_num f 2) (ring_mul f y (a3:A)))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ec_velu_uq; ec_vgy] THEN VLB_KEEP_EQS_TAC [] THEN RING_TAC;
      ASM_REWRITE_TAC[] THEN VLB_KEEP_EQS_TAC [] THEN RING_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* VLB part 3: the key factorization. For a finite subgroup g of odd order,  *)
(* a set S of coordinates with one point of each pair {Q, -Q} of g - {O},    *)
(* and a 2-torsion point T = (e,s), Kohel's numerator N and the kernel       *)
(* polynomial psi satisfy N(x) - X_g(T) psi(x)^2 =                           *)
(* (x - e) prod_{P in S} (x - x(P + T))^2 (VLB_KEY); the summing set of a    *)
(* point of order 2n + 1 is such an S (VLB_SUMMING).                         *)
(* ------------------------------------------------------------------------- *)

let VLB_SAME_X = prove
 (`!f a1 a2 a3 a4 a6:A p r.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) r /\
        ~(p = NONE) /\ ~(r = NONE) /\ FST(ec_coords p) = FST(ec_coords r)
        ==> r = p \/ r = ec_neg(f,a1,a2,a3,a4,a6) p`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `y0:A`; `x1:A`; `y1:A`] THEN
  REWRITE_TAC[ec_coords; ec_neg; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `y1:A`] EC_CURVE_SAME_X) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier f /\ y0 IN ring_carrier f /\
    y1 IN ring_carrier f`
  MP_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  UNDISCH_TAC `(a1:A) IN ring_carrier f` THEN
  UNDISCH_TAC `(a3:A) IN ring_carrier f` THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let VLB_SUMMING = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1
        ==> group_carrier(subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})
            subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
            FINITE(group_carrier
              (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})) /\
            CARD(group_carrier
              (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})) =
            2 * n + 1 /\
            FINITE(ec_summing_set(f,a1,a2,a3,a4,a6) q n) /\
            CARD(ec_summing_set(f,a1,a2,a3,a4,a6) q n) = n /\
            (!p. p IN ec_summing_set(f,a1,a2,a3,a4,a6) q n
                 ==> SOME p IN group_carrier
                      (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})) /\
            (!p p'. p IN ec_summing_set(f,a1,a2,a3,a4,a6) q n /\
                    p' IN ec_summing_set(f,a1,a2,a3,a4,a6) q n /\
                    FST p = FST p'
                    ==> p = p') /\
            ec_kerset(f,a1,a2,a3,a4,a6)
              (group_carrier
                (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6)) {q})) =
            IMAGE FST (ec_summing_set(f,a1,a2,a3,a4,a6) q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dec") (CONJUNCTS_THEN2 (LABEL_TAC "dis")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 (K ALL_TAC)
    (LABEL_TAC "mem"))))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `q:(A#A)option`]
      CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[ec_summing_set; FINITE_IMAGE; FINITE_NUMSEG];
    REWRITE_TAC[ec_summing_set] THEN
    TRANS_TAC EQ_TRANS `CARD(1..n)` THEN CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_1]] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mem" (fun th ->
      MP_TAC(SPEC `i:num` th) THEN MP_TAC(SPEC `j:num` th)) THEN
    REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    ASM_SMT_TAC[VLA_COORDS_INJ];
    REWRITE_TAC[ec_summing_set; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "mem" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[VLA_SOME_COORDS];
    REWRITE_TAC[ec_summing_set; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "mem" (fun th ->
      MP_TAC(SPEC `i:num` th) THEN MP_TAC(SPEC `j:num` th)) THEN
    REPEAT(ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q i`;
                   `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q j`]
      VLB_SAME_X) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      USE_THEN "dis" (MP_TAC o
        SPEC `group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q j` o
        MATCH_MP (SET_RULE
         `DISJOINT s t ==> !x:(A#A)option. x IN s ==> ~(x IN t)`)) THEN
      REWRITE_TAC[IN_IMAGE] THEN ANTS_TAC THENL
       [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[ec_kerset; ec_summing_set] THEN
    USE_THEN "dec" SUBST1_TAC THEN
    REWRITE_TAC[IMAGE_UNION; GSYM IMAGE_o; o_DEF; VLA_NEG_FST;
                UNION_IDEMPOT]]);;

let VLB_KOHEL_X_AT = prove
 (`!f a1 a2 a3 a4 a6:A g x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ ~(SOME(x0,y0) IN g)
        ==> poly_eval f (ec_kohel_num(f,a1,a2,a3,a4,a6) g) x0 =
            ring_mul f (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0)))
              (ring_pow f
                 (poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) x0) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERPOLY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_NUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`; `ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g`]
    EC_FAT_FPOLY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ring_pow (poly_ring f (:1))
                    (ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g) 2`]
    EC_FAT_FPOLY) THEN
  ASM_SIMP_TAC[RING_POW; VLB_POLY_EVAL] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_X) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> W(fun (asl,w) ->
    MP_TAC(EC_FAT_EQ_RULE (map snd asl) th))) THEN
  ASM_SIMP_TAC[VLB_POLY_EVAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REFL_TAC);;

let VLB_KOHEL_Y_AT = prove
 (`!f a1 a2 a3 a4 a6:A g x0 y0.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\ ~(SOME(x0,y0) IN g)
        ==> ring_mul f
              (ring_add f
                (ring_mul f (ring_of_num f 2)
                   (ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
                (ring_add f
                  (ring_mul f a1
                     (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(x0,y0))))
                  a3))
              (ring_pow f
                 (poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) x0) 3) =
            ring_mul f
              (ring_add f (ring_mul f (ring_of_num f 2) y0)
                          (ring_add f (ring_mul f a1 x0) a3))
              (ring_sub f
                (ring_mul f
                  (poly_eval f
                     (poly_deriv f (ec_kohel_num(f,a1,a2,a3,a4,a6) g)) x0)
                  (poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) x0))
                (ring_mul f (ring_of_num f 2)
                  (ring_mul f
                    (poly_eval f (ec_kohel_num(f,a1,a2,a3,a4,a6) g) x0)
                    (poly_eval f
                       (poly_deriv f (ec_kerpoly(f,a1,a2,a3,a4,a6) g)) x0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERPOLY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_NUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VELU_MAP_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  ABBREV_TAC `N = ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `psi = ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g` THEN
  SUBGOAL_THEN
   `poly_deriv f N IN ring_carrier(poly_ring f (:1)) /\
    poly_deriv f psi IN ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ring_sub (poly_ring f (:1))
                    (ring_mul (poly_ring f (:1)) (poly_deriv f N) psi)
                    (ring_mul (poly_ring f (:1))
                       (poly_const f (ring_of_num f 2))
                       (ring_mul (poly_ring f (:1)) N
                          (poly_deriv f psi))):(1->num)->A`]
    EC_FAT_FPOLY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x0:A`; `y0:A`;
                 `ring_pow (poly_ring f (:1)) psi 3:(1->num)->A`]
    EC_FAT_FPOLY) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUB; POLY_CONST; RING_OF_NUM;
               VLB_POLY_EVAL] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_Y) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> W(fun (asl,w) ->
    MP_TAC(EC_FAT_EQ_RULE (map snd asl) th))) THEN
  ASM_SIMP_TAC[VLB_POLY_EVAL; RING_OF_NUM]);;

let VLB_GROUP_FACTS = prove
 (`!G (g:A->bool) x t.
        abelian_group G /\ g subgroup_of G /\ x IN g /\
        t IN group_carrier G /\ ~(t IN g) /\ group_inv G t = t /\
        ~(group_inv G x = x)
        ==> ~(group_mul G x t IN g) /\
            ~(group_inv G (group_mul G x t) IN g) /\
            ~(group_inv G (group_mul G x t) = group_mul G x t) /\
            ~(group_mul G x t = t) /\
            ~(group_mul G x t = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `g:A->bool`; `x:A`; `t:A`]
    IN_SUBGROUP_MUL_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_INV o
      CONJ (ASSUME `(g:A->bool) subgroup_of G`)) THEN
    ASM_SIMP_TAC[GROUP_INV_INV; GROUP_MUL];
    ASM_SIMP_TAC[GROUP_INV_MUL] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC ONCE_DEPTH_CONV
      [MATCH_MP (REWRITE_RULE[abelian_group] th)
        (CONJ (ASSUME `(t:A) IN group_carrier G`)
              (MATCH_MP GROUP_INV (ASSUME `(x:A) IN group_carrier G`)))]) THEN
    ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_INV];
    DISCH_TAC THEN
    SUBGOAL_THEN `x:A = group_id G` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(ISPEC `G:A group` GROUP_MUL_RCANCEL_IMP) THEN
      EXISTS_TAC `t:A` THEN ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID];
      UNDISCH_TAC `~(group_inv G (group_id G) = group_id (G:A group))` THEN
      REWRITE_TAC[GROUP_INV_ID]];
    DISCH_TAC THEN UNDISCH_TAC `~(group_mul G x t IN (g:A->bool))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let VLB_POINT_FACTS = prove
 (`!f a1 a2 a3 a4 a6:A g e s p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f /\
        SOME p IN g
        ==> ~(SOME(e,s) IN g) /\
            ec_neg(f,a1,a2,a3,a4,a6) (SOME(e,s)) = SOME(e,s) /\
            ec_curve(f,a1,a2,a3,a4,a6)
              (ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s))) /\
            ~(ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s)) IN g) /\
            ~(ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s)) = NONE) /\
            ~(ec_neg(f,a1,a2,a3,a4,a6)
                (ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s))) =
              ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s))) /\
            ~(FST p = e) /\
            ~(FST(ec_coords
                (ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s)))) = e) /\
            ~(FST(ec_coords
                (ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s)))) IN
              ec_kerset(f,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_neg(f,a1,a2,a3,a4,a6) (SOME(e,s)) = SOME(e:A,s:A)` ASSUME_TAC THENL
   [UNDISCH_TAC `ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 (f:A ring)` THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier f /\ (s:A) IN ring_carrier f`
    MP_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
    REWRITE_TAC[ec_neg; ec_vgy; option_INJ; PAIR_EQ] THEN
    REPEAT STRIP_TAC THEN UNDISCH_TAC
     `ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) s)
                             (ring_add f (ring_mul f a1 e) a3)) =
      ring_0 (f:A ring)` THEN
    VLB_KEEP_EQS_TAC [] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(SOME(e:A,s:A) IN g)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `SOME(e:A,s:A)`]
      KPA_NO_2TORSION) THEN
    ASM_REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_neg(f,a1,a2,a3,a4,a6) (SOME(p:A#A)) = SOME p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `SOME(p:A#A)`]
      KPA_NO_2TORSION) THEN
    ASM_REWRITE_TAC[option_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `SOME(p:A#A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
    SOME(e:A,s:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET (ASSUME
       `(g:(A#A)option->bool) subgroup_of ec_group(f:A ring,a1,a2,a3,a4,a6)`))
      THEN REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[IN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(f,a1,a2,a3,a4,a6) (SOME(p:A#A))` ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(p:A#A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `g:(A#A)option->bool`;
                 `SOME(p:A#A)`; `SOME(e:A,s:A)`] VLB_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(f,a1,a2,a3,a4,a6)
      (ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e:A,s:A)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(e:A,s:A)`; `SOME(p:A#A)`] VLB_SAME_X) THEN
    ASM_REWRITE_TAC[option_DISTINCT; ec_coords] THEN
    DISCH_TAC THEN UNDISCH_TAC `SOME(p:A#A) IN g` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(e:A,s:A)`;
                   `ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e:A,s:A))`]
      VLB_SAME_X) THEN
    ASM_REWRITE_TAC[option_DISTINCT; ec_coords];
    REWRITE_TAC[ec_kerset; IN_IMAGE; IN_DELETE] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:(A#A)option` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (r:(A#A)option)` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET (ASSUME
       `(g:(A#A)option->bool) subgroup_of ec_group(f:A ring,a1,a2,a3,a4,a6)`))
      THEN ASM_REWRITE_TAC[SUBSET] THEN
      DISCH_THEN(MP_TAC o SPEC `r:(A#A)option`) THEN ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e:A,s:A))`;
                   `r:(A#A)option`] VLB_SAME_X) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `(r:(A#A)option) IN g` THEN ASM_REWRITE_TAC[]]);;

let VLB_GROUP_INJ = prove
 (`!G x y t:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        t IN group_carrier G /\ group_inv G t = t
        ==> (group_mul G y t = group_mul G x t ==> y = x) /\
            (group_mul G y t = group_inv G (group_mul G x t)
             ==> y = group_inv G x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_INV_MUL] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC ONCE_DEPTH_CONV
    [MATCH_MP (REWRITE_RULE[abelian_group] th)
      (CONJ (ASSUME `(t:A) IN group_carrier G`)
            (MATCH_MP GROUP_INV (ASSUME `(x:A) IN group_carrier G`)))]) THEN
  ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_INV]);;

let VLB_R_INJ = prove
 (`!f a1 a2 a3 a4 a6:A g e s p p'.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f /\
        SOME p IN g /\ SOME p' IN g /\
        FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s)))) =
        FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME p') (SOME(e,s))))
        ==> FST p = FST p'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `e:A`; `s:A`; `p:A#A`]
    VLB_POINT_FACTS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `e:A`; `s:A`; `p':A#A`]
    VLB_POINT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `SOME(p:A#A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
    SOME(p':A#A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
    SOME(e:A,s:A) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBGROUP_OF_IMP_SUBSET (ASSUME
     `(g:(A#A)option->bool) subgroup_of ec_group(f:A ring,a1,a2,a3,a4,a6)`))
    THEN REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(p:A#A)`;
                 `SOME(p':A#A)`; `SOME(e:A,s:A)`] VLB_GROUP_INJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e:A,s:A))`;
                 `ec_add(f,a1,a2,a3,a4,a6) (SOME p') (SOME(e:A,s:A))`]
    VLB_SAME_X) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [SUBGOAL_THEN `SOME(p':A#A) = SOME p` MP_TAC THENL
     [ASM_SMT_TAC[]; SIMP_TAC[option_INJ]];
    SUBGOAL_THEN `SOME(p':A#A) = ec_neg(f,a1,a2,a3,a4,a6) (SOME p)` MP_TAC
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\q:(A#A)option. FST(ec_coords q)`) THEN
    REWRITE_TAC[VLA_NEG_FST; ec_coords] THEN MESON_TAC[]]);;

let VLB_DERIV_Q = prove
 (`!(f:A ring) N P c.
        N IN ring_carrier(poly_ring f (:1)) /\
        P IN ring_carrier(poly_ring f (:1)) /\ c IN ring_carrier f
        ==> poly_deriv f
              (ring_sub (poly_ring f (:1)) N
                 (ring_mul (poly_ring f (:1)) (poly_const f c)
                    (ring_pow (poly_ring f (:1)) P 2))) =
            ring_sub (poly_ring f (:1)) (poly_deriv f N)
              (ring_mul (poly_ring f (:1)) (poly_const f c)
                 (ring_add (poly_ring f (:1))
                    (ring_mul (poly_ring f (:1)) (poly_deriv f P) P)
                    (ring_mul (poly_ring f (:1)) P (poly_deriv f P))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_const f (c:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_deriv f P IN ring_carrier(poly_ring f (:1)) /\
    poly_deriv f N IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[KPD_DERIV_RULES; RING_MUL; RING_POW; RING_POW_2] THEN
  ASM_REWRITE_TAC[POLY_DERIV_CONST; POLY_CLAUSES] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_ADD_LZERO THEN RING_CARRIER_TAC);;

let VLB_KEY_ALG = prove
 (`!(f:A ring) N N1 P P1 c Y y0 a1 a3 x0.
        integral_domain f /\
        N IN ring_carrier f /\ N1 IN ring_carrier f /\ P IN ring_carrier f /\
        P1 IN ring_carrier f /\ c IN ring_carrier f /\ Y IN ring_carrier f /\
        y0 IN ring_carrier f /\ a1 IN ring_carrier f /\
        a3 IN ring_carrier f /\ x0 IN ring_carrier f /\
        N = ring_mul f c (ring_pow f P 2) /\
        ring_add f (ring_mul f (ring_of_num f 2) Y)
                   (ring_add f (ring_mul f a1 c) a3) = ring_0 f /\
        ring_mul f
          (ring_add f (ring_mul f (ring_of_num f 2) Y)
                      (ring_add f (ring_mul f a1 c) a3))
          (ring_pow f P 3) =
        ring_mul f
          (ring_add f (ring_mul f (ring_of_num f 2) y0)
                      (ring_add f (ring_mul f a1 x0) a3))
          (ring_sub f (ring_mul f N1 P)
                      (ring_mul f (ring_of_num f 2) (ring_mul f N P1))) /\
        ~(ring_add f (ring_mul f (ring_of_num f 2) y0)
                     (ring_add f (ring_mul f a1 x0) a3) = ring_0 f) /\
        ~(P = ring_0 f)
        ==> ring_sub f N (ring_mul f c (ring_pow f P 2)) = ring_0 f /\
            ring_sub f N1
              (ring_mul f c (ring_add f (ring_mul f P1 P) (ring_mul f P P1))) =
            ring_0 f`,
  INTEGRAL_DOMAIN_TAC);;

let VLB_EVAL_Q = prove
 (`!(f:A ring) N P c x.
        N IN ring_carrier(poly_ring f (:1)) /\
        P IN ring_carrier(poly_ring f (:1)) /\
        c IN ring_carrier f /\ x IN ring_carrier f
        ==> poly_eval f
              (ring_sub (poly_ring f (:1)) N
                 (ring_mul (poly_ring f (:1)) (poly_const f c)
                    (ring_pow (poly_ring f (:1)) P 2))) x =
            ring_sub f (poly_eval f N x)
              (ring_mul f c (ring_pow f (poly_eval f P x) 2)) /\
            poly_eval f
              (poly_deriv f
                (ring_sub (poly_ring f (:1)) N
                   (ring_mul (poly_ring f (:1)) (poly_const f c)
                      (ring_pow (poly_ring f (:1)) P 2)))) x =
            ring_sub f (poly_eval f (poly_deriv f N) x)
              (ring_mul f c
                (ring_add f
                  (ring_mul f (poly_eval f (poly_deriv f P) x)
                              (poly_eval f P x))
                  (ring_mul f (poly_eval f P x)
                              (poly_eval f (poly_deriv f P) x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[VLB_DERIV_Q] THEN
  SUBGOAL_THEN
   `poly_const f (c:A) IN ring_carrier(poly_ring f (:1)) /\
    poly_deriv f P IN ring_carrier(poly_ring f (:1)) /\
    poly_deriv f N IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; POLY_DERIV_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (poly_ring f (:1)) P 2 IN ring_carrier(poly_ring f (:1)) /\
    ring_mul (poly_ring f (:1)) (poly_deriv f P) P IN
    ring_carrier(poly_ring f (:1)) /\
    ring_mul (poly_ring f (:1)) P (poly_deriv f P) IN
    ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1)) (poly_const f c)
      (ring_pow (poly_ring f (:1)) P 2) IN ring_carrier(poly_ring f (:1)) /\
    ring_add (poly_ring f (:1))
      (ring_mul (poly_ring f (:1)) (poly_deriv f P) P)
      (ring_mul (poly_ring f (:1)) P (poly_deriv f P)) IN
    ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (poly_ring f (:1)) (poly_const f c)
      (ring_add (poly_ring f (:1))
        (ring_mul (poly_ring f (:1)) (poly_deriv f P) P)
        (ring_mul (poly_ring f (:1)) P (poly_deriv f P))) IN
    ring_carrier(poly_ring (f:A ring) (:1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[VLB_POLY_EVAL]);;

let VLB_KEY_ROOT = prove
 (`!f a1 a2 a3 a4 a6:A g e s p.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f /\
        SOME p IN g
        ==> poly_eval f
              (ring_sub (poly_ring f (:1)) (ec_kohel_num(f,a1,a2,a3,a4,a6) g)
                (ring_mul (poly_ring f (:1))
                  (poly_const f
                     (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s))))
                  (ring_pow (poly_ring f (:1))
                     (ec_kerpoly(f,a1,a2,a3,a4,a6) g) 2)))
              (FST(ec_coords
                (ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s))))) =
            ring_0 f /\
            poly_eval f
              (poly_deriv f
                (ring_sub (poly_ring f (:1)) (ec_kohel_num(f,a1,a2,a3,a4,a6) g)
                  (ring_mul (poly_ring f (:1))
                    (poly_const f
                       (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s))))
                    (ring_pow (poly_ring f (:1))
                       (ec_kerpoly(f,a1,a2,a3,a4,a6) g) 2))))
              (FST(ec_coords
                (ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s))))) =
            ring_0 f`,

  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `e:A`; `s:A`; `p:A#A`]
    VLB_POINT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERPOLY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_NUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(p:A#A))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `NONE IN (g:(A#A)option->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(e:A,s:A)`; `SOME(p:A#A)`]
    VMB_MAP_COSETS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(e:A,s:A)`; `NONE:(A#A)option`]
    VMB_MAP_COSETS) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(e:A,s:A)`; `SOME(p:A#A)`]
    VELU_MAP_INVARIANT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(e:A,s:A)`; `SOME(p:A#A)`] EC_ADD_SYM) THEN
  ASM_REWRITE_TAC[ec_add] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[ec_velu_map; option_INJ; PAIR_EQ] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `R = ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e:A,s:A))` THEN
  ABBREV_TAC `x0 = FST(ec_coords(R:(A#A)option))` THEN
  ABBREV_TAC `y0 = SND(ec_coords(R:(A#A)option))` THEN
  SUBGOAL_THEN `R = SOME(x0:A,y0:A)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x0"; "y0"] THEN
    ASM_SIMP_TAC[VLA_SOME_COORDS; PAIR];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `R:(A#A)option`)) THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VLB_KOHEL_X_AT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VLB_KOHEL_Y_AT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ring_add f (ring_mul f (ring_of_num f 2) y0)
                 (ring_add f (ring_mul f a1 x0) a3) = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ec_neg(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) = SOME(x0:A,y0:A))` THEN
    REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
    UNDISCH_TAC
     `ring_add f (ring_mul f (ring_of_num f 2) y0)
                 (ring_add f (ring_mul f a1 x0) a3) = ring_0 (f:A ring)` THEN
    VLB_KEEP_EQS_TAC [] THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) (x0:A) = ring_0 f)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~(FST(ec_coords(SOME(x0:A,y0:A))) IN
                   ec_kerset(f,a1,a2,a3,a4,a6) g)` THEN
    REWRITE_TAC[ec_coords];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A)) IN ring_carrier f /\
    ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A)) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_px; ec_velu_py] THEN
    REWRITE_TAC[ec_coords] THEN
    UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(e:A,s:A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[RING_ADD; RING_SUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VLB_EVAL_Q] THEN
  MP_TAC(ISPECL
   [`f:A ring`;
    `poly_eval f (ec_kohel_num(f,a1,a2,a3,a4,a6) g) (x0:A)`;
    `poly_eval f (poly_deriv f (ec_kohel_num(f,a1,a2,a3,a4,a6) g)) (x0:A)`;
    `poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) (x0:A)`;
    `poly_eval f (poly_deriv f (ec_kerpoly(f,a1,a2,a3,a4,a6) g)) (x0:A)`;
    `ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A))`;
    `ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A))`;
    `y0:A`; `a1:A`; `a3:A`; `x0:A`] VLB_KEY_ALG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; POLY_EVAL] THEN
    UNDISCH_TAC
     `ec_velu_py (f,a1,a2,a3,a4,a6) g (SOME(e,s)) =
      ring_neg f
       (ring_add f (ec_velu_py (f,a1,a2,a3,a4,a6) g (SOME(e,s)))
        (ring_add f
          (ring_mul f a1 (ec_velu_px (f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A))))
          a3))` THEN
    UNDISCH_TAC
     `ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A)) IN ring_carrier f` THEN
    UNDISCH_TAC
     `ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A)) IN ring_carrier f` THEN
    VLB_KEEP_EQS_TAC [] THEN
    SPEC_TAC(`ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A))`,`Y:A`) THEN
    SPEC_TAC(`ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A))`,`X:A`) THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL; RING_POW; POLY_EVAL]]);;

let VLB_KEY_E = prove
 (`!f a1 a2 a3 a4 a6:A g e s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f
        ==> ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s)) IN ring_carrier f /\
            poly_eval f
              (ring_sub (poly_ring f (:1)) (ec_kohel_num(f,a1,a2,a3,a4,a6) g)
                (ring_mul (poly_ring f (:1))
                  (poly_const f
                     (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s))))
                  (ring_pow (poly_ring f (:1))
                     (ec_kerpoly(f,a1,a2,a3,a4,a6) g) 2))) e =
            ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier f /\ (s:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(e:A,s:A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A)) IN ring_carrier f`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_px; ec_coords] THEN ASM_SIMP_TAC[RING_ADD; RING_SUM];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(SOME(e:A,s:A) IN g)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `SOME(e:A,s:A)`]
      KPA_NO_2TORSION) THEN
    ASM_REWRITE_TAC[option_DISTINCT] THEN
    UNDISCH_TAC `ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 (f:A ring)` THEN
    REWRITE_TAC[ec_neg; ec_vgy; option_INJ; PAIR_EQ] THEN
    VLB_KEEP_EQS_TAC [] THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERPOLY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_NUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VLB_EVAL_Q] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `e:A`; `s:A`] VLB_KOHEL_X_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUB_REFL THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; POLY_EVAL]);;

let VLB_KEY = prove
 (`!f a1 a2 a3 a4 a6:A g S e s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        FINITE S /\ (!p. p IN S ==> SOME p IN g) /\
        (!p p'. p IN S /\ p' IN S /\ FST p = FST p' ==> p = p') /\
        ec_kerset(f,a1,a2,a3,a4,a6) g = IMAGE FST S /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f
        ==> !x. x IN ring_carrier f
                ==> ring_sub f
                      (poly_eval f (ec_kohel_num(f,a1,a2,a3,a4,a6) g) x)
                      (ring_mul f
                        (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s)))
                        (ring_pow f
                          (poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) x)
                          2)) =
                    ring_mul f (ring_sub f x e)
                      (ring_pow f
                        (ring_product f S
                          (\p. ring_sub f x
                                (FST(ec_coords
                                  (ec_add(f,a1,a2,a3,a4,a6) (SOME p)
                                     (SOME(e,s))))))) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `r = \p:A#A. FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME p)
                                 (SOME(e:A,s:A))))` THEN
  SUBGOAL_THEN
   `!p:A#A. FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME p)
                              (SOME(e:A,s:A)))) = r p`
  ASSUME_TAC THENL [EXPAND_TAC "r" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p p'. p IN S /\ p' IN S /\ (r:A#A->A) p = r p' ==> p = p') /\
    CARD(ec_kerset(f:A ring,a1,a2,a3,a4,a6) g) = CARD(S:A#A->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 2)) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                           `a6:A`; `g:(A#A)option->bool`; `e:A`; `s:A`]
        VLB_R_INJ) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `e:A`; `s:A`] VLB_KEY_E) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERPOLY) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] KOHEL_NUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERSET_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  ABBREV_TAC `c = ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A))` THEN
  ABBREV_TAC `N = ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `psi = ec_kerpoly(f:A ring,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `m = CARD(S:A#A->bool)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_lead f (2 * m + 1)
      (ring_sub (poly_ring f (:1)) N
        (ring_mul (poly_ring f (:1)) (poly_const f c)
           (ring_pow (poly_ring f (:1)) psi 2)))
      (ring_sub f (ring_1 f) (ring_0 (f:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_LEAD_SUB THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[poly_lead; LE_REFL] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC POLY_LEAD_LT THEN EXISTS_TAC `0 + 2 * m` THEN
      EXISTS_TAC `ring_mul f c (ring_pow f (ring_1 f) 2):A` THEN
      REWRITE_TAC[ARITH_RULE `0 + 2 * m < 2 * m + 1`] THEN
      MATCH_MP_TAC POLY_LEAD_MUL THEN
      ASM_SIMP_TAC[POLY_LEAD_CONST] THEN
      MATCH_MP_TAC POLY_LEAD_POW THEN ASM_REWRITE_TAC[poly_lead; LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN S
        ==> (r:A#A->A) p IN ring_carrier f /\ ~(r p = e) /\
            poly_eval f
              (ring_sub (poly_ring f (:1)) N
                (ring_mul (poly_ring f (:1)) (poly_const f c)
                   (ring_pow (poly_ring f (:1)) psi 2))) (r p) = ring_0 f /\
            poly_eval f
              (poly_deriv f
                (ring_sub (poly_ring f (:1)) N
                  (ring_mul (poly_ring f (:1)) (poly_const f c)
                     (ring_pow (poly_ring f (:1)) psi 2)))) (r p) = ring_0 f`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `SOME(p:A#A) IN g` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term ((=) `g:(A#A)option->bool`)) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `e:A`; `s:A`; `p:A#A`]
      VLB_KEY_ROOT) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `e:A`; `s:A`; `p:A#A`]
      VLB_POINT_FACTS) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e:A,s:A))`]
      VIN_COORDS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (r:A#A->A) S) = m` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `CARD(S:A#A->bool)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier f` ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(e:A,s:A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub f (ring_1 f) (ring_0 f) = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_RZERO; RING_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg f
     (ring_sub (poly_ring f (:1)) (N:(1->num)->A)
      (ring_mul (poly_ring f (:1)) (poly_const f (c:A))
         (ring_pow (poly_ring f (:1)) psi 2))) = 2 * m + 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POLY_LEAD_DEG THEN
    EXISTS_TAC `ring_sub f (ring_1 f) (ring_0 (f:A ring))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [poly_lead]) THEN
  SIMP_TAC[RING_SUB_RZERO; RING_1] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `e:A`; `IMAGE (r:A#A->A) S`;
    `ring_sub (poly_ring f (:1)) N
       (ring_mul (poly_ring f (:1)) (poly_const f c)
          (ring_pow (poly_ring f (:1)) psi 2)):(1->num)->A`]
    VLB_POLY_ROOTS_SQUARES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `N:(1->num)->A`; `psi:(1->num)->A`; `c:A`;
                 `x:A`] VLB_EVAL_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `IMAGE (r:A#A->A) S`)) (rhs(concl th)))) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> poly_sub f (poly_var f one) (poly_const f c) IN
            ring_carrier(poly_ring f (:1)) /\
            poly_eval f (poly_sub f (poly_var f one) (poly_const f c)) x =
            ring_sub f x (c:A)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_X_MINUS_A_IN_CARRIER; POLY_EVAL_SUB;
                 RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                 POLY_EVAL_VAR; POLY_EVAL_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (r:A#A->A) S SUBSET ring_carrier f` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product (poly_ring f (:1)) (IMAGE (r:A#A->A) S)
      (\c. poly_sub f (poly_var f one) (poly_const f c)) IN
    ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL [REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  ASM_SIMP_TAC[VLB_POLY_EVAL; RING_POW] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN ASM_SMT_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[o_DEF] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* VLB part 4: the core identity. For a 2-torsion point T = (e,s) of E, its  *)
(* image T' = phi_g(T) on E/g, B = g^x(T) and B' = g^x of E/g at T',         *)
(* B' prod_{P in S} (x(P) - e)^4 = B^(2 #S + 1) (VLB_UNI). Proof: evaluate   *)
(* VLB_KEY at a generic point R and at R + T, use the translation formula   *)
(* on E and on E/g and the additivity of phi_g.                              *)
(* ------------------------------------------------------------------------- *)

let VLB_TWO_TORSION_NEG = prove
 (`!f a1 a2 a3 a4 a6 e s:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f
        ==> e IN ring_carrier f /\ s IN ring_carrier f /\
            ec_neg(f,a1,a2,a3,a4,a6) (SOME(e,s)) = SOME(e,s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve; ec_vgy; ec_neg] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  UNDISCH_TAC
   `ring_neg f (ring_add f (ring_mul f (ring_of_num f 2) s)
                           (ring_add f (ring_mul f a1 e) a3)) =
    ring_0 (f:A ring)` THEN
  VLB_KEEP_EQS_TAC [] THEN RING_TAC);;

let VLB_IMAGE_TWO_TORSION = prove
 (`!f a1 a2 a3 a4 a6:A g e s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f
        ==> ~(SOME(e,s) IN g) /\
            ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(e,s)) =
            SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s)),
                 ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e,s))) /\
            ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g)
              (SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s)),
                    ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e,s)))) /\
            ec_vgy(ec_velu(f,a1,a2,a3,a4,a6) g)
              (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s)),
               ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e,s))) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `e:A`; `s:A`] VLB_TWO_TORSION_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(SOME(e:A,s:A) IN g)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `SOME(e:A,s:A)`]
      KPA_NO_2TORSION) THEN
    ASM_SIMP_TAC[option_DISTINCT; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_velu_map(f,a1,a2,a3,a4,a6) g (SOME(e,s)) =
    SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s)),
         ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ec_velu_map]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(e:A,s:A)`] VELU_MAP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(e:A,s:A)`; `NONE:(A#A)option`]
    VMB_MAP_COSETS) THEN
  ASM_REWRITE_TAC[ec_add] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`] VIN_GROUP) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[ec_velu; ec_vgy] THEN
  SUBGOAL_THEN
   `ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A)) IN ring_carrier f /\
    ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A)) IN ring_carrier f`
  MP_TAC THENL
   [UNDISCH_TAC
     `ec_curve(ec_velu(f,a1,a2,a3,a4,a6) g)
        (SOME(ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s)),
              ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A))))` THEN
    REWRITE_TAC[ec_velu; ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A))`,`Y:A`) THEN
  SPEC_TAC(`ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e:A,s:A))`,`X:A`) THEN
  VLB_KEEP_EQS_TAC [] THEN REPEAT STRIP_TAC THEN RING_TAC);;

let VLB_KERPOLY_EVAL = prove
 (`!f a1 a2 a3 a4 a6:A g (S:A#A->bool) x.
        field f /\ FINITE S /\ S SUBSET {p | FST p IN ring_carrier f} /\
        (!p p'. p IN S /\ p' IN S /\ FST p = FST p' ==> p = p') /\
        ec_kerset(f,a1,a2,a3,a4,a6) g = IMAGE FST S /\ x IN ring_carrier f
        ==> poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) x =
            ring_product f S (\p. ring_sub f x (FST p))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ec_kerpoly] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EVAL_RING_PRODUCT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_X_MINUS_A_IN_CARRIER THEN
    ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[o_DEF] THEN
  X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `FST(p:A#A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_EVAL_SUB; RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
               POLY_EVAL_VAR; POLY_EVAL_CONST]);;

let VLB_MAP_ADD = prove
 (`!f a1 a2 a3 a4 a6:A g p q.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ec_curve(f,a1,a2,a3,a4,a6) q
        ==> ec_velu_map(f,a1,a2,a3,a4,a6) g (ec_add(f,a1,a2,a3,a4,a6) p q) =
            ec_add(ec_velu(f,a1,a2,a3,a4,a6) g)
              (ec_velu_map(f,a1,a2,a3,a4,a6) g p)
              (ec_velu_map(f,a1,a2,a3,a4,a6) g q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VELU_MAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p:(A#A)option`; `q:(A#A)option`] o
    MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_velu] THEN
  SUBGOAL_THEN
   `group_carrier(ec_group(f,a1,a2,a3,a4,a6)) = ec_curve(f,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(f,a1,a2,a3,a4,a6)) = ec_add(f,a1,a2,a3,a4,a6) /\
    group_mul(ec_group(f,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
                       ec_velu_a6(f,a1,a2,a3,a4,a6) g)) =
    ec_add(f:A ring,a1,a2,a3,ec_velu_a4(f,a1,a2,a3,a4,a6) g,
           ec_velu_a6(f,a1,a2,a3,a4,a6) g)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular];
    ASM_REWRITE_TAC[IN]]);;

let VLB_GROUP_TT = prove
 (`!G x t:A.
        x IN group_carrier G /\ t IN group_carrier G /\ group_inv G t = t
        ==> group_mul G (group_mul G x t) t = x`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [SYM th]) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
               GROUP_INV]);;

let VLB_GENERIC = prove
 (`!f a1 a2 a3 a4 a6:A g e s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_neg(f,a1,a2,a3,a4,a6) (SOME(e,s)) = SOME(e,s)
        ==> ?x0 y0. ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) /\
                    ~(SOME(x0,y0) IN g) /\
                    ~(ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) (SOME(e,s))
                      IN g) /\
                    ~(x0 = e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VME_CURVE_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ec_curve(f:A ring,a1,a2,a3,a4,a6)`;
    `(g:(A#A)option->bool) UNION
     IMAGE (\q. ec_add(f,a1,a2,a3,a4,a6) q (SOME(e:A,s:A))) g`]
    INFINITE_AVOID_FINITE) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; IN_UNION; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(A#A)option` MP_TAC) THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_EXISTS_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN
  DISCH_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `NONE IN (g:(A#A)option->bool)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `NONE:(A#A)option`)) THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r:(A#A)option = NONE)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `r:(A#A)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` SUBST_ALL_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x0:A`; `y0:A`] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[IN] o check (fun th ->
    concl th = `SOME(x0:A,y0:A) IN ec_curve(f,a1,a2,a3,a4,a6)`)) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) (SOME(e:A,s:A))` o
     check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(x0:A,y0:A)`;
                   `SOME(e:A,s:A)`] VLB_GROUP_TT) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `SOME(e:A,s:A)`; `SOME(x0:A,y0:A)`] VLB_SAME_X) THEN
    ASM_REWRITE_TAC[option_DISTINCT; ec_coords] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `NONE:(A#A)option` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[ec_add]]);;

let VLB_UNI_ALG = prove
 (`!(f:A ring) D0 D1 d0 d1 A Bb U0 U1 W B B' Bn.
        integral_domain f /\
        D0 IN ring_carrier f /\ D1 IN ring_carrier f /\
        d0 IN ring_carrier f /\ d1 IN ring_carrier f /\
        A IN ring_carrier f /\ Bb IN ring_carrier f /\
        U0 IN ring_carrier f /\ U1 IN ring_carrier f /\ W IN ring_carrier f /\
        B IN ring_carrier f /\ B' IN ring_carrier f /\ Bn IN ring_carrier f /\
        ring_mul f D0 (ring_pow f A 2) = ring_mul f d0 (ring_pow f U0 2) /\
        ring_mul f D1 (ring_pow f Bb 2) = ring_mul f d1 (ring_pow f U1 2) /\
        ring_mul f D1 D0 = B' /\ ring_mul f d1 d0 = B /\
        ring_mul f (ring_mul f U0 U1) (ring_pow f W 2) =
        ring_mul f Bn (ring_mul f A Bb) /\
        ~(A = ring_0 f) /\ ~(Bb = ring_0 f)
        ==> ring_mul f B' (ring_pow f W 4) = ring_mul f B (ring_pow f Bn 2)`,
  INTEGRAL_DOMAIN_TAC);;

let VLB_UNI_PER = prove
 (`!(r:A ring) x0 x1 xp rp e B.
        x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
        xp IN ring_carrier r /\ rp IN ring_carrier r /\
        e IN ring_carrier r /\ B IN ring_carrier r /\
        ring_mul r (ring_sub r x1 e) (ring_sub r x0 e) = B /\
        ring_mul r (ring_sub r rp e) (ring_sub r xp e) = B
        ==> ring_mul r
              (ring_mul r (ring_sub r x0 rp) (ring_sub r x1 rp))
              (ring_pow r (ring_sub r xp e) 2) =
            ring_mul r B
              (ring_mul r (ring_sub r x0 xp) (ring_sub r x1 xp))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let VLB_NOT_KERSET = prove
 (`!f a1 a2 a3 a4 a6:A g x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~(SOME(x,y) IN g)
        ==> ~(x IN ec_kerset(f,a1,a2,a3,a4,a6) g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_kerset; IN_IMAGE; IN_DELETE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(A#A)option` (CONJUNCTS_THEN2
    (ASSUME_TAC o SYM) STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VIN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(x:A,y:A)`; `q:(A#A)option`] VLB_SAME_X) THEN
  ASM_SIMP_TAC[option_DISTINCT; ec_coords] THEN
  STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(SOME(x:A,y:A) IN g)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `SOME(x:A,y:A) =
    ec_neg(f,a1,a2,a3,a4,a6) (ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_NEG_NEG THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      lhs(concl th) = `q:(A#A)option`)) THEN
    UNDISCH_TAC `(q:(A#A)option) IN g` THEN ASM_SIMP_TAC[]]);;

let VLB_PROD_ID = prove
 (`!(r:A ring) (S:K->bool) (xp:K->A) (rp:K->A) x0 x1 e B.
        FINITE S /\ x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
        e IN ring_carrier r /\ B IN ring_carrier r /\
        (!p. p IN S
             ==> xp p IN ring_carrier r /\ rp p IN ring_carrier r /\
                 ring_mul r (ring_sub r (rp p) e) (ring_sub r (xp p) e) = B) /\
        ring_mul r (ring_sub r x1 e) (ring_sub r x0 e) = B
        ==> ring_mul r
              (ring_mul r (ring_product r S (\p. ring_sub r x0 (rp p)))
                          (ring_product r S (\p. ring_sub r x1 (rp p))))
              (ring_pow r (ring_product r S (\p. ring_sub r (xp p) e)) 2) =
            ring_mul r (ring_pow r B (CARD S))
              (ring_mul r (ring_product r S (\p. ring_sub r x0 (xp p)))
                          (ring_product r S (\p. ring_sub r x1 (xp p))))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  REPLICATE_TAC 2 (ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`S:K->bool`,`S:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; ring_pow] THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:K` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[IN_INSERT];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:K` o check (is_forall o concl)) THEN
  REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN t ==> (xp:K->A) p IN ring_carrier r /\
                   (rp:K->A) p IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:K` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; ring_pow; RING_SUB] THEN
  MP_TAC(ISPECL [`r:A ring`; `x0:A`; `x1:A`; `(xp:K->A) a`; `(rp:K->A) a`;
                 `e:A`; `B:A`] VLB_UNI_PER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `P0 = ring_product r t (\p. ring_sub r x0 ((rp:K->A) p))` THEN
  ABBREV_TAC `P1 = ring_product r t (\p. ring_sub r x1 ((rp:K->A) p))` THEN
  ABBREV_TAC `W = ring_product r t (\p. ring_sub r ((xp:K->A) p) e)` THEN
  ABBREV_TAC `Q0 = ring_product r t (\p. ring_sub r x0 ((xp:K->A) p))` THEN
  ABBREV_TAC `Q1 = ring_product r t (\p. ring_sub r x1 ((xp:K->A) p))` THEN
  ABBREV_TAC `Bn = ring_pow r (B:A) (CARD(t:K->bool))` THEN
  SUBGOAL_THEN
   `(P0:A) IN ring_carrier r /\ (P1:A) IN ring_carrier r /\
    (W:A) IN ring_carrier r /\ (Q0:A) IN ring_carrier r /\
    (Q1:A) IN ring_carrier r /\ (Bn:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P0"; "P1"; "W"; "Q0"; "Q1"; "Bn"] THEN
    ASM_SIMP_TAC[RING_PRODUCT; RING_POW];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  RING_TAC);;

let VLB_POW_ODD = prove
 (`!r (x:A) n.
        x IN ring_carrier r
        ==> ring_pow r x (2 * n + 1) =
            ring_mul r x (ring_pow r (ring_pow r x n) 2)`,
  SIMP_TAC[RING_POW_POW; RING_POW_ADD; RING_POW_1; RING_POW] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `n * 2 = 2 * n`] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW]);;

let VLB_UNI = prove
 (`!f a1 a2 a3 a4 a6:A g S e s.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        FINITE S /\ (!p. p IN S ==> SOME p IN g) /\
        (!p p'. p IN S /\ p' IN S /\ FST p = FST p' ==> p = p') /\
        ec_kerset(f,a1,a2,a3,a4,a6) g = IMAGE FST S /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f
        ==> ring_mul f
              (ec_vgx(ec_velu(f,a1,a2,a3,a4,a6) g)
                 (ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e,s)),
                  ec_velu_py(f,a1,a2,a3,a4,a6) g (SOME(e,s))))
              (ring_pow f (ring_product f S (\p. ring_sub f (FST p) e)) 4) =
            ring_pow f (ec_vgx(f,a1,a2,a3,a4,a6) (e,s)) (2 * CARD S + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `e:A`; `s:A`] VLB_TWO_TORSION_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `e:A`; `s:A`]
    VLB_IMAGE_TWO_TORSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `e:A`; `s:A`] VLB_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` (X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `e:A`; `s:A`; `x0:A`; `y0:A`] VLB_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_curve(f,a1,a2,a3,a4,a6)
      (ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) (SOME(e:A,s:A)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `R1 = ec_add(f,a1,a2,a3,a4,a6) (SOME(x0,y0)) (SOME(e:A,s:A))` THEN
  ABBREV_TAC `x1 = FST(ec_coords(R1:(A#A)option))` THEN
  ABBREV_TAC `y1 = SND(ec_coords(R1:(A#A)option))` THEN
  SUBGOAL_THEN `R1 = SOME(x1:A,y1:A)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x1"; "y1"] THEN
    ASM_SIMP_TAC[VLA_SOME_COORDS; PAIR];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `R1:(A#A)option`)) THEN
  SUBGOAL_THEN
   `(x0:A) IN ring_carrier f /\ (y0:A) IN ring_carrier f /\
    (x1:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0:A,y0:A))`;
      `ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1:A,y1:A))`] THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `S:A#A->bool`; `e:A`; `s:A`]
    VLB_KEY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `x0:A` th) THEN MP_TAC(SPEC `x1:A` th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VLB_KOHEL_X_AT) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x1:A`; `y1:A`] VLB_KOHEL_X_AT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] EC_KERPOLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x0:A`; `y0:A`] VLB_NOT_KERSET) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `x1:A`; `y1:A`] VLB_NOT_KERSET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `~(poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) x0 = ring_0 f) /\
    ~(poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) (x1:A) = ring_0 f)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(x0:A,y0:A)`; `SOME(e:A,s:A)`]
    VLB_MAP_ADD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(x0:A,y0:A)`] VELU_MAP_CURVE) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(e:A,s:A)`; `SOME(x0:A,y0:A)`]
    VELU_MAP_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_velu_map] THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_velu]) THEN REWRITE_TAC[ec_velu] THEN
  ABBREV_TAC `b4 = ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `b6 = ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `c = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(e,s))` THEN
  ABBREV_TAC `s' = ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(e,s))` THEN
  ABBREV_TAC `u0 = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))` THEN
  ABBREV_TAC `v0 = ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x0,y0))` THEN
  ABBREV_TAC `u1 = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(x1,y1))` THEN
  ABBREV_TAC `v1 = ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(x1,y1))` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`;
                 `c:A`; `s':A`] VLB_TWO_TORSION_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u0:A = c)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`;
                   `SOME(c:A,s':A)`; `SOME(c:A,v0:A)`] VLB_SAME_X) THEN
    ASM_REWRITE_TAC[option_DISTINCT; ec_coords];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`;
                 `c:A`; `s':A`; `u0:A`; `v0:A`] VLB_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `SOME(u1:A,v1:A)`)) THEN
  REWRITE_TAC[ec_coords] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN S
        ==> FST(p:A#A) IN ring_carrier f /\
            FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e,s)))) IN
            ring_carrier f /\
            ring_mul f
              (ring_sub f
                (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME p)
                                 (SOME(e,s))))) e)
              (ring_sub f (FST p) e) =
            ec_vgx(f,a1,a2,a3,a4,a6) (e,s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `SOME(p:A#A) IN g` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
        can (find_term ((=) `S:A#A->bool`)) (concl th) &&
        can (find_term ((=) `g:(A#A)option->bool`)) (concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(A#A)option->bool`; `e:A`; `s:A`; `p:A#A`]
      VLB_POINT_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(FST(p:A#A),SND p))`
    ASSUME_TAC THENL
     [REWRITE_TAC[PAIR] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `g:(A#A)option->bool`] VIN_GROUP) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `e:A`; `s:A`; `FST(p:A#A)`; `SND(p:A#A)`]
      VLB_TRANSLATE) THEN
    ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `ec_curve(f,a1,a2,a3,a4,a6) (SOME(FST(p:A#A),SND p))` THEN
      REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `ec_add(f,a1,a2,a3,a4,a6) (SOME p) (SOME(e:A,s:A))`]
        VIN_COORDS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:A#A->bool) SUBSET {p | FST p IN ring_carrier f}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `S:A#A->bool`; `x0:A`]
    VLB_KERPOLY_EVAL) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `S:A#A->bool`; `x1:A`]
    VLB_KERPOLY_EVAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`f:A ring`; `S:A#A->bool`; `FST:A#A->A`;
    `\p:A#A. FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6) (SOME p)
                             (SOME(e:A,s:A))))`;
    `x0:A`; `x1:A`; `e:A`; `ec_vgx(f,a1,a2,a3,a4,a6) (e:A,s:A)`]
    VLB_PROD_ID)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[ec_vgx] THEN RING_CARRIER_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ec_vgx(f,a1,a2,a3,a4,a6) (e:A,s:A) IN ring_carrier f /\
    ec_vgx(f,a1,a2,a3,b4,b6) (c:A,s':A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_vgx] THEN CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VLB_POW_ODD] THEN
  MATCH_MP_TAC(ISPEC `f:A ring` VLB_UNI_ALG) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub f u0 (c:A)`; `ring_sub f u1 (c:A)`;
    `ring_sub f x0 (e:A)`; `ring_sub f x1 (e:A)`;
    `poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) (x0:A)`;
    `poly_eval f (ec_kerpoly(f,a1,a2,a3,a4,a6) g) (x1:A)`;
    `ring_product f S
      (\p:A#A. ring_sub f x0 (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                                (SOME p) (SOME(e:A,s:A))))))`;
    `ring_product f S
      (\p:A#A. ring_sub f x1 (FST(ec_coords(ec_add(f,a1,a2,a3,a4,a6)
                                (SOME p) (SOME(e:A,s:A))))))`] THEN
  SUBGOAL_THEN `(u0:A) IN ring_carrier f /\ (u1:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = t))) [`u0:A`; `u1:A`] THEN
    REWRITE_TAC[ec_velu_px; ec_coords] THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_SUM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; POLY_EVAL;
                   RING_PRODUCT; RING_POW] THEN NO_TAC) THEN
  W(fun (asl,w) -> FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = rhs w))) THEN
  W(fun (asl,w) ->
    let x = rand(lhand(rand(lhand w))) in
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rand(lhs(concl th)) = x &&
      can (find_term ((=) `ec_kohel_num(f:A ring,a1,a2,a3,a4,a6) g`))
          (lhs(concl th))))) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC(GSYM RING_SUB_RDISTRIB) THEN
  ASM_SIMP_TAC[RING_POW; POLY_EVAL]);;

(* ------------------------------------------------------------------------- *)
(* VLB part 5: the formula over an algebraically closed field, by cases.     *)
(* - characteristic 2, a1 = 0 (no 2-torsion): Delta = a3^4 and u_Q = a3^2,   *)
(*   so both sides are a3^(8n+4) (VLB_CASE_SS, over any field);              *)
(* - characteristic 2, a1 <> 0: one 2-torsion point T = (e,s), with          *)
(*   Delta = a1^4 B^2 and u_Q = a1^2 (x_Q - e)^2 (VLB_CASE_ORD);             *)
(* - characteristic not 2: three 2-torsion points T_i = (e_i,s_i), with      *)
(*   Delta = -16 B1 B2 B3 and u_Q = 4 prod_i (x_Q - e_i) (VLB_CASE_ODD);     *)
(* each by VLB_UNI on E and on E/<q> at the images of the T_i.               *)
(* ------------------------------------------------------------------------- *)

let VLB_POW_SS = prove
 (`!r (x:A) n.
        x IN ring_carrier r
        ==> ring_mul r (ring_pow r x 4)
              (ring_pow r (ring_pow r (ring_pow r x 2) n) 4) =
            ring_pow r (ring_pow r x 4) (2 * n + 1)`,
  SIMP_TAC[RING_POW_POW; GSYM RING_POW_ADD] THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN ARITH_TAC);;

let VLB_CASE_SS = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1 /\
        ring_of_num f 2 = ring_0 f /\ a1 = ring_0 f
        ==> ring_mul f
              (ec_disc(ec_velu_quotient(f,a1,a2,a3,a4,a6)
                         (ec_summing_set(f,a1,a2,a3,a4,a6) q n)))
              (ring_pow f
                 (ring_product f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
                    (ec_velu_uq(f,a1,a2,a3,a4,a6)))
                 4) =
            ring_pow f (ec_disc(f,a1,a2,a3,a4,a6)) (2 * n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `a1 = ring_0 (f:A ring)`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLB_SUMMING) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] EC_VELU_QUOTIENT_SUMMING_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `G = group_carrier(subgroup_generated
          (ec_group(f:A ring,ring_0 f,a2,a3,a4,a6)) {q})` THEN
  ABBREV_TAC `S = ec_summing_set(f:A ring,ring_0 f,a2,a3,a4,a6) q n` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `G:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VLB_DISC_CHAR2_SS) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `a3:A`;
                 `ec_velu_a4(f:A ring,ring_0 f,a2,a3,a4,a6) G`;
                 `ec_velu_a6(f:A ring,ring_0 f,a2,a3,a4,a6) G`]
    VLB_DISC_CHAR2_SS) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_velu] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_product f S (ec_velu_uq(f:A ring,ring_0 f,a2,a3,a4,a6)) =
    ring_product f S (\p. ring_pow f a3 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `ec_curve(f,ring_0 f,a2,a3,a4,a6) (SOME(x:A,y:A))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `a3:A`; `a4:A`;
                     `a6:A`; `G:(A#A)option->bool`] VIN_GROUP) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      REWRITE_TAC[ec_curve] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CONST; RING_POW; VLB_POW_SS]);;

let VLB_POW_SWAP = prove
 (`!r (x:A) k n.
        x IN ring_carrier r
        ==> ring_pow r (ring_pow r x k) n = ring_pow r (ring_pow r x n) k`,
  SIMP_TAC[RING_POW_POW; MULT_SYM]);;

let VLB_FINAL_ORD = prove
 (`!r (a:A) B B' W n.
        a IN ring_carrier r /\ B IN ring_carrier r /\
        B' IN ring_carrier r /\ W IN ring_carrier r /\
        ring_mul r B' (ring_pow r W 4) = ring_pow r B (2 * n + 1)
        ==> ring_mul r (ring_mul r (ring_pow r a 4) (ring_pow r B' 2))
              (ring_pow r
                 (ring_mul r (ring_pow r (ring_pow r a 2) n)
                             (ring_pow r W 2)) 4) =
            ring_pow r (ring_mul r (ring_pow r a 4) (ring_pow r B 2))
              (2 * n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VLB_POW_ODD; RING_MUL; RING_POW; RING_MUL_POW] THEN
  ASM_SIMP_TAC[VLB_POW_SWAP] THEN
  UNDISCH_TAC
   `ring_mul r (B':A) (ring_pow r W 4) = ring_pow r B (2 * n + 1)` THEN
  ASM_SIMP_TAC[VLB_POW_ODD] THEN
  SUBGOAL_THEN
   `ring_pow r (a:A) n IN ring_carrier r /\
    ring_pow r (B:A) n IN ring_carrier r`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow r (a:A) n`,`P:A`) THEN
  SPEC_TAC(`ring_pow r (B:A) n`,`K:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let VLB_TWO_TORSION_IFF = prove
 (`!f a1 a2 a3 a4 a6 e s:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s))
        ==> (ec_add(f,a1,a2,a3,a4,a6) (SOME(e,s)) (SOME(e,s)) = NONE <=>
             ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `SOME(e:A,s:A)`;
                 `ec_neg(f,a1,a2,a3,a4,a6) (SOME(e:A,s:A))`]
    EC_ADD_NEG_EQ_NONE) THEN
  ASM_SIMP_TAC[EC_CURVE_NEG; EC_NEG_NEG] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier f /\ (s:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  REWRITE_TAC[ec_neg; ec_vgy; option_INJ; PAIR_EQ] THEN
  VLB_KEEP_EQS_TAC [] THEN EQ_TAC THEN DISCH_TAC THEN RING_TAC);;

let VLB_IN_TWO_TORS = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE) /\
        group_pow (ec_group(f,a1,a2,a3,a4,a6)) p 2 = NONE
        ==> ?e s. p = SOME(e,s) /\ ec_curve(f,a1,a2,a3,a4,a6) (SOME(e,s)) /\
                  ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f`,
  REPLICATE_TAC 6 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`] VLB_TWO_TORSION_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC
   `group_pow (ec_group(f,a1,a2,a3,a4,a6)) (SOME(x:A,y:A)) 2 = NONE` THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(x:A,y:A)`]
    GROUP_POW_2) THEN
  ASM_SIMP_TAC[EC_GROUP; EC_GROUP_NONSINGULAR; ec_nonsingular] THEN
  ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let VLB_TWO_TORS_SAME_X = prove
 (`!f a1 a2 a3 a4 a6 x y1 y2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y2)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (x,y1) = ring_0 f
        ==> y2 = y1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y1:A`; `y2:A`] EC_CURVE_SAME_X) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier f /\ (y1:A) IN ring_carrier f /\
    (y2:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  UNDISCH_TAC `ec_vgy(f,a1,a2,a3,a4,a6) (x,y1) = ring_0 (f:A ring)` THEN
  REWRITE_TAC[ec_vgy] THEN VLB_KEEP_EQS_TAC [] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let VLB_TWO_TORS_DISTINCT = prove
 (`!f a1 a2 a3 a4 a6 x1 y1 x2 y2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (x1,y1) = ring_0 f /\
        ~(SOME(x1,y1) = SOME(x2,y2))
        ==> ~(x1 = x2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(SOME(x2:A,y1:A) = SOME(x2,y2))` THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                       `x2:A`; `y1:A`; `y2:A`] VLB_TWO_TORS_SAME_X) THEN
  ASM_REWRITE_TAC[]);;

let VLB_THREE_POINTS = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ring_of_num f 2 = ring_0 f)
        ==> ?e1 s1 e2 s2 e3 s3.
              ec_curve(f,a1,a2,a3,a4,a6) (SOME(e1,s1)) /\
              ec_vgy(f,a1,a2,a3,a4,a6) (e1,s1) = ring_0 f /\
              ec_curve(f,a1,a2,a3,a4,a6) (SOME(e2,s2)) /\
              ec_vgy(f,a1,a2,a3,a4,a6) (e2,s2) = ring_0 f /\
              ec_curve(f,a1,a2,a3,a4,a6) (SOME(e3,s3)) /\
              ec_vgy(f,a1,a2,a3,a4,a6) (e3,s3) = ring_0 f /\
              ~(e1 = e2) /\ ~(e1 = e3) /\ ~(e2 = e3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `2`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  ABBREV_TAC
   `t = {p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) p 2 = NONE}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `NONE IN (t:(A#A)option->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM; ec_curve] THEN
    SUBGOAL_THEN `group_id(ec_group(f:A ring,a1,a2,a3,a4,a6)) = NONE`
     (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[EC_GROUP]; REWRITE_TAC[GROUP_POW_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t DELETE (NONE:(A#A)option)) HAS_SIZE 3` MP_TAC THENL
   [ASM_SIMP_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p1:(A#A)option`; `p2:(A#A)option`;
                       `p3:(A#A)option`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p:(A#A)option. p IN {p1,p2,p3}
        ==> ec_curve(f,a1,a2,a3,a4,a6) p /\ ~(p = NONE) /\
            group_pow (ec_group(f,a1,a2,a3,a4,a6)) p 2 = NONE`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `t DELETE (NONE:(A#A)option)`)) THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  MAP_EVERY (fun p ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; p]
      VLB_IN_TWO_TORS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [`p1:(A#A)option`; `p2:(A#A)option`; `p3:(A#A)option`] THEN
  MAP_EVERY EXISTS_TAC [`e:A`; `s:A`; `e':A`; `s':A`; `e'':A`; `s'':A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    type_of(lhs(concl th)) = `:(A#A)option`))) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC VLB_TWO_TORS_DISTINCT THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
  THENL
   [MAP_EVERY EXISTS_TAC [`s:A`; `s':A`];
    MAP_EVERY EXISTS_TAC [`s:A`; `s'':A`];
    MAP_EVERY EXISTS_TAC [`s':A`; `s'':A`]] THEN
  ASM_REWRITE_TAC[]);;

let VLB_GROUP_INV_MUL2 = prove
 (`!G x y:A.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        group_inv G x = x /\ group_inv G y = y /\ ~(x = y)
        ==> group_inv G (group_mul G x y) = group_mul G x y /\
            ~(group_mul G x y = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL] THEN
    ASM_MESON_TAC[abelian_group];
    DISCH_TAC THEN UNDISCH_TAC `~(x:A = y)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x = group_inv G (y:A)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_RINV_EQ]]);;
let VLB_IMAGE_DISTINCT = prove
 (`!f a1 a2 a3 a4 a6:A g e1 s1 e2 s2.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        g subgroup_of ec_group(f,a1,a2,a3,a4,a6) /\ FINITE g /\ ODD(CARD g) /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e1,s1)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e1,s1) = ring_0 f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(e2,s2)) /\
        ec_vgy(f,a1,a2,a3,a4,a6) (e2,s2) = ring_0 f /\
        ~(e1 = e2)
        ==> ~(ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e1,s1)) =
              ec_velu_px(f,a1,a2,a3,a4,a6) g (SOME(e2,s2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `e1:A`; `s1:A`]
    VLB_IMAGE_TWO_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `e2:A`; `s2:A`]
    VLB_IMAGE_TWO_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `e1:A`; `s1:A`] VLB_TWO_TORSION_NEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `e2:A`; `s2:A`] VLB_TWO_TORSION_NEG) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_velu] THEN
  ABBREV_TAC `b4 = ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `b6 = ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) g` THEN
  ABBREV_TAC `c1 = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(e1,s1))` THEN
  ABBREV_TAC `d1 = ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(e1,s1))` THEN
  ABBREV_TAC `c2 = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) g (SOME(e2,s2))` THEN
  ABBREV_TAC `d2 = ec_velu_py(f:A ring,a1,a2,a3,a4,a6) g (SOME(e2,s2))` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM((fun th -> RULE_ASSUM_TAC(REWRITE_RULE[SYM th])) o
    check (fun th -> concl th = `c1:A = c2`)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`;
                 `c1:A`; `d1:A`; `d2:A`] VLB_TWO_TORS_SAME_X) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`; `SOME(e1:A,s1:A)`; `SOME(e2:A,s2:A)`]
    VELU_MAP_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_NONSINGULAR) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    ABELIAN_EC_GROUP) THEN
  ASM_REWRITE_TAC[ec_nonsingular] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`; `SOME(e2:A,s2:A)`;
                 `SOME(e1:A,s1:A)`] VLB_GROUP_INV_MUL2) THEN
  ASM_REWRITE_TAC[IN; option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(A#A)option->bool`;
                 `ec_add(f,a1,a2,a3,a4,a6) (SOME(e2:A,s2:A)) (SOME(e1,s1))`]
    KPA_NO_2TORSION) THEN
  ASM_REWRITE_TAC[]);;

let VLB_PROD_CUBIC = prove
 (`!(r:A ring) (S:K->bool) (xp:K->A) c e1 e2 e3.
        FINITE S /\ c IN ring_carrier r /\ e1 IN ring_carrier r /\
        e2 IN ring_carrier r /\ e3 IN ring_carrier r /\
        (!p. p IN S ==> xp p IN ring_carrier r)
        ==> ring_product r S
              (\p. ring_mul r c
                    (ring_mul r (ring_sub r (xp p) e1)
                      (ring_mul r (ring_sub r (xp p) e2)
                                  (ring_sub r (xp p) e3)))) =
            ring_mul r (ring_pow r c (CARD S))
              (ring_mul r (ring_product r S (\p. ring_sub r (xp p) e1))
                (ring_mul r (ring_product r S (\p. ring_sub r (xp p) e2))
                            (ring_product r S (\p. ring_sub r (xp p) e3))))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`S:K->bool`,`S:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; ring_pow] THEN
    REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:K` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT];
    DISCH_TAC] THEN
  SUBGOAL_THEN `(xp:K->A) a IN ring_carrier r /\
                (!p. p IN t ==> (xp:K->A) p IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r c
      (ring_mul r (ring_sub r ((xp:K->A) a) e1)
        (ring_mul r (ring_sub r (xp a) e2) (ring_sub r (xp a) e3))) IN
    ring_carrier r /\
    ring_sub r ((xp:K->A) a) e1 IN ring_carrier r /\
    ring_sub r ((xp:K->A) a) e2 IN ring_carrier r /\
    ring_sub r ((xp:K->A) a) e3 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; CARD_CLAUSES; ring_pow] THEN
  ABBREV_TAC `P1 = ring_product r t (\p. ring_sub r ((xp:K->A) p) e1)` THEN
  ABBREV_TAC `P2 = ring_product r t (\p. ring_sub r ((xp:K->A) p) e2)` THEN
  ABBREV_TAC `P3 = ring_product r t (\p. ring_sub r ((xp:K->A) p) e3)` THEN
  ABBREV_TAC `Cn = ring_pow r (c:A) (CARD(t:K->bool))` THEN
  SUBGOAL_THEN
   `(P1:A) IN ring_carrier r /\ (P2:A) IN ring_carrier r /\
    (P3:A) IN ring_carrier r /\ (Cn:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P1"; "P2"; "P3"; "Cn"] THEN
    ASM_SIMP_TAC[RING_PRODUCT; RING_POW];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th))))) THEN
  ABBREV_TAC
   `Q = ring_product r t
         (\p. ring_mul r c
               (ring_mul r (ring_sub r ((xp:K->A) p) e1)
                 (ring_mul r (ring_sub r (xp p) e2) (ring_sub r (xp p) e3))))`
  THEN
  SUBGOAL_THEN `(Q:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `Q:A`)) THEN
  RING_TAC);;

let VLB_FINAL_ODD = prove
 (`!r B1 B2 B3 B1' B2' B3' W1 W2 W3:A n.
        B1 IN ring_carrier r /\ B2 IN ring_carrier r /\ B3 IN ring_carrier r /\
        B1' IN ring_carrier r /\ B2' IN ring_carrier r /\
        B3' IN ring_carrier r /\
        W1 IN ring_carrier r /\ W2 IN ring_carrier r /\ W3 IN ring_carrier r /\
        ring_mul r B1' (ring_pow r W1 4) = ring_pow r B1 (2 * n + 1) /\
        ring_mul r B2' (ring_pow r W2 4) = ring_pow r B2 (2 * n + 1) /\
        ring_mul r B3' (ring_pow r W3 4) = ring_pow r B3 (2 * n + 1)
        ==> ring_mul r
              (ring_neg r (ring_mul r (ring_of_num r 16)
                 (ring_mul r B1' (ring_mul r B2' B3'))))
              (ring_pow r
                (ring_mul r (ring_pow r (ring_of_num r 4) n)
                  (ring_mul r W1 (ring_mul r W2 W3))) 4) =
            ring_pow r
              (ring_neg r (ring_mul r (ring_of_num r 16)
                 (ring_mul r B1 (ring_mul r B2 B3))))
              (2 * n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_neg r (ring_mul r (ring_of_num r 16)
                 (ring_mul r B1 (ring_mul r B2 B3))) =
    ring_mul r (ring_neg r (ring_of_num r 16))
      (ring_mul r B1 (ring_mul r B2 (B3:A)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LNEG THEN
    ASM_SIMP_TAC[RING_OF_NUM; RING_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VLB_POW_ODD; RING_MUL; RING_NEG; RING_OF_NUM; RING_MUL_POW;
               RING_POW] THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_mul r B1' (ring_pow r W1 4) = ring_pow r (B1:A) (2 * n + 1)`;
    `ring_mul r B2' (ring_pow r W2 4) = ring_pow r (B2:A) (2 * n + 1)`;
    `ring_mul r B3' (ring_pow r W3 4) = ring_pow r (B3:A) (2 * n + 1)`] THEN
  ASM_SIMP_TAC[VLB_POW_ODD] THEN
  SUBGOAL_THEN
   `ring_pow r (ring_pow r (ring_of_num (r:A ring) 4) n) 4 =
    ring_pow r (ring_pow r (ring_neg r (ring_of_num r 16)) n) (2:num)`
  MP_TAC THENL
   [SIMP_TAC[RING_POW_POW; RING_OF_NUM; RING_NEG] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    SIMP_TAC[RING_POW_MUL; RING_OF_NUM; RING_NEG] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r (B1:A) n IN ring_carrier r /\
    ring_pow r (B2:A) n IN ring_carrier r /\
    ring_pow r (B3:A) n IN ring_carrier r /\
    ring_pow r (ring_of_num r 4:A) n IN ring_carrier r /\
    ring_pow r (ring_neg r (ring_of_num r 16):A) n IN ring_carrier r`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; RING_NEG]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow r (B1:A) n`,`K1:A`) THEN
  SPEC_TAC(`ring_pow r (B2:A) n`,`K2:A`) THEN
  SPEC_TAC(`ring_pow r (B3:A) n`,`K3:A`) THEN
  SPEC_TAC(`ring_pow r (ring_of_num r 4:A) n`,`M:A`) THEN
  SPEC_TAC(`ring_pow r (ring_neg r (ring_of_num r 16):A) n`,`N:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM_LIST(MAP_EVERY (fun th ->
    if is_eq(concl th) then ALL_TAC else ASSUME_TAC th)) THEN
  REPEAT DISCH_TAC THEN RING_TAC);;

let VLB_CASE_ORD = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1 /\
        ring_of_num f 2 = ring_0 f /\ ~(a1 = ring_0 f)
        ==> ring_mul f
              (ec_disc(ec_velu_quotient(f,a1,a2,a3,a4,a6)
                         (ec_summing_set(f,a1,a2,a3,a4,a6) q n)))
              (ring_pow f
                 (ring_product f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
                    (ec_velu_uq(f,a1,a2,a3,a4,a6)))
                 4) =
            ring_pow f (ec_disc(f,a1,a2,a3,a4,a6)) (2 * n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLB_SUMMING) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] EC_VELU_QUOTIENT_SUMMING_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `G = group_carrier(subgroup_generated
          (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q})` THEN
  ABBREV_TAC `S = ec_summing_set(f:A ring,a1,a2,a3,a4,a6) q n` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ODD(CARD(G:(A#A)option->bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?e:A. e IN ring_carrier f /\ ring_add f (ring_mul f a1 e) a3 = ring_0 f`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `ring_mul f (ring_inv f a1) (ring_neg f a3):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_NEG] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`] RING_INV) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_inv f (a1:A)`,`h:A`) THEN
    VLB_KEEP_EQS_TAC [] THEN REPEAT STRIP_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ring_add f (ring_mul f a1 e) a3:A`;
    `ring_add f (ring_pow f e 3)
      (ring_add f (ring_mul f a2 (ring_pow f e 2))
                  (ring_add f (ring_mul f a4 e) a6)):A`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ec_curve(f,a1,a2,a3,a4,a6) (SOME(e:A,s:A)) /\
    ec_vgy(f,a1,a2,a3,a4,a6) (e,s) = ring_0 f`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_curve; ec_vgy] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_add f (ring_pow f s 2)
          (ring_mul f (ring_add f (ring_mul f a1 e) a3) s) =
        ring_add f (ring_pow f e 3)
          (ring_add f (ring_mul f a2 (ring_pow f e 2))
                      (ring_add f (ring_mul f a4 e) (a6:A)))` THEN
      VLB_KEEP_EQS_TAC [] THEN RING_TAC;
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_NEG_0; RING_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `G:(A#A)option->bool`; `S:A#A->bool`; `e:A`; `s:A`]
    VLB_UNI) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `G:(A#A)option->bool`; `e:A`; `s:A`]
    VLB_IMAGE_TWO_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `G:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_velu] THEN
  ABBREV_TAC `b4 = ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) G` THEN
  ABBREV_TAC `b6 = ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) G` THEN
  ABBREV_TAC `c = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) G (SOME(e,s))` THEN
  ABBREV_TAC `s' = ec_velu_py(f:A ring,a1,a2,a3,a4,a6) G (SOME(e,s))` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `e:A`; `s:A`] VLB_DISC_CHAR2) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`;
                 `c:A`; `s':A`] VLB_DISC_CHAR2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p:A#A. p IN S ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(FST p,SND p)) /\
                      FST p IN ring_carrier f`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN REWRITE_TAC[PAIR] THEN
    SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(p:A#A))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `G:(A#A)option->bool`] VIN_GROUP) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `SOME(p:A#A)`] VIN_COORDS) THEN
      ASM_REWRITE_TAC[option_DISTINCT; ec_coords] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product f S (ec_velu_uq(f:A ring,a1,a2,a3,a4,a6)) =
    ring_mul f (ring_pow f (ring_pow f a1 2) n)
      (ring_pow f (ring_product f S (\p. ring_sub f (FST p) e)) 2)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_product f S
        (\p:A#A. ring_mul f (ring_pow f a1 2)
                   (ring_pow f (ring_sub f (FST p) e) 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN
      BETA_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `ec_velu_uq(f:A ring,a1,a2,a3,a4,a6)`))
            (concl th) && is_forall(concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`f:A ring`; `\p:A#A. ring_pow f (a1:A) 2`;
      `\p:A#A. ring_pow f (ring_sub f (FST p) e) 2`; `S:A#A->bool`]
      RING_PRODUCT_MUL)) THEN
    ASM_SIMP_TAC[RING_POW; RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    BINOP_TAC THENL
     [ASM_SIMP_TAC[RING_PRODUCT_CONST; RING_POW];
      MP_TAC(BETA_RULE(ISPECL
       [`f:A ring`; `\p:A#A. ring_sub f (FST p) e`; `S:A#A->bool`; `2`]
        RING_PRODUCT_POW)) THEN
      ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f /\ (s':A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ec_curve(f,a1,a2,a3,b4,b6) (SOME(c:A,s':A))` THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VLB_FINAL_ORD THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_vgx; RING_PRODUCT] THEN REPEAT CONJ_TAC THEN
  RING_CARRIER_TAC);;

let VLB_CASE_ODD = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1 /\
        ~(ring_of_num f 2 = ring_0 f)
        ==> ring_mul f
              (ec_disc(ec_velu_quotient(f,a1,a2,a3,a4,a6)
                         (ec_summing_set(f,a1,a2,a3,a4,a6) q n)))
              (ring_pow f
                 (ring_product f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
                    (ec_velu_uq(f,a1,a2,a3,a4,a6)))
                 4) =
            ring_pow f (ec_disc(f,a1,a2,a3,a4,a6)) (2 * n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLB_SUMMING) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] EC_VELU_QUOTIENT_SUMMING_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `G = group_carrier(subgroup_generated
          (ec_group(f:A ring,a1,a2,a3,a4,a6)) {q})` THEN
  ABBREV_TAC `S = ec_summing_set(f:A ring,a1,a2,a3,a4,a6) q n` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ODD(CARD(G:(A#A)option->bool))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    VLB_THREE_POINTS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`e1:A`; `s1:A`; `e2:A`; `s2:A`; `e3:A`; `s3:A`] THEN
  STRIP_TAC THEN
  MAP_EVERY (fun (e,s) ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `G:(A#A)option->bool`; `S:A#A->bool`; e; s] VLB_UNI) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `G:(A#A)option->bool`; e; s] VLB_IMAGE_TWO_TORSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC)
   [`e1:A`,`s1:A`; `e2:A`,`s2:A`; `e3:A`,`s3:A`] THEN
  MAP_EVERY (fun (e,s,e',s') ->
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `G:(A#A)option->bool`; e; s; e'; s']
      VLB_IMAGE_DISTINCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`e1:A`,`s1:A`,`e2:A`,`s2:A`; `e1:A`,`s1:A`,`e3:A`,`s3:A`;
    `e2:A`,`s2:A`,`e3:A`,`s3:A`] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `G:(A#A)option->bool`] VMD_VELU_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_velu]) THEN REWRITE_TAC[ec_velu] THEN
  ABBREV_TAC `b4 = ec_velu_a4(f:A ring,a1,a2,a3,a4,a6) G` THEN
  ABBREV_TAC `b6 = ec_velu_a6(f:A ring,a1,a2,a3,a4,a6) G` THEN
  ABBREV_TAC `c1 = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) G (SOME(e1,s1))` THEN
  ABBREV_TAC `d1 = ec_velu_py(f:A ring,a1,a2,a3,a4,a6) G (SOME(e1,s1))` THEN
  ABBREV_TAC `c2 = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) G (SOME(e2,s2))` THEN
  ABBREV_TAC `d2 = ec_velu_py(f:A ring,a1,a2,a3,a4,a6) G (SOME(e2,s2))` THEN
  ABBREV_TAC `c3 = ec_velu_px(f:A ring,a1,a2,a3,a4,a6) G (SOME(e3,s3))` THEN
  ABBREV_TAC `d3 = ec_velu_py(f:A ring,a1,a2,a3,a4,a6) G (SOME(e3,s3))` THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `e1:A`; `s1:A`; `e2:A`; `s2:A`; `e3:A`; `s3:A`]
    VLB_DISC_THREE_TORSION) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `b4:A`; `b6:A`;
                 `c1:A`; `d1:A`; `c2:A`; `d2:A`; `c3:A`; `d3:A`]
    VLB_DISC_THREE_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(e1:A) IN ring_carrier f /\ (s1:A) IN ring_carrier f /\
    (e2:A) IN ring_carrier f /\ (s2:A) IN ring_carrier f /\
    (e3:A) IN ring_carrier f /\ (s3:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(f,a1,a2,a3,a4,a6) (SOME(e1:A,s1:A))`;
      `ec_curve(f,a1,a2,a3,a4,a6) (SOME(e2:A,s2:A))`;
      `ec_curve(f,a1,a2,a3,a4,a6) (SOME(e3:A,s3:A))`] THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:A#A. p IN S ==> ec_curve(f,a1,a2,a3,a4,a6) (SOME(FST p,SND p)) /\
                      FST p IN ring_carrier f`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN REWRITE_TAC[PAIR] THEN
    SUBGOAL_THEN `ec_curve(f,a1,a2,a3,a4,a6) (SOME(p:A#A))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `G:(A#A)option->bool`] VIN_GROUP) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `SOME(p:A#A)`] VIN_COORDS) THEN
      ASM_REWRITE_TAC[option_DISTINCT; ec_coords] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product f S (ec_velu_uq(f:A ring,a1,a2,a3,a4,a6)) =
    ring_mul f (ring_pow f (ring_of_num f 4) n)
      (ring_mul f (ring_product f S (\p. ring_sub f (FST p) e1))
        (ring_mul f (ring_product f S (\p. ring_sub f (FST p) e2))
                    (ring_product f S (\p. ring_sub f (FST p) e3))))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_product f S
        (\p:A#A. ring_mul f (ring_of_num f 4)
                  (ring_mul f (ring_sub f (FST p) e1)
                    (ring_mul f (ring_sub f (FST p) e2)
                                (ring_sub f (FST p) e3))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN
      BETA_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `ec_velu_uq(f:A ring,a1,a2,a3,a4,a6)`))
            (concl th) && is_forall(concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`f:A ring`; `S:A#A->bool`; `FST:A#A->A`; `ring_of_num f 4:A`;
      `e1:A`; `e2:A`; `e3:A`] VLB_PROD_CUBIC) THEN
    ASM_SIMP_TAC[RING_OF_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VLB_FINAL_ODD THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(c1:A) IN ring_carrier f /\ (d1:A) IN ring_carrier f /\
    (c2:A) IN ring_carrier f /\ (d2:A) IN ring_carrier f /\
    (c3:A) IN ring_carrier f /\ (d3:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ec_curve(f,a1,a2,a3,b4,b6) (SOME(c1:A,d1:A))`;
      `ec_curve(f,a1,a2,a3,b4,b6) (SOME(c2:A,d2:A))`;
      `ec_curve(f,a1,a2,a3,b4,b6) (SOME(c3:A,d3:A))`] THEN
    REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_vgx; RING_PRODUCT] THEN REPEAT CONJ_TAC THEN
  RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* VLB part 6: transfer to any field. A monomorphism h of fields carries the *)
(* summing set of q to that of ec_map h q (VLB_SUMMING_MAP) and commutes     *)
(* with the discriminant of the quotient and the product of the u_Q          *)
(* (VLB_QUOTIENT_MAP); with h an algebraic closure the formula over the      *)
(* closure (VLB_DISC_ALGCLOSED) gives EC_VELU_QUOTIENT_DISC.                 *)
(* ------------------------------------------------------------------------- *)

let VLB_VELU_Q_MAP = prove
 (`!f l (h:A->B) a1 a2 a3 a4 a6 x y.
        ring_homomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_velu_tq(l,h a1,h a2,h a3,h a4,h a6) (h x,h y) =
            h(ec_velu_tq(f,a1,a2,a3,a4,a6) (x,y)) /\
            ec_velu_uq(l,h a1,h a2,h a3,h a4,h a6) (h x,h y) =
            h(ec_velu_uq(f,a1,a2,a3,a4,a6) (x,y)) /\
            ec_velu_wq(l,h a1,h a2,h a3,h a4,h a6) (h x,h y) =
            h(ec_velu_wq(f,a1,a2,a3,a4,a6) (x,y)) /\
            ec_b2(l,h a1,h a2,h a3,h a4,h a6) =
            h(ec_b2(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_velu_tq; ec_velu_uq; ec_velu_wq; ec_vgx; ec_vgy; ec_b2] THEN
  REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(fun th -> W(fun (asl,w) ->
    MP_TAC(RING_HOMOMORPHISM_IMAGE_RULE th (rand(lhs w))))) THEN
  ASM_REWRITE_TAC[]);;

let VLB_VELU_Q_MAP2 = prove
 (`!f l (h:A->B) a1 a2 a3 a4 a6 p.
        ring_homomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        FST p IN ring_carrier f /\ SND p IN ring_carrier f
        ==> ec_velu_tq(l,h a1,h a2,h a3,h a4,h a6) (h(FST p),h(SND p)) =
            h(ec_velu_tq(f,a1,a2,a3,a4,a6) p) /\
            ec_velu_uq(l,h a1,h a2,h a3,h a4,h a6) (h(FST p),h(SND p)) =
            h(ec_velu_uq(f,a1,a2,a3,a4,a6) p) /\
            ec_velu_wq(l,h a1,h a2,h a3,h a4,h a6) (h(FST p),h(SND p)) =
            h(ec_velu_wq(f,a1,a2,a3,a4,a6) p) /\
            ec_velu_tq(f,a1,a2,a3,a4,a6) p IN ring_carrier f /\
            ec_velu_uq(f,a1,a2,a3,a4,a6) p IN ring_carrier f /\
            ec_velu_wq(f,a1,a2,a3,a4,a6) p IN ring_carrier f`,
  REPLICATE_TAC 8 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[FST; SND] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x:A`; `y:A`] VLB_VELU_Q_MAP) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ec_velu_tq; ec_velu_wq; ec_velu_uq; ec_vgx; ec_vgy] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let VLB_SUM_MAP = prove
 (`!f l (h:A->B) (S:K->bool) g g'.
        ring_homomorphism(f,l) h /\ FINITE S /\
        (!p. p IN S ==> g p IN ring_carrier f /\ g' p = h(g p))
        ==> ring_sum l S g' = h(ring_sum f S g) /\
            ring_product l S g' = h(ring_product f S g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(ISPECL [`g:K->A`; `S:K->bool`]
      (MATCH_MP RING_HOMOMORPHISM_SUM th)) THEN
    MP_TAC(ISPECL [`g:K->A`; `S:K->bool`]
      (MATCH_MP RING_HOMOMORPHISM_PRODUCT th))) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ; MATCH_MP_TAC RING_PRODUCT_EQ] THEN
  ASM_SIMP_TAC[o_THM]);;

let VLB_DISC_FORM = prove
 (`!f l (h:A->B) a1 a2 a3 a4 a6 b s1 s2.
        ring_homomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b IN ring_carrier f /\ s1 IN ring_carrier f /\ s2 IN ring_carrier f
        ==> ec_disc(l,h a1,h a2,h a3,
                    ring_sub l (h a4) (ring_mul l (ring_of_num l 5) (h s1)),
                    ring_sub l (ring_sub l (h a6) (ring_mul l (h b) (h s1)))
                               (ring_mul l (ring_of_num l 7) (h s2))) =
            h(ec_disc(f,a1,a2,a3,
                    ring_sub f a4 (ring_mul f (ring_of_num f 5) s1),
                    ring_sub f (ring_sub f a6 (ring_mul f b s1))
                               (ring_mul f (ring_of_num f 7) s2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l ((h:A->B) a4) (ring_mul l (ring_of_num l 5) (h s1)) =
    h(ring_sub f a4 (ring_mul f (ring_of_num f 5) s1)) /\
    ring_sub l (ring_sub l (h a6) (ring_mul l (h b) (h s1)))
               (ring_mul l (ring_of_num l 7) (h s2)) =
    h(ring_sub f (ring_sub f a6 (ring_mul f b s1))
                 (ring_mul f (ring_of_num f 7) s2))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []);
    MATCH_MP_TAC EC_DISC_MAP THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN RING_CARRIER_TAC]);;

let VLB_QUOTIENT_MAP = prove
 (`!f l (h:A->B) a1 a2 a3 a4 a6 S.
        ring_monomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ FINITE S /\
        (!p. p IN S ==> FST p IN ring_carrier f /\ SND p IN ring_carrier f)
        ==> ec_disc(ec_velu_quotient(l,h a1,h a2,h a3,h a4,h a6)
                      (IMAGE (\p. h(FST p),h(SND p)) S)) =
            h(ec_disc(ec_velu_quotient(f,a1,a2,a3,a4,a6) S)) /\
            ring_product l (IMAGE (\p. h(FST p),h(SND p)) S)
              (ec_velu_uq(l,h a1,h a2,h a3,h a4,h a6)) =
            h(ring_product f S (ec_velu_uq(f,a1,a2,a3,a4,a6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!p p'. p IN S /\ p' IN S /\
           (\p. (h:A->B)(FST p),h(SND p)) p = (\p. h(FST p),h(SND p)) p'
           ==> p = p'`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `x':A`; `y':A`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `(x:A,y:A)` o check (is_forall o concl)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `(x':A,y':A)` o check (is_forall o concl)) THEN
    REWRITE_TAC[FST; SND] THEN ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism])
    THEN DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:B#B->B.
      ring_sum l (IMAGE (\p. (h:A->B)(FST p),h(SND p)) S) g =
      ring_sum l S (\p. g(h(FST p),h(SND p))) /\
      ring_product l (IMAGE (\p. (h:A->B)(FST p),h(SND p)) S) g =
      ring_product l S (\p. g(h(FST p),h(SND p)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd);
      W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd)]
    THEN ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. (p:A#A) IN S
        ==> ec_velu_tq(f,a1,a2,a3,a4,a6) p IN ring_carrier f /\
            ec_velu_uq(f,a1,a2,a3,a4,a6) p IN ring_carrier f /\
            ec_velu_wq(f,a1,a2,a3,a4,a6) p IN ring_carrier f`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A#A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p:A#A`] VLB_VELU_Q_MAP2) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `S:A#A->bool`;
                 `ec_velu_tq(f:A ring,a1,a2,a3,a4,a6)`;
                 `\p. ec_velu_tq(l,h a1,h a2,h a3,h a4,h a6)
                        ((h:A->B)(FST p),h(SND p))`] VLB_SUM_MAP) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `S:A#A->bool`;
                 `ec_velu_wq(f:A ring,a1,a2,a3,a4,a6)`;
                 `\p. ec_velu_wq(l,h a1,h a2,h a3,h a4,h a6)
                        ((h:A->B)(FST p),h(SND p))`] VLB_SUM_MAP) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `S:A#A->bool`;
                 `ec_velu_uq(f:A ring,a1,a2,a3,a4,a6)`;
                 `\p. ec_velu_uq(l,h a1,h a2,h a3,h a4,h a6)
                        ((h:A->B)(FST p),h(SND p))`] VLB_SUM_MAP) THEN
  ASM_SIMP_TAC[VLB_VELU_Q_MAP2] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[ec_velu_quotient] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `ring_0 f:A`; `ring_0 f:A`]
    VLB_VELU_Q_MAP) THEN
  ASM_SIMP_TAC[RING_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VLB_DISC_FORM THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_SUM] THEN REWRITE_TAC[ec_b2] THEN RING_CARRIER_TAC);;

let VLB_SUMMING_MAP = prove
 (`!f l (h:A->B) a1 a2 a3 a4 a6 q n.
        field f /\ field l /\ ring_monomorphism(f,l) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1
        ==> h a1 IN ring_carrier l /\ h a2 IN ring_carrier l /\
            h a3 IN ring_carrier l /\ h a4 IN ring_carrier l /\
            h a6 IN ring_carrier l /\
            ~(ec_disc(l,h a1,h a2,h a3,h a4,h a6) = ring_0 l) /\
            ec_map h q IN
            group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6)) /\
            group_element_order (ec_group(l,h a1,h a2,h a3,h a4,h a6))
              (ec_map h q) = 2 * n + 1 /\
            ec_summing_set(l,h a1,h a2,h a3,h a4,h a6) (ec_map h q) n =
            IMAGE (\p. h(FST p),h(SND p))
                  (ec_summing_set(f,a1,a2,a3,a4,a6) q n)`,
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
  SUBGOAL_THEN `~(ec_disc(l,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_monomorphism(ec_group(f,a1,a2,a3,a4,a6),
                       ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6))
                      (ec_map h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VME_EC_GROUP] THEN REWRITE_TAC[IN] THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
                option_DISTINCT; option_INJ; PAIR_EQ] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_monomorphism])
    THEN REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `q:(A#A)option` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`ec_map (h:A->B)`; `ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_group(l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                   `q:(A#A)option`] GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_monomorphism]) THEN
  REWRITE_TAC[ec_summing_set; GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:num. x IN s ==> (f:num->B#B) x = g x)
    ==> IMAGE f s = IMAGE g s`) THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:(A#A)option`; `k:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_EC_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  SPEC_TAC(`group_pow (ec_group(f:A ring,a1,a2,a3,a4,a6)) q k`,
           `p:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_coords;
              option_DISTINCT]);;

let VLB_DISC_ALGCLOSED = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1
        ==> ring_mul f
              (ec_disc(ec_velu_quotient(f,a1,a2,a3,a4,a6)
                         (ec_summing_set(f,a1,a2,a3,a4,a6) q n)))
              (ring_pow f
                 (ring_product f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
                    (ec_velu_uq(f,a1,a2,a3,a4,a6)))
                 4) =
            ring_pow f (ec_disc(f,a1,a2,a3,a4,a6)) (2 * n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL VLB_CASE_SS) THEN MP_TAC(SPEC_ALL VLB_CASE_ORD) THEN
  MP_TAC(SPEC_ALL VLB_CASE_ODD) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC TAUT);;

let EC_VELU_QUOTIENT_DISC = prove
 (`!f a1 a2 a3 a4 a6:A q n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        q IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(f,a1,a2,a3,a4,a6)) q = 2 * n + 1
        ==> ring_mul f
              (ec_disc(ec_velu_quotient(f,a1,a2,a3,a4,a6)
                         (ec_summing_set(f,a1,a2,a3,a4,a6) q n)))
              (ring_pow f
                 (ring_product f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
                    (ec_velu_uq(f,a1,a2,a3,a4,a6)))
                 4) =
            ring_pow f (ec_disc(f,a1,a2,a3,a4,a6)) (2 * n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `q:(A#A)option`; `n:num`] VLA_SUMMING_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (ec_velu_tq(f,a1,a2,a3,a4,a6)) IN ring_carrier f /\
    ring_sum f (ec_summing_set(f,a1,a2,a3,a4,a6) q n)
      (ec_velu_wq(f,a1,a2,a3,a4,a6)) IN ring_carrier f /\
    ring_product f (ec_summing_set(f:A ring,a1,a2,a3,a4,a6) q n)
      (ec_velu_uq(f,a1,a2,a3,a4,a6)) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_SUM; RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(ec_velu_quotient(f,a1,a2,a3,a4,a6)
              (ec_summing_set(f,a1,a2,a3,a4,a6) q n)) IN ring_carrier f /\
    ec_disc(f:A ring,a1,a2,a3,a4,a6) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_velu_quotient; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(A#num) ring`
   (X_CHOOSE_THEN `h:A->A#num` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(LABEL_TAC "hom" o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
  THEN
  MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `q:(A#A)option`; `n:num`]
    VLB_SUMMING_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`;
                 `ec_summing_set(f:A ring,a1,a2,a3,a4,a6) q n`]
    VLB_QUOTIENT_MAP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:(A#num) ring`; `(h:A->A#num) a1`; `(h:A->A#num) a2`;
                 `(h:A->A#num) a3`; `(h:A->A#num) a4`; `(h:A->A#num) a6`;
                 `ec_map (h:A->A#num) q`; `n:num`] VLB_DISC_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:(A#num) ring`; `h:A->A#num`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] EC_DISC_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  USE_THEN "hom" (fun th ->
    ASM_SIMP_TAC[RING_MUL; RING_POW; MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_POW th]));;

(* ------------------------------------------------------------------------- *)
(* A Galois action trivial on E[p]/N.                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Abstract group lemmas.                                                    *)
(* ------------------------------------------------------------------------- *)

(* If x is outside a subgroup s and x^p = 1 with p prime, no power x^j with  *)
(* 0 < j < p lies in s.                                                      *)

let VLC_POW_IN_SUBGROUP = prove
 (`!G s (x:A) p j.
        s subgroup_of G /\ x IN group_carrier G /\ ~(x IN s) /\ prime p /\
        group_pow G x p = group_id G /\ j < p /\ group_pow G x j IN s
        ==> j = 0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `j:num`] CONG_UNIQUE_INVERSE_PRIME) THEN
  ASM_REWRITE_TAC[LT_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` MP_TAC o EXISTENCE) THEN
  REWRITE_TAC[CONG] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_pow G (group_pow G (x:A) j) u = x` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_POW] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `p:num`; `j * u:num`] FRC_POW_MOD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `2 <= p ==> 1 < (p:num)`; GROUP_POW_1];
    ASM_MESON_TAC[IN_SUBGROUP_POW]]);;

(* Group identities used below.                                              *)

let VLC_GROUP_EQ_DIV = prove
 (`!G a b c (d:A).
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G
        ==> (group_mul G a b = group_mul G c d <=>
             group_mul G b (group_inv G d) = group_mul G (group_inv G a) c)`,
  GROUP_TAC);;

(* A nonzero R in s and Q0 outside s, both killed by p, form a basis of the *)
(* p-torsion t when CARD t = p^2: independence from s, spanning by counting. *)

let VLC_BASIS_ABSTRACT = prove
 (`!G s t (R:A) Q0 p.
        abelian_group G /\ prime p /\ s subgroup_of G /\
        (!x. x IN t <=>
             x IN group_carrier G /\ group_pow G x p = group_id G) /\
        FINITE t /\ CARD t = p EXP 2 /\
        R IN s /\ R IN t /\ ~(R = group_id G) /\ Q0 IN t /\ ~(Q0 IN s)
        ==> !x. x IN t
                ==> ?!c. FST c < p /\ SND c < p /\
                         x = group_mul G (group_pow G R (FST c))
                                         (group_pow G Q0 (SND c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(R:A) IN group_carrier G /\ group_pow G R p = group_id G /\
    (Q0:A) IN group_carrier G /\ group_pow G Q0 p = group_id G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j j'. j' <= j /\ j < p /\
           group_mul G (group_pow G (Q0:A) j) (group_inv G (group_pow G Q0 j'))
           IN s
           ==> j = j'`
  (LABEL_TAC "half") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->bool`; `Q0:A`; `p:num`; `j - j':num`]
      VLC_POW_IN_SUBGROUP) THEN
    ASM_SIMP_TAC[GROUP_POW_SUB; group_div] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j i' j'. i < p /\ j < p /\ i' < p /\ j' < p /\
                group_mul G (group_pow G (R:A) i) (group_pow G Q0 j) =
                group_mul G (group_pow G R i') (group_pow G Q0 j')
                ==> i = i' /\ j = j'`
  (LABEL_TAC "inj") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `j:num = j'` SUBST_ALL_TAC THENL
     [DISJ_CASES_TAC(ARITH_RULE `j':num <= j \/ j <= j'`) THENL
       [USE_THEN "half" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `group_pow G (R:A) i`;
                       `group_pow G (Q0:A) j`; `group_pow G (R:A) i'`;
                       `group_pow G (Q0:A) j'`] VLC_GROUP_EQ_DIV);
        CONV_TAC SYM_CONV THEN
        USE_THEN "half" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `group_pow G (R:A) i'`;
                       `group_pow G (Q0:A) j'`; `group_pow G (R:A) i`;
                       `group_pow G (Q0:A) j`] VLC_GROUP_EQ_DIV)] THEN
      ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; IN_SUBGROUP_POW];
      REWRITE_TAC[] THEN
      UNDISCH_TAC
       `group_mul G (group_pow G (R:A) i) (group_pow G Q0 j') =
        group_mul G (group_pow G R i') (group_pow G Q0 j')` THEN
      ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_POW; GROUP_POW_EQ] THEN
      MP_TAC(ISPECL [`G:A group`; `R:A`; `p:num`]
        GROUP_ELEMENT_ORDER_UNIQUE_PRIME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_MESON_TAC[CONG_IMP_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\c. group_mul G (group_pow G (R:A) (FST c))
                           (group_pow G Q0 (SND c)))
          ({i | i < p} CROSS {j | j < p}) = t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN DISCH_TAC THEN
      REMOVE_THEN "inj" (K ALL_TAC) THEN REMOVE_THEN "half" (K ALL_TAC) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; ABELIAN_GROUP_MUL_POW] THEN
      ASM_SIMP_TAC[GROUP_POW_TORSION_MULTIPLE; GROUP_MUL_LID; GROUP_ID];
      W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
      ANTS_TAC THENL
       [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
        REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; EXP_2]];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; FORALL_PAIR_THM; EXISTS_PAIR_THM] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(x:A) IN t` THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MESON_TAC[];
    REWRITE_TAC[PAIR_EQ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates in an adapted basis, a fixed point of a map                   *)
(* trivial on t/s, and 2x2 arithmetic over Z/p.                              *)
(* ------------------------------------------------------------------------- *)

let VLC_GROUP_DIV_EQ = prove
 (`!G a b x (y:A).
        a IN group_carrier G /\ b IN group_carrier G /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> (group_mul G a (group_inv G x) = group_mul G b (group_inv G y) <=>
             group_mul G (group_inv G b) a = group_mul G (group_inv G y) x)`,
  GROUP_TAC);;

let VLC_GROUP_SHIFT1 = prove
 (`!G (x:A) y z.
        x IN group_carrier G /\ y IN group_carrier G /\ z IN group_carrier G
        ==> y = group_mul G (group_inv G x)
                  (group_mul G (group_mul G (group_mul G x y) (group_inv G z))
                     z)`,
  GROUP_TAC);;

let VLC_GROUP_SHIFT2 = prove
 (`!G (x:A) y z.
        x IN group_carrier G /\ y IN group_carrier G /\ z IN group_carrier G
        ==> group_mul G y (group_inv G z) =
            group_mul G (group_inv G x)
                        (group_mul G (group_mul G x y) (group_inv G z))`,
  GROUP_TAC);;

(* In a basis (R,Q0) with R in s and Q0 outside s, a map fr with             *)
(* fr(x) - x in s for x = R, Q0 has coordinates fr R = (a,0), fr Q0 = (b,1). *)

let VLC_ADAPTED_COORDS = prove
 (`!G s (R:A) Q0 p (fr:A->A) a b c d.
        s subgroup_of G /\ prime p /\ R IN s /\
        Q0 IN group_carrier G /\ group_pow G Q0 p = group_id G /\
        ~(Q0 IN s) /\ c < p /\ d < p /\
        fr R = group_mul G (group_pow G R a) (group_pow G Q0 c) /\
        fr Q0 = group_mul G (group_pow G R b) (group_pow G Q0 d) /\
        group_mul G (fr R) (group_inv G R) IN s /\
        group_mul G (fr Q0) (group_inv G Q0) IN s
        ==> c = 0 /\ d = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(R:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VLC_POW_IN_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `s:A->bool`; `Q0:A`; `p:num`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_pow G (Q0:A) c =
      group_mul G (group_inv G (group_pow G R a))
        (group_mul G (group_mul G ((fr:A->A) R) (group_inv G R)) R)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC VLC_GROUP_SHIFT1 THEN ASM_SIMP_TAC[GROUP_POW];
      ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; IN_SUBGROUP_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (group_pow G (Q0:A) d) (group_inv G Q0) IN s`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul G (group_pow G (Q0:A) d) (group_inv G Q0) =
      group_mul G (group_inv G (group_pow G R b))
        (group_mul G ((fr:A->A) Q0) (group_inv G Q0))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC VLC_GROUP_SHIFT2 THEN ASM_SIMP_TAC[GROUP_POW];
      ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV; IN_SUBGROUP_POW]];
    ALL_TAC] THEN
  ASM_CASES_TAC `d:num = 0` THENL
   [UNDISCH_TAC `group_mul G (group_pow G (Q0:A) d) (group_inv G Q0) IN s` THEN
    ASM_SIMP_TAC[GROUP_POW_0; GROUP_MUL_LID; GROUP_INV] THEN
    ASM_MESON_TAC[IN_SUBGROUP_INV; GROUP_INV_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->bool`; `Q0:A`; `p:num`; `(d:num) - 1`]
    VLC_POW_IN_SUBGROUP) THEN
  ASM_SIMP_TAC[GROUP_POW_SUB; LE_1; group_div; GROUP_POW_1] THEN
  ASM_ARITH_TAC);;

(* A homomorphism fr of a finite subgroup t with fr(x) x^-1 in s for all x  *)
(* in t, where s does not contain t, fixes a nontrivial element of t.       *)

let VLC_FIXED_POINT = prove
 (`!G s t (fr:A->A) e.
        t subgroup_of G /\ FINITE t /\ group_homomorphism(G,G) fr /\
        (!x. x IN t ==> fr x IN t) /\
        (!x. x IN t ==> group_mul G (fr x) (group_inv G x) IN s) /\
        e IN t /\ ~(e IN s)
        ==> ?z. z IN t /\ ~(z = group_id G) /\ fr z = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN t ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`t:A->bool`; `\x:A. group_mul G (fr x) (group_inv G x)`]
    SURJECTIVE_IFF_INJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~p /\ (~q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `e:A` THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  SUBGOAL_THEN
   `(x:A) IN group_carrier G /\ y IN group_carrier G /\
    (fr:A->A) x IN group_carrier G /\ fr y IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `group_mul G (group_inv G y) (x:A)` THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV];
    ASM_SIMP_TAC[GROUP_RULE
     `group_mul G (group_inv G y) x = group_id G <=> (x:A) = y`];
    ASM_SIMP_TAC[GROUP_INV] THEN
    UNDISCH_TAC
     `group_mul G ((fr:A->A) x) (group_inv G x) =
      group_mul G (fr y) (group_inv G y)` THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC VLC_GROUP_DIV_EQ THEN ASM_REWRITE_TAC[]]);;

(* The determinant of an upper triangular matrix with 1 in the corner.     *)

let VLC_DET_MAT2_UPPER = prove
 (`!p a b. 1 < p /\ a < p /\ b < p
           ==> ring_matrix_det (integer_mod_ring p)
                 (ring_mat2 (&a) (&b) (&0) (&1)) = &a`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_DET_MAT2 o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT;
                INT_OF_NUM_EQ] THEN
    ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_SUB_REM; INT_MUL_RID; INT_MUL_RZERO; INT_SUB_RZERO] THEN
  ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]);;

(* A nonzero fixed vector (x,y) of a 2x2 matrix over Z/p: det - tr + 1 = 0. *)

let VLC_INT_EIGEN_RULE = prove
 (`!a b c d w z t u n:int.
        (a + d == t) (mod n) /\ (a * d - b * c == u) (mod n) /\
        (a * w + b * z == w) (mod n) /\ (c * w + d * z == z) (mod n)
        ==> n divides ((u + &1 - t) * w) /\ n divides ((u + &1 - t) * z)`,
  INTEGER_TAC);;

let VLC_FIXED_VECTOR_DIVIDES = prove
 (`!p a b c d x y t u.
        prime p /\ a < p /\ b < p /\ c < p /\ d < p /\
        x < p /\ y < p /\ ~(x = 0 /\ y = 0) /\
        (a * x + b * y) MOD p = x /\ (c * x + d * y) MOD p = y /\
        ring_matrix_trace (integer_mod_ring p)
          (ring_mat2 (&a) (&b) (&c) (&d)) = t rem &p /\
        ring_matrix_det (integer_mod_ring p)
          (ring_mat2 (&a) (&b) (&c) (&d)) = u rem &p
        ==> &p divides (u + &1 - t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z < p ==> (&z:int) IN ring_carrier(integer_mod_ring p)`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_POS; INT_OF_NUM_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&a + &d == t:int) (mod &p) /\ (&a * &d - &b * &c == u:int) (mod &p)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`ring_matrix_trace (integer_mod_ring p)
        (ring_mat2 (&a) (&b) (&c) (&d)) = t rem &p`;
      `ring_matrix_det (integer_mod_ring p)
        (ring_mat2 (&a) (&b) (&c) (&d)) = u rem &p`] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2] THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN REWRITE_TAC[INT_SUB_REM] THEN
    REWRITE_TAC[INT_REM_EQ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&a * &x + &b * &y == &x:int) (mod &p) /\
    (&c * &x + &d * &y == &y:int) (mod &p)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; GSYM num_congruent; CONG] THEN
    ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&a:int`; `&b:int`; `&c:int`; `&d:int`; `&x:int`; `&y:int`;
                `t:int`; `u:int`; `&p:int`] VLC_INT_EIGEN_RULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:num) divides x /\ p divides y)` MP_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `x:num`] DIVIDES_LE) THEN
    MP_TAC(SPECL [`p:num`; `y:num`] DIVIDES_LE) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REWRITE_TAC[num_divides; DE_MORGAN_THM]] THEN
  MP_TAC(SPEC `&p:int` INT_PRIME_DIVPROD) THEN ASM_REWRITE_TAC[INT_PRIME] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Galois action on s in a basis adapted to s, over any                  *)
(* algebraically closed field with p prime to the characteristic.            *)
(* ------------------------------------------------------------------------- *)

(* If ec_map g preserves E[p] and is trivial on E[p]/s for a proper          *)
(* subgroup s of E[p], and D is the determinant of its matrix in every       *)
(* basis of E[p], then g acts on s as multiplication by D.                   *)

let VLC_DET_ACTION_CORE = prove
 (`!(k:A ring) b1 b2 b3 b4 b6 p s (g:A->A) D R.
        algebraically_closed_field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        ~(ring_char k divides p) /\ prime p /\
        s subgroup_of ec_group(k,b1,b2,b3,b4,b6) /\
        s SUBSET ec_tors (k,b1,b2,b3,b4,b6) p /\
        ~(s = ec_tors (k,b1,b2,b3,b4,b6) p) /\
        group_homomorphism (ec_group(k,b1,b2,b3,b4,b6),
                            ec_group(k,b1,b2,b3,b4,b6)) (ec_map g) /\
        (!R. R IN ec_tors (k,b1,b2,b3,b4,b6) p
             ==> ec_map g R IN ec_tors (k,b1,b2,b3,b4,b6) p) /\
        (!R. R IN ec_tors (k,b1,b2,b3,b4,b6) p
             ==> ec_add (k,b1,b2,b3,b4,b6) (ec_map g R)
                   (ec_neg (k,b1,b2,b3,b4,b6) R) IN s) /\
        (!P Q. ec_torsion_basis (k,b1,b2,b3,b4,b6) p (P,Q)
               ==> ring_matrix_det (integer_mod_ring p)
                     (ec_galois_rep (k,b1,b2,b3,b4,b6) p (P,Q) g) = D) /\
        R IN s
        ==> ec_map g R =
            group_pow (ec_group(k,b1,b2,b3,b4,b6)) R (num_of_int D)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 15 DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "det") THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `group_id(ec_group(k:A ring,b1,b2,b3,b4,b6)) = NONE /\
    (!R. R IN ec_tors (k,b1,b2,b3,b4,b6) p
         ==> group_mul (ec_group(k,b1,b2,b3,b4,b6)) (ec_map (g:A->A) R)
               (group_inv (ec_group(k,b1,b2,b3,b4,b6)) R) IN s)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_GROUP_CURVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `R:(A#A)option = NONE` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[ec_map] THEN
    UNDISCH_TAC `group_id(ec_group(k:A ring,b1,b2,b3,b4,b6)) = NONE` THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th; GROUP_POW_ID]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Q0. Q0 IN ec_tors (k:A ring,b1,b2,b3,b4,b6) p /\ ~(Q0 IN s)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`s SUBSET ec_tors (k:A ring,b1,b2,b3,b4,b6) p`;
      `~(s = ec_tors (k:A ring,b1,b2,b3,b4,b6) p)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(R:(A#A)option) IN ec_tors (k,b1,b2,b3,b4,b6) p`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(R:(A#A)option) IN s` THEN
    UNDISCH_TAC `s SUBSET ec_tors (k:A ring,b1,b2,b3,b4,b6) p` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ec_torsion_basis (k:A ring,b1,b2,b3,b4,b6) p (R,Q0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_torsion_basis] THEN
    MATCH_MP_TAC VLC_BASIS_ABSTRACT THEN
    EXISTS_TAC `s:(A#A)option->bool` THEN
    ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_TORS_GROUP_POW; IN_ELIM_THM];
    ALL_TAC] THEN
  REMOVE_THEN "det" (MP_TAC o SPECL [`R:(A#A)option`; `Q0:(A#A)option`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ec_map (g:A->A) R IN ec_tors (k,b1,b2,b3,b4,b6) p /\
    ec_map g Q0 IN ec_tors (k,b1,b2,b3,b4,b6) p`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ec_galois_rep] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `R:(A#A)option`; `Q0:(A#A)option`; `ec_map (g:A->A) R`]
    EC_TORSION_COORDS) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `R:(A#A)option`; `Q0:(A#A)option`; `ec_map (g:A->A) Q0`]
    EC_TORSION_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ec_torsion_coords (k:A ring,b1,b2,b3,b4,b6) p (R,Q0)
              (ec_map (g:A->A) Q0)`,`v:num#num`) THEN
  SPEC_TAC(`ec_torsion_coords (k:A ring,b1,b2,b3,b4,b6) p (R,Q0)
              (ec_map (g:A->A) R)`,`u:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `c:num`; `b:num`; `d:num`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,b1,b2,b3,b4,b6)`; `s:(A#A)option->bool`;
                 `R:(A#A)option`; `Q0:(A#A)option`; `p:num`;
                 `ec_map(g:A->A)`; `a:num`; `b:num`; `c:num`; `d:num`]
    VLC_ADAPTED_COORDS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(Q0:(A#A)option) IN ec_tors (k,b1,b2,b3,b4,b6) p` THEN
    ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM] THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> is_eq(concl th) &&
                 rator(lhs(concl th)) = `ec_map (g:A->A)`))) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC)] THEN
  MP_TAC(SPECL [`p:num`; `a:num`; `b:num`] VLC_DET_MAT2_UPPER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; GROUP_POW_0] THEN
  FIND_ASSUM (fun th -> REWRITE_TAC[SYM th])
    `group_id(ec_group(k:A ring,b1,b2,b3,b4,b6)) = NONE` THEN
  MATCH_MP_TAC GROUP_MUL_RID THEN MATCH_MP_TAC GROUP_POW THEN
  UNDISCH_TAC `(R:(A#A)option) IN ec_tors (k,b1,b2,b3,b4,b6) p` THEN
  ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* A map trivial on E[p]/s has eigenvalue 1 on E[p].                         *)
(* ------------------------------------------------------------------------- *)

(* The arithmetic for a nonzero fixed vector, in the shape produced by the  *)
(* coordinates of ecgalrep.ml.                                              *)

let VLC_FROB_ARITH = prove
 (`!G (P:A) Q R p t u.
        prime p /\ ~(R = group_id G)
        ==> !x y a c b d.
              ring_matrix_det (integer_mod_ring p)
                (ring_mat2 (&a) (&b) (&c) (&d)) = u rem &p
              ==> ring_matrix_trace (integer_mod_ring p)
                    (ring_mat2 (&a) (&b) (&c) (&d)) = t rem &p
              ==> x = (a * x + b * y) MOD p /\ y = (c * x + d * y) MOD p
              ==> x < p /\ y < p /\
                  R = group_mul G (group_pow G P x) (group_pow G Q y)
              ==> b < p /\ d < p
              ==> a < p /\ c < p
              ==> &p divides (u + &1 - t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC VLC_FIXED_VECTOR_DIVIDES THEN
  MAP_EVERY EXISTS_TAC
   [`a:num`; `b:num`; `c:num`; `d:num`; `x:num`; `y:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(FIRST_ASSUM(ACCEPT_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  UNDISCH_TAC `~(R:A = group_id G)` THEN
  FIRST_X_ASSUM(SUBST1_TAC o check
   (fun th -> is_eq(concl th) && lhs(concl th) = `R:A`)) THEN
  REWRITE_TAC[GROUP_POW_0] THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ID]);;

(* If ec_map g preserves E[p] and is trivial on E[p]/s, where s does not   *)
(* contain E[p], then g fixes a nonzero point of E[p], and the trace t and  *)
(* determinant u of its matrix satisfy p | u + 1 - t.                       *)

let VLC_FROBENIUS_CORE = prove
 (`!(k:A ring) b1 b2 b3 b4 b6 p s (g:A->A) P Q e t u.
        algebraically_closed_field k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        ~(ring_char k divides p) /\ prime p /\
        s subgroup_of ec_group(k,b1,b2,b3,b4,b6) /\
        ec_torsion_basis (k,b1,b2,b3,b4,b6) p (P,Q) /\
        group_homomorphism (ec_group(k,b1,b2,b3,b4,b6),
                            ec_group(k,b1,b2,b3,b4,b6)) (ec_map g) /\
        (!R. R IN ec_tors (k,b1,b2,b3,b4,b6) p
             ==> ec_map g R IN ec_tors (k,b1,b2,b3,b4,b6) p) /\
        (!R. R IN ec_tors (k,b1,b2,b3,b4,b6) p
             ==> ec_add (k,b1,b2,b3,b4,b6) (ec_map g R)
                   (ec_neg (k,b1,b2,b3,b4,b6) R) IN s) /\
        e IN ec_tors (k,b1,b2,b3,b4,b6) p /\ ~(e IN s) /\
        ring_matrix_trace (integer_mod_ring p)
          (ec_galois_rep (k,b1,b2,b3,b4,b6) p (P,Q) g) = t rem &p /\
        ring_matrix_det (integer_mod_ring p)
          (ec_galois_rep (k,b1,b2,b3,b4,b6) p (P,Q) g) = u rem &p
        ==> &p divides (u + &1 - t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `group_id(ec_group(k:A ring,b1,b2,b3,b4,b6)) = NONE /\
    (!R. R IN ec_tors (k,b1,b2,b3,b4,b6) p
         ==> group_mul (ec_group(k,b1,b2,b3,b4,b6)) (ec_map (g:A->A) R)
               (group_inv (ec_group(k,b1,b2,b3,b4,b6)) R) IN s)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_GROUP_CURVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM ec_tors] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ec_group(k:A ring,b1,b2,b3,b4,b6)`; `s:(A#A)option->bool`;
                 `ec_tors(k:A ring,b1,b2,b3,b4,b6) p`; `ec_map (g:A->A)`;
                 `e:(A#A)option`] VLC_FIXED_POINT) THEN
  ASM_SIMP_TAC[EC_TORS_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:(A#A)option` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`] GRC_BASIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_map (g:A->A) P IN ec_tors (k,b1,b2,b3,b4,b6) p /\
    ec_map g Q IN ec_tors (k,b1,b2,b3,b4,b6) p`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `ec_map (g:A->A) P`]
    GRC_COORDS_LT) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `ec_map (g:A->A) Q`]
    GRC_COORDS_LT) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `R:(A#A)option`]
    EC_TORSION_COORDS) THEN
  MP_TAC(ISPECL [`k:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `P:(A#A)option`;
                 `Q:(A#A)option`; `ec_map (g:A->A)`; `R:(A#A)option`]
    GRC_COORDS_MAP) THEN
  MAP_EVERY UNDISCH_TAC
   [`ring_matrix_trace (integer_mod_ring p)
      (ec_galois_rep (k:A ring,b1,b2,b3,b4,b6) p (P,Q) g) = t rem &p`;
    `ring_matrix_det (integer_mod_ring p)
      (ec_galois_rep (k:A ring,b1,b2,b3,b4,b6) p (P,Q) g) = u rem &p`] THEN
  ASM_REWRITE_TAC[ec_galois_rep] THEN
  SPEC_TAC(`ec_torsion_coords (k:A ring,b1,b2,b3,b4,b6) p (P,Q)
              (ec_map (g:A->A) Q)`,`cq:num#num`) THEN
  SPEC_TAC(`ec_torsion_coords (k:A ring,b1,b2,b3,b4,b6) p (P,Q)
              (ec_map (g:A->A) P)`,`cp:num#num`) THEN
  SPEC_TAC(`ec_torsion_coords (k:A ring,b1,b2,b3,b4,b6) p (P,Q) R`,
           `cr:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
  MATCH_MP_TAC VLC_FROB_ARITH THEN ASM_REWRITE_TAC[]);;

let EC_COFIXED_DET_ACTION = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p s P Q g R.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        s subgroup_of ec_group(k,h a1,h a2,h a3,h a4,h a6) /\
        s SUBSET ec_tors (k,h a1,h a2,h a3,h a4,h a6) p /\
        ~(s = ec_tors (k,h a1,h a2,h a3,h a4,h a6) p) /\
        g IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
        (!g' R'. g' IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                 R' IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) p
                 ==> ec_add (k,h a1,h a2,h a3,h a4,h a6) (ec_map g' R')
                       (ec_neg (k,h a1,h a2,h a3,h a4,h a6) R') IN s) /\
        R IN s
        ==> ec_map g R =
            group_pow (ec_group(k,h a1,h a2,h a3,h a4,h a6)) R
              (num_of_int
                (ring_matrix_det (integer_mod_ring p)
                  (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`; `g:A->A`]
    EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
   (ASSUME_TAC o SPEC `p:num`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                 `p:num`; `s:(A#A)option->bool`; `g:A->A`;
                 `ring_matrix_det (integer_mod_ring p)
                    (ec_galois_rep (k,(h:real->A) a1,h a2,h a3,h a4,h a6) p
                       (P,Q) g)`;
                 `R:(A#A)option`] VLC_DET_ACTION_CORE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  MAP_EVERY X_GEN_TAC [`P':(A#A)option`; `Q':(A#A)option`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `p:num`; `P':(A#A)option`;
                 `Q':(A#A)option`; `g:A->A`] EC_GALOIS_REP_DET_RATIONAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `g:A->A`] EC_GALOIS_REP_DET_RATIONAL) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ]);;

let EC_COFIXED_PRIME_DIVIDES_CARD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p l s e v m f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ prime l /\ ~(l = p) /\
        ~(&l divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        s subgroup_of ec_group(k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) /\
        valuation_lies_over k (v,m) l /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) l f /\
        (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p
             ==> ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6)
                   (ec_map f R)
                   (ec_neg (k,ring_of_int k A1,ring_of_int k A2,
                            ring_of_int k A3,ring_of_int k A4,
                            ring_of_int k A6) R) IN s) /\
        e IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) p /\
        ~(e IN s)
        ==> p divides CARD(ec_curve(integer_mod_ring l,A1 rem &l,A2 rem &l,
                                    A3 rem &l,A4 rem &l,A6 rem &l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k)
                                          I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) l
                      (f:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `f:A->A`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM)
   (ASSUME_TAC o SPEC `p:num`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `l:num`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_GALOIS_REP_FROBENIUS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`; `s:(A#A)option->bool`;
                 `f:A->A`; `P:(A#A)option`; `Q:(A#A)option`;
                 `e:(A#A)option`;
                 `&l + &1 -
                  &(CARD(ec_curve(integer_mod_ring l,A1 rem &l,A2 rem &l,
                                  A3 rem &l,A4 rem &l,A6 rem &l))):int`;
                 `&l:int`] VLC_FROBENIUS_CORE) THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  REWRITE_TAC[num_divides; INT_ARITH `!x y:int. x + &1 - (x + &1 - y) = y`]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_veluq_iface;;
type_invention_error := ellport_veluq_tie;;
