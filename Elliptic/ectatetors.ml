(* ========================================================================= *)
(* The p-torsion of the Tate curve E_q0: with zeta a primitive p-th root of  *)
(* unity in O and Q in J with Q^p = q0, TP(w) = P(w, q0/w) and ZQ i j =      *)
(* zeta^i Q^j,                                                               *)
(*                                                                           *)
(*   the points TP(ZQ i j), 0 <= i, j < p, lie on E_q0 and add like          *)
(*   (Z/p)^2: TP(ZQ i j) + TP(ZQ i' j') = TP(ZQ ((i+i') MOD p)               *)
(*   ((j+j') MOD p)), and only TP(ZQ 0 0) is O (TATE_TORSION_ADD; from the   *)
(*   addition law and the inverse of ectateeval.ml, through i P(zeta) + j    *)
(*   P(Q)) over an algebraically closed field of characteristic 0 they are   *)
(*   all                                                                     *)
(*   of E_q0[p], and distinct (TATE_TORSION_BASIS)                           *)
(*   a ring automorphism of L that maps O into O and J into J and fixes q0   *)
(*   acts on the points through their argument (TATE_TORSION_GALOIS)         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectateeval.ml";;
needs "Elliptic/ectors.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectatetors_iface = !the_interface;;
let ellport_ectatetors_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The points zeta^i Q^j and their sums.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Roots of unity and group algebra.                                         *)
(* ------------------------------------------------------------------------- *)

let TTA_ROOT = prove
 (`!(r:A ring) z p i.
        z IN ring_carrier r /\ prime p /\ ring_pow r z p = ring_1 r /\
        ~(z = ring_1 r) /\ i < p
        ==> (ring_pow r z i = ring_1 r <=> i = 0)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = 0` THEN
  ASM_REWRITE_TAC[RING_POW_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A`; `i:num`; `p:num`]
    RING_POW_COPRIME_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let TTA_POW_MOD = prove
 (`!G (a:A) p n.
        a IN group_carrier G /\ ~(p = 0) /\ group_pow G a p = group_id G
        ==> group_pow G a (n MOD p) = group_pow G a n`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP DIVISION) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [CONJUNCT1 th]) THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_MUL; GROUP_POW] THEN
  ASM_SIMP_TAC[GROUP_POW_ID; GROUP_MUL_LID; GROUP_POW]);;

let TTA_GROUP = prove
 (`!G (f:num->num->A) a b p.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        ~(p = 0) /\ group_pow G a p = group_id G /\
        group_pow G b p = group_id G /\
        (!i j. i < p /\ j < p
               ==> f i j = group_mul G (group_pow G b j) (group_pow G a i))
        ==> !i j i' j'.
              i < p /\ j < p /\ i' < p /\ j' < p
              ==> group_mul G (f i j) (f i' j') =
                  f ((i + i') MOD p) ((j + j') MOD p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MOD_LT_EQ] THEN
  ASM_SIMP_TAC[TTA_POW_MOD; GROUP_POW_ADD] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN ASM_SIMP_TAC[GROUP_POW]);;

let TTA_GROUP_FORMULA = prove
 (`!G (f:num->num->A) p.
        abelian_group G /\ 2 <= p /\
        (!i j. j < p ==> f i j IN group_carrier G) /\
        (!i j. j < p ==> group_mul G (f i j) (f 1 0) = f (SUC i) j) /\
        (!i j. SUC j < p ==> group_mul G (f i j) (f 0 1) = f i (SUC j)) /\
        f 0 0 = group_id G /\ f p 0 = group_id G /\
        f 0 (p - 1) = group_inv G (f 0 1)
        ==> !i j i' j'.
              i < p /\ j < p /\ i' < p /\ j' < p
              ==> group_mul G (f i j) (f i' j') =
                  f ((i + i') MOD p) ((j + j') MOD p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:num->num->A) 1 0 IN group_carrier G /\ f 0 1 IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < p ==> (f:num->num->A) 0 j = group_pow G (f 0 1) j`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[group_pow] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    REWRITE_TAC[GSYM group_pow; ADD1] THEN
    ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM ADD1] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. j < p
          ==> (f:num->num->A) i j =
              group_mul G (group_pow G (f 0 1) j) (group_pow G (f 1 0) i)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[group_pow; GROUP_MUL_RID; GROUP_POW];
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      TRANS_TAC EQ_TRANS `group_mul G ((f:num->num->A) i j) (f 1 0)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[ADD1] THEN
        ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1; GROUP_MUL_ASSOC;
                     GROUP_POW]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G ((f:num->num->A) 1 0) p = group_id G`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `0:num`]) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> 0 < p`; group_pow; GROUP_MUL_LID;
                 GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G ((f:num->num->A) 0 1) p = group_id G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`0:num`; `p - 1`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[group_pow; GROUP_MUL_RID; GROUP_POW] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `p = SUC(p - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_pow] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV];
    ALL_TAC] THEN
  MATCH_MP_TAC TTA_GROUP THEN EXISTS_TAC `(f:num->num->A) 1 0` THEN
  EXISTS_TAC `(f:num->num->A) 0 1` THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> ~(p = 0)`]);;

(* ------------------------------------------------------------------------- *)
(* The arguments zeta^i Q^j.                                                 *)
(* ------------------------------------------------------------------------- *)

let TTA_POW_IDENTITY = prove
 (`!(r:A ring) z x i j p.
        z IN ring_carrier r /\ x IN ring_carrier r /\ 1 <= p /\ j <= p /\
        ring_pow r z p = ring_1 r
        ==> ring_mul r (ring_mul r (ring_pow r z ((p - 1) * i))
                                   (ring_pow r x (p - j)))
                       (ring_mul r (ring_pow r z i) (ring_pow r x j)) =
            ring_pow r x p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow r x p = ring_mul r (ring_pow r x (p - j)) (ring_pow r (x:A) j)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD; SUB_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r z ((p - 1) * i)) (ring_pow r z i) =
    ring_1 (r:A ring)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 MULT_CLAUSES)] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= p ==> SUC(p - 1) = p`] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r (z:A) ((p - 1) * i) IN ring_carrier r /\
    ring_pow r x (p - j) IN ring_carrier r /\
    ring_pow r z i IN ring_carrier r /\
    ring_pow r (x:A) j IN ring_carrier r`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow r (z:A) ((p - 1) * i)`,`a:A`) THEN
  SPEC_TAC(`ring_pow r (x:A) (p - j)`,`b:A`) THEN
  SPEC_TAC(`ring_pow r (z:A) i`,`c:A`) THEN
  SPEC_TAC(`ring_pow r (x:A) j`,`d:A`) THEN
  RING_TAC);;

let TTA_MUL_SUC = prove
 (`!(r:A ring) z x i j.
        z IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r (ring_mul r (ring_pow r z i) (ring_pow r x j)) z =
            ring_mul r (ring_pow r z (SUC i)) (ring_pow r x j) /\
            ring_mul r (ring_mul r (ring_pow r z i) (ring_pow r x j)) x =
            ring_mul r (ring_pow r z i) (ring_pow r x (SUC j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_pow] THEN
  SUBGOAL_THEN `ring_pow r z i IN ring_carrier r /\
                ring_pow r x j IN ring_carrier (r:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  UNDISCH_TAC `(x:A) IN ring_carrier r` THEN
  UNDISCH_TAC `(z:A) IN ring_carrier r` THEN
  SPEC_TAC(`ring_pow r (z:A) i`,`a:A`) THEN
  SPEC_TAC(`ring_pow r (x:A) j`,`b:A`) THEN
  RING_TAC);;

let TTA_ZQ_FACTS = prove
 (`!(L:B ring) Vs O J ZQ p zeta Q q0.
        field L /\ O = subring_generated L Vs /\ ring_ideal O J /\
        ~(ring_1 O IN J) /\
        ZQ = (\i j. ring_mul L (ring_pow L zeta i) (ring_pow L Q j)) /\
        prime p /\ zeta IN ring_carrier O /\ ring_pow O zeta p = ring_1 O /\
        ~(zeta = ring_1 O) /\ Q IN J /\ ring_pow O Q p = q0 /\
        ~(q0 = ring_0 O)
        ==> q0 IN J /\ Q IN ring_carrier O /\
            ~(zeta = ring_0 L) /\ ~(Q = ring_0 L) /\
            (!i j. ZQ i j IN ring_carrier O) /\
            (!i j. ~(ZQ i j = ring_0 L)) /\
            (!i j. j < p ==> ring_div L q0 (ZQ i j) IN J) /\
            (!i j. ~(j = 0) ==> ZQ i j IN J) /\
            (!i j. ring_mul L (ZQ i j) zeta = ZQ (SUC i) j) /\
            (!i j. ring_mul L (ZQ i j) Q = ZQ i (SUC j)) /\
            ZQ 0 0 = ring_1 L /\ ZQ p 0 = ring_1 L /\
            ZQ 1 0 = zeta /\ ZQ 0 1 = Q /\
            ring_mul L Q (ZQ 0 (p - 1)) = q0 /\
            (!i j. i < p /\ j < p ==> (ZQ i j = ring_1 L <=> i = 0 /\ j = 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `ZQ:num->num->B`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `O:B ring`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED;
                              RING_POW_SUBRING_GENERATED]) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
    (fun th -> rand(concl th) = `q0:B`)) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier(subring_generated L Vs) /\
           y IN ring_carrier(subring_generated L Vs)
           ==> ring_mul L x y IN ring_carrier(subring_generated L Vs)) /\
    (!x n. x IN ring_carrier(subring_generated L Vs)
           ==> ring_pow L x n IN ring_carrier(subring_generated L Vs)) /\
    (!x y. x IN ring_carrier(subring_generated L Vs) /\ y IN J
           ==> ring_mul L x y IN J) /\
    (!x n. x IN J /\ ~(n = 0) ==> ring_pow L x n IN J) /\
    (!x. x IN J ==> x IN ring_carrier(subring_generated L Vs)) /\
    (!x. x IN ring_carrier(subring_generated L Vs)
         ==> x IN ring_carrier(L:B ring))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `subring_generated L Vs:B ring` RING_MUL) THEN
    MP_TAC(ISPEC `subring_generated L Vs:B ring` RING_POW) THEN
    MP_TAC(ISPECL [`subring_generated L Vs:B ring`; `J:B->bool`]
      IN_RING_IDEAL_LMUL) THEN
    MP_TAC(ISPECL [`subring_generated L Vs:B ring`; `J:B->bool`]
      RING_POW_IN_IDEAL) THEN
    MP_TAC(ISPECL [`subring_generated L Vs:B ring`; `J:B->bool`]
      RING_IDEAL_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`L:B ring`; `Vs:B->bool`]
      RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED;
                    RING_POW_SUBRING_GENERATED; SUBSET] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Q IN ring_carrier(subring_generated L Vs) /\
    zeta IN ring_carrier (L:B ring) /\ Q IN ring_carrier L /\ 2 <= p`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(zeta = ring_0 (L:B ring)) /\ ~(Q = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [UNDISCH_TAC `ring_pow L (ring_0 L) p = ring_1 (L:B ring)`;
      UNDISCH_TAC `~(ring_pow L (ring_0 L) p = ring_0 (L:B ring))`] THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_RULE `2 <= p ==> ~(p = 0)`] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> ~(p = 0)`];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_POW];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_div L (ring_pow L Q p)
       (ring_mul L (ring_pow L zeta i) (ring_pow L Q j)) =
      ring_mul L (ring_pow L zeta ((p - 1) * i)) (ring_pow L (Q:B) (p - j))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
      ASM_SIMP_TAC[RING_POW; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                   INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      MATCH_MP_TAC TTA_POW_IDENTITY THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[ARITH_RULE `j < p ==> ~(p - j = 0)`]];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[TTA_MUL_SUC];
    ASM_SIMP_TAC[TTA_MUL_SUC];
    SIMP_TAC[RING_POW_0; RING_MUL_LID; RING_1];
    ASM_REWRITE_TAC[RING_POW_0] THEN SIMP_TAC[RING_MUL_LID; RING_1];
    ASM_SIMP_TAC[RING_POW_1; RING_POW_0; RING_MUL_RID];
    ASM_SIMP_TAC[RING_POW_1; RING_POW_0; RING_MUL_LID];
    ASM_SIMP_TAC[RING_POW_0; RING_MUL_LID; RING_POW] THEN
    SUBGOAL_THEN `p = SUC(p - 1)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]];
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_POW_0; RING_MUL_RID; RING_POW] THEN
      MATCH_MP_TAC TTA_ROOT THEN EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN UNDISCH_TAC `~(ring_1 L IN (J:B->bool))` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The points TP w = P(w, q0/w) from the properties C1, C3, C4 of P.         *)
(* ------------------------------------------------------------------------- *)

let TTA_FIELD_DIV = prove
 (`!(f:A ring) a u v.
        field f /\ a IN ring_carrier f /\ u IN ring_carrier f /\
        v IN ring_carrier f /\ ~(u = ring_0 f) /\ ~(v = ring_0 f)
        ==> ring_mul f v (ring_div f a (ring_mul f u v)) = ring_div f a u /\
            ring_mul f u (ring_div f a (ring_mul f u v)) = ring_div f a v /\
            ring_mul f u (ring_mul f v (ring_div f a (ring_mul f u v))) = a`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let TTA_TP_CURVE = prove
 (`!(L:B ring) Vs O J (P:B->B->(B#B)option) a4f a6f TP q0.
        field L /\ O = subring_generated L Vs /\ ring_ideal O J /\
        (!w t. w IN ring_carrier O /\ t IN J /\ ~(ring_mul O w t = ring_0 O)
               ==> P w t IN
                   ec_points(L,ring_1 L,ring_0 L,ring_0 L,
                             a4f(ring_mul O w t),a6f(ring_mul O w t))) /\
        TP = (\w. P w (ring_div L q0 w)) /\
        q0 IN ring_carrier O /\ ~(q0 = ring_0 O)
        ==> !w. w IN ring_carrier O /\ ~(w = ring_0 L) /\
                ring_div L q0 w IN J
                ==> TP w IN ec_points(L,ring_1 L,ring_0 L,ring_0 L,
                                      a4f q0,a6f q0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `TP:B->(B#B)option`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `O:B ring`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]) THEN
  X_GEN_TAC `w:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q0:B) IN ring_carrier L /\ w IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul L w (ring_div L q0 w) = (q0:B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_DIV_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:B`; `ring_div L q0 w:B`]) THEN
  ASM_REWRITE_TAC[]);;

let TTA_TP_ADD = prove
 (`!(L:B ring) Vs O J (P:B->B->(B#B)option) a4f a6f TP q0.
        field L /\ O = subring_generated L Vs /\ ring_ideal O J /\
        (!u0 v0 s0.
           u0 IN ring_carrier O /\ v0 IN ring_carrier O /\ s0 IN J /\
           ~(ring_mul O u0 (ring_mul O v0 s0) = ring_0 O)
           ==> ec_add(L,ring_1 L,ring_0 L,ring_0 L,
                      a4f(ring_mul O u0 (ring_mul O v0 s0)),
                      a6f(ring_mul O u0 (ring_mul O v0 s0)))
                 (P u0 (ring_mul O v0 s0)) (P v0 (ring_mul O u0 s0)) =
               P (ring_mul O u0 v0) s0) /\
        TP = (\w. P w (ring_div L q0 w)) /\
        q0 IN ring_carrier O /\ ~(q0 = ring_0 O)
        ==> !u0 v0. u0 IN ring_carrier O /\ v0 IN ring_carrier O /\
                    ~(u0 = ring_0 L) /\ ~(v0 = ring_0 L) /\
                    ring_div L q0 (ring_mul L u0 v0) IN J
                    ==> ec_add(L,ring_1 L,ring_0 L,ring_0 L,a4f q0,a6f q0)
                          (TP u0) (TP v0) = TP (ring_mul L u0 v0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `TP:B->(B#B)option`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `O:B ring`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]) THEN
  MAP_EVERY X_GEN_TAC [`u0:B`; `v0:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(q0:B) IN ring_carrier L /\ u0 IN ring_carrier L /\ v0 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `q0:B`; `u0:B`; `v0:B`] TTA_FIELD_DIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`u0:B`; `v0:B`; `ring_div L q0 (ring_mul L u0 v0):B`]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[]);;

let TTA_TP_NEG = prove
 (`!(L:B ring) Vs O J (P:B->B->(B#B)option) a4f a6f TP q0.
        field L /\ O = subring_generated L Vs /\ ring_ideal O J /\
        (!w t0. w IN J /\ t0 IN J
                ==> P t0 w =
                    ec_neg(L,ring_1 L,ring_0 L,ring_0 L,a4f(ring_mul O w t0),
                           a6f(ring_mul O w t0)) (P w t0)) /\
        TP = (\w. P w (ring_div L q0 w)) /\
        q0 IN ring_carrier O /\ ~(q0 = ring_0 O)
        ==> !w t0. w IN J /\ t0 IN J /\ ring_mul L w t0 = q0
                   ==> TP t0 =
                       ec_neg(L,ring_1 L,ring_0 L,ring_0 L,a4f q0,a6f q0)
                             (TP w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `TP:B->(B#B)option`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> lhs(concl th) = `O:B ring`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED]) THEN
  MAP_EVERY X_GEN_TAC [`w:B`; `t0:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(q0:B) IN ring_carrier L /\ w IN ring_carrier L /\ t0 IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET;
                  RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w = ring_0 L) /\ ~(t0 = ring_0 (L:B ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(q0 = ring_0 (L:B ring))` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div L q0 t0 = w /\ ring_div L q0 w = (t0:B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_MESON_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPECL [`w:B`; `t0:B`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The torsion statement for any P with these properties, and the target.    *)
(* ------------------------------------------------------------------------- *)

let TTA_TORSION_ABS = prove
 (`!(L:B ring) Vs O J (P:B->B->(B#B)option) a4f a6f a4 a6 TP ZQ
   p zeta Q q0.
        field L /\ O = subring_generated L Vs /\ ring_ideal O J /\
        ~(ring_1 O IN J) /\
        (!w t. P w t = NONE <=> w = ring_1 L) /\
        (!w t. w IN ring_carrier O /\ t IN J /\ ~(ring_mul O w t = ring_0 O)
               ==> P w t IN
                   ec_points(L,ring_1 L,ring_0 L,ring_0 L,
                             a4f(ring_mul O w t),a6f(ring_mul O w t))) /\
        (!u0 v0 s0.
           u0 IN ring_carrier O /\ v0 IN ring_carrier O /\ s0 IN J /\
           ~(ring_mul O u0 (ring_mul O v0 s0) = ring_0 O)
           ==> ec_add(L,ring_1 L,ring_0 L,ring_0 L,
                      a4f(ring_mul O u0 (ring_mul O v0 s0)),
                      a6f(ring_mul O u0 (ring_mul O v0 s0)))
                 (P u0 (ring_mul O v0 s0)) (P v0 (ring_mul O u0 s0)) =
               P (ring_mul O u0 v0) s0) /\
        (!w t0. w IN J /\ t0 IN J
                ==> P t0 w =
                    ec_neg(L,ring_1 L,ring_0 L,ring_0 L,a4f(ring_mul O w t0),
                           a6f(ring_mul O w t0)) (P w t0)) /\
        a4 = a4f q0 /\ a6 = a6f q0 /\
        a4 IN ring_carrier L /\ a6 IN ring_carrier L /\
        TP = (\w. P w (ring_div L q0 w)) /\
        ZQ = (\i j. ring_mul L (ring_pow L zeta i) (ring_pow L Q j)) /\
        prime p /\ zeta IN ring_carrier O /\ ring_pow O zeta p = ring_1 O /\
        ~(zeta = ring_1 O) /\ Q IN J /\ ring_pow O Q p = q0 /\
        ~(q0 = ring_0 O)
        ==> (!i j. i < p /\ j < p
                   ==> TP (ZQ i j) IN
                       ec_points(L,ring_1 L,ring_0 L,ring_0 L,a4,a6)) /\
            (!i j i' j'.
               i < p /\ j < p /\ i' < p /\ j' < p
               ==> ec_add(L,ring_1 L,ring_0 L,ring_0 L,a4,a6)
                     (TP (ZQ i j))
                     (TP (ZQ i' j')) =
                   TP (ZQ ((i + i') MOD p) ((j + j') MOD p))) /\
            (!i j. i < p /\ j < p
                   ==> (TP (ZQ i j) = NONE <=>
                        i = 0 /\ j = 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
                 `ZQ:num->num->B`; `p:num`; `zeta:B`; `Q:B`; `q0:B`]
    TTA_ZQ_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(q0:B) IN ring_carrier O` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
                 `P:B->B->(B#B)option`; `a4f:B->B`; `a6f:B->B`;
                 `TP:B->(B#B)option`; `q0:B`] TTA_TP_CURVE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(LABEL_TAC "tc")] THEN
  MP_TAC(ISPECL [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
                 `P:B->B->(B#B)option`; `a4f:B->B`; `a6f:B->B`;
                 `TP:B->(B#B)option`; `q0:B`] TTA_TP_ADD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(LABEL_TAC "ta")] THEN
  MP_TAC(ISPECL [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
                 `P:B->B->(B#B)option`; `a4f:B->B`; `a6f:B->B`;
                 `TP:B->(B#B)option`; `q0:B`] TTA_TP_NEG) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(LABEL_TAC "tn")] THEN
  SUBGOAL_THEN `!w. (TP:B->(B#B)option) w = NONE <=> w = ring_1 L`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
    (fun th -> free_in `P:B->B->(B#B)option` (concl th)))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
    (fun th -> is_eq(concl th) &&
               (lhs(concl th) = `O:B ring` ||
                lhs(concl th) = `ZQ:num->num->B`)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> is_eq(concl th) && lhs(concl th) = `a4:B`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> is_eq(concl th) && lhs(concl th) = `a6:B`)) THEN
  MP_TAC(ISPECL [`L:B ring`; `ring_1 L:B`; `ring_0 L:B`; `ring_0 L:B`;
                 `a4f (q0:B):B`; `a6f (q0:B):B`] ABELIAN_EC_GROUP) THEN
  MP_TAC(ISPECL [`L:B ring`; `ring_1 L:B`; `ring_0 L:B`; `ring_0 L:B`;
                 `a4f (q0:B):B`; `a6f (q0:B):B`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  ABBREV_TAC `G = ec_group(L:B ring,ring_1 L,ring_0 L,ring_0 L,
                           (a4f:B->B) q0,(a6f:B->B) q0)` THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:((B#B)option)group`;
                 `\i j. (TP:B->(B#B)option) ((ZQ:num->num->B) i j)`;
                 `p:num`] TTA_GROUP_FORMULA) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[PRIME_GE_2];
      REPEAT STRIP_TAC THEN USE_THEN "tc" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      USE_THEN "ta" (MP_TAC o SPECL [`(ZQ:num->num->B) i j`; `zeta:B`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN
      USE_THEN "ta" (MP_TAC o SPECL [`(ZQ:num->num->B) i j`; `Q:B`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      USE_THEN "tn" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `2 <= p ==> ~(p - 1 = 0)`; PRIME_GE_2]];
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "tc" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let TTA_EV1_CARRIER = prove
 (`!(L:B ring) Vs O J EV1 f q.
        O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i:num. q0) (f:(num->num)->int)) /\
        f IN ring_carrier(powser_ring integer_ring {0}) /\ q IN J
        ==> EV1 f q IN ring_carrier L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `Vs:B->bool`]
    RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
    (fun th -> is_eq(concl th) && lhs(concl th) = `O:B ring`)) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                 `ring_of_int (O:B ring)`; `{0:num}`; `(\i:num. (q:B))`;
                 `f:(num->num)->int`] POWSER_EXTEND) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING; IN_SING]);;

let TATE_TORSION_ADD = prove
 (`!(L:B ring) Vs O J EV1 EV2 P TP R u v Du Dv Dw Dt XH YH a4q a6q A4 A6
   XHu XHv XHw YHu YHv YHw Nx Ny Sx Mx p zeta Q q0 ZQ a4 a6.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i:num. q0) (f:(num->num)->int)) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        v = poly_var integer_ring (1:num) /\
        Dv = ring_sub R (ring_1 R) v /\
        Dw = ring_sub R (ring_1 R) (ring_mul R u v) /\
        XHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then XH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then YH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        Nx = ring_sub R (ring_mul R XHv (ring_pow R Du 2))
                        (ring_mul R XHu (ring_pow R Dv 2)) /\
        Ny = ring_sub R (ring_mul R YHv (ring_pow R Du 3))
                        (ring_mul R YHu (ring_pow R Dv 3)) /\
        Sx = ring_add R
              (ring_mul R XHw
                 (ring_mul R (ring_pow R Du 2) (ring_pow R Dv 2)))
              (ring_add R
                (ring_mul R XHu
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Dv 2)))
                (ring_mul R XHv
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Du 2)))) /\
        Mx = ring_sub R (ring_mul R (ring_mul R YHu XHv) Dv)
                        (ring_mul R (ring_mul R YHv XHu) Du) /\
        ring_mul R (ring_mul R Sx Nx) Nx =
        ring_mul R (ring_pow R Dw 2)
          (ring_add R (ring_pow R Ny 2)
                      (ring_mul R (ring_mul R Ny Nx) (ring_mul R Du Dv))) /\
        ring_mul R (ring_mul R YHw Nx) (ring_mul R Du Dv) =
        ring_sub R
          (ring_neg R (ring_mul R (ring_mul R (ring_add R Ny
             (ring_mul R Nx (ring_mul R Du Dv))) XHw) Dw))
          (ring_mul R Mx (ring_pow R Dw 3)) /\
        Dt = ring_sub R (ring_1 R) v /\
        ring_mul R
          (\m. XH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 2) =
        ring_mul R XH (ring_pow R Dt 2) /\
        ring_mul R
          (\m. YH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 3) =
        ring_neg R
          (ring_mul R (ring_pow R Dt 3) (ring_add R (ring_mul R XH Du) YH)) /\
        P = (\w t. if w = ring_1 L then NONE
                   else SOME(ring_div L (EV2 XH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 2),
                             ring_div L (EV2 YH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 3))) /\
        TP = (\w. P w (ring_div L q0 w)) /\
        ZQ = (\i j. ring_mul L (ring_pow L zeta i) (ring_pow L Q j)) /\
        a4 = EV1 a4q q0 /\ a6 = EV1 a6q q0 /\
        prime p /\ ~(ring_1 O IN J) /\
        zeta IN ring_carrier O /\ ring_pow O zeta p = ring_1 O /\
        ~(zeta = ring_1 O) /\
        Q IN J /\ ring_pow O Q p = q0 /\ ~(q0 = ring_0 O)
        ==> (!i j. i < p /\ j < p
                   ==> TP (ZQ i j) IN
                       ec_points(L,ring_1 L,ring_0 L,ring_0 L,a4,a6)) /\
            (!i j i' j'.
               i < p /\ j < p /\ i' < p /\ j' < p
               ==> ec_add(L,ring_1 L,ring_0 L,ring_0 L,a4,a6)
                     (TP (ZQ i j))
                     (TP (ZQ i' j')) =
                   TP (ZQ ((i + i') MOD p) ((j + j') MOD p))) /\
            (!i j. i < p /\ j < p
                   ==> (TP (ZQ i j) = NONE <=>
                        i = 0 /\ j = 0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `(q0:B) IN J` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
      (fun th -> is_eq(concl th) && rand(concl th) = `q0:B`)) THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(SPEC `p:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a4:B) IN ring_carrier L` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check
      (fun th -> is_eq(concl th) && lhs(concl th) = `a4:B`)) THEN
    MATCH_MP_TAC TTA_EV1_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`Vs:B->bool`; `O:B ring`; `J:B->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a6:B) IN ring_carrier L` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check
      (fun th -> is_eq(concl th) && lhs(concl th) = `a6:B`)) THEN
    MATCH_MP_TAC TTA_EV1_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`Vs:B->bool`; `O:B ring`; `J:B->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
    `P:B->B->(B#B)option`; `(EV1:((num->num)->int)->B->B) a4q`;
    `(EV1:((num->num)->int)->B->B) a6q`; `a4:B`; `a6:B`;
    `TP:B->(B#B)option`; `ZQ:num->num->B`; `p:num`; `zeta:B`; `Q:B`;
    `q0:B`] TTA_TORSION_ABS) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = `P:B->B->(B#B)option`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_DISTINCT; GSYM option_DISTINCT];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
      `EV1:((num->num)->int)->B->B`; `EV2:((num->num)->int)->B->B->B`;
      `P:B->B->(B#B)option`; `R:((num->num)->int)ring`;
      `u:(num->num)->int`; `Du:(num->num)->int`; `XH:(num->num)->int`;
      `YH:(num->num)->int`; `a4q:(num->num)->int`; `a6q:(num->num)->int`;
      `A4:(num->num)->int`; `A6:(num->num)->int`; `w:B`; `t:B`]
      TATE_EVAL_CURVE) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
      `EV1:((num->num)->int)->B->B`; `EV2:((num->num)->int)->B->B->B`;
      `P:B->B->(B#B)option`; `R:((num->num)->int)ring`;
      `u:(num->num)->int`; `v:(num->num)->int`; `Du:(num->num)->int`;
      `Dv:(num->num)->int`; `Dw:(num->num)->int`; `XH:(num->num)->int`;
      `YH:(num->num)->int`; `a4q:(num->num)->int`; `a6q:(num->num)->int`;
      `A4:(num->num)->int`; `A6:(num->num)->int`;
      `XHu:(num->num)->int`; `XHv:(num->num)->int`; `XHw:(num->num)->int`;
      `YHu:(num->num)->int`; `YHv:(num->num)->int`; `YHw:(num->num)->int`;
      `Nx:(num->num)->int`; `Ny:(num->num)->int`; `Sx:(num->num)->int`;
      `Mx:(num->num)->int`; `u0:B`; `v0:B`; `s0:B`]
      TATE_EVAL_ADD) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
      `EV1:((num->num)->int)->B->B`; `EV2:((num->num)->int)->B->B->B`;
      `P:B->B->(B#B)option`; `R:((num->num)->int)ring`;
      `u:(num->num)->int`; `v:(num->num)->int`; `Du:(num->num)->int`;
      `Dt:(num->num)->int`; `XH:(num->num)->int`;
      `YH:(num->num)->int`; `a4q:(num->num)->int`; `a6q:(num->num)->int`;
      `A4:(num->num)->int`; `A6:(num->num)->int`; `w:B`; `t0:B`]
      TATE_EVAL_NEG) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* All of the p-torsion.                                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Residues mod p.                                                           *)
(* ------------------------------------------------------------------------- *)

let TTB_MOD_NEG = prove
 (`!p i. ~(p = 0) /\ i < p
         ==> (p - i) MOD p < p /\ (i + (p - i) MOD p) MOD p = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ] THEN
  ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  REWRITE_TAC[MOD_ADD_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `(i:num) < p ==> i + (p - i) = p`; MOD_REFL]);;

let TTB_MOD_SUC = prove
 (`!p i n. i < p ==> (i + (n * i) MOD p) MOD p = (SUC n * i) MOD p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV)
    [GSYM(MATCH_MP MOD_LT th)]) THEN
  REWRITE_TAC[MOD_ADD_MOD; MULT_CLAUSES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let TTB_MOD_CANCEL = prove
 (`!p i i' a. i < p /\ i' < p /\ (i + a) MOD p = (i' + a) MOD p
              ==> i = i'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(i:num) MOD p = i' MOD p` MP_TAC THENL
   [ASM_MESON_TAC[CONG; CONG_ADD_RCANCEL_EQ]; ASM_SIMP_TAC[MOD_LT]]);;

(* ------------------------------------------------------------------------- *)
(* A grid of points pt i j, 0 <= i, j < p, that adds like (Z/p)^2 and is O  *)
(* only at (0,0) is all of E[p] over an algebraically closed field of        *)
(* characteristic 0, and its points are distinct.                            *)
(* ------------------------------------------------------------------------- *)

let TTB_TORSION_GRID = prove
 (`!(L:B ring) a4 a6 p (pt:num->num->(B#B)option).
        algebraically_closed_field L /\ ring_char L = 0 /\
        a4 IN ring_carrier L /\ a6 IN ring_carrier L /\
        ~(ec_disc(L,ring_1 L,ring_0 L,ring_0 L,a4,a6) = ring_0 L) /\
        prime p /\
        (!i j. i < p /\ j < p
               ==> pt i j IN ec_points(L,ring_1 L,ring_0 L,ring_0 L,a4,a6)) /\
        (!i j i' j'.
           i < p /\ j < p /\ i' < p /\ j' < p
           ==> ec_add(L,ring_1 L,ring_0 L,ring_0 L,a4,a6) (pt i j)
                 (pt i' j') =
               pt ((i + i') MOD p) ((j + j') MOD p)) /\
        (!i j. i < p /\ j < p ==> (pt i j = NONE <=> i = 0 /\ j = 0))
        ==> ec_tors(L,ring_1 L,ring_0 L,ring_0 L,a4,a6) p =
            {pt i j | i < p /\ j < p} /\
            (!i j i' j'.
               i < p /\ j < p /\ i' < p /\ j' < p /\ pt i j = pt i' j'
               ==> i = i' /\ j = j')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "pts")
         (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "none"))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `0 < (p:num)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(pt:num->num->(B#B)option) 0 0 = NONE` ASSUME_TAC THENL
   [USE_THEN "none" (MP_TAC o SPECL [`0:num`; `0:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `ring_1 L:B`; `ring_0 L:B`; `ring_0 L:B`;
                 `a4:B`; `a6:B`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. i < p /\ j < p
          ==> !n. group_pow (ec_group(L,ring_1 L,ring_0 L,ring_0 L,a4,a6))
                    ((pt:num->num->(B#B)option) i j) n =
                  pt ((n * i) MOD p) ((n * j) MOD p)`
  (LABEL_TAC "pow") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
     [ASM_REWRITE_TAC[group_pow; MULT_CLAUSES; MOD_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[group_pow] THEN
    REMOVE_THEN "add" (MP_TAC o SPECL
      [`i:num`; `j:num`; `(n * i) MOD p`; `(n * j) MOD p`]) THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[TTB_MOD_SUC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j i' j'. i < p /\ j < p /\ i' < p /\ j' < p /\
                (pt:num->num->(B#B)option) i j = pt i' j'
                ==> i = i' /\ j = j'`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `i':num`] TTB_MOD_NEG) THEN
    MP_TAC(SPECL [`p:num`; `j':num`] TTB_MOD_NEG) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `a = (p - i') MOD p` THEN ABBREV_TAC `b = (p - j') MOD p` THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(pt:num->num->(B#B)option) ((i + a) MOD p) ((j + b) MOD p) = NONE`
    MP_TAC THENL
     [REMOVE_THEN "add" (fun th ->
        MP_TAC(SPECL [`i:num`; `j:num`; `a:num`; `b:num`] th) THEN
        MP_TAC(SPECL [`i':num`; `j':num`; `a:num`; `b:num`] th)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    REMOVE_THEN "none" (MP_TAC o SPECL [`(i + a) MOD p`; `(j + b) MOD p`]) THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC TTB_MOD_CANCEL THENL
     [MAP_EVERY EXISTS_TAC [`p:num`; `a:num`];
      MAP_EVERY EXISTS_TAC [`p:num`; `b:num`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "inj" ACCEPT_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `ring_1 L:B`; `ring_0 L:B`; `ring_0 L:B`;
                 `a4:B`; `a6:B`; `p:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[RING_0; RING_1; DIVIDES_ZERO] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_tors] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "pts" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP EC_POINTS_IMP_CURVE);
      USE_THEN "pow" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[MOD_MULT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{(pt:num->num->(B#B)option) i j | i < p /\ j < p} =
    IMAGE (\x. pt (FST x) (SND x)) ({i | i < p} CROSS {j | j < p})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM;
                IN_CROSS; FST; SND] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x. (pt:num->num->(B#B)option) (FST x) (SND x))
          ({i | i < p} CROSS {j | j < p}) HAS_SIZE (p * p)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    SIMP_TAC[HAS_SIZE_CROSS; HAS_SIZE_NUMSEG_LT] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ;
                FST; SND] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[HAS_SIZE; EXP_2]]);;

(* ------------------------------------------------------------------------- *)
(* The Tate curve's coefficients lie in L and its discriminant is nonzero.   *)
(* ------------------------------------------------------------------------- *)

let TTB_UNIT_NZ = prove
 (`!(L:B ring) s e.
        field L /\ ring_unit (subring_generated L s) e ==> ~(e = ring_0 L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPEC `subring_generated (L:B ring) s` RING_UNIT_0) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED; TRIVIAL_RING_10] THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

let TTB_CURVE_FACTS = prove
 (`!(L:B ring) Vs O J EV1 a4q a6q q0 a4 a6.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i:num. q0) (f:(num->num)->int)) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        a4 = EV1 a4q q0 /\ a6 = EV1 a6q q0 /\
        q0 IN J /\ ~(q0 = ring_0 O)
        ==> a4 IN ring_carrier L /\ a6 IN ring_carrier L /\
            ~(ec_disc(L,ring_1 L,ring_0 L,ring_0 L,a4,a6) = ring_0 L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    mem (fst(dest_var(lhs(concl th)))) ["a4"; "a6"]))) THEN
  MP_TAC(SPECL [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
                `EV1:((num->num)->int)->B->B`; `a4q:(num->num)->int`;
                `a6q:(num->num)->int`; `q0:B`] TATE_EVAL_DISC) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `ring_carrier(O:B ring) SUBSET ring_carrier L`
  (LABEL_TAC "sub") THENL
   [FIRST_ASSUM(SUBST1_TAC o check ((=) `O:B ring` o lhs o concl)) THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier(powser_ring integer_ring {0})
        ==> (EV1:((num->num)->int)->B->B) f q0 IN ring_carrier L`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `f:(num->num)->int` THEN DISCH_TAC THEN
    USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM(SUBST1_TAC o
      check ((=) `EV1:((num->num)->int)->B->B` o lhs o concl)) THEN
    BETA_TAC THEN
    MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `J:B->bool`;
                   `ring_of_int(O:B ring)`; `{0:num}`; `\i:num. (q0:B)`;
                   `f:(num->num)->int`] POWSER_EXTEND) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; FINITE_SING;
                  IN_SING; FORALL_UNWIND_THM2] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q0:B) IN ring_carrier L /\ (e:B) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_UNIT_IN_CARRIER)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((q0:B) = ring_0 L)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((q0:B) = ring_0 O)` THEN
    FIRST_ASSUM(SUBST1_TAC o check ((=) `O:B ring` o lhs o concl)) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((e:B) = ring_0 L)` ASSUME_TAC THENL
   [MATCH_MP_TAC TTB_UNIT_NZ THEN EXISTS_TAC `Vs:B->bool` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check ((=) `O:B ring` o lhs o concl)) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ev" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "ev" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`L:B ring`; `q0:B`; `e:B`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]]);;

(* ------------------------------------------------------------------------- *)
(* T2: the p^2 points TP(zeta^i Q^j) are exactly E_q0[p], and distinct.     *)
(* ------------------------------------------------------------------------- *)

let TATE_TORSION_BASIS = prove
 (`!(L:B ring) Vs O J EV1 EV2 P TP R u v Du Dv Dw Dt XH YH a4q a6q A4 A6
   XHu XHv XHw YHu YHv YHw Nx Ny Sx Mx p zeta Q q0 ZQ a4 a6.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i:num. q0) (f:(num->num)->int)) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        v = poly_var integer_ring (1:num) /\
        Dv = ring_sub R (ring_1 R) v /\
        Dw = ring_sub R (ring_1 R) (ring_mul R u v) /\
        XHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then XH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        XHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then XH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHu = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 1 = m 2
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHv = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 2
                  then YH (\i. if i = 0 then m 1 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        YHw = (\m. if (!k. 3 <= k ==> m k = 0) /\ m 0 = m 1
                  then YH (\i. if i = 0 then m 0 else if i = 1 then m 2
                              else 0)
                  else &0) /\
        Nx = ring_sub R (ring_mul R XHv (ring_pow R Du 2))
                        (ring_mul R XHu (ring_pow R Dv 2)) /\
        Ny = ring_sub R (ring_mul R YHv (ring_pow R Du 3))
                        (ring_mul R YHu (ring_pow R Dv 3)) /\
        Sx = ring_add R
              (ring_mul R XHw
                 (ring_mul R (ring_pow R Du 2) (ring_pow R Dv 2)))
              (ring_add R
                (ring_mul R XHu
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Dv 2)))
                (ring_mul R XHv
                   (ring_mul R (ring_pow R Dw 2) (ring_pow R Du 2)))) /\
        Mx = ring_sub R (ring_mul R (ring_mul R YHu XHv) Dv)
                        (ring_mul R (ring_mul R YHv XHu) Du) /\
        ring_mul R (ring_mul R Sx Nx) Nx =
        ring_mul R (ring_pow R Dw 2)
          (ring_add R (ring_pow R Ny 2)
                      (ring_mul R (ring_mul R Ny Nx) (ring_mul R Du Dv))) /\
        ring_mul R (ring_mul R YHw Nx) (ring_mul R Du Dv) =
        ring_sub R
          (ring_neg R (ring_mul R (ring_mul R (ring_add R Ny
             (ring_mul R Nx (ring_mul R Du Dv))) XHw) Dw))
          (ring_mul R Mx (ring_pow R Dw 3)) /\
        Dt = ring_sub R (ring_1 R) v /\
        ring_mul R
          (\m. XH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 2) =
        ring_mul R XH (ring_pow R Dt 2) /\
        ring_mul R
          (\m. YH (\i. if i = 0 then m 1 else if i = 1 then m 0 else m i))
          (ring_pow R Du 3) =
        ring_neg R
          (ring_mul R (ring_pow R Dt 3) (ring_add R (ring_mul R XH Du) YH)) /\
        P = (\w t. if w = ring_1 L then NONE
                   else SOME(ring_div L (EV2 XH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 2),
                             ring_div L (EV2 YH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 3))) /\
        TP = (\w. P w (ring_div L q0 w)) /\
        ZQ = (\i j. ring_mul L (ring_pow L zeta i) (ring_pow L Q j)) /\
        a4 = EV1 a4q q0 /\ a6 = EV1 a6q q0 /\
        prime p /\ ~(ring_1 O IN J) /\
        zeta IN ring_carrier O /\ ring_pow O zeta p = ring_1 O /\
        ~(zeta = ring_1 O) /\
        Q IN J /\ ring_pow O Q p = q0 /\ ~(q0 = ring_0 O) /\
        algebraically_closed_field L /\ ring_char L = 0
        ==> ec_tors(L,ring_1 L,ring_0 L,ring_0 L,a4,a6) p =
            {TP (ZQ i j) | i < p /\ j < p} /\
            (!i j i' j'.
               i < p /\ j < p /\ i' < p /\ j' < p /\
               TP (ZQ i j) =
               TP (ZQ i' j')
               ==> i = i' /\ j = j')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MP_TAC(MATCH_MP TATE_TORSION_ADD (end_itlist CONJ (butlast(butlast cs))))
    THEN MAP_EVERY ASSUME_TAC cs) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `(q0:B) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN MATCH_MP_TAC RING_POW_IN_IDEAL THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:B ring`; `Vs:B->bool`; `O:B ring`; `J:B->bool`;
                `EV1:((num->num)->int)->B->B`; `a4q:(num->num)->int`;
                `a6q:(num->num)->int`; `q0:B`; `a4:B`; `a6:B`]
    TTB_CURVE_FACTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `a4:B`; `a6:B`; `p:num`;
                 `\i j. (TP:B->(B#B)option) ((ZQ:num->num->B) i j)`]
    TTB_TORSION_GRID) THEN
  BETA_TAC THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The Galois action.                                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* EV2 commutes with a ring endomorphism of O mapping J into J, for series   *)
(* supported in {0,1} with m 0 <= 2 m 1 + c (POWSER_BOUNDED_MIXED_2).        *)
(* ------------------------------------------------------------------------- *)

let TTG_EV2_IMAGE = prove
 (`!(O:B ring) J EV2 (sg:B->B) ps c w t.
        ring_ideal O J /\ adically_complete O J /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        ring_homomorphism(O,O) sg /\ (!x. x IN J ==> sg x IN J) /\
        (!m. ~(ps m = &0)
             ==> (!k. 2 <= k ==> m k = 0) /\ m 0 <= 2 * m 1 + c) /\
        w IN ring_carrier O /\ t IN J
        ==> EV2 ps w t IN ring_carrier O /\
            sg(EV2 ps w t) = EV2 ps (sg w) (sg t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    let l = lhs(concl th) in is_var l && fst(dest_var l) = "EV2")) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`integer_ring`; `ps:(num->num)->int`; `c:num`]
    POWSER_BOUNDED_MIXED_2) THEN
  REWRITE_TAC[INTEGER_RING; TSS_IN_POWSER_01] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`poly_ring integer_ring {0:num}`; `O:B ring`; `J:B->bool`;
      `poly_extend (integer_ring,O) (ring_of_int O) (\i:num. w:B)`;
      `{1:num}`; `\i:num. (t:B)`;
      `\m1 m2. if monomial {1:num} m1 /\ monomial {0} m2
               then (ps:(num->num)->int)(monomial_mul m1 m2) else &0`]
      POWSER_EXTEND) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; IN_SING;
                      FORALL_UNWIND_THM2];
      MP_TAC(ISPECL [`integer_ring`; `{0:num}`; `{1:num}`;
                     `ps:(num->num)->int`] POWSER_MIXED_IN_POWSER_POLY) THEN
      ASM_REWRITE_TAC[INTEGER_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sg:B->B) o ring_of_int O = ring_of_int O` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `O:B ring`; `O:B ring`; `J:B->bool`;
    `J:B->bool`; `ring_of_int (O:B ring)`; `{0:num}`; `{1:num}`;
    `\i:num. (w:B)`; `\i:num. (t:B)`; `sg:B->B`; `ps:(num->num)->int`]
    POWSER_EXTEND_MIXED_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                  IN_SING; FINITE_SING; DISJOINT_SING; FORALL_UNWIND_THM2;
                  ARITH_EQ; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Remove the assumptions in which a variable with one of the names occurs.  *)
(* ------------------------------------------------------------------------- *)

let TTG_DROP_TAC (names:string list) : tactic =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    exists (fun v -> mem (fst(dest_var v)) names) (frees(concl th)))));;

(* ------------------------------------------------------------------------- *)
(* T3. sg acts on the points TP w = P(w,q0/w) through w.                     *)
(* ------------------------------------------------------------------------- *)

let TATE_TORSION_GALOIS = prove
 (`!(L:B ring) Vs O J EV1 EV2 P TP R u Du XH YH a4q a6q A4 A6 q0 sg w.
        field L /\ O = subring_generated L Vs /\
        ring_ideal O J /\ adically_complete O J /\
        EV1 = (\f q0. powser_extend (integer_ring,O) J (ring_of_int O)
                                  (\i:num. q0) (f:(num->num)->int)) /\
        EV2 = (\ps w t.
                 powser_extend (poly_ring integer_ring {0},O) J
                  (poly_extend (integer_ring,O) (ring_of_int O) (\i. w))
                  (\i. t)
                  (\m1 m2. if monomial {1} m1 /\ monomial {0} m2
                           then ps(monomial_mul m1 m2) else &0)) /\
        R = powser_ring integer_ring (:num) /\
        u = poly_var integer_ring (0:num) /\
        Du = ring_sub R (ring_1 R) u /\
        XH IN ring_carrier R /\ YH IN ring_carrier R /\
        (!m. ~(XH m = &0) \/ ~(YH m = &0) ==> !k. 2 <= k ==> m k = 0) /\
        (?c. !m. ~(XH m = &0) \/ ~(YH m = &0) ==> m 0 <= 2 * m 1 + c) /\
        (!a. XH (\i. if i = 0 then a else 0) = if a = 1 then &1 else &0) /\
        (!a. YH (\i. if i = 0 then a else 0) = if a = 2 then &1 else &0) /\
        a4q IN ring_carrier(powser_ring integer_ring {0}) /\
        a6q IN ring_carrier(powser_ring integer_ring {0}) /\
        a4q monomial_1 = &0 /\ a6q monomial_1 = &0 /\
        a6q (monomial_var 0) = -- &1 /\
        A4 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a4q (\i. if i = 0 then m 0 else 0) else &0) /\
        A6 = (\m. if (!k. 2 <= k ==> m k = 0) /\ m 0 = m 1
                  then a6q (\i. if i = 0 then m 0 else 0) else &0) /\
        ring_add R (ring_pow R YH 2) (ring_mul R (ring_mul R Du XH) YH) =
        ring_add R (ring_pow R XH 3)
          (ring_add R (ring_mul R (ring_mul R A4 (ring_pow R Du 4)) XH)
                      (ring_mul R A6 (ring_pow R Du 6))) /\
        P = (\w t. if w = ring_1 L then NONE
                   else SOME(ring_div L (EV2 XH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 2),
                             ring_div L (EV2 YH w t)
                              (ring_pow L (ring_sub L (ring_1 L) w) 3))) /\
        TP = (\w. P w (ring_div L q0 w)) /\
        q0 IN J /\ ~(q0 = ring_0 O) /\
        ring_automorphism L sg /\
        (!x. x IN ring_carrier O ==> sg x IN ring_carrier O) /\
        (!x. x IN J ==> sg x IN J) /\ sg q0 = q0 /\
        w IN ring_carrier O /\ ring_div L q0 w IN J
        ==> ec_map sg (TP w) = TP (sg w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TTG_DROP_TAC ["EV1"; "R"; "u"; "Du"; "A4"; "A6"; "a4q"; "a6q"] THEN
  SUBGOAL_THEN `ring_homomorphism(L:B ring,L) sg` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism (L:B ring) sg` THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier O SUBSET ring_carrier (L:B ring) /\
    ring_homomorphism(O:B ring,O) sg`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `!x. x IN ring_carrier O ==> (sg:B->B) x IN ring_carrier O` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      lhs(concl th) = `O:B ring`)) THEN
    DISCH_TAC THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:B) IN ring_carrier L /\ (q0:B) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    MAP_EVERY UNDISCH_TAC
     [`ring_carrier O SUBSET ring_carrier (L:B ring)`;
      `(w:B) IN ring_carrier O`; `(q0:B) IN J`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((sg:B->B) w = ring_1 L <=> w = ring_1 L) /\
    sg(ring_div L q0 w) = ring_div L q0 (sg w) /\
    sg w IN ring_carrier O`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `ring_automorphism (L:B ring) sg` THEN
      REWRITE_TAC[ring_automorphism; RING_ISOMORPHISM] THEN
      DISCH_THEN(MP_TAC o SPECL [`w:B`; `ring_1 L:B`] o
                 CONJUNCT2 o CONJUNCT2) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism(L:B ring,L) sg`)) THEN
      SIMP_TAC[RING_1; ASSUME `(w:B) IN ring_carrier L`] THEN
      MESON_TAC[];
      MP_TAC(ISPECL [`L:B ring`; `L:B ring`; `sg:B->B`]
        FIELD_HOMOMORPHISM_DIV) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ps:(num->num)->int.
        ps = XH \/ ps = YH
        ==> EV2 ps w (ring_div L q0 w) IN ring_carrier (L:B ring) /\
            (sg:B->B)(EV2 ps w (ring_div L q0 w)) =
            EV2 ps (sg w) (ring_div L q0 (sg w))`
  (fun th -> MP_TAC(SPEC `XH:(num->num)->int` th) THEN
             MP_TAC(SPEC `YH:(num->num)->int` th)) THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`O:B ring`; `J:B->bool`;
                   `EV2:((num->num)->int)->B->B->B`; `sg:B->B`;
                   `ps:(num->num)->int`; `c:num`; `w:B`;
                   `ring_div L q0 (w:B)`] TTG_EV2_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num->num` THEN DISCH_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
                    check (is_disj o concl)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    REWRITE_TAC[] THEN REPEAT STRIP_TAC] THEN
  MAP_EVERY (fun s -> FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let l = lhs(concl th) in is_var l && fst(dest_var l) = s)))
   ["EV2"; "O"] THEN
  MAP_EVERY (fun s -> FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    let l = lhs(concl th) in is_var l && fst(dest_var l) = s)))
   ["TP"; "P"] THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ec_map; option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN
   `!n. (sg:B->B)(ring_pow L (ring_sub L (ring_1 L) w) n) =
        ring_pow L (ring_sub L (ring_1 L) (sg w)) n`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_homomorphism(L:B ring,L) (sg:B->B)`) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[RING_1; RING_SUB;
      MATCH_MP RING_HOMOMORPHISM_POW th;
      MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_1 th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `L:B ring`; `sg:B->B`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_SIMP_TAC[RING_POW; RING_SUB; RING_1]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectatetors_iface;;
type_invention_error := ellport_ectatetors_tie;;
