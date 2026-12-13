(* ========================================================================= *)
(* Minimal models and the conductor of semistable curves.                    *)
(* * Changes of variables compose and invert (EC_COV_COMPOSE,                *)
(*   EC_COV_INVERSE), so ec_rational_model, being related by a rational      *)
(*   change of variables, is an equivalence. The curve-level notions         *)
(*   ec_good_at and ec_semistable_at (some rational model has good,          *)
(*   respectively good or multiplicative, reduction at p) are therefore      *)
(*   isomorphism invariants. Over Q the coefficient formulas of a change of  *)
(*   variables (EC_RATIONAL_COV_EQ, EC_RATIONAL_COV_B), rationality,         *)
(*   composition and inverse (EC_RATIONAL_COV_RATIONAL, _COMPOSE, _INVERSE). *)
(* * EC_PMINIMAL_C4: a p-integral model with p not dividing c4 is p-minimal. *)
(*   Hence a model with multiplicative reduction at p shows the curve does   *)
(*   not have good reduction at p (EC_MULTIPLICATIVE_NOT_GOOD_AT).           *)
(* * FREY_CONDUCTOR_RAD: the Frey curve of a solution of a^p + b^p = c^p     *)
(*   (p >= 5) is semistable at every prime, with good reduction exactly at   *)
(*   the primes not dividing abc. Its conductor, the product of the bad      *)
(*   primes, is the radical of abc.                                          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/frey.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_minimal_iface = !the_interface;;
let ellport_minimal_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Composition, identity and inverse of changes of variables, over any       *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let COV2_RING_TAC : tactic =
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_INV_MUL; RING_MUL] THEN
  SUBGOAL_THEN `ring_mul f u1 (ring_inv f u1) = ring_1 (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f u2 (ring_inv f u2) = ring_1 (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f u1 IN ring_carrier (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f u2 IN ring_carrier (f:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f u1:A`,`v1:A`) THEN
  SPEC_TAC(`ring_inv f u2:A`,`v2:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RING_TAC;;

let EC_COV_COMPOSE = prove
 (`!f a1 a2 a3 a4 a6 u1 r1 s1 t1 u2 r2 s2 t2:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u1 IN ring_carrier f /\ r1 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\ ~(u1 = ring_0 f) /\
        u2 IN ring_carrier f /\ r2 IN ring_carrier f /\
        s2 IN ring_carrier f /\ t2 IN ring_carrier f /\ ~(u2 = ring_0 f)
        ==> ec_cov(ec_cov(f,a1,a2,a3,a4,a6) (u1,r1,s1,t1)) (u2,r2,s2,t2) =
            ec_cov(f,a1,a2,a3,a4,a6)
             (ring_mul f u1 u2,
              ring_add f r1 (ring_mul f (ring_pow f u1 2) r2),
              ring_add f s1 (ring_mul f u1 s2),
              ring_add f t1
               (ring_add f (ring_mul f (ring_pow f u1 2) (ring_mul f s1 r2))
                           (ring_mul f (ring_pow f u1 3) t2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN COV2_RING_TAC);;

let EC_COV_ID = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_cov(f,a1,a2,a3,a4,a6) (ring_1 f,ring_0 f,ring_0 f,ring_0 f) =
            (f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; ring_div; RING_POW_ONE; RING_INV_1; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_COV_INVERSE = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ec_cov(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t))
             (ring_inv f u,
              ring_neg f (ring_mul f r (ring_pow f (ring_inv f u) 2)),
              ring_neg f (ring_mul f s (ring_inv f u)),
              ring_mul f (ring_sub f (ring_mul f r s) t)
                         (ring_pow f (ring_inv f u) 3)) =
            (f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv f u IN ring_carrier f /\ ~(ring_inv f u = ring_0 f) /\
                ring_mul f u (ring_inv f (u:A)) = ring_1 f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  W(fun (asl,w) ->
    MP_TAC(PART_MATCH (lhand o rand) EC_COV_COMPOSE (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_mul f u (ring_inv f u) = ring_1 f /\
    ring_add f r (ring_mul f (ring_pow f u 2)
      (ring_neg f (ring_mul f r (ring_pow f (ring_inv f u) 2)))) = ring_0 f /\
    ring_add f s (ring_mul f u (ring_neg f (ring_mul f s (ring_inv f u)))) =
    ring_0 f /\
    ring_add f t
     (ring_add f
       (ring_mul f (ring_pow f u 2)
          (ring_mul f s
            (ring_neg f (ring_mul f r (ring_pow f (ring_inv f u) 2)))))
       (ring_mul f (ring_pow f u 3)
         (ring_mul f (ring_sub f (ring_mul f r s) t)
                     (ring_pow f (ring_inv f u) 3)))) = ring_0 (f:A ring)`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `ring_mul f u (ring_inv f (u:A)) = ring_1 f` THEN
    UNDISCH_TAC `ring_inv f (u:A) IN ring_carrier f` THEN
    SPEC_TAC(`ring_inv f (u:A)`,`v:A`) THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    MATCH_MP_TAC EC_COV_ID THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Over Q: c4 and Delta scale by u^-4 and u^-12, and a nonzero rational u    *)
(* either has positive valuation or a p-integral inverse. A p-integral       *)
(* model with p not dividing c4 is p-minimal.                                *)
(* ------------------------------------------------------------------------- *)

let RAT_PMULT_UNIT_CASES = prove
 (`!p u. prime p /\ rational u /\ ~(u = &0)
         ==> rat_pmult p 1 u \/ rat_pint p (inv u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RAT_PMULT_1] THEN
  ASM_CASES_TAC `rat_pint p u` THENL
   [ASM_MESON_TAC[RAT_PINT_INV]; ALL_TAC] THEN
  DISJ2_TAC THEN
  MP_TAC(SPECL [`p:num`; `u:real`] RAT_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `inv u = &p * (inv u / &p)` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(&p:real = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
      CONV_TAC REAL_FIELD];
    MATCH_MP_TAC RAT_PINT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RAT_PINT_NUM THEN ASM_MESON_TAC[PRIME_1]]);;

let EC_RATIONAL_COV_INVARIANTS = prove
 (`!a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> ec_c4(rational_field,b1,b2,b3,b4,b6) =
            ec_c4(rational_field,a1,a2,a3,a4,a6) / u pow 4 /\
            ec_disc(rational_field,b1,b2,b3,b4,b6) =
            ec_disc(rational_field,a1,a2,a3,a4,a6) / u pow 12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                 `t:real`] EC_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    SUBST1_TAC)) THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Changes of variables over Q: the coefficient formulas, rationality,       *)
(* composition and inverse.                                                  *)
(* ------------------------------------------------------------------------- *)

let GMIN_DIV_EQ = prove
 (`!x y z. ~(y = &0) ==> (x / y = z <=> y * z = x)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~(y = &0)` THEN CONV_TAC REAL_FIELD);;

let EC_RATIONAL_COV_EQ = prove
 (`!a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0)
        ==> (ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
             (rational_field,b1,b2,b3,b4,b6) <=>
             u * b1 = a1 + &2 * s /\
             u pow 2 * b2 = a2 - s * a1 + &3 * r - s pow 2 /\
             u pow 3 * b3 = a3 + r * a1 + &2 * t /\
             u pow 4 * b4 = a4 - s * a3 + &2 * r * a2 - (t + r * s) * a1 +
                            &3 * r pow 2 - &2 * s * t /\
             u pow 6 * b6 = a6 + r * a4 + r pow 2 * a2 + r pow 3 - t * a3 -
                            t pow 2 - r * t * a1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov; PAIR_EQ; RATIONAL_FIELD_CLAUSES] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_CLOSED] THEN
  ASM_SIMP_TAC[GMIN_DIV_EQ; REAL_POW_EQ_0] THEN
  REPEAT(MATCH_MP_TAC(TAUT `(a <=> b) /\ (c <=> d) ==> (a /\ c <=> b /\ d)`)
         THEN CONJ_TAC) THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let GMIN_B_SCALE = prove
 (`!u b1 b2 b3 b4 b6.
        u pow 2 * ec_b2(rational_field,b1,b2,b3,b4,b6) =
        ec_b2(rational_field,u * b1,u pow 2 * b2,u pow 3 * b3,
              u pow 4 * b4,u pow 6 * b6) /\
        u pow 4 * ec_b4(rational_field,b1,b2,b3,b4,b6) =
        ec_b4(rational_field,u * b1,u pow 2 * b2,u pow 3 * b3,
              u pow 4 * b4,u pow 6 * b6) /\
        u pow 6 * ec_b6(rational_field,b1,b2,b3,b4,b6) =
        ec_b6(rational_field,u * b1,u pow 2 * b2,u pow 3 * b3,
              u pow 4 * b4,u pow 6 * b6) /\
        u pow 8 * ec_b8(rational_field,b1,b2,b3,b4,b6) =
        ec_b8(rational_field,u * b1,u pow 2 * b2,u pow 3 * b3,
              u pow 4 * b4,u pow 6 * b6)`,
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

let EC_RATIONAL_COV_B = prove
 (`!a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> u pow 2 * ec_b2(rational_field,b1,b2,b3,b4,b6) =
            ec_b2(rational_field,a1,a2,a3,a4,a6) + &12 * r /\
            u pow 4 * ec_b4(rational_field,b1,b2,b3,b4,b6) =
            ec_b4(rational_field,a1,a2,a3,a4,a6) +
            r * ec_b2(rational_field,a1,a2,a3,a4,a6) + &6 * r pow 2 /\
            u pow 6 * ec_b6(rational_field,b1,b2,b3,b4,b6) =
            ec_b6(rational_field,a1,a2,a3,a4,a6) +
            &2 * r * ec_b4(rational_field,a1,a2,a3,a4,a6) +
            r pow 2 * ec_b2(rational_field,a1,a2,a3,a4,a6) + &4 * r pow 3 /\
            u pow 8 * ec_b8(rational_field,b1,b2,b3,b4,b6) =
            ec_b8(rational_field,a1,a2,a3,a4,a6) +
            &3 * r * ec_b6(rational_field,a1,a2,a3,a4,a6) +
            &3 * r pow 2 * ec_b4(rational_field,a1,a2,a3,a4,a6) +
            r pow 3 * ec_b2(rational_field,a1,a2,a3,a4,a6) + &3 * r pow 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  REWRITE_TAC[GMIN_B_SCALE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
              RATIONAL_FIELD_OPS] THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

let EC_RATIONAL_COV_RATIONAL = prove
 (`!a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> rational b1 /\ rational b2 /\ rational b3 /\
        rational b4 /\ rational b6`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`] EC_COV_RATIONAL) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

let EC_RATIONAL_COV_COMPOSE = prove
 (`!a1 a2 a3 a4 a6 u1 r1 s1 t1 u2 r2 s2 t2 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u1 /\ rational r1 /\ rational s1 /\ rational t1 /\
        ~(u1 = &0) /\
        rational u2 /\ rational r2 /\ rational s2 /\ rational t2 /\
        ~(u2 = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u1,r1,s1,t1) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> ec_cov(rational_field,b1,b2,b3,b4,b6) (u2,r2,s2,t2) =
            ec_cov(rational_field,a1,a2,a3,a4,a6)
             (u1 * u2,r1 + u1 pow 2 * r2,s1 + u1 * s2,
              t1 + u1 pow 2 * s1 * r2 + u1 pow 3 * t2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `u1:real`; `r1:real`; `s1:real`;
                 `t1:real`; `u2:real`; `r2:real`; `s2:real`; `t2:real`]
    EC_COV_COMPOSE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  SIMP_TAC[RATIONAL_FIELD_OPS]);;

let EC_RATIONAL_COV_INVERSE = prove
 (`!a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> ec_cov(rational_field,b1,b2,b3,b4,b6)
             (inv u,--(r * inv u pow 2),--(s * inv u),
              (r * s - t) * inv u pow 3) =
            (rational_field,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                 `t:real`] EC_COV_INVERSE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES] THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_OPS]);;

let ec_pminimal = new_definition
 `ec_pminimal p (a1,a2,a3,a4,a6) <=>
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        !u r s t b1 b2 b3 b4 b6.
            rational u /\ rational r /\ rational s /\ rational t /\
            ~(u = &0) /\
            ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
            (rational_field,b1,b2,b3,b4,b6) /\
            rat_pint p b1 /\ rat_pint p b2 /\ rat_pint p b3 /\
            rat_pint p b4 /\ rat_pint p b6
            ==> !k. rat_pmult p k (ec_disc(rational_field,a1,a2,a3,a4,a6))
                    ==> rat_pmult p k
                         (ec_disc(rational_field,b1,b2,b3,b4,b6))`;;

let EC_PMINIMAL_C4 = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6))
        ==> ec_pminimal p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ec_pminimal] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                `u:real`; `r:real`; `s:real`; `t:real`;
                `b1:real`; `b2:real`; `b3:real`; `b4:real`; `b6:real`]
    EC_RATIONAL_COV_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b1:real`; `b2:real`; `b3:real`; `b4:real`;
                `b6:real`] EC_REDUCE_C4) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`p:num`; `u:real`] RAT_PMULT_UNIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [UNDISCH_TAC `~rat_pmult p 1 (ec_c4(rational_field,a1,a2,a3,a4,a6))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN `ec_c4(rational_field,a1,a2,a3,a4,a6) =
                  ec_c4(rational_field,b1,b2,b3,b4,b6) * u pow 4`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(u = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC RAT_PMULT_MONO THEN EXISTS_TAC `0 + 4 * 1` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    MATCH_MP_TAC RAT_PMULT_POW THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ec_disc(rational_field,a1,a2,a3,a4,a6) / u pow 12 =
                  ec_disc(rational_field,a1,a2,a3,a4,a6) * inv u pow 12`
    SUBST1_TAC THENL [REWRITE_TAC[real_div; REAL_POW_INV]; ALL_TAC] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [ARITH_RULE `k = k + 0`] THEN
    MATCH_MP_TAC RAT_PMULT_MUL THEN ASM_REWRITE_TAC[RAT_PMULT_0] THEN
    ASM_SIMP_TAC[RAT_PINT_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Rational models of a curve and the isomorphism-invariant reduction        *)
(* notions.                                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_COV_REACHABLE = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u r s t c1 c2 c3 c4 c6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        rational u /\ rational r /\ rational s /\ rational t /\ ~(u = &0) /\
        ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
        (rational_field,b1,b2,b3,b4,b6)
        ==> ((?u' r' s' t'.
                rational u' /\ rational r' /\ rational s' /\ rational t' /\
                ~(u' = &0) /\
                ec_cov(rational_field,a1,a2,a3,a4,a6) (u',r',s',t') =
                (rational_field,c1,c2,c3,c4,c6)) <=>
             (?u' r' s' t'.
                rational u' /\ rational r' /\ rational s' /\ rational t' /\
                ~(u' = &0) /\
                ec_cov(rational_field,b1,b2,b3,b4,b6) (u',r',s',t') =
                (rational_field,c1,c2,c3,c4,c6)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `u':real` (X_CHOOSE_THEN `r':real`
   (X_CHOOSE_THEN `s':real` (X_CHOOSE_THEN `t':real` STRIP_ASSUME_TAC)))) THENL
   [SUBGOAL_THEN `rational b1 /\ rational b2 /\ rational b3 /\
                    rational b4 /\ rational b6`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
                      `u:real`; `r:real`; `s:real`; `t:real`]
        EC_COV_RATIONAL) THEN
        ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                     `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                     `t:real`] EC_COV_INVERSE) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                   RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`rational_field`; `b1:real`; `b2:real`; `b3:real`;
                     `b4:real`; `b6:real`;
                      `inv u:real`; `--(r * inv u pow 2):real`;
                      `--(s * inv u):real`;
                     `((r * s - t) * inv u pow 3):real`;
                     `u':real`; `r':real`; `s':real`; `t':real`]
        EC_COV_COMPOSE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                     RATIONAL_FIELD_CLAUSES; REAL_INV_EQ_0] THEN
        REPEAT CONJ_TAC THEN RATIONAL_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
      DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
       [`inv u * u':real`; `--(r * inv u pow 2) + inv u pow 2 * r':real`;
        `--(s * inv u) + inv u * s':real`;
        `((r * s - t) * inv u pow 3 + inv u pow 2 * --(s * inv u) * r' +
          inv u pow 3 * t'):real`] THEN
      ASM_REWRITE_TAC[REAL_ENTIRE; REAL_INV_EQ_0] THEN REPEAT CONJ_TAC THEN
      RATIONAL_TAC;
    MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                      `a4:real`; `a6:real`; `u:real`; `r:real`; `s:real`;
                      `t:real`;
                      `u':real`; `r':real`; `s':real`; `t':real`]
        EC_COV_COMPOSE) THEN
      ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                      RATIONAL_FIELD_CLAUSES] THEN
      SIMP_TAC[RATIONAL_FIELD_OPS] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
       [`u * u':real`; `r + u pow 2 * r':real`; `s + u * s':real`;
        `t + u pow 2 * s * r' + u pow 3 * t':real`] THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_ENTIRE] THEN
    RATIONAL_TAC]);;

let ec_rational_model = new_definition
 `ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6) <=>
        ?u r s t. rational u /\ rational r /\ rational s /\ rational t /\
                  ~(u = &0) /\
                  ec_cov(rational_field,a1,a2,a3,a4,a6) (u,r,s,t) =
                  (rational_field,b1,b2,b3,b4,b6)`;;

let ec_good_at = new_definition
 `ec_good_at p a <=> ?b. ec_rational_model a b /\ ec_good_reduction p b`;;

let ec_semistable_at = new_definition
 `ec_semistable_at p a <=>
        ?b. ec_rational_model a b /\
            (ec_good_reduction p b \/ ec_multiplicative_reduction p b)`;;

let EC_RATIONAL_MODEL_REFL = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> ec_rational_model (a1,a2,a3,a4,a6) (a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_rational_model] THEN
  MAP_EVERY EXISTS_TAC [`&1`; `&0`; `&0`; `&0`] THEN
  REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_COV_ID) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD;
                  RATIONAL_FIELD_CLAUSES]);;

let EC_RATIONAL_MODEL_TRANS = prove
 (`!a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> !c. ec_rational_model (b1,b2,b3,b4,b6) c <=>
                ec_rational_model (a1,a2,a3,a4,a6) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_rational_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:real` (X_CHOOSE_THEN `r:real`
      (X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `t:real`
        STRIP_ASSUME_TAC))))))))) THEN
  REWRITE_TAC[FORALL_PAIR_THM; ec_rational_model] THEN
  MAP_EVERY X_GEN_TAC [`c1:real`; `c2:real`; `c3:real`; `c4:real`;
                       `c6:real`] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_COV_REACHABLE THEN
  MAP_EVERY EXISTS_TAC [`u:real`; `r:real`; `s:real`; `t:real`] THEN
  ASM_REWRITE_TAC[]);;

let EC_GOOD_AT_MODEL = prove
 (`!p a1 a2 a3 a4 a6 b1 b2 b3 b4 b6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_rational_model (a1,a2,a3,a4,a6) (b1,b2,b3,b4,b6)
        ==> (ec_good_at p (b1,b2,b3,b4,b6) <=>
             ec_good_at p (a1,a2,a3,a4,a6)) /\
            (ec_semistable_at p (b1,b2,b3,b4,b6) <=>
             ec_semistable_at p (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP EC_RATIONAL_MODEL_TRANS) THEN
  ASM_REWRITE_TAC[ec_good_at; ec_semistable_at]);;

let EC_GOOD_AT_SELF = prove
 (`!p a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> (ec_good_reduction p (a1,a2,a3,a4,a6)
             ==> ec_good_at p (a1,a2,a3,a4,a6)) /\
            (ec_good_reduction p (a1,a2,a3,a4,a6) \/
             ec_multiplicative_reduction p (a1,a2,a3,a4,a6)
             ==> ec_semistable_at p (a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP EC_RATIONAL_MODEL_REFL) THEN
  REWRITE_TAC[ec_good_at; ec_semistable_at] THEN ASM_MESON_TAC[]);;

let EC_MULTIPLICATIVE_NOT_GOOD_AT = prove
 (`!p a1 a2 a3 a4 a6.
        prime p /\ ec_multiplicative_reduction p (a1,a2,a3,a4,a6)
        ==> ~ec_good_at p (a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                `a6:real`] EC_PMINIMAL_C4) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_multiplicative_reduction]) THEN
  ASM_REWRITE_TAC[ec_pminimal; ec_good_at; FORALL_PAIR_THM;
                  EXISTS_PAIR_THM; ec_rational_model; ec_good_reduction] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`u:real`; `r:real`; `s:real`; `t:real`; `p1:real`; `p1':real`;
    `p1'':real`; `p1''':real`; `p2:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Frey curve is semistable, with conductor rad(abc).                    *)
(* ------------------------------------------------------------------------- *)

let FREY_CONDUCTOR = prove
 (`!p a b c:int.
        prime p /\ 5 <= p /\ a pow p + b pow p = c pow p /\
        ~(a * b * c = &0) /\ coprime(a,b)
        ==> ?A B:int.
              (A * B * (A + B)) pow 2 = (a * b * c) pow (2 * p) /\
              !l. prime l
                  ==> ec_semistable_at l
                        (&0,real_of_int(B - A),&0,real_of_int(--(A * B)),&0) /\
                      (ec_good_at l
                        (&0,real_of_int(B - A),&0,
                         real_of_int(--(A * B)),&0) <=>
                       ~((&l:int) divides a * b * c))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FREY_SEMISTABLE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`A:int`; `B:int`; `a2:int`; `a4:int`] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`A:int`; `B:int`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`l:num`; `&0`; `real_of_int(B - A)`; `&0`;
                `real_of_int(--(A * B))`; `&0`; `&1`; `real_of_int a2`; `&0`;
                `real_of_int a4`; `&0`] EC_GOOD_AT_MODEL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RATIONAL_NUM; RATIONAL_REAL_OF_INT; ec_rational_model] THEN
    MAP_EVERY EXISTS_TAC [`&2`; `&0`; `&1`; `&0`] THEN
    ASM_REWRITE_TAC[RATIONAL_NUM; REAL_OF_NUM_EQ; ARITH_EQ];
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`l:num`; `&1`; `real_of_int a2`; `&0`; `real_of_int a4`;
                `&0`] EC_GOOD_AT_SELF) THEN
  REWRITE_TAC[RATIONAL_NUM; RATIONAL_REAL_OF_INT] THEN
  COND_CASES_TAC THEN ASM_SMT_TAC[EC_MULTIPLICATIVE_NOT_GOOD_AT]);;

let ec_semistable_conductor = new_definition
 `ec_semistable_conductor a =
        nproduct {p | prime p /\ ~ec_good_at p a} (\p. p)`;;

let FREY_CONDUCTOR_RAD = prove
 (`!p a b c:int.
        prime p /\ 5 <= p /\ a pow p + b pow p = c pow p /\
        ~(a * b * c = &0) /\ coprime(a,b)
        ==> ?A B:int.
              (A * B * (A + B)) pow 2 = (a * b * c) pow (2 * p) /\
              (!l. prime l
                   ==> ec_semistable_at l
                        (&0,real_of_int(B - A),&0,
                         real_of_int(--(A * B)),&0)) /\
              ec_semistable_conductor
               (&0,real_of_int(B - A),&0,real_of_int(--(A * B)),&0) =
              nproduct {l | prime l /\ (&l:int) divides a * b * c} (\l. l)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FREY_CONDUCTOR) THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ec_semistable_conductor] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_minimal_iface;;
type_invention_error := ellport_minimal_tie;;
