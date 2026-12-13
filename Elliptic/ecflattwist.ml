(* ========================================================================= *)
(* Quadratic twists and flat Galois modules, and the reduction of E[n] flat  *)
(* at a prime of multiplicative reduction to the Tate curve (the twist       *)
(* step):                                                                    *)
(*                                                                           *)
(*   for s^2 = d, E[n] of ec_twist d E and of E are isomorphic, the Galois   *)
(*   action changing by the sign of g s / s (EC_TWIST_TORS_ISOMORPHISM)      *)
(*   for a model over Z_p (p odd) and a unit d of Z_p, the twist by d of a   *)
(*   flat E[n](c) is flat (EC_FLAT_GALOIS_MODULE_TWIST, by                   *)
(*   FLAT_GALOIS_MODULE_QUADRATIC_TWIST)                                     *)
(*   for an integer model with multiplicative reduction at an odd p and q    *)
(*   its Tate parameter, E[n](c) is flat over Z_p if E_q[n](c) is            *)
(*   (EC_FLAT_GALOIS_MODULE_MULTIPLICATIVE_OF_TATE)                          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectateloc.ml";;
needs "Elliptic/ecflatadic.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecflattwist_iface = !the_interface;;
let ellport_ecflattwist_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* E[n] of a quadratic twist.                                                *)
(* ------------------------------------------------------------------------- *)

(* The twist by s^2 goes back to the curve by (2 s, 0, a1 s, 4 a3 s^3).      *)

let TWI_COV_TWIST = prove
 (`!(c:C ring) b1 b2 b3 b4 b6 s.
        field c /\ ~(ring_of_num c 2 = ring_0 c) /\
        b1 IN ring_carrier c /\ b2 IN ring_carrier c /\ b3 IN ring_carrier c /\
        b4 IN ring_carrier c /\ b6 IN ring_carrier c /\
        s IN ring_carrier c /\ ~(s = ring_0 c)
        ==> ec_cov(c,ec_twist c (ring_mul c s s) (b1,b2,b3,b4,b6))
                  (ring_mul c (ring_of_num c 2) s,ring_0 c,ring_mul c b1 s,
                   ring_mul c (ring_of_num c 4)
                    (ring_mul c b3 (ring_pow c s 3))) =
            (c,b1,b2,b3,b4,b6)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_mul c (ring_of_num c 2) s = ring_0 (c:C ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[ec_twist; ec_cov; PAIR_EQ; ec_b2; ec_b4; ec_b6] THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_MUL; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`c:C ring`; `ring_mul c (ring_of_num c 2) s:C`]
    FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`c:C ring`; `ring_mul c (ring_of_num c 2) s:C`] RING_INV) THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
  SPEC_TAC(`ring_inv c (ring_mul c (ring_of_num c 2) s):C`,`v:C`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* A change of variables onto a nonsingular curve is an isomorphism of the   *)
(* groups E[n].                                                              *)

let TWI_COV_TORS_ISO = prove
 (`!(c:C ring) a1 a2 a3 a4 a6 e1 e2 e3 e4 e6 u r s t n.
        field c /\
        a1 IN ring_carrier c /\ a2 IN ring_carrier c /\ a3 IN ring_carrier c /\
        a4 IN ring_carrier c /\ a6 IN ring_carrier c /\
        u IN ring_carrier c /\ r IN ring_carrier c /\ s IN ring_carrier c /\
        t IN ring_carrier c /\ ~(u = ring_0 c) /\
        ~(ec_disc(c,e1,e2,e3,e4,e6) = ring_0 c) /\
        ec_cov(c,a1,a2,a3,a4,a6) (u,r,s,t) = (c,e1,e2,e3,e4,e6)
        ==> group_isomorphism
             (subgroup_generated (ec_group(c,a1,a2,a3,a4,a6))
                                 (ec_tors(c,a1,a2,a3,a4,a6) n),
              subgroup_generated (ec_group(c,e1,e2,e3,e4,e6))
                                 (ec_tors(c,e1,e2,e3,e4,e6) n))
             (ec_cov_point c (u,r,s,t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_SUBGROUPS THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `a1:C`; `a2:C`; `a3:C`; `a4:C`; `a6:C`;
                   `u:C`; `r:C`; `s:C`; `t:C`] EC_COV_GROUP_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(ec_disc(c,a1,a2,a3,a4,a6) = ring_0 (c:C ring))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `a1:C`; `a2:C`; `a3:C`; `a4:C`; `a6:C`;
                     `u:C`; `r:C`; `s:C`; `t:C`] EC_COV_INVARIANTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_CASES_TAC `ec_disc(c,a1,a2,a3,a4,a6) = ring_0 (c:C ring)` THEN
      ASM_REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; RING_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `a1:C`; `a2:C`; `a3:C`; `a4:C`; `a6:C`;
                   `n:num`] EC_TORS_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[subgroup_of];
    MATCH_MP_TAC QGB_EC_COV_TORS THEN ASM_REWRITE_TAC[]]);;

(* An endomorphism g fixing a1 and a3 carries the change of variables for s  *)
(* to the one for g s.                                                       *)

let TWI_COV_POINT_MAP = prove
 (`!(c:C ring) (g:C->C) b1 b3 s x y.
        field c /\ ring_homomorphism(c,c) g /\
        b1 IN ring_carrier c /\ b3 IN ring_carrier c /\ s IN ring_carrier c /\
        g b1 = b1 /\ g b3 = b3 /\ x IN ring_carrier c /\ y IN ring_carrier c
        ==> ec_map g
             (ec_cov_point c
               (ring_mul c (ring_of_num c 2) s,ring_0 c,ring_mul c b1 s,
                ring_mul c (ring_of_num c 4) (ring_mul c b3 (ring_pow c s 3)))
               (SOME(x,y))) =
            ec_cov_point c
             (ring_mul c (ring_of_num c 2) (g s),ring_0 c,ring_mul c b1 (g s),
              ring_mul c (ring_of_num c 4)
               (ring_mul c b3 (ring_pow c (g s) 3)))
             (SOME(g x,g y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov_point; ec_map; option_INJ; PAIR_EQ] THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
    `ring_homomorphism(c,c) (g:C->C)`) `field(c:C ring)` THEN
  ASM_REWRITE_TAC[]);;

(* If g fixes s^2 but not s, then g s = -s.                                  *)

let TWI_SQRT_CONJ = prove
 (`!(c:C ring) (g:C->C) s.
        field c /\ ring_homomorphism(c,c) g /\ s IN ring_carrier c /\
        g(ring_mul c s s) = ring_mul c s s /\ ~(g s = s)
        ==> g s = ring_neg c s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:C->C) s IN ring_carrier c` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul c ((g:C->C) s) (g s) = ring_mul c s s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `g:C->C`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`s:C`; `s:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `(g:C->C) s`; `s:C`]
    INTEGRAL_DOMAIN_SQUARE_EQ) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW_2]);;

(* The change of variables for -s is the one for s followed by negation.     *)

let TWI_COV_POINT_NEG = prove
 (`!(c:C ring) b1 b2 b3 b4 b6 s x y.
        field c /\ ~(ring_of_num c 2 = ring_0 c) /\
        b1 IN ring_carrier c /\ b3 IN ring_carrier c /\
        s IN ring_carrier c /\ ~(s = ring_0 c) /\
        x IN ring_carrier c /\ y IN ring_carrier c
        ==> ec_cov_point c
             (ring_mul c (ring_of_num c 2) s,ring_0 c,ring_mul c b1 s,
              ring_mul c (ring_of_num c 4) (ring_mul c b3 (ring_pow c s 3)))
             (SOME(x,y)) =
            ec_neg(c,b1,b2,b3,b4,b6)
             (ec_cov_point c
               (ring_mul c (ring_of_num c 2) (ring_neg c s),ring_0 c,
                ring_mul c b1 (ring_neg c s),
                ring_mul c (ring_of_num c 4)
                 (ring_mul c b3 (ring_pow c (ring_neg c s) 3)))
               (SOME(x,y)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov_point; ec_neg; option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN
   `~(ring_mul c (ring_of_num c 2) s = ring_0 (c:C ring)) /\
    ~(ring_mul c (ring_of_num c 2) (ring_neg c s) = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM; RING_NEG; RING_NEG_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  ASM_SIMP_TAC[RING_INV_POW; RING_MUL; RING_OF_NUM; RING_NEG] THEN
  MP_TAC(ISPECL [`c:C ring`; `ring_mul c (ring_of_num c 2) s:C`]
    FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`c:C ring`; `ring_mul c (ring_of_num c 2) s:C`] RING_INV) THEN
  MP_TAC(ISPECL [`c:C ring`;
                 `ring_mul c (ring_of_num c 2) (ring_neg c s):C`]
    FIELD_MUL_RINV) THEN
  MP_TAC(ISPECL [`c:C ring`;
                 `ring_mul c (ring_of_num c 2) (ring_neg c s):C`]
    RING_INV) THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_NEG] THEN
  SPEC_TAC(`ring_inv c (ring_mul c (ring_of_num c 2) (ring_neg c s)):C`,
           `w:C`) THEN
  SPEC_TAC(`ring_inv c (ring_mul c (ring_of_num c 2) s):C`,`v:C`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_TWIST_TORS_ISOMORPHISM = prove
 (`!(c:C ring) b1 b2 b3 b4 b6 d s n.
        field c /\ ~(ring_of_num c 2 = ring_0 c) /\
        b1 IN ring_carrier c /\ b2 IN ring_carrier c /\ b3 IN ring_carrier c /\
        b4 IN ring_carrier c /\ b6 IN ring_carrier c /\
        ~(ec_disc(c,b1,b2,b3,b4,b6) = ring_0 c) /\
        s IN ring_carrier c /\ ~(s = ring_0 c) /\ ring_mul c s s = d
        ==> ?f. group_isomorphism
                 (subgroup_generated
                   (ec_group(c,ec_twist c d (b1,b2,b3,b4,b6)))
                   (ec_tors(c,ec_twist c d (b1,b2,b3,b4,b6)) n),
                  subgroup_generated (ec_group(c,b1,b2,b3,b4,b6))
                                     (ec_tors(c,b1,b2,b3,b4,b6) n)) f /\
                !g R. ring_automorphism c g /\
                      g b1 = b1 /\ g b2 = b2 /\ g b3 = b3 /\ g b4 = b4 /\
                      g b6 = b6 /\ g d = d /\
                      R IN ec_tors(c,ec_twist c d (b1,b2,b3,b4,b6)) n
                      ==> f(ec_map g R) =
                          if g s = s then ec_map g (f R)
                          else ec_neg(c,b1,b2,b3,b4,b6) (ec_map g (f R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `ec_b2(c,b1,b2,b3,b4,b6) IN ring_carrier c /\
    ec_b4(c,b1,b2,b3,b4,b6) IN ring_carrier c /\
    ec_b6(c,b1,b2,b3,b4,b6) IN ring_carrier (c:C ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `b1:C`; `b2:C`; `b3:C`; `b4:C`; `b6:C`; `s:C`]
    TWI_COV_TWIST) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ec_twist] THEN DISCH_TAC THEN
  EXISTS_TAC
   `ec_cov_point c
     (ring_mul c (ring_of_num c 2) s,ring_0 c,ring_mul c b1 s,
      ring_mul c (ring_of_num c 4) (ring_mul c b3 (ring_pow c s 3))):
    (C#C)option->(C#C)option` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TWI_COV_TORS_ISO THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM];
    ALL_TAC] THEN
  X_GEN_TAC `g:C->C` THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_map; ec_cov_point; ec_neg; COND_ID]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
  REWRITE_TAC[ec_tors; IN_ELIM_THM; ec_curve] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (g:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->C) x IN ring_carrier c /\ g y IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 ec_map] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->C`; `b1:C`; `b3:C`; `s:C`; `x:C`; `y:C`]
    TWI_COV_POINT_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->C`; `s:C`] TWI_SQRT_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC TWI_COV_POINT_NEG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Flatness under twists by units of Z_p.                                    *)
(* ------------------------------------------------------------------------- *)

(* The twist commutes with ring homomorphisms.                               *)

let TWF_TWIST_MAP = prove
 (`!(r:A ring) (k:B ring) u d a1 a2 a3 a4 a6 t1 t2 t3 t4 t6.
        ring_homomorphism(r,k) u /\ d IN ring_carrier r /\
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\ a3 IN ring_carrier r /\
        a4 IN ring_carrier r /\ a6 IN ring_carrier r /\
        ec_twist r d (a1,a2,a3,a4,a6) = (t1,t2,t3,t4,t6)
        ==> ec_twist k (u d) (u a1,u a2,u a3,u a4,u a6) =
            (u t1,u t2,u t3,u t4,u t6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_twist; PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && is_var(rhs(concl th))))) THEN
  REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN
  REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th []));;

(* Over a PID r inside a field c with Galois descent, 2 and d units of r    *)
(* and s^2 = u d in c: if E[n](c) is a flat Galois module over r, so is the  *)
(* twist's E[n](c).                                                          *)

let TWF_FLAT_GENERIC = prove
 (`!(r:A ring) (c:C ring) u b1 b2 b3 b4 b6 d s n.
        PID r /\ field c /\ ring_monomorphism(r,c) u /\
        (!y. y IN ring_carrier c /\
             (!g. g IN group_carrier(galois_group(r,c) u) ==> g y = y)
             ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                       ~(b = ring_0 r) /\ ring_mul c (u b) y = u a) /\
        ring_unit r (ring_of_num r 2) /\ ring_unit r d /\
        b1 IN ring_carrier r /\ b2 IN ring_carrier r /\ b3 IN ring_carrier r /\
        b4 IN ring_carrier r /\ b6 IN ring_carrier r /\
        ~(ec_disc(r,b1,b2,b3,b4,b6) = ring_0 r) /\ ~(n = 0) /\
        s IN ring_carrier c /\ ring_mul c s s = u d /\
        flat_galois_module (r,c) u
         (subgroup_generated (ec_group(c,u b1,u b2,u b3,u b4,u b6))
                             (ec_tors(c,u b1,u b2,u b3,u b4,u b6) n))
         (\g. ec_map g)
        ==> flat_galois_module (r,c) u
             (subgroup_generated
               (ec_group(c,ec_twist c (u d) (u b1,u b2,u b3,u b4,u b6)))
               (ec_tors(c,ec_twist c (u d) (u b1,u b2,u b3,u b4,u b6)) n))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num r 2 = ring_0 (r:A ring)) /\ ~(d = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_0; TRIVIAL_RING_10; INTEGRAL_DOMAIN_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t1 t2 t3 t4 t6. ec_twist r d (b1,b2,b3,b4,b6) = (t1,t2,t3,t4,t6:A)`
  (X_CHOOSE_THEN `t1:A` (X_CHOOSE_THEN `t2:A` (X_CHOOSE_THEN `t3:A`
    (X_CHOOSE_THEN `t4:A` (X_CHOOSE_THEN `t6:A` (LABEL_TAC "twr"))))))
  THENL [REWRITE_TAC[ec_twist; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `t1 IN ring_carrier r /\ t2 IN ring_carrier r /\ t3 IN ring_carrier r /\
    t4 IN ring_carrier r /\ (t6:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "twr" (MP_TAC o REWRITE_RULE[ec_twist; PAIR_EQ]) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[ec_b2; ec_b4; ec_b6] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(r,t1,t2,t3,t4,t6) = ring_0 (r:A ring))`
  ASSUME_TAC THENL
   [USE_THEN "twr" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[EC_TWIST_DISC] THEN
    SUBGOAL_THEN `ring_of_num r 4096 = ring_pow r (ring_of_num r 2) 12:A`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_NUM_EXP] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                 RING_POW; RING_MUL; RING_OF_NUM; EC_INVARIANTS_IN_CARRIER;
                 ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `d:A`; `b1:A`; `b2:A`;
                 `b3:A`; `b4:A`; `b6:A`; `t1:A`; `t2:A`; `t3:A`; `t4:A`;
                 `t6:A`] TWF_TWIST_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "twc") THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (u:A->C) x IN ring_carrier c`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num c 2 = ring_0 (c:C ring)) /\ ~((u:A->C) d = ring_0 c) /\
    ~(ec_disc(c,u b1,u b2,u b3,u b4,u b6) = ring_0 c) /\
    ~(ec_disc(c,u t1,u t2,u t3,u t4,u t6) = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `2` o MATCH_MP
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `ring_of_num r 2:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `d:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `b1:A`; `b2:A`;
                   `b3:A`; `b4:A`; `b6:A`] EC_DISC_MONOMORPHISM) THEN
    MP_TAC(ISPECL [`r:A ring`; `c:C ring`; `u:A->C`; `t1:A`; `t2:A`;
                   `t3:A`; `t4:A`; `t6:A`] EC_DISC_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s = ring_0 (c:C ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_mul c s s = (u:A->C) d` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r,c) (u:A->C))
        ==> ring_automorphism c g /\
            (!x. x IN ring_carrier r ==> g(u x) = u x)`
  (LABEL_TAC "gal") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`u:A->C`; `g:C->C`; `r:A ring`; `c:C ring`]
        GALOIS_GROUP_FIXES) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `(u:A->C) b1`; `(u:A->C) b2`; `(u:A->C) b3`;
                 `(u:A->C) b4`; `(u:A->C) b6`; `n:num`] RVF_MODULE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "carE") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "invE") (CONJUNCTS_THEN2
   (LABEL_TAC "abE") (CONJUNCTS_THEN2 (LABEL_TAC "finE") (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL [`c:C ring`; `(u:A->C) t1`; `(u:A->C) t2`; `(u:A->C) t3`;
                 `(u:A->C) t4`; `(u:A->C) t6`; `n:num`] RVF_MODULE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "carT" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r,c) (u:A->C))
        ==> group_homomorphism
             (subgroup_generated (ec_group(c,u b1,u b2,u b3,u b4,u b6))
                                 (ec_tors(c,u b1,u b2,u b3,u b4,u b6) n),
              subgroup_generated (ec_group(c,u b1,u b2,u b3,u b4,u b6))
                                 (ec_tors(c,u b1,u b2,u b3,u b4,u b6) n))
             (ec_map g) /\
            group_homomorphism
             (subgroup_generated (ec_group(c,u t1,u t2,u t3,u t4,u t6))
                                 (ec_tors(c,u t1,u t2,u t3,u t4,u t6) n),
              subgroup_generated (ec_group(c,u t1,u t2,u t3,u t4,u t6))
                                 (ec_tors(c,u t1,u t2,u t3,u t4,u t6) n))
             (ec_map g)`
  (LABEL_TAC "hom") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "gal" (MP_TAC o SPEC `g:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RVF_GALOIS_HOM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `c:C ring`; `u:A->C`;
    `subgroup_generated (ec_group(c,(u:A->C) b1,u b2,u b3,u b4,u b6))
                        (ec_tors(c,u b1,u b2,u b3,u b4,u b6) n)`;
    `\g:C->C. ec_map g`; `d:A`; `s:C`] FLAT_GALOIS_MODULE_QUADRATIC_TWIST) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN USE_THEN "hom" (MP_TAC o SPEC `g:C->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "flat2" o BETA_RULE)] THEN
  MP_TAC(ISPECL [`c:C ring`; `(u:A->C) b1`; `(u:A->C) b2`; `(u:A->C) b3`;
                 `(u:A->C) b4`; `(u:A->C) b6`; `(u:A->C) d`; `s:C`; `n:num`]
    EC_TWIST_TORS_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "twc" SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(C#C)option->(C#C)option`
    (CONJUNCTS_THEN2 (LABEL_TAC "iso") (LABEL_TAC "eqv"))) THEN
  USE_THEN "iso" (fun iso -> USE_THEN "flat2" (fun fl ->
    MATCH_MP_TAC(MATCH_MP (MATCH_MP (MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FTN_FLAT_ISO_INV)
      (ASSUME `ring_homomorphism(r,c) (u:A->C)`)) fl) iso))) THEN
  MAP_EVERY X_GEN_TAC [`g:C->C`; `x:(C#C)option`] THEN BETA_TAC THEN
  USE_THEN "carT" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  USE_THEN "gal" (MP_TAC o SPEC `g:C->C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism] o CONJUNCT2 o C MATCH_MP
      (ASSUME `g IN group_carrier(galois_group(r,c) (u:A->C))`)) THEN
    USE_THEN "carT" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "invE" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "eqv" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* For a model over Z_p (p odd) and a unit d of Z_p: if E[n](c) is a flat   *)
(* Galois module over Z_p, so is the twist's E[n](c).                       *)

let EC_FLAT_GALOIS_MODULE_TWIST = prove
 (`!p n (c:C ring) h b1 b2 b3 b4 b6 d.
        prime p /\ ~(p = 2) /\ ~(n = 0) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        b1 IN ring_carrier(padic_integer_ring p) /\
        b2 IN ring_carrier(padic_integer_ring p) /\
        b3 IN ring_carrier(padic_integer_ring p) /\
        b4 IN ring_carrier(padic_integer_ring p) /\
        b6 IN ring_carrier(padic_integer_ring p) /\
        ring_unit (padic_integer_ring p) d /\
        ~(ec_disc(padic_integer_ring p,b1,b2,b3,b4,b6) =
          ring_0(padic_integer_ring p)) /\
        flat_galois_module
         (padic_integer_ring p,c) (h o padic_integer_inclusion p)
         (subgroup_generated
           (ec_group(c,(h o padic_integer_inclusion p) b1,
                       (h o padic_integer_inclusion p) b2,
                       (h o padic_integer_inclusion p) b3,
                       (h o padic_integer_inclusion p) b4,
                       (h o padic_integer_inclusion p) b6))
           (ec_tors(c,(h o padic_integer_inclusion p) b1,
                      (h o padic_integer_inclusion p) b2,
                      (h o padic_integer_inclusion p) b3,
                      (h o padic_integer_inclusion p) b4,
                      (h o padic_integer_inclusion p) b6) n))
         (\g. ec_map g)
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,ec_twist c ((h o padic_integer_inclusion p) d)
                             ((h o padic_integer_inclusion p) b1,
                              (h o padic_integer_inclusion p) b2,
                              (h o padic_integer_inclusion p) b3,
                              (h o padic_integer_inclusion p) b4,
                              (h o padic_integer_inclusion p) b6)))
               (ec_tors(c,ec_twist c ((h o padic_integer_inclusion p) d)
                            ((h o padic_integer_inclusion p) b1,
                             (h o padic_integer_inclusion p) b2,
                             (h o padic_integer_inclusion p) b3,
                             (h o padic_integer_inclusion p) b4,
                             (h o padic_integer_inclusion p) b6)) n))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    galois_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_INTEGER_RING_EMBEDDED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`c:C ring`;
                 `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                   padic_integer_inclusion p) d`; `2:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `padic_integer_ring p` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_UNIT_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN `s:C` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ring_mul c s s =
    ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p) d`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM RING_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `PID(padic_integer_ring p)` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_SIMP_TAC[DVR];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` GMC_TWO_UNIT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`padic_integer_ring p`; `c:C ring`;
    `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
     padic_integer_inclusion p`;
    `b1:num->int->bool`; `b2:num->int->bool`; `b3:num->int->bool`;
    `b4:num->int->bool`; `b6:num->int->bool`; `d:num->int->bool`; `s:C`;
    `n:num`] TWF_FLAT_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `padic_number_field p`;
                 `c:C ring`; `padic_integer_inclusion p`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `y:C`] FIELD_OF_FRACTIONS_GALOIS_DESCENT) THEN
  ASM_SIMP_TAC[PADIC_NUMBER_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Multiplicative reduction: from E_q[n] to E[n].                            *)
(* ------------------------------------------------------------------------- *)

(* The Galois group of l over r (through h o i) fixes h(k) for k the        *)
(* fraction field of r (through i): x = a / b with a, b in r.               *)

let TWM_GALOIS_FRACTIONS = prove
 (`!(r:A ring) (k:B ring) (l:C ring) i h g.
        field_of_fractions(r,k) i /\ field l /\ ring_monomorphism(k,l) h /\
        g IN group_carrier(galois_group(r,l) (h o i))
        ==> g IN group_carrier(galois_group(k,l) h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[field_of_fractions; IN_GALOIS_GROUP; o_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (g:C->C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:B->C) /\
                ring_homomorphism(r,k) (i:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(i:A->B) a IN ring_carrier k /\ (i:A->B) b IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->C) x IN ring_carrier l /\ h((i:A->B) b) IN ring_carrier l /\
    (g:C->C)(h x) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:B->C)((i:A->B) b) = ring_0 l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `h:B->C`; `(i:A->B) b`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `i:A->B`; `b:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:B->C)((i:A->B) b)) (h x) = h(i a)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [SYM th]) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `h:B->C`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`l:C ring`; `(h:B->C)((i:A->B) b)`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `g:C->C` o check (fun th ->
    concl th = `ring_mul l ((h:B->C)((i:A->B) b)) (h x) = h(i a)`)) THEN
  MP_TAC(ISPECL [`l:C ring`; `l:C ring`; `g:C->C`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[]);;

(* Flatness of E[n] transfers along a change of variables over the fraction *)
(* field k of r, mapped into the field c by h.                              *)

let TWM_FLAT_COV = prove
 (`!(r:A ring) (k:B ring) (c:C ring) i h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6
    u r1 s t n.
        field_of_fractions(r,k) i /\ field c /\ ring_monomorphism(k,c) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r1 IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\ ~(u = ring_0 k) /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r1,s,t) = (k,b1,b2,b3,b4,b6) /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        flat_galois_module (r,c) (h o i)
         (subgroup_generated (ec_group(c,h a1,h a2,h a3,h a4,h a6))
                             (ec_tors(c,h a1,h a2,h a3,h a4,h a6) n))
         (\g. ec_map g)
        ==> flat_galois_module (r,c) (h o i)
             (subgroup_generated (ec_group(c,h b1,h b2,h b3,h b4,h b6))
                                 (ec_tors(c,h b1,h b2,h b3,h b4,h b6) n))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring) /\ ring_monomorphism(r:A ring,k) i`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:B->C`; `a1:B`; `a2:B`; `a3:B`;
                 `a4:B`; `a6:B`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `u:B`; `r1:B`; `s:B`; `t:B`; `n:num`]
    EC_COV_GALOIS_EQUIVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "eqv"))) THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,c:C ring) h /\
                ring_homomorphism(r:A ring,c) (h o i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:B->C) a1 IN ring_carrier c /\ h a2 IN ring_carrier c /\
    h a3 IN ring_carrier c /\ h a4 IN ring_carrier c /\
    h a6 IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc(c,(h:B->C) a1,h a2,h a3,h a4,h a6) = ring_0 c)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:B->C`; `a1:B`; `a2:B`;
                   `a3:B`; `a4:B`; `a6:B`] EC_DISC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `c:C ring`; `h:B->C`;
                   `ec_disc(k,a1,a2,a3,a4,a6):B`] RING_MONOMORPHISM_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
      RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_tors(c,(h:B->C) a1,h a2,h a3,h a4,h a6) n subgroup_of
    ec_group(c,h a1,h a2,h a3,h a4,h a6)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `c:C ring`; `(h:B->C) o (i:A->B)`;
    `subgroup_generated (ec_group(c,(h:B->C) a1,h a2,h a3,h a4,h a6))
                        (ec_tors(c,(h:B->C) a1,h a2,h a3,h a4,h a6) n)`;
    `\g:C->C. ec_map g`;
    `subgroup_generated (ec_group(c,(h:B->C) b1,h b2,h b3,h b4,h b6))
                        (ec_tors(c,(h:B->C) b1,h b2,h b3,h b4,h b6) n)`;
    `\g:C->C. ec_map g`;
    `ec_cov_point c ((h:B->C) u,h r1,h s,h t)`]
   FLAT_GALOIS_MODULE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_SUBGROUPS THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subgroup_of];
    MAP_EVERY X_GEN_TAC [`g:C->C`; `x:(C#C)option`] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "eqv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TWM_GALOIS_FRACTIONS THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `i:A->B`] THEN ASM_REWRITE_TAC[]]);;

(* The twist as a literal 5-tuple (0,t2,0,t4,t6), and its image under a     *)
(* ring homomorphism.                                                       *)

let TWM_TWIST_FORM = prove
 (`!(k:A ring) d b1 b2 b3 b4 b6.
        d IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k
        ==> ?t2 t4 t6.
              ec_twist k d (b1,b2,b3,b4,b6) = (ring_0 k,t2,ring_0 k,t4,t6) /\
              t2 IN ring_carrier k /\ t4 IN ring_carrier k /\
              t6 IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k d (ec_b2(k,b1,b2,b3,b4,b6)):A`;
    `ring_mul k (ring_of_num k 8)
      (ring_mul k (ring_pow k d 2) (ec_b4(k,b1,b2,b3,b4,b6))):A`;
    `ring_mul k (ring_of_num k 16)
      (ring_mul k (ring_pow k d 3) (ec_b6(k,b1,b2,b3,b4,b6))):A`] THEN
  REWRITE_TAC[ec_twist; ec_b2; ec_b4; ec_b6] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* In a local ring of characteristic 0, the j-equation of an integer model  *)
(* with Delta <> 0 and the Tate curve (1,0,0,x4,x6), x4 and x6 in the       *)
(* maximal ideal, forces Delta(E_q) <> 0 (c4(E_q) is a unit).               *)

let TWM_TATE_DISC_NZ = prove
 (`!(r:A ring) m A1 A2 A3 A4 A6 x4 x6.
        local_ring r /\ maximal_ideal r m /\ ring_char r = 0 /\
        x4 IN m /\ x6 IN m /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ring_mul r
         (ring_pow r (ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6)) 3)
         (ring_of_int r (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
        ring_mul r
         (ring_of_int r (ec_c4(integer_ring,A1,A2,A3,A4,A6) pow 3))
         (ec_disc(r,ring_1 r,ring_0 r,ring_0 r,x4,x6))
        ==> ~(ec_disc(r,ring_1 r,ring_0 r,ring_0 r,x4,x6) = ring_0 r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x4:A) IN ring_carrier r /\ (x6:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `x4:A`; `x6:A`]
    TPW_TATE_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `3:num` o
    MATCH_MP RING_UNIT_POW o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IMP_REGULAR) THEN
  UNDISCH_TAC `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)` THEN
  REWRITE_TAC[GSYM INT_DIVIDES_ZERO] THEN
  SUBGOAL_THEN `&0:int = &(ring_char(r:A ring))` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_OF_INT_EQ_0] THEN
  MATCH_MP_TAC RING_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `ring_pow (r:A ring) (ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6)) 3`] THEN
  ASM_REWRITE_TAC[RING_OF_INT; RING_0] THEN
  UNDISCH_TAC
   `ring_mul r
     (ring_pow r (ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6)) 3)
     (ring_of_int r (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
    ring_mul r
     (ring_of_int r (ec_c4(integer_ring,A1,A2,A3,A4,A6) pow 3))
     (ec_disc(r,ring_1 r,ring_0 r,ring_0 r,x4,x6)):A` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_pow r (ec_c4(r,ring_1 r,ring_0 r,ring_0 r,x4,x6)) 3
    IN ring_carrier(r:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POW THEN REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN
    RING_CARRIER_TAC;
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT]]);;

(* An integer model with Delta <> 0 stays nonsingular in characteristic 0.  *)

(* The theorem for abstract Tate coefficients x4, x6 and twist parameter d. *)

let TWM_MAIN = prove
 (`!p n (c:C ring) h A1 A2 A3 A4 A6 x4 x6 d.
        prime p /\ ~(p = 2) /\ ~(n = 0) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        x4 IN ring_carrier(padic_integer_ring p) /\
        x6 IN ring_carrier(padic_integer_ring p) /\
        ~(ec_disc(padic_integer_ring p,ring_1(padic_integer_ring p),
                  ring_0(padic_integer_ring p),ring_0(padic_integer_ring p),
                  x4,x6) = ring_0(padic_integer_ring p)) /\
        ring_unit (padic_integer_ring p) d /\
        ec_isomorphic
         (padic_number_field p,
          ring_of_int (padic_number_field p) A1,
          ring_of_int (padic_number_field p) A2,
          ring_of_int (padic_number_field p) A3,
          ring_of_int (padic_number_field p) A4,
          ring_of_int (padic_number_field p) A6)
         (padic_number_field p,
          ec_twist (padic_number_field p) (padic_integer_inclusion p d)
           (ring_1(padic_number_field p),ring_0(padic_number_field p),
            ring_0(padic_number_field p),padic_integer_inclusion p x4,
            padic_integer_inclusion p x6)) /\
        flat_galois_module
         (padic_integer_ring p,c) (h o padic_integer_inclusion p)
         (subgroup_generated
           (ec_group(c,ring_1 c,ring_0 c,ring_0 c,
                     (h o padic_integer_inclusion p) x4,
                     (h o padic_integer_inclusion p) x6))
           (ec_tors(c,ring_1 c,ring_0 c,ring_0 c,
                    (h o padic_integer_inclusion p) x4,
                    (h o padic_integer_inclusion p) x6) n))
         (\g. ec_map g)
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                           ring_of_int c A4,ring_of_int c A6))
               (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                          ring_of_int c A4,ring_of_int c A6) n))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(padic_number_field p) /\
    ring_monomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_of_fractions(padic_integer_ring p,padic_number_field p)
     (padic_integer_inclusion p)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[PADIC_NUMBER_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,padic_number_field p)
     (padic_integer_inclusion p) /\
    ring_homomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `n:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `ring_1(padic_integer_ring p)`; `ring_0(padic_integer_ring p)`;
    `ring_0(padic_integer_ring p)`; `x4:num->int->bool`;
    `x6:num->int->bool`; `d:num->int->bool`]
   EC_FLAT_GALOIS_MODULE_TWIST) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                                    MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN
  SUBGOAL_THEN
   `padic_integer_inclusion p d IN ring_carrier(padic_number_field p) /\
    padic_integer_inclusion p x4 IN ring_carrier(padic_number_field p) /\
    padic_integer_inclusion p x6 IN ring_carrier(padic_number_field p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `padic_integer_inclusion p d`;
    `ring_1(padic_number_field p)`; `ring_0(padic_number_field p)`;
    `ring_0(padic_number_field p)`; `padic_integer_inclusion p x4`;
    `padic_integer_inclusion p x6`] TWM_TWIST_FORM) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:(num->int->bool)#(num->int->bool)->bool`
   (X_CHOOSE_THEN `t4:(num->int->bool)#(num->int->bool)->bool`
   (X_CHOOSE_THEN `t6:(num->int->bool)#(num->int->bool)->bool`
    STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `padic_integer_inclusion p d`;
    `ring_1(padic_number_field p)`; `ring_0(padic_number_field p)`;
    `ring_0(padic_number_field p)`; `padic_integer_inclusion p x4`;
    `padic_integer_inclusion p x6`; `ring_0(padic_number_field p)`;
    `t2:(num->int->bool)#(num->int->bool)->bool`;
    `ring_0(padic_number_field p)`;
    `t4:(num->int->bool)#(num->int->bool)->bool`;
    `t6:(num->int->bool)#(num->int->bool)->bool`] TWF_TWIST_MAP) THEN
  ASM_REWRITE_TAC[RING_0; RING_1] THEN
  FIRST_ASSUM((fun hth -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 hth;
                                      MATCH_MP RING_HOMOMORPHISM_1 hth]) o
    check (fun th -> concl th =
     `ring_homomorphism(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`)) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "ec_isomorphic"))
        (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(ec_disc(padic_number_field p,ring_0(padic_number_field p),t2,
              ring_0(padic_number_field p),t4,t6) =
      ring_0(padic_number_field p))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_isomorphic]) THEN
    REWRITE_TAC[IN_EC_COVS] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(num->int->bool)#(num->int->bool)->bool`
     (X_CHOOSE_THEN `r:(num->int->bool)#(num->int->bool)->bool`
     (X_CHOOSE_THEN `s:(num->int->bool)#(num->int->bool)->bool`
     (X_CHOOSE_THEN `t:(num->int->bool)#(num->int->bool)->bool`
      STRIP_ASSUME_TAC)))) THEN
    MATCH_MP_TAC EC_COV_DISC_NZ THEN
    MAP_EVERY EXISTS_TAC
     [`ring_of_int (padic_number_field p) A1`;
      `ring_of_int (padic_number_field p) A2`;
      `ring_of_int (padic_number_field p) A3`;
      `ring_of_int (padic_number_field p) A4`;
      `ring_of_int (padic_number_field p) A6`;
      `u:(num->int->bool)#(num->int->bool)->bool`;
      `r:(num->int->bool)#(num->int->bool)->bool`;
      `s:(num->int->bool)#(num->int->bool)->bool`;
      `t:(num->int->bool)#(num->int->bool)->bool`] THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN MATCH_MP_TAC GXA_EC_DISC_INT THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_isomorphic
     (padic_number_field p,ring_0(padic_number_field p),t2,
      ring_0(padic_number_field p),t4,t6)
     (padic_number_field p,
      ring_of_int (padic_number_field p) A1,
      ring_of_int (padic_number_field p) A2,
      ring_of_int (padic_number_field p) A3,
      ring_of_int (padic_number_field p) A4,
      ring_of_int (padic_number_field p) A6)`
  MP_TAC THENL
   [MATCH_MP_TAC EC_ISOMORPHIC_SYM THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  REWRITE_TAC[ec_isomorphic; IN_EC_COVS] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(num->int->bool)#(num->int->bool)->bool`
   (X_CHOOSE_THEN `r:(num->int->bool)#(num->int->bool)->bool`
   (X_CHOOSE_THEN `s:(num->int->bool)#(num->int->bool)->bool`
   (X_CHOOSE_THEN `t:(num->int->bool)#(num->int->bool)->bool`
    STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`; `c:C ring`;
    `padic_integer_inclusion p`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `ring_0(padic_number_field p)`;
    `t2:(num->int->bool)#(num->int->bool)->bool`;
    `ring_0(padic_number_field p)`;
    `t4:(num->int->bool)#(num->int->bool)->bool`;
    `t6:(num->int->bool)#(num->int->bool)->bool`;
    `ring_of_int (padic_number_field p) A1`;
    `ring_of_int (padic_number_field p) A2`;
    `ring_of_int (padic_number_field p) A3`;
    `ring_of_int (padic_number_field p) A4`;
    `ring_of_int (padic_number_field p) A6`;
    `u:(num->int->bool)#(num->int->bool)->bool`;
    `r:(num->int->bool)#(num->int->bool)->bool`;
    `s:(num->int->bool)#(num->int->bool)->bool`;
    `t:(num->int->bool)#(num->int->bool)->bool`; `n:num`]
   TWM_FLAT_COV) THEN
  FIRST_ASSUM((fun hth ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 hth;
                MATCH_MP RING_HOMOMORPHISM_RING_OF_INT hth]) o
    check (fun th -> concl th =
     `ring_homomorphism(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)`)) THEN
  ASM_REWRITE_TAC[RING_0]);;

(* The main theorem.                                                        *)

let EC_FLAT_GALOIS_MODULE_MULTIPLICATIVE_OF_TATE = prove
 (`!p n (c:C ring) h A1 A2 A3 A4 A6 S4 S6 q.
        prime p /\ ~(p = 2) /\ ~(n = 0) /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        (&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        S4 IN ring_carrier(powser_ring integer_ring {0}) /\
        S4 monomial_1 = &0 /\
        S6 IN ring_carrier(powser_ring integer_ring {0}) /\
        S6 monomial_1 = &0 /\ S6 (monomial_var 0) = --(&1) /\
        q IN ideal_generated (padic_integer_ring p)
               {padic_integer_map p (&p)} /\
        ring_mul (padic_integer_ring p)
         (ring_pow (padic_integer_ring p)
           (ec_c4(padic_integer_ring p,ring_1(padic_integer_ring p),
                  ring_0(padic_integer_ring p),
                  ring_0(padic_integer_ring p),
                  powser_extend (integer_ring,padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                       {padic_integer_map p (&p)})
                    (ring_of_int (padic_integer_ring p))
                    (\i:num. q) S4,
                  powser_extend (integer_ring,padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                       {padic_integer_map p (&p)})
                    (ring_of_int (padic_integer_ring p))
                    (\i:num. q) S6)) 3)
         (ring_of_int (padic_integer_ring p)
           (ec_disc(integer_ring,A1,A2,A3,A4,A6))) =
        ring_mul (padic_integer_ring p)
         (ring_of_int (padic_integer_ring p)
           (ec_c4(integer_ring,A1,A2,A3,A4,A6) pow 3))
         (ec_disc(padic_integer_ring p,ring_1(padic_integer_ring p),
                  ring_0(padic_integer_ring p),
                  ring_0(padic_integer_ring p),
                  powser_extend (integer_ring,padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                       {padic_integer_map p (&p)})
                    (ring_of_int (padic_integer_ring p))
                    (\i:num. q) S4,
                  powser_extend (integer_ring,padic_integer_ring p)
                    (ideal_generated (padic_integer_ring p)
                       {padic_integer_map p (&p)})
                    (ring_of_int (padic_integer_ring p))
                    (\i:num. q) S6)) /\
        flat_galois_module
         (padic_integer_ring p,c) (h o padic_integer_inclusion p)
         (subgroup_generated
           (ec_group(c,ring_1 c,ring_0 c,ring_0 c,
                     (h o padic_integer_inclusion p)
                      (powser_extend (integer_ring,padic_integer_ring p)
                        (ideal_generated (padic_integer_ring p)
                           {padic_integer_map p (&p)})
                        (ring_of_int (padic_integer_ring p))
                        (\i:num. q) S4),
                     (h o padic_integer_inclusion p)
                      (powser_extend (integer_ring,padic_integer_ring p)
                        (ideal_generated (padic_integer_ring p)
                           {padic_integer_map p (&p)})
                        (ring_of_int (padic_integer_ring p))
                        (\i:num. q) S6)))
           (ec_tors(c,ring_1 c,ring_0 c,ring_0 c,
                    (h o padic_integer_inclusion p)
                     (powser_extend (integer_ring,padic_integer_ring p)
                       (ideal_generated (padic_integer_ring p)
                          {padic_integer_map p (&p)})
                       (ring_of_int (padic_integer_ring p))
                       (\i:num. q) S4),
                    (h o padic_integer_inclusion p)
                     (powser_extend (integer_ring,padic_integer_ring p)
                       (ideal_generated (padic_integer_ring p)
                          {padic_integer_map p (&p)})
                       (ring_of_int (padic_integer_ring p))
                       (\i:num. q) S6)) n))
         (\g. ec_map g)
        ==> flat_galois_module
             (padic_integer_ring p,c) (h o padic_integer_inclusion p)
             (subgroup_generated
               (ec_group(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                           ring_of_int c A4,ring_of_int c A6))
               (ec_tors(c,ring_of_int c A1,ring_of_int c A2,ring_of_int c A3,
                          ring_of_int c A4,ring_of_int c A6) n))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
                 `S4:(num->num)->int`; `S6:(num->num)->int`;
                 `q:num->int->bool`] EC_TATE_PARAMETER_TWIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num->int->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN `local_ring(padic_integer_ring p)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR(padic_integer_ring p)` THEN SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (padic_integer_ring p)
     (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(padic_integer_ring p) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `padic_integer_ring p`;
                   `padic_integer_map p`] RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[INTEGER_RING_CHAR] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `powser_extend (integer_ring,padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
      (ring_of_int (padic_integer_ring p)) (\i:num. q) S4 IN
    ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)} /\
    powser_extend (integer_ring,padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
      (ring_of_int (padic_integer_ring p)) (\i:num. q) S6 IN
    ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TPC_EVAL_IN_IDEAL]; ALL_TAC] THEN
  MATCH_MP_TAC TWM_MAIN THEN
  MAP_EVERY EXISTS_TAC
   [`powser_extend (integer_ring,padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
      (ring_of_int (padic_integer_ring p)) (\i:num. q) S4`;
    `powser_extend (integer_ring,padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
      (ring_of_int (padic_integer_ring p)) (\i:num. q) S6`;
    `d:num->int->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    MATCH_MP_TAC TWM_TATE_DISC_NZ THEN
    MAP_EVERY EXISTS_TAC
     [`ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`;
      `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
    ASM_REWRITE_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecflattwist_iface;;
type_invention_error := ellport_ecflattwist_tie;;
