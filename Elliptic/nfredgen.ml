(* ========================================================================= *)
(* Reduction of general Weierstrass models y^2 + a1 x y + a3 y =             *)
(* x^3 + a2 x^2 + a4 x + a6 modulo a nonzero prime P of a number field,      *)
(* at every prime (P over 2 included): the general forms of nfreduce.ml's    *)
(* results for a1 = a3 = 0, with the same model-free definitions nf_pint,    *)
(* nf_pmult, nf_residue, nf_ec_filt, nf_ec_tcoord and nf_ec_reduce.          *)
(*                                                                           *)
(*   integral points and the filtration: x is P-integral iff y is, and E_1   *)
(*   is the set of non-integral points (NF_EC_FILT_POINT_GENERAL); levels    *)
(*   (NF_EC_FILT_LEVEL_GENERAL, NF_EC_FILT_MAXLEVEL_GENERAL); negation       *)
(*   (NF_EC_FILT_NEG_GENERAL)                                                *)
(*   E_nu is closed under addition with t(Q1 + Q2) == t(Q1) + t(Q2) mod      *)
(*   P^(2 nu) (NF_EC_FILT_ADD_GENERAL; mod P^(2 nu) because of the a1 term   *)
(*   of the formal group law), and under multiples (NF_EC_FILT_MUL_GENERAL)  *)
(*   E_1 has no point of finite order prime to the residue characteristic    *)
(*   (NF_EC_FILT_COPRIME_MULT_GENERAL; no ramification hypothesis)           *)
(*   with good reduction, nf_ec_reduce is a homomorphism with kernel E_1     *)
(*   (NF_EC_REDUCE_ADD_GENERAL, NF_EC_REDUCE_GROUP_HOMOMORPHISM_GENERAL,     *)
(*   NF_EC_REDUCE_KERNEL_GENERAL), injective on the torsion of order prime   *)
(*   to the residue characteristic (NF_EC_REDUCE_TORSION_INJECTIVE_GENERAL)  *)
(*                                                                           *)
(* The FLT coordination needs reduction at primes over 2 (the 3-5 switch     *)
(* curve may be good at 2), where no model with a1 = a3 = 0 is good.         *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfreduce.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_nfredgen_iface = !the_interface;;
let ellport_nfredgen_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Integral points, levels and negation.                                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Points with non-P-integral coordinates.                                   *)
(* ------------------------------------------------------------------------- *)

(* Ring identities: the curve equation times z^2 (z = 1 / y), times u^3     *)
(* (u = 1 / x, in terms of m = y u), and in (t,s) = (x / y,1 / y)            *)
(* coordinates: s (1 + a1 t + a3 s - a2 t^2 - a4 t s - a6 s^2) = t^3.        *)

let GWA_ID_Y = prove
 (`!r a1 a2 a3 a4 a6 x y z:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        a3 IN ring_carrier r /\ a4 IN ring_carrier r /\
        a6 IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r a1 (ring_mul r x y)) (ring_mul r a3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a2 (ring_pow r x 2))
                      (ring_add r (ring_mul r a4 x) a6)) /\
        ring_mul r y z = ring_1 r
        ==> ring_1 r =
            ring_sub r
             (ring_mul r
               (ring_add r (ring_pow r x 3)
                 (ring_add r (ring_mul r a2 (ring_pow r x 2))
                             (ring_add r (ring_mul r a4 x) a6)))
               (ring_pow r z 2))
             (ring_mul r (ring_add r (ring_mul r a1 x) a3) z)`,
  RING_TAC);;

let GWA_ID_M = prove
 (`!r a1 a2 a3 a4 a6 x y u:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        a3 IN ring_carrier r /\ a4 IN ring_carrier r /\
        a6 IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ u IN ring_carrier r /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r a1 (ring_mul r x y)) (ring_mul r a3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a2 (ring_pow r x 2))
                      (ring_add r (ring_mul r a4 x) a6)) /\
        ring_mul r x u = ring_1 r
        ==> ring_1 r =
            ring_sub r
             (ring_add r (ring_mul r (ring_pow r (ring_mul r y u) 2) u)
               (ring_add r (ring_mul r a1 (ring_mul r (ring_mul r y u) u))
                 (ring_mul r a3
                   (ring_mul r (ring_mul r y u) (ring_pow r u 2)))))
             (ring_add r (ring_mul r a2 u)
               (ring_add r (ring_mul r a4 (ring_pow r u 2))
                           (ring_mul r a6 (ring_pow r u 3))))`,
  RING_TAC);;

let GWA_TS_CURVE = prove
 (`!r a1 a2 a3 a4 a6 x y s t:A.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        a3 IN ring_carrier r /\ a4 IN ring_carrier r /\
        a6 IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ s IN ring_carrier r /\ t IN ring_carrier r /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r a1 (ring_mul r x y)) (ring_mul r a3 y)) =
        ring_add r (ring_pow r x 3)
          (ring_add r (ring_mul r a2 (ring_pow r x 2))
                      (ring_add r (ring_mul r a4 x) a6)) /\
        ring_mul r y s = ring_1 r /\ ring_mul r x s = t
        ==> ring_mul r
             (ring_add r (ring_1 r)
               (ring_sub r
                 (ring_add r (ring_mul r a1 t) (ring_mul r a3 s))
                 (ring_add r (ring_mul r a2 (ring_pow r t 2))
                   (ring_add r (ring_mul r a4 (ring_mul r t s))
                               (ring_mul r a6 (ring_pow r s 2))))))
             s =
            ring_pow r t 3`,
  RING_TAC);;

let GWA_DIV_INV = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(x = ring_0 f) /\ ~(y = ring_0 f)
        ==> ring_div f x y = ring_inv f (ring_mul f y (ring_inv f x))`,
  FIELD_TAC);;

(* Negation: y' = -(y + a1 x + a3) = -y (1 + a1 t + a3 s), so with           *)
(* w = 1 / (1 + a1 t + a3 s): 1 / y' = -s w, t(-Q) = -t w and                *)
(* t(-Q) + t(Q) = t (a1 t + a3 s) w.                                         *)

let GWA_NEG_FIELD = prove
 (`!f a1 a3 x y w:A.
        field f /\ a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\ w IN ring_carrier f /\
        ~(y = ring_0 f) /\
        ring_mul f
         (ring_add f (ring_1 f)
           (ring_add f (ring_mul f a1 (ring_div f x y))
                       (ring_mul f a3 (ring_inv f y)))) w = ring_1 f
        ==> ~(ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3)) =
              ring_0 f) /\
            ring_inv f
             (ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3))) =
            ring_neg f (ring_mul f (ring_inv f y) w) /\
            ring_div f x
             (ring_neg f (ring_add f y (ring_add f (ring_mul f a1 x) a3))) =
            ring_neg f (ring_mul f (ring_div f x y) w) /\
            ring_add f (ring_neg f (ring_mul f (ring_div f x y) w))
                       (ring_div f x y) =
            ring_mul f (ring_div f x y)
             (ring_mul f
               (ring_add f (ring_mul f a1 (ring_div f x y))
                           (ring_mul f a3 (ring_inv f y))) w)`,
  FIELD_TAC);;

(* GWA_SETUP_TAC: field k, the carrier facts of a1, ..., a6 and the curve    *)
(* equations of the points SOME(x,y) among the assumptions.                  *)

let GWA_SETUP_TAC =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]));;

(* x is P-integral iff y is.                                                 *)

let GWA_INT_Y = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ nf_pint k P x
        ==> nf_pint k P y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GWA_SETUP_TAC THEN
  ASM_CASES_TAC `nf_pint k P (y:A)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NFR_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k y IN ring_carrier k /\
                ring_mul k y (ring_inv k y) = ring_1 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFF_PMULT_NOT_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `ring_inv k y:A`] GWA_ID_Y) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
  NFF_PMULT_ASM_TAC `1`);;

let GWA_M_NONINT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~nf_pint k P x
        ==> ~(x = ring_0 k) /\ nf_pmult k P 1 (ring_inv k x) /\
            ~nf_pint k P (ring_mul k y (ring_inv k x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GWA_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`] NFR_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv k x IN ring_carrier k /\
                ring_mul k x (ring_inv k x) = ring_1 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NFF_PMULT_NOT_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `ring_inv k x:A`] GWA_ID_M) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
  NFF_PMULT_ASM_TAC `1`);;

let GWA_INT_X = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ nf_pint k P y
        ==> nf_pint k P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `nf_pint k P (x:A)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] GWA_M_NONINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `~nf_pint k P (ring_mul k y (ring_inv k (x:A)))` THEN
  REWRITE_TAC[GSYM NF_PMULT_0] THEN NFF_PMULT_ASM_TAC `0`);;

(* A point with non-P-integral x: t = x / y = 1 / (y / x) and s = 1 / y lie  *)
(* in P.                                                                     *)

let GWA_NONINT_T = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~nf_pint k P x
        ==> ~nf_pint k P y /\ ~(y = ring_0 k) /\
            nf_pmult k P 1 (ring_div k x y) /\
            nf_pmult k P 1 (ring_inv k y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~nf_pint k P (y:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                   `a6:A`; `x:A`; `y:A`] GWA_INT_X) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] GWA_M_NONINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN GWA_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`] NFR_PINT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `ring_mul k y (ring_inv k x):A`] NFR_PINT_NONINT) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `y:A`] GWA_DIV_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* The level of s from the level of t: s = t^3 / d with d a unit.           *)

let GWA_S_UNIT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~(y = ring_0 k) /\
        nf_pmult k P 1 (ring_div k x y) /\ nf_pmult k P 1 (ring_inv k y)
        ==> ?d. d IN ring_carrier k /\ ~(d = ring_0 k) /\
                nf_pint k P (ring_inv k d) /\
                ring_mul k d (ring_inv k y) = ring_pow k (ring_div k x y) 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GWA_SETUP_TAC THEN
  SUBGOAL_THEN
   `ring_inv k y IN ring_carrier k /\ ring_div k x y IN ring_carrier k /\
    ring_mul k y (ring_inv k y) = ring_1 k /\
    ring_mul k x (ring_inv k y) = ring_div k x (y:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV] THEN
    REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
    `x:A`; `y:A`; `ring_inv k y:A`; `ring_div k x y:A`] GWA_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_sub k
       (ring_add k (ring_mul k a1 (ring_div k x y))
                   (ring_mul k a3 (ring_inv k y)))
       (ring_add k (ring_mul k a2 (ring_pow k (ring_div k x y) 2))
         (ring_add k (ring_mul k a4 (ring_mul k (ring_div k x y)
                                                (ring_inv k y)))
                     (ring_mul k a6 (ring_pow k (ring_inv k (y:A)) 2)))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> is_eq(concl th) &&
               rhs(concl th) = `ring_pow k (ring_div k x y) 3:A`) asl) in
    EXISTS_TAC (lhand(lhs(concl th)))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC);;

let GWA_S_FROM_T = prove
 (`!k:A ring P m a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~(y = ring_0 k) /\
        nf_pmult k P 1 (ring_div k x y) /\ nf_pmult k P 1 (ring_inv k y) /\
        nf_pmult k P m (ring_div k x y)
        ==> nf_pmult k P (3 * m) (ring_inv k y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] GWA_S_UNIT) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  GWA_SETUP_TAC THEN
  SUBGOAL_THEN `ring_inv k y IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  NFF_SOLVE_TAC `ring_inv k y:A` THEN NFF_PMULT_ASM_TAC `m:num`);;

let GWA_POINT_NONINT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ ~nf_pint k P x
        ==> ~nf_pint k P y /\ nf_ec_filt k P 1 (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] GWA_NONINT_T) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x:A`; `y:A`] GWA_S_FROM_T) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[nf_ec_filt]);;

(* ------------------------------------------------------------------------- *)
(* E_1 is the set of points with non-P-integral coordinates, and E_nu is     *)
(* closed under negation, with t(-Q) = -t(Q) mod P^(2 nu).                   *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FILT_POINT_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y))
        ==> (nf_pint k P x <=> nf_pint k P y) /\
            (nf_ec_filt k P 1 (SOME(x,y)) <=> ~nf_pint k P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] GWA_INT_Y) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] GWA_INT_X) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] GWA_POINT_NONINT) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:A`; `y:A`] NFF_FILT_NONINT) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let NF_EC_FILT_NEG_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 nu Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        1 <= nu /\ ec_curve (k,a1,a2,a3,a4,a6) Q /\ nf_ec_filt k P nu Q
        ==> nf_ec_filt k P nu (ec_neg (k,a1,a2,a3,a4,a6) Q) /\
            nf_pmult k P (2 * nu)
             (ring_add k (nf_ec_tcoord k (ec_neg (k,a1,a2,a3,a4,a6) Q))
                         (nf_ec_tcoord k Q))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg; nf_ec_tcoord;
              nf_ec_filt] THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_ADD_LZERO; RING_0; NF_PMULT_ZERO]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  GWA_SETUP_TAC THEN
  SUBGOAL_THEN
   `nf_pmult k P 1 (ring_add k (ring_mul k a1 (ring_div k x y))
                               (ring_mul k a3 (ring_inv k (y:A))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN
   `ring_add k (ring_1 k) (ring_add k (ring_mul k a1 (ring_div k x y))
                                      (ring_mul k a3 (ring_inv k (y:A))))
    IN ring_carrier k`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a3:A`; `x:A`; `y:A`;
   `ring_inv k (ring_add k (ring_1 k)
     (ring_add k (ring_mul k a1 (ring_div k x y))
                 (ring_mul k a3 (ring_inv k (y:A)))))`] GWA_NEG_FIELD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)))] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NFF_PMULT_ASM_TAC `nu:num`);;

(* ------------------------------------------------------------------------- *)
(* Levels of points in E_1, and the points that reduce to O.                 *)
(* ------------------------------------------------------------------------- *)

let NF_EC_FILT_LEVEL_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 nu x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        nf_ec_filt k P 1 (SOME(x,y)) /\ nf_pmult k P nu (ring_div k x y)
        ==> nf_ec_filt k P nu (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt] o
    check (fun th -> concl th = `nf_ec_filt k P 1 (SOME(x:A,y))`)) THEN
  SUBGOAL_THEN `nf_pmult k P 1 (ring_inv k (y:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `3 * 1` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `x:A`; `y:A`] GWA_S_FROM_T) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[nf_ec_filt]);;

let NF_EC_FILT_MAXLEVEL_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) (SOME(x,y)) /\ nf_ec_filt k P 1 (SOME(x,y))
        ==> ~(ring_div k x y = ring_0 k) /\
            ?nu. 1 <= nu /\ nf_ec_filt k P nu (SOME(x,y)) /\
                 ~nf_pmult k P (nu + 1) (ring_div k x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt] o
    check (fun th -> concl th = `nf_ec_filt k P 1 (SOME(x:A,y))`)) THEN
  SUBGOAL_THEN `nf_pmult k P 1 (ring_inv k (y:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `3 * 1` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] GWA_S_UNIT) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONJUNCT2 ec_curve] o
    check (fun th -> concl th =
     `ec_curve (k,a1,a2,a3,a4,a6) (SOME(x:A,y))`)) THEN
  SUBGOAL_THEN `~(ring_div k x y = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `ring_pow k (ring_div k x y) 3:A`)) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_INV; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_div k x y IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  UNDISCH_TAC `nf_pmult k P 1 (ring_div k x (y:A))` THEN
  ASM_REWRITE_TAC[nf_pmult] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?n. dedekind_valuation (ring_of_integers k,k) I P
                (ring_div k x (y:A)) = &n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN
    UNDISCH_TAC `&1 <= dedekind_valuation (ring_of_integers k,k) I P
                 (ring_div k x (y:A))` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN
  UNDISCH_TAC `&1 <= dedekind_valuation (ring_of_integers k,k) I P
               (ring_div k x (y:A))` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_LE; INT_OF_NUM_ADD] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `~(n + 1 <= n)`] THEN
  MATCH_MP_TAC NF_EC_FILT_LEVEL_GENERAL THEN
  MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  ASM_REWRITE_TAC[nf_pmult; INT_LE_REFL]);;

let NF_EC_REDUCE_EQ_NONE_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve (k,a1,a2,a3,a4,a6) Q
        ==> (nf_ec_reduce k P Q = NONE <=> nf_ec_filt k P 1 Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `Q:(A#A)option` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` SUBST_ALL_TAC))) THENL
   [REWRITE_TAC[nf_ec_reduce; nf_ec_filt]; ALL_TAC] THEN
  REWRITE_TAC[nf_ec_reduce] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] NF_EC_FILT_POINT_GENERAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) SUBST1_TAC) THEN
  ASM_CASES_TAC `nf_pint k P (x:A)` THEN ASM_REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The filtration is closed under addition: the (t,s)                        *)
(* chord-and-tangent algebra for general models.                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The (t,s) = (x / y,1 / y) algebra for general Weierstrass models, in any  *)
(* ring, with inverses as variables (y s = 1, x s = t, n be = 1).            *)
(* ------------------------------------------------------------------------- *)

let GWB_TS_CURVE = prove
 (`!f a1 a2 a3 a4 a6 x y s t:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ring_add f (ring_pow f y 2)
         (ring_add f (ring_mul f a1 (ring_mul f x y)) (ring_mul f a3 y)) =
        ring_add f (ring_pow f x 3)
         (ring_add f (ring_mul f a2 (ring_pow f x 2))
                     (ring_add f (ring_mul f a4 x) a6)) /\
        ring_mul f y s = ring_1 f /\ ring_mul f x s = t
        ==> ring_add f s
             (ring_add f (ring_mul f a1 (ring_mul f t s))
                         (ring_mul f a3 (ring_pow f s 2))) =
            ring_add f (ring_pow f t 3)
             (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f t 2) s))
               (ring_add f (ring_mul f a4 (ring_mul f t (ring_pow f s 2)))
                           (ring_mul f a6 (ring_pow f s 3))))`,
  RING_TAC);;

let GWB_TS_SAME = prove
 (`!f a1 a2 a3 a4 a6 t s1 s2:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        t IN ring_carrier f /\ s1 IN ring_carrier f /\ s2 IN ring_carrier f /\
        ring_add f s1
         (ring_add f (ring_mul f a1 (ring_mul f t s1))
                     (ring_mul f a3 (ring_pow f s1 2))) =
        ring_add f (ring_pow f t 3)
         (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f t 2) s1))
           (ring_add f (ring_mul f a4 (ring_mul f t (ring_pow f s1 2)))
                       (ring_mul f a6 (ring_pow f s1 3)))) /\
        ring_add f s2
         (ring_add f (ring_mul f a1 (ring_mul f t s2))
                     (ring_mul f a3 (ring_pow f s2 2))) =
        ring_add f (ring_pow f t 3)
         (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f t 2) s2))
           (ring_add f (ring_mul f a4 (ring_mul f t (ring_pow f s2 2)))
                       (ring_mul f a6 (ring_pow f s2 3))))
        ==> ring_mul f (ring_sub f s1 s2)
             (ring_add f (ring_1 f)
               (ring_sub f
                 (ring_add f (ring_mul f a1 t)
                             (ring_mul f a3 (ring_add f s1 s2)))
                 (ring_add f (ring_mul f a2 (ring_pow f t 2))
                   (ring_add f
                     (ring_mul f a4 (ring_mul f t (ring_add f s1 s2)))
                     (ring_mul f a6
                       (ring_add f (ring_pow f s1 2)
                         (ring_add f (ring_mul f s1 s2)
                                     (ring_pow f s2 2)))))))) =
            ring_0 f`,
  RING_TAC);;

let GWB_TS_CHORD_ALPHA = prove
 (`!f a1 a2 a3 a4 a6 al be t1 t2 s1 s2:A.
        integral_domain f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        al IN ring_carrier f /\ be IN ring_carrier f /\
        t1 IN ring_carrier f /\ t2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\
        ring_add f s1
         (ring_add f (ring_mul f a1 (ring_mul f t1 s1))
                     (ring_mul f a3 (ring_pow f s1 2))) =
        ring_add f (ring_pow f t1 3)
         (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f t1 2) s1))
           (ring_add f (ring_mul f a4 (ring_mul f t1 (ring_pow f s1 2)))
                       (ring_mul f a6 (ring_pow f s1 3)))) /\
        ring_add f s2
         (ring_add f (ring_mul f a1 (ring_mul f t2 s2))
                     (ring_mul f a3 (ring_pow f s2 2))) =
        ring_add f (ring_pow f t2 3)
         (ring_add f (ring_mul f a2 (ring_mul f (ring_pow f t2 2) s2))
           (ring_add f (ring_mul f a4 (ring_mul f t2 (ring_pow f s2 2)))
                       (ring_mul f a6 (ring_pow f s2 3)))) /\
        s1 = ring_add f (ring_mul f al t1) be /\
        s2 = ring_add f (ring_mul f al t2) be /\ ~(t1 = t2)
        ==> ring_mul f al
             (ring_add f (ring_1 f)
               (ring_sub f
                 (ring_add f (ring_mul f a1 t1)
                             (ring_mul f a3 (ring_add f s1 s2)))
                 (ring_add f (ring_mul f a2 (ring_pow f t1 2))
                   (ring_add f
                     (ring_mul f a4 (ring_mul f t1 (ring_add f s1 s2)))
                     (ring_mul f a6
                       (ring_add f (ring_pow f s1 2)
                         (ring_add f (ring_mul f s1 s2)
                                     (ring_pow f s2 2)))))))) =
            ring_sub f
             (ring_add f (ring_pow f t1 2)
               (ring_add f (ring_mul f t1 t2)
                 (ring_add f (ring_pow f t2 2)
                   (ring_add f
                     (ring_mul f a2 (ring_mul f (ring_add f t1 t2) s2))
                     (ring_mul f a4 (ring_pow f s2 2))))))
             (ring_mul f a1 s2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NFF_ID_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_sub f t1 t2:A`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    UNDISCH_TAC `~(t1:A = t2)` THEN DISCH_THEN(K ALL_TAC) THEN
    RING_TAC]);;

let GWB_TS_TANGENT_ALPHA = prove
 (`!f a1 a2 a3 a4 a6 l n x1 y1 s1 t1 be al:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\ be IN ring_carrier f /\
        ring_add f (ring_pow f y1 2)
         (ring_add f (ring_mul f a1 (ring_mul f x1 y1)) (ring_mul f a3 y1)) =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                     (ring_add f (ring_mul f a4 x1) a6)) /\
        ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f a1 x1) a3)) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1)) a4))
         (ring_mul f a1 y1) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f n be = ring_1 f /\ ring_neg f (ring_mul f l be) = al
        ==> ring_mul f al
             (ring_add f (ring_1 f)
               (ring_sub f
                 (ring_add f (ring_mul f a1 t1)
                   (ring_mul f (ring_of_num f 2) (ring_mul f a3 s1)))
                 (ring_add f (ring_mul f a2 (ring_pow f t1 2))
                   (ring_add f
                     (ring_mul f (ring_of_num f 2)
                                 (ring_mul f a4 (ring_mul f t1 s1)))
                     (ring_mul f (ring_of_num f 3)
                                 (ring_mul f a6 (ring_pow f s1 2))))))) =
            ring_sub f
             (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f t1 2))
               (ring_add f
                 (ring_mul f (ring_of_num f 2)
                             (ring_mul f a2 (ring_mul f t1 s1)))
                 (ring_mul f a4 (ring_pow f s1 2))))
             (ring_mul f a1 s1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let GWB_TS_TANGENT_ZERO = prove
 (`!f a1 a2 a3 a4 a6 l n x1 y1 s1 t1:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        s1 IN ring_carrier f /\ t1 IN ring_carrier f /\
        ring_add f (ring_pow f y1 2)
         (ring_add f (ring_mul f a1 (ring_mul f x1 y1)) (ring_mul f a3 y1)) =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                     (ring_add f (ring_mul f a4 x1) a6)) /\
        ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f a1 x1) a3)) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1)) a4))
         (ring_mul f a1 y1) /\
        y1 = ring_add f (ring_mul f l x1) n /\ n = ring_0 f /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1
        ==> ring_add f (ring_1 f)
             (ring_sub f
               (ring_add f (ring_mul f a1 t1)
                 (ring_mul f (ring_of_num f 2) (ring_mul f a3 s1)))
               (ring_add f (ring_mul f a2 (ring_pow f t1 2))
                 (ring_add f
                   (ring_mul f (ring_of_num f 2)
                               (ring_mul f a4 (ring_mul f t1 s1)))
                   (ring_mul f (ring_of_num f 3)
                               (ring_mul f a6 (ring_pow f s1 2)))))) =
            ring_0 f`,
  RING_TAC);;

let GWB_TS_SOLVED_A2 = prove
 (`!f a1 a2 l x1 x2 x3:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ l IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f x1 x2))
        ==> a2 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                            (ring_add f x1 (ring_add f x2 x3))`,
  RING_TAC);;

let GWB_TS_CHORD_SOLVED_A4_LEMMA = prove
 (`!f a1 a2 a3 a4 a6 l n x1 y1 x2 y2 x3:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_add f (ring_pow f y1 2)
         (ring_add f (ring_mul f a1 (ring_mul f x1 y1)) (ring_mul f a3 y1)) =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                     (ring_add f (ring_mul f a4 x1) a6)) /\
        ring_add f (ring_pow f y2 2)
         (ring_add f (ring_mul f a1 (ring_mul f x2 y2)) (ring_mul f a3 y2)) =
        ring_add f (ring_pow f x2 3)
         (ring_add f (ring_mul f a2 (ring_pow f x2 2))
                     (ring_add f (ring_mul f a4 x2) a6)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f x1 x2))
        ==> ring_mul f (ring_sub f x1 x2)
             (ring_sub f a4
               (ring_add f
                 (ring_add f (ring_mul f x1 x2)
                   (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
                 (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f l n))
                   (ring_add f (ring_mul f a1 n) (ring_mul f a3 l))))) =
            ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let GWB_TS_CHORD_SOLVED_A4 = prove
 (`!f a1 a2 a3 a4 a6 l n x1 y1 x2 y2 x3:A.
        integral_domain f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_add f (ring_pow f y1 2)
         (ring_add f (ring_mul f a1 (ring_mul f x1 y1)) (ring_mul f a3 y1)) =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                     (ring_add f (ring_mul f a4 x1) a6)) /\
        ring_add f (ring_pow f y2 2)
         (ring_add f (ring_mul f a1 (ring_mul f x2 y2)) (ring_mul f a3 y2)) =
        ring_add f (ring_pow f x2 3)
         (ring_add f (ring_mul f a2 (ring_pow f x2 2))
                     (ring_add f (ring_mul f a4 x2) a6)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\ ~(x1 = x2) /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f x1 x2))
        ==> a4 = ring_add f
                  (ring_add f (ring_mul f x1 x2)
                    (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
                  (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f l n))
                    (ring_add f (ring_mul f a1 n) (ring_mul f a3 l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NFF_ID_CANCEL THEN
  MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_sub f x1 x2:A`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    RING_CARRIER_TAC;
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    MATCH_MP_TAC GWB_TS_CHORD_SOLVED_A4_LEMMA THEN
    MAP_EVERY EXISTS_TAC [`a2:A`; `a6:A`; `y1:A`; `y2:A`] THEN
    NFF_ACC_TAC]);;

let GWB_TS_TANGENT_SOLVED_A4 = prove
 (`!f a1 a2 a3 a4 l n x1 y1 x3:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_mul f l
         (ring_add f (ring_mul f (ring_of_num f 2) y1)
                     (ring_add f (ring_mul f a1 x1) a3)) =
        ring_sub f
         (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2))
           (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f a2 x1)) a4))
         (ring_mul f a1 y1) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        x3 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f a2 (ring_add f x1 x1))
        ==> a4 = ring_add f
                  (ring_add f (ring_mul f x1 x1)
                    (ring_add f (ring_mul f x1 x3) (ring_mul f x1 x3)))
                  (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f l n))
                    (ring_add f (ring_mul f a1 n) (ring_mul f a3 l)))`,
  RING_TAC);;

let GWB_TS_SOLVED_A6 = prove
 (`!f a1 a2 a3 a4 a6 l n x1 y1 x2 x3:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a6 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        ring_add f (ring_pow f y1 2)
         (ring_add f (ring_mul f a1 (ring_mul f x1 y1)) (ring_mul f a3 y1)) =
        ring_add f (ring_pow f x1 3)
         (ring_add f (ring_mul f a2 (ring_pow f x1 2))
                     (ring_add f (ring_mul f a4 x1) a6)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        a2 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f x1 (ring_add f x2 x3)) /\
        a4 = ring_add f
              (ring_add f (ring_mul f x1 x2)
                (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
              (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f l n))
                (ring_add f (ring_mul f a1 n) (ring_mul f a3 l)))
        ==> a6 = ring_sub f (ring_add f (ring_pow f n 2) (ring_mul f a3 n))
                            (ring_mul f x1 (ring_mul f x2 x3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let GWB_TS_THIRD = prove
 (`!f a1 a2 a3 a4 a6 l n x1 y1 x2 y2 x3 w s1 t1 s2 t2 al be:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        l IN ring_carrier f /\ n IN ring_carrier f /\
        x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
        x3 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\ be IN ring_carrier f /\
        a2 = ring_sub f (ring_add f (ring_pow f l 2) (ring_mul f a1 l))
                        (ring_add f x1 (ring_add f x2 x3)) /\
        a4 = ring_add f
              (ring_add f (ring_mul f x1 x2)
                (ring_add f (ring_mul f x1 x3) (ring_mul f x2 x3)))
              (ring_add f (ring_mul f (ring_of_num f 2) (ring_mul f l n))
                (ring_add f (ring_mul f a1 n) (ring_mul f a3 l))) /\
        a6 = ring_sub f (ring_add f (ring_pow f n 2) (ring_mul f a3 n))
                        (ring_mul f x1 (ring_mul f x2 x3)) /\
        y1 = ring_add f (ring_mul f l x1) n /\
        y2 = ring_add f (ring_mul f l x2) n /\
        w = ring_add f (ring_mul f l x3) n /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f x1 s1 = t1 /\
        ring_mul f y2 s2 = ring_1 f /\ ring_mul f x2 s2 = t2 /\
        ring_mul f n be = ring_1 f /\ ring_neg f (ring_mul f l be) = al
        ==> ring_add f (ring_1 f)
             (ring_add f (ring_mul f a2 al)
               (ring_add f (ring_mul f a4 (ring_pow f al 2))
                           (ring_mul f a6 (ring_pow f al 3)))) =
            ring_mul f (ring_pow f be 3) (ring_mul f y1 (ring_mul f y2 w)) /\
            !s3 t3. s3 IN ring_carrier f /\
                    ring_mul f w s3 = ring_1 f /\ ring_mul f x3 s3 = t3
                    ==> ring_mul f
                         (ring_add f (ring_1 f)
                           (ring_add f (ring_mul f a2 al)
                             (ring_add f (ring_mul f a4 (ring_pow f al 2))
                                         (ring_mul f a6 (ring_pow f al 3)))))
                         (ring_add f t3 (ring_add f t1 t2)) =
                        ring_sub f
                         (ring_add f (ring_mul f a1 al)
                                     (ring_mul f a3 (ring_pow f al 2)))
                         (ring_mul f be
                           (ring_add f a2
                             (ring_add f
                               (ring_mul f (ring_of_num f 2)
                                           (ring_mul f a4 al))
                               (ring_mul f (ring_of_num f 3)
                                 (ring_mul f a6 (ring_pow f al 2)))))) /\
                        s3 = ring_add f (ring_mul f al t3) be`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rhs o concl))) THEN
  CONJ_TAC THENL [RING_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_var o rhs o concl)) THEN
  CONJ_TAC THEN RING_TAC);;

let GWB_D_ZERO = prove
 (`!f d be y1 y2 w:A.
        be IN ring_carrier f /\ y1 IN ring_carrier f /\ y2 IN ring_carrier f /\
        d = ring_mul f (ring_pow f be 3) (ring_mul f y1 (ring_mul f y2 w))
        ==> w = ring_0 f ==> d = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN RING_TAC);;

let GWB_Y3_EQ = prove
 (`!f l a1 a3 x3 n y3:A.
        l IN ring_carrier f /\ a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x3 IN ring_carrier f /\ n IN ring_carrier f /\
        y3 = ring_sub f
              (ring_neg f (ring_add f (ring_mul f (ring_add f l a1) x3) n))
              a3
        ==> y3 = ring_neg f
                  (ring_add f (ring_add f (ring_mul f l x3) n)
                              (ring_add f (ring_mul f a1 x3) a3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  RING_TAC);;

let GWB_Y3_UNIT = prove
 (`!f w x3 s3 t3 a1 a3 y3:A.
        w IN ring_carrier f /\ x3 IN ring_carrier f /\
        s3 IN ring_carrier f /\ a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        ring_mul f w s3 = ring_1 f /\ ring_mul f x3 s3 = t3 /\
        y3 = ring_neg f (ring_add f w (ring_add f (ring_mul f a1 x3) a3))
        ==> y3 = ring_neg f
                  (ring_mul f w
                    (ring_add f (ring_1 f)
                      (ring_add f (ring_mul f a1 t3) (ring_mul f a3 s3))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rhs o concl))) THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let GWB_NEG_MUL_NZ = prove
 (`!f w u:A.
        integral_domain f /\ w IN ring_carrier f /\ u IN ring_carrier f /\
        ~(w = ring_0 f) /\ ~(u = ring_0 f)
        ==> ~(ring_neg f (ring_mul f w u) = ring_0 f)`,
  SIMP_TAC[RING_NEG_EQ_0; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]);;

let GWB_INV_Y3 = prove
 (`!f w u iu s3 y3:A.
        w IN ring_carrier f /\ u IN ring_carrier f /\
        iu IN ring_carrier f /\ s3 IN ring_carrier f /\
        ring_mul f w s3 = ring_1 f /\ ring_mul f u iu = ring_1 f /\
        y3 = ring_neg f (ring_mul f w u)
        ==> ring_mul f y3 (ring_neg f (ring_mul f s3 iu)) = ring_1 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let GWB_T3_DIFF = prove
 (`!f x3 d3 iy3 s3 iu t3 t1 t2 a1 a3:A.
        x3 IN ring_carrier f /\ s3 IN ring_carrier f /\
        iu IN ring_carrier f /\ t1 IN ring_carrier f /\
        t2 IN ring_carrier f /\ a1 IN ring_carrier f /\
        a3 IN ring_carrier f /\
        d3 = ring_mul f x3 iy3 /\ iy3 = ring_neg f (ring_mul f s3 iu) /\
        ring_mul f x3 s3 = t3 /\
        ring_mul f
         (ring_add f (ring_1 f)
           (ring_add f (ring_mul f a1 t3) (ring_mul f a3 s3))) iu =
        ring_1 f
        ==> ring_sub f (ring_sub f d3 t1) t2 =
            ring_mul f iu
             (ring_sub f (ring_neg f (ring_add f t3 (ring_add f t1 t2)))
               (ring_mul f (ring_add f (ring_mul f a1 t3) (ring_mul f a3 s3))
                           (ring_add f t1 t2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rhs o concl))) THEN
  POP_ASSUM MP_TAC THEN RING_TAC);;

let GWB_CORE = prove
 (`!k:A ring P nu a1 a2 a3 a4 a6 t1 t2 al be x3 w y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        nf_pmult k P nu t1 /\ nf_pmult k P nu t2 /\
        nf_pmult k P (3 * nu) be /\ nf_pmult k P (2 * nu) al /\
        x3 IN ring_carrier k /\ w IN ring_carrier k /\
        y3 = ring_neg k (ring_add k w (ring_add k (ring_mul k a1 x3) a3)) /\
        (w = ring_0 k
         ==> ring_add k (ring_1 k)
              (ring_add k (ring_mul k a2 al)
                (ring_add k (ring_mul k a4 (ring_pow k al 2))
                            (ring_mul k a6 (ring_pow k al 3)))) =
             ring_0 k) /\
        (~(w = ring_0 k)
         ==> ring_mul k
              (ring_add k (ring_1 k)
                (ring_add k (ring_mul k a2 al)
                  (ring_add k (ring_mul k a4 (ring_pow k al 2))
                              (ring_mul k a6 (ring_pow k al 3)))))
              (ring_add k (ring_div k x3 w) (ring_add k t1 t2)) =
             ring_sub k
              (ring_add k (ring_mul k a1 al)
                          (ring_mul k a3 (ring_pow k al 2)))
              (ring_mul k be
                (ring_add k a2
                  (ring_add k
                    (ring_mul k (ring_of_num k 2) (ring_mul k a4 al))
                    (ring_mul k (ring_of_num k 3)
                                (ring_mul k a6 (ring_pow k al 2)))))) /\
             ring_inv k w = ring_add k (ring_mul k al (ring_div k x3 w)) be)
        ==> nf_ec_filt k P nu (SOME(x3,y3)) /\
            nf_pmult k P (2 * nu)
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`t1:A`; `t2:A`; `al:A`; `be:A`] THEN
  SUBGOAL_THEN
   `nf_pmult k P (2 * nu)
     (ring_add k (ring_mul k a2 al)
       (ring_add k (ring_mul k a4 (ring_pow k al 2))
                   (ring_mul k a6 (ring_pow k (al:A) 3))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
    `ring_add k (ring_mul k a2 al)
       (ring_add k (ring_mul k a4 (ring_pow k al 2))
                   (ring_mul k a6 (ring_pow k (al:A) 3)))`] NFF_UNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC NF_PMULT_MONO THEN EXISTS_TAC `2 * nu` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `1 <= nu` THEN ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(w:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_imp(concl th) && not(is_neg(lhand(concl th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check
     (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_div k x3 w IN ring_carrier (k:A ring) /\
    ring_inv k w IN ring_carrier k /\
    ring_mul k w (ring_inv k w) = ring_1 k /\
    ring_mul k x3 (ring_inv k w) = ring_div k x3 (w:A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
      REWRITE_TAC[ring_div]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (2 * nu)
     (ring_add k (ring_div k x3 w) (ring_add k t1 (t2:A)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
      `ring_add k (ring_1 k)
        (ring_add k (ring_mul k a2 al)
          (ring_add k (ring_mul k a4 (ring_pow k al 2))
                      (ring_mul k a6 (ring_pow k (al:A) 3))))`;
      `ring_add k (ring_div k x3 w) (ring_add k t1 (t2:A))`;
      `ring_sub k
        (ring_add k (ring_mul k a1 al)
                    (ring_mul k a3 (ring_pow k al 2)))
        (ring_mul k be
          (ring_add k a2
            (ring_add k
              (ring_mul k (ring_of_num k 2) (ring_mul k a4 al))
              (ring_mul k (ring_of_num k 3)
                          (ring_mul k a6 (ring_pow k (al:A) 2))))))`]
      NFF_FIELD_SOLVE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC THEN NFF_PMULT_ASM_TAC `nu:num`];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P nu (ring_div k x3 (w:A))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k x3 w =
      ring_sub k (ring_sub k
        (ring_add k (ring_div k x3 w) (ring_add k t1 t2)) t1) (t2:A)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `t1 IN ring_carrier (k:A ring)` THEN
      UNDISCH_TAC `t2 IN ring_carrier (k:A ring)` THEN
      UNDISCH_TAC `ring_div k x3 w IN ring_carrier (k:A ring)` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;
      NFF_PMULT_ASM_TAC `nu:num`];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (ring_inv k (w:A))` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_inv k (w:A)`)) THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_add k (ring_mul k a1 (ring_div k x3 w))
                 (ring_mul k a3 (ring_inv k (w:A))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN
   `ring_add k (ring_1 k)
     (ring_add k (ring_mul k a1 (ring_div k x3 w))
                 (ring_mul k a3 (ring_inv k (w:A)))) IN ring_carrier k /\
    ring_inv k
     (ring_add k (ring_1 k)
       (ring_add k (ring_mul k a1 (ring_div k x3 w))
                   (ring_mul k a3 (ring_inv k (w:A))))) IN ring_carrier k /\
    ring_mul k
     (ring_add k (ring_1 k)
       (ring_add k (ring_mul k a1 (ring_div k x3 w))
                   (ring_mul k a3 (ring_inv k (w:A)))))
     (ring_inv k
       (ring_add k (ring_1 k)
         (ring_add k (ring_mul k a1 (ring_div k x3 w))
                     (ring_mul k a3 (ring_inv k (w:A)))))) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; DISCH_TAC] THEN
    CONJ_TAC THENL
     [RING_CARRIER_TAC; MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y3 = ring_neg k
          (ring_mul k w
            (ring_add k (ring_1 k)
              (ring_add k (ring_mul k a1 (ring_div k x3 w))
                          (ring_mul k a3 (ring_inv k (w:A))))))`
  MP_TAC THENL
   [MATCH_MP_TAC GWB_Y3_UNIT THEN EXISTS_TAC `x3:A` THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y3:A`)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(y3:A) IN ring_carrier k /\ ~(y3 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y3:A`)) THEN
    CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    MATCH_MP_TAC GWB_NEG_MUL_NZ THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k y3 =
    ring_neg k
     (ring_mul k (ring_inv k w)
       (ring_inv k
         (ring_add k (ring_1 k)
           (ring_add k (ring_mul k a1 (ring_div k x3 w))
                       (ring_mul k a3 (ring_inv k (w:A)))))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      RING_CARRIER_TAC;
      MATCH_MP_TAC GWB_INV_Y3 THEN
      MAP_EVERY EXISTS_TAC
       [`w:A`;
        `ring_add k (ring_1 k)
          (ring_add k (ring_mul k a1 (ring_div k x3 w))
                      (ring_mul k a3 (ring_inv k (w:A))))`] THEN
      NFF_ACC_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (ring_inv k (y3:A))` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_inv k (y3:A)`)) THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2 =
    ring_mul k
     (ring_inv k
       (ring_add k (ring_1 k)
         (ring_add k (ring_mul k a1 (ring_div k x3 w))
                     (ring_mul k a3 (ring_inv k w)))))
     (ring_sub k
       (ring_neg k (ring_add k (ring_div k x3 w) (ring_add k t1 t2)))
       (ring_mul k
         (ring_add k (ring_mul k a1 (ring_div k x3 w))
                     (ring_mul k a3 (ring_inv k w)))
         (ring_add k t1 (t2:A))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GWB_T3_DIFF THEN
    MAP_EVERY EXISTS_TAC [`x3:A`; `ring_inv k y3:A`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P (2 * nu)
     (ring_sub k (ring_sub k (ring_div k x3 y3) t1) (t2:A))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2:A`))
    THEN NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P nu (ring_div k x3 (y3:A))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_div k x3 y3 =
      ring_add k (ring_add k
        (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2) t1) (t2:A)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_div k x3 y3 IN ring_carrier (k:A ring)` MP_TAC
      THENL [RING_CARRIER_TAC; ALL_TAC] THEN
      UNDISCH_TAC `t1 IN ring_carrier (k:A ring)` THEN
      UNDISCH_TAC `t2 IN ring_carrier (k:A ring)` THEN
      POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN RING_TAC;
      NFF_PMULT_ASM_TAC `nu:num`];
    ALL_TAC] THEN
  REWRITE_TAC[nf_ec_filt] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let GWB_UNIQUE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 x1 y1 x2 y2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        nf_ec_filt k P 1 (SOME(x1,y1)) /\ nf_ec_filt k P 1 (SOME(x2,y2)) /\
        ring_div k x1 y1 = ring_div k x2 y2
        ==> x1 = x2 /\ y1 = y2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 ec_curve])) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt])) THEN
  SUBGOAL_THEN
   `ring_inv k y1 IN ring_carrier k /\ ring_inv k y2 IN ring_carrier k /\
    ring_div k x1 y1 IN ring_carrier k /\
    ring_mul k y1 (ring_inv k y1) = ring_1 k /\
    ring_mul k y2 (ring_inv k y2) = ring_1 k /\
    ring_mul k x1 (ring_inv k y1) = ring_div k x1 y1 /\
    ring_mul k x2 (ring_inv k y2) = ring_div k x1 (y1:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_DIV; FIELD_MUL_RINV] THEN
    ASM_REWRITE_TAC[GSYM ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k y1 = ring_inv k (y2:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `x1:A`; `y1:A`; `ring_inv k y1:A`; `ring_div k x1 y1:A`]
      GWB_TS_CURVE) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `x2:A`; `y2:A`; `ring_inv k y2:A`; `ring_div k x1 y1:A`]
      GWB_TS_CURVE) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
      `ring_div k x1 y1:A`; `ring_inv k y1:A`; `ring_inv k y2:A`]
      GWB_TS_SAME) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `nf_pmult k P 1
       (ring_sub k
         (ring_add k (ring_mul k a1 (ring_div k x1 y1))
           (ring_mul k a3 (ring_add k (ring_inv k y1) (ring_inv k y2))))
         (ring_add k (ring_mul k a2 (ring_pow k (ring_div k x1 y1) 2))
           (ring_add k
             (ring_mul k a4 (ring_mul k (ring_div k x1 y1)
                                       (ring_add k (ring_inv k y1)
                                                   (ring_inv k y2))))
             (ring_mul k a6
               (ring_add k (ring_pow k (ring_inv k y1) 2)
                 (ring_add k (ring_mul k (ring_inv k y1) (ring_inv k y2))
                             (ring_pow k (ring_inv k (y2:A)) 2)))))))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `ring_div k x1 (y1:A)` &&
        rhs(concl th) = `ring_div k x2 (y2:A)`)) THEN
      NFF_PMULT_ASM_TAC `1`;
      ALL_TAC] THEN
    NFF_UNIT_TAC THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`k:A ring`; lhand(lhs(lhand w));
                                  rand(lhs(lhand w))]
                     INTEGRAL_DOMAIN_MUL_EQ_0)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC NFF_UNIQUE_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `ring_inv k y1:A`; `ring_inv k y2:A`;
    `ring_div k x1 y1:A`] THEN
  NFF_ACC_TAC);;

let GWB_ADD_TANGENT = prove
 (`!k:A ring P nu a1 a2 a3 a4 a6 x1 y1 t1 s1 l n be al x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ~(y1 = ring_0 k) /\ ring_div k x1 y1 = t1 /\ ring_inv k y1 = s1 /\
        nf_pmult k P nu t1 /\ nf_pmult k P (3 * nu) s1 /\
        l IN ring_carrier k /\
        ring_mul k l
         (ring_add k (ring_mul k (ring_of_num k 2) y1)
                     (ring_add k (ring_mul k a1 x1) a3)) =
        ring_sub k
         (ring_add k (ring_mul k (ring_of_num k 3) (ring_pow k x1 2))
           (ring_add k (ring_mul k (ring_of_num k 2) (ring_mul k a2 x1)) a4))
         (ring_mul k a1 y1) /\
        ring_sub k y1 (ring_mul k l x1) = n /\ ring_inv k n = be /\
        ring_neg k (ring_mul k l be) = al /\
        x3 = ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k a1 l))
                        (ring_add k a2 (ring_add k x1 x1)) /\
        y3 = ring_sub k
              (ring_neg k (ring_add k (ring_mul k (ring_add k l a1) x3) n))
              a3
        ==> nf_ec_filt k P nu (SOME(x3,y3)) /\
            nf_pmult k P (2 * nu)
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t1)`,
  let tacA = MATCH_MP_TAC GWB_TS_SOLVED_A2 THEN NFF_ACC_TAC
  and tacB = MATCH_MP_TAC GWB_TS_TANGENT_SOLVED_A4 THEN
             MAP_EVERY EXISTS_TAC [`a2:A`; `y1:A`] THEN NFF_ACC_TAC in
  let tacC = MATCH_MP_TAC GWB_TS_SOLVED_A6 THEN
             MAP_EVERY EXISTS_TAC
              [`a1:A`; `a2:A`; `a4:A`; `l:A`; `y1:A`] THEN
             REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`t1:A`; `s1:A`] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(be:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(al:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add k (ring_mul k l x3) n IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `y3 = ring_neg k (ring_add k (ring_add k (ring_mul k l x3) n)
                                (ring_add k (ring_mul k a1 x3) (a3:A)))`
  ASSUME_TAC THENL [MATCH_MP_TAC GWB_Y3_EQ THEN NFF_ACC_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k y1 s1 = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x1 s1 = (t1:A)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "s1"] THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (t1:A) /\ nf_pmult k P 3 (s1:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
     [EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `1 <= nu` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_sub k
       (ring_add k (ring_mul k a1 t1)
         (ring_mul k (ring_of_num k 2) (ring_mul k a3 s1)))
       (ring_add k (ring_mul k a2 (ring_pow k t1 2))
         (ring_add k
           (ring_mul k (ring_of_num k 2) (ring_mul k a4 (ring_mul k t1 s1)))
           (ring_mul k (ring_of_num k 3)
                       (ring_mul k a6 (ring_pow k (s1:A) 2))))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN `y1 = ring_add k (ring_mul k l x1) (n:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC NFF_LINE_EQ THEN NFF_ACC_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n:A = ring_0 k` THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`]
      GWB_TS_TANGENT_ZERO) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k n be = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`; `be:A`; `al:A`]
    GWB_TS_TANGENT_ALPHA) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (2 * nu) (al:A)` ASSUME_TAC THENL
   [NFF_SOLVE_TAC `al:A` THEN NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (be:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s1:A`; `al:A`; `t1:A`; `be:A`] NFF_BE_EQ) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `l:A`; `n:A`; `x1:A`; `y1:A`; `x1:A`; `y1:A`; `x3:A`;
                 `ring_add k (ring_mul k l x3) (n:A)`;
                 `s1:A`; `t1:A`; `s1:A`; `t1:A`; `al:A`; `be:A`]
    GWB_TS_THIRD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; tacA; tacB; tacC];
    STRIP_TAC] THEN
  MATCH_MP_TAC GWB_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `al:A`; `be:A`;
    `ring_add k (ring_mul k l x3) (n:A)`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC GWB_D_ZERO THEN
    MAP_EVERY EXISTS_TAC [`be:A`; `y1:A`; `y1:A`] THEN NFF_ACC_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
      REWRITE_TAC[ring_div]]]);;

let GWB_ADD_CHORD = prove
 (`!k:A ring P nu a1 a2 a3 a4 a6 x1 y1 t1 s1 x2 y2 t2 s2 l n be al x3 y3.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x1,y1)) /\
        ec_curve(k,a1,a2,a3,a4,a6) (SOME(x2,y2)) /\
        ~(y1 = ring_0 k) /\ ring_div k x1 y1 = t1 /\ ring_inv k y1 = s1 /\
        nf_pmult k P nu t1 /\ nf_pmult k P (3 * nu) s1 /\
        ~(y2 = ring_0 k) /\ ring_div k x2 y2 = t2 /\ ring_inv k y2 = s2 /\
        nf_pmult k P nu t2 /\ nf_pmult k P (3 * nu) s2 /\
        ~(x1 = x2) /\ l IN ring_carrier k /\
        ring_mul k l (ring_sub k x2 x1) = ring_sub k y2 y1 /\
        ring_sub k y1 (ring_mul k l x1) = n /\ ring_inv k n = be /\
        ring_neg k (ring_mul k l be) = al /\
        x3 = ring_sub k (ring_add k (ring_pow k l 2) (ring_mul k a1 l))
                        (ring_add k a2 (ring_add k x1 x2)) /\
        y3 = ring_sub k
              (ring_neg k (ring_add k (ring_mul k (ring_add k l a1) x3) n))
              a3
        ==> nf_ec_filt k P nu (SOME(x3,y3)) /\
            nf_pmult k P (2 * nu)
             (ring_sub k (ring_sub k (ring_div k x3 y3) t1) t2)`,
  let tacL1 = MATCH_MP_TAC NFF_LINE_EQ THEN NFF_ACC_TAC
  and tacL2 = MATCH_MP_TAC NFF_LINE_EQ2 THEN
              MAP_EVERY EXISTS_TAC [`x1:A`; `y1:A`] THEN NFF_ACC_TAC in
  let tacA = MATCH_MP_TAC GWB_TS_SOLVED_A2 THEN NFF_ACC_TAC
  and tacB = MATCH_MP_TAC GWB_TS_CHORD_SOLVED_A4 THEN
             MAP_EVERY EXISTS_TAC [`a2:A`; `a6:A`; `y1:A`; `y2:A`] THEN
             REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacL1; tacL2] in
  let tacC = MATCH_MP_TAC GWB_TS_SOLVED_A6 THEN
             MAP_EVERY EXISTS_TAC
              [`a1:A`; `a2:A`; `a4:A`; `l:A`; `y1:A`] THEN
             REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacA; tacB; tacL1] in
  let tacS = REPEAT CONJ_TAC THEN
             FIRST [FIRST_ASSUM ACCEPT_TAC; tacL1; tacL2] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PMULT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`t1:A`; `s1:A`; `t2:A`; `s2:A`] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [CONJUNCT2 ec_curve])) THEN
  SUBGOAL_THEN `(n:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(be:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(al:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x3:A`)) THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k y1 s1 = ring_1 (k:A ring) /\
                ring_mul k y2 s2 = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN
    CONJ_TAC THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k x1 s1 = (t1:A) /\ ring_mul k x2 s2 = (t2:A)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t1"; "s1"; "t2"; "s2"] THEN REWRITE_TAC[ring_div];
    ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P 1 (t1:A) /\ nf_pmult k P 3 (s1:A) /\
                nf_pmult k P 1 (t2:A) /\ nf_pmult k P 3 (s2:A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NF_PMULT_MONO THENL
     [EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`;
      EXISTS_TAC `nu:num`; EXISTS_TAC `3 * nu`] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `1 <= nu` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `n:A = ring_0 k` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`;
                   `s1:A`; `t1:A`; `s2:A`; `t2:A`] NFF_TS_LINE0) THEN
    ANTS_TAC THENL [tacS; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                   `a6:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`] GWB_UNIQUE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[ec_curve] THEN NFF_ACC_TAC;
        REWRITE_TAC[ec_curve] THEN NFF_ACC_TAC;
        REWRITE_TAC[nf_ec_filt] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[nf_ec_filt] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k n be = ring_1 (k:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `s1:A`; `t1:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x2:A`; `y2:A`; `s2:A`; `t2:A`;
                 `be:A`; `al:A`] NFF_TS_LINE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A`; `n:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`;
                 `s1:A`; `t1:A`; `s2:A`; `t2:A`] NFF_TS_T_NE) THEN
  ANTS_TAC THENL [tacS; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `s1:A`; `t1:A`] GWB_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x2:A`; `y2:A`; `s2:A`; `t2:A`] GWB_TS_CURVE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `al:A`; `be:A`; `t1:A`; `t2:A`; `s1:A`; `s2:A`]
    GWB_TS_CHORD_ALPHA) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `nf_pmult k P 1
     (ring_sub k
       (ring_add k (ring_mul k a1 t1)
                   (ring_mul k a3 (ring_add k s1 s2)))
       (ring_add k (ring_mul k a2 (ring_pow k t1 2))
         (ring_add k
           (ring_mul k a4 (ring_mul k t1 (ring_add k s1 s2)))
           (ring_mul k a6
             (ring_add k (ring_pow k s1 2)
               (ring_add k (ring_mul k s1 s2) (ring_pow k (s2:A) 2)))))))`
  ASSUME_TAC THENL [NFF_PMULT_ASM_TAC `1`; ALL_TAC] THEN
  NFF_UNIT_TAC THEN
  SUBGOAL_THEN `nf_pmult k P (2 * nu) (al:A)` ASSUME_TAC THENL
   [NFF_SOLVE_TAC `al:A` THEN NFF_PMULT_ASM_TAC `nu:num`; ALL_TAC] THEN
  SUBGOAL_THEN `nf_pmult k P (3 * nu) (be:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s1:A`; `al:A`; `t1:A`; `be:A`] NFF_BE_EQ) THEN
    ANTS_TAC THENL [NFF_ACC_TAC; DISCH_THEN SUBST1_TAC] THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add k (ring_mul k l x3) n IN ring_carrier (k:A ring)`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `y3 = ring_neg k (ring_add k (ring_add k (ring_mul k l x3) n)
                                (ring_add k (ring_mul k a1 x3) (a3:A)))`
  ASSUME_TAC THENL [MATCH_MP_TAC GWB_Y3_EQ THEN NFF_ACC_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `l:A`; `n:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`; `x3:A`;
                 `ring_add k (ring_mul k l x3) (n:A)`;
                 `s1:A`; `t1:A`; `s2:A`; `t2:A`; `al:A`; `be:A`]
    GWB_TS_THIRD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; tacA; tacB; tacC;
           tacL1; tacL2];
    STRIP_TAC] THEN
  MATCH_MP_TAC GWB_CORE THEN
  MAP_EVERY EXISTS_TAC
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `al:A`; `be:A`;
    `ring_add k (ring_mul k l x3) (n:A)`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC GWB_D_ZERO THEN
    MAP_EVERY EXISTS_TAC [`be:A`; `y1:A`; `y2:A`] THEN NFF_ACC_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
      REWRITE_TAC[ring_div]]]);;

let GWB_NEG_SUM_TS = prove
 (`!f a1 a3 x1 y1 x2 y2 s1 s2 t1 t2:A.
        a1 IN ring_carrier f /\ a3 IN ring_carrier f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        s1 IN ring_carrier f /\ s2 IN ring_carrier f /\
        ring_mul f y1 s1 = ring_1 f /\ ring_mul f y2 s2 = ring_1 f /\
        ring_mul f x1 s1 = t1 /\ ring_mul f x2 s2 = t2 /\ x1 = x2 /\
        ring_add f y1 (ring_add f y2 (ring_add f (ring_mul f a1 x2) a3)) =
        ring_0 f
        ==> ring_sub f (ring_sub f (ring_0 f) t1) t2 =
            ring_add f (ring_mul f a1 (ring_mul f t1 t2))
                       (ring_mul f a3 (ring_mul f t1 s2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (is_var o rhs o concl))) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC);;

let NF_EC_FILT_ADD_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 nu Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        1 <= nu /\ ec_curve (k,a1,a2,a3,a4,a6) Q1 /\
        ec_curve (k,a1,a2,a3,a4,a6) Q2 /\
        nf_ec_filt k P nu Q1 /\ nf_ec_filt k P nu Q2
        ==> nf_ec_filt k P nu (ec_add (k,a1,a2,a3,a4,a6) Q1 Q2) /\
            nf_pmult k P (2 * nu)
             (ring_sub k
               (ring_sub k (nf_ec_tcoord k (ec_add (k,a1,a2,a3,a4,a6) Q1 Q2))
                           (nf_ec_tcoord k Q1))
               (nf_ec_tcoord k Q2))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun v -> SPEC_TAC(v,v)) [`Q2:(A#A)option`; `Q1:(A#A)option`] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM] THEN
  REWRITE_TAC[CONJUNCT1 ec_add; CONJUNCT1(CONJUNCT2 ec_add);
              nf_ec_tcoord; CONJUNCT1 nf_ec_filt] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RING_SUB_RZERO; RING_0; NF_PMULT_ZERO];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_SUB_REFL; RING_DIV; RING_0;
                 NF_PMULT_ZERO];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [CONJUNCT2 ec_curve]) THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_SUB_REFL; RING_DIV; RING_0;
                 NF_PMULT_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t)))
   [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier k /\ y1 IN ring_carrier k /\
                (x2:A) IN ring_carrier k /\ y2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  ASM_CASES_TAC
   `x1 = x2 /\
    ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k a1 x2) a3)) =
    ring_0 (k:A ring)`
  THENL
   [POP_ASSUM STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `ec_add(k:A ring,a1,a2,a3,a4,a6)
                   (SOME(x1:A,y1)) (SOME(x2,y2)) = NONE` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EC_ADD_EQ_NONE]; ALL_TAC] THEN
    REWRITE_TAC[nf_ec_filt; nf_ec_tcoord] THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [CONJUNCT2 nf_ec_filt])) THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a3:A`; `x1:A`; `y1:A`; `x2:A`;
                   `y2:A`; `ring_inv k y1:A`; `ring_inv k y2:A`;
                   `ring_div k x1 y1:A`; `ring_div k x2 y2:A`]
      GWB_NEG_SUM_TS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; RING_CARRIER_TAC;
             MATCH_MP_TAC FIELD_MUL_RINV THEN NFF_ACC_TAC;
             REWRITE_TAC[ring_div]];
      DISCH_THEN SUBST1_TAC] THEN
    NFF_PMULT_ASM_TAC `nu:num`;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x1:A`; `y1:A`; `x2:A`; `y2:A`] EC_ADD_EXPLICIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
  REWRITE_TAC[nf_ec_tcoord] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 nf_ec_filt]) THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC GWB_ADD_TANGENT THEN
    MAP_EVERY EXISTS_TAC
     [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x1:A`; `y1:A`;
      `ring_inv k y1:A`; `l:A`;
      `ring_sub k y1 (ring_mul k l x1):A`;
      `ring_inv k (ring_sub k y1 (ring_mul k l x1)):A`;
      `ring_neg k (ring_mul k l
         (ring_inv k (ring_sub k y1 (ring_mul k l x1)))):A`]
    THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MATCH_MP_TAC GWB_ADD_CHORD THEN
    MAP_EVERY EXISTS_TAC
     [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `x1:A`; `y1:A`;
      `ring_inv k y1:A`; `x2:A`; `y2:A`; `ring_inv k y2:A`; `l:A`;
      `ring_sub k y1 (ring_mul k l x1):A`;
      `ring_inv k (ring_sub k y1 (ring_mul k l x1)):A`;
      `ring_neg k (ring_mul k l
         (ring_inv k (ring_sub k y1 (ring_mul k l x1)))):A`]
    THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Reduction commutes with addition.                                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* E_1 is closed under negation: a point is in E_1 iff it reduces to O.      *)
(* ------------------------------------------------------------------------- *)

let GWD_EC_FILT_NEG_IFF = prove
 (`!k:A ring P a1 a2 a3 a4 a6 Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ec_curve(k,a1,a2,a3,a4,a6) Q
        ==> (nf_ec_filt k P 1 (ec_neg(k,a1,a2,a3,a4,a6) Q) <=>
             nf_ec_filt k P 1 Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `ec_curve(k,a1,a2,a3,a4,a6) (ec_neg(k,a1,a2,a3,a4,a6) (Q:(A#A)option))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `ec_neg(k,a1,a2,a3,a4,a6) (Q:(A#A)option)`]
    NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `Q:(A#A)option`] NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `Q:(A#A)option`] NF_EC_REDUCE_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SPEC_TAC(`nf_ec_reduce k P (Q:(A#A)option)`,
           `R:((A->bool)#(A->bool))option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_neg;
              option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* Two points outside E_1 (so with P-integral coordinates).                  *)
(* ------------------------------------------------------------------------- *)

let GWD_EC_REDUCE_ADD_NONFILT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
        ec_curve(k,a1,a2,a3,a4,a6) Q1 /\ ec_curve(k,a1,a2,a3,a4,a6) Q2 /\
        ~nf_ec_filt k P 1 Q1 /\ ~nf_ec_filt k P 1 Q2
        ==> nf_ec_reduce k P (ec_add(k,a1,a2,a3,a4,a6) Q1 Q2) =
            ec_add(nf_residue_field k P,nf_residue k P a1,nf_residue k P a2,
                   nf_residue k P a3,nf_residue k P a4,nf_residue k P a6)
                  (nf_ec_reduce k P Q1) (nf_ec_reduce k P Q2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  ASM_SIMP_TAC[NFR_EC_REDUCE_SOME] THEN
  MATCH_MP_TAC NFR_EC_REDUCE_ADD_INTEGRAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One point in E_1: the sum reduces like the other point.                   *)
(* ------------------------------------------------------------------------- *)

let GWD_EC_REDUCE_ADD_FILT = prove
 (`!k:A ring P a1 a2 a3 a4 a6 Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6)) /\
        ec_curve(k,a1,a2,a3,a4,a6) Q1 /\ ec_curve(k,a1,a2,a3,a4,a6) Q2 /\
        nf_ec_filt k P 1 Q1 /\ ~nf_ec_filt k P 1 Q2
        ==> nf_ec_reduce k P (ec_add(k,a1,a2,a3,a4,a6) Q1 Q2) =
            nf_ec_reduce k P Q2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,(a6:A)))` THEN
    ASM_REWRITE_TAC[NF_PMULT_ZERO];
    ALL_TAC] THEN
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
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `R:(A#A)option`;
                 `ec_neg(k:A ring,a1,a2,a3,a4,a6) Q2`]
    GWD_EC_REDUCE_ADD_NONFILT) THEN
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

(* ------------------------------------------------------------------------- *)
(* Reduction commutes with addition.                                         *)
(* ------------------------------------------------------------------------- *)

let NF_EC_REDUCE_ADD_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc (k,a1,a2,a3,a4,a6)) /\
        ec_curve (k,a1,a2,a3,a4,a6) Q1 /\ ec_curve (k,a1,a2,a3,a4,a6) Q2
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
    REWRITE_TAC[ec_add] THEN MATCH_MP_TAC GWD_EC_REDUCE_ADD_FILT THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `nf_ec_reduce k P (Q2:(A#A)option) = NONE` SUBST1_TAC
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ec_add] THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `Q1:(A#A)option`; `Q2:(A#A)option`] EC_ADD_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GWD_EC_REDUCE_ADD_FILT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GWD_EC_REDUCE_ADD_NONFILT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Multiples, prime-to-p torsion, and the reduction                          *)
(* homomorphism.                                                             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Multiples of points of E_nu, general Weierstrass models.                  *)
(* ------------------------------------------------------------------------- *)

let GWC_TCOORD_CARRIER = prove
 (`!k a1 a2 a3 a4 a6 Q:(A#A)option.
        ec_curve(k,a1,a2,a3,a4,a6) Q
        ==> nf_ec_tcoord k Q IN ring_carrier k`,
  GEN_TAC THEN REPLICATE_TAC 5 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; nf_ec_tcoord; RING_0;
              ec_curve] THEN
  SIMP_TAC[RING_DIV]);;

let GWC_MUL = prove
 (`!k:A ring P a1 a2 a3 a4 a6 nu Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        1 <= nu /\ ec_curve(k,a1,a2,a3,a4,a6) Q /\ nf_ec_filt k P nu Q
        ==> ec_curve(k,a1,a2,a3,a4,a6)
             (group_pow (ec_group(k,a1,a2,a3,a4,a6)) Q n) /\
            nf_ec_filt k P nu
             (group_pow (ec_group(k,a1,a2,a3,a4,a6)) Q n) /\
            nf_pmult k P (2 * nu)
             (ring_sub k
               (nf_ec_tcoord k
                 (group_pow (ec_group(k,a1,a2,a3,a4,a6)) Q n))
               (ring_mul k (ring_of_num k n) (nf_ec_tcoord k Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  NFR_CARRIER_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GWC_TCOORD_CARRIER) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow] THENL
   [REWRITE_TAC[CONJUNCT1 ec_curve; CONJUNCT1 nf_ec_filt; nf_ec_tcoord;
                RING_OF_NUM_0] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_REFL; RING_0; NF_PMULT_ZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
     `a6:A`; `nu:num`; `Q:(A#A)option`;
     `group_pow (ec_group(k,a1,a2,a3,a4,a6)) (Q:(A#A)option) n`]
    NF_EC_FILT_ADD_GENERAL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(k,a1,a2,a3,a4,a6)
     (ec_add(k,a1,a2,a3,a4,a6) Q
       (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (Q:(A#A)option) n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_CURVE_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `nf_ec_tcoord k (ec_add(k,a1,a2,a3,a4,a6) Q
       (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (Q:(A#A)option) n))`;
    `nf_ec_tcoord k (Q:(A#A)option)`;
    `nf_ec_tcoord k
       (group_pow (ec_group(k,a1,a2,a3,a4,a6)) (Q:(A#A)option) n)`;
    `n:num`] NFF_MUL_LEMMA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC GWC_TCOORD_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  NFF_PMULT_ASM_TAC `nu:num`);;

let NF_EC_FILT_MUL_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 nu Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        1 <= nu /\ ~(ec_disc (k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve (k,a1,a2,a3,a4,a6) Q /\ nf_ec_filt k P nu Q
        ==> nf_ec_filt k P nu (group_pow (ec_group (k,a1,a2,a3,a4,a6)) Q n) /\
            nf_pmult k P (2 * nu)
             (ring_sub k
               (nf_ec_tcoord k (group_pow (ec_group (k,a1,a2,a3,a4,a6)) Q n))
               (ring_mul k (ring_of_num k n) (nf_ec_tcoord k Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `nu:num`; `Q:(A#A)option`; `n:num`] GWC_MUL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; SIMP_TAC[]]);;

let GWC_MULT_NONE = prove
 (`!k:A ring P a1 a2 a3 a4 a6 nu x y m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        1 <= nu /\ ec_curve(k,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        nf_ec_filt k P nu (SOME(x,y)) /\
        group_pow (ec_group(k,a1,a2,a3,a4,a6)) (SOME(x,y)) m = NONE
        ==> nf_pmult k P (2 * nu) (ring_mul k (ring_of_num k m)
                                              (ring_div k x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `nu:num`; `SOME(x:A,y:A)`; `m:num`] GWC_MUL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; ASM_REWRITE_TAC[nf_ec_tcoord]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NF_PMULT_NEG o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve] o
    check (fun th -> concl th =
     `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x:A,y))`)) THEN
  SUBGOAL_THEN `ring_div k x y IN ring_carrier (k:A ring)` MP_TAC THENL
   [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_OF_NUM) THEN
  SPEC_TAC(`ring_div k x y:A`,`t:A`) THEN
  SPEC_TAC(`ring_of_num k m:A`,`u:A`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let NF_EC_FILT_COPRIME_MULT_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 Q m.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~(ec_disc (k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ec_curve (k,a1,a2,a3,a4,a6) Q /\ nf_ec_filt k P 1 Q /\ ~(Q = NONE) /\
        ~(ring_char (nf_residue_field k P) divides m)
        ==> ~(group_pow (ec_group (k,a1,a2,a3,a4,a6)) Q m = NONE)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `x:A`; `y:A`] NF_EC_FILT_MAXLEVEL_GENERAL) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `nu:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `nu:num`; `x:A`; `y:A`; `m:num`] GWC_MULT_NONE) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NF_RESIDUE_CHAR) THEN
  ANTS_TAC THENL [NFF_ACC_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve] o
    check (fun th -> concl th =
     `ec_curve(k,a1,a2,a3,a4,a6) (SOME(x:A,y))`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `2 * nu:num`; `ring_of_num k m:A`;
                 `ring_div k x y:A`] NF_PMULT_UNIT_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; GSYM NF_PMULT_0; NF_PMULT_NUM];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  UNDISCH_TAC `~nf_pmult k P (nu + 1) (ring_div k x (y:A))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NF_PMULT_MONO THEN
  EXISTS_TAC `2 * nu:num` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `1 <= nu` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Reduction as a group homomorphism, its kernel E_1, and injectivity on     *)
(* the m-torsion for m prime to the residue characteristic.                  *)
(* ------------------------------------------------------------------------- *)

let GWC_EC_REDUCE_GROUPS = prove
 (`!k:A ring P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,a6))
        ==> field k /\ ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
            abelian_group(ec_group(k,a1,a2,a3,a4,a6)) /\
            group_carrier(ec_group(k,a1,a2,a3,a4,a6)) =
            ec_curve(k,a1,a2,a3,a4,a6) /\
            group_id(ec_group(k,a1,a2,a3,a4,a6)) = NONE /\
            group_inv(ec_group(k,a1,a2,a3,a4,a6)) =
            ec_neg(k,a1,a2,a3,a4,a6) /\
            group_mul(ec_group(k,a1,a2,a3,a4,a6)) =
            ec_add(k,a1,a2,a3,a4,a6) /\
            field(nf_residue_field k P) /\
            ~(ec_disc(nf_residue_field k P,nf_residue k P a1,
                      nf_residue k P a2,nf_residue k P a3,
                      nf_residue k P a4,nf_residue k P a6) =
              ring_0(nf_residue_field k P)) /\
            abelian_group(ec_group(nf_residue_field k P,nf_residue k P a1,
                                   nf_residue k P a2,nf_residue k P a3,
                                   nf_residue k P a4,nf_residue k P a6)) /\
            group_carrier(ec_group(nf_residue_field k P,nf_residue k P a1,
                                   nf_residue k P a2,nf_residue k P a3,
                                   nf_residue k P a4,nf_residue k P a6)) =
            ec_curve(nf_residue_field k P,nf_residue k P a1,
                     nf_residue k P a2,nf_residue k P a3,
                     nf_residue k P a4,nf_residue k P a6) /\
            group_id(ec_group(nf_residue_field k P,nf_residue k P a1,
                              nf_residue k P a2,nf_residue k P a3,
                              nf_residue k P a4,nf_residue k P a6)) = NONE /\
            group_inv(ec_group(nf_residue_field k P,nf_residue k P a1,
                               nf_residue k P a2,nf_residue k P a3,
                               nf_residue k P a4,nf_residue k P a6)) =
            ec_neg(nf_residue_field k P,nf_residue k P a1,
                   nf_residue k P a2,nf_residue k P a3,
                   nf_residue k P a4,nf_residue k P a6) /\
            group_mul(ec_group(nf_residue_field k P,nf_residue k P a1,
                               nf_residue k P a2,nf_residue k P a3,
                               nf_residue k P a4,nf_residue k P a6)) =
            ec_add(nf_residue_field k P,nf_residue k P a1,
                   nf_residue k P a2,nf_residue k P a3,
                   nf_residue k P a4,nf_residue k P a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN NFR_CARRIER_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(nf_residue_field k (P:A->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; NF_RESIDUE_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 (k:A ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~nf_pmult k P 1 (ec_disc(k,a1,a2,a3,a4,(a6:A)))` THEN
    ASM_REWRITE_TAC[NF_PMULT_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] NF_EC_REDUCE_DISC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EC_GROUP_CURVE; ABELIAN_EC_GROUP; NF_RESIDUE;
               NF_RESIDUE_EQ_0]);;

let NF_EC_REDUCE_GROUP_HOMOMORPHISM_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc (k,a1,a2,a3,a4,a6))
        ==> group_homomorphism
             (ec_group (k,a1,a2,a3,a4,a6),
              ec_group (nf_residue_field k P,nf_residue k P a1,
                        nf_residue k P a2,nf_residue k P a3,
                        nf_residue k P a4,nf_residue k P a6))
             (nf_ec_reduce k P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GWC_EC_REDUCE_GROUPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN; nf_ec_reduce] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `Q:(A#A)option`] NF_EC_REDUCE_CURVE) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `Q:(A#A)option`] NF_EC_REDUCE_NEG) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`Q1:(A#A)option`; `Q2:(A#A)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `Q1:(A#A)option`; `Q2:(A#A)option`]
      NF_EC_REDUCE_ADD_GENERAL) THEN
    ASM_REWRITE_TAC[]]);;

let NF_EC_REDUCE_KERNEL_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc (k,a1,a2,a3,a4,a6))
        ==> group_kernel
             (ec_group (k,a1,a2,a3,a4,a6),
              ec_group (nf_residue_field k P,nf_residue k P a1,
                        nf_residue k P a2,nf_residue k P a3,
                        nf_residue k P a4,nf_residue k P a6))
             (nf_ec_reduce k P) =
            {Q | ec_curve (k,a1,a2,a3,a4,a6) Q /\ nf_ec_filt k P 1 Q}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GWC_EC_REDUCE_GROUPS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  ASM_REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
  REWRITE_TAC[IN] THEN X_GEN_TAC `Q:(A#A)option` THEN
  ASM_CASES_TAC `ec_curve(k,a1,a2,a3,a4,a6) (Q:(A#A)option)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `Q:(A#A)option`]
    NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
  ASM_REWRITE_TAC[]);;

let GWC_GROUP_POW_DIV = prove
 (`!G x y:A n.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        group_pow G x n = group_id G /\ group_pow G y n = group_id G
        ==> group_pow G (group_div G x y) n = group_id G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW;
               GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID]);;

let NF_EC_REDUCE_TORSION_INJECTIVE_GENERAL = prove
 (`!(k:A ring) P a1 a2 a3 a4 a6 m Q1 Q2.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a1 /\ nf_pint k P a2 /\ nf_pint k P a3 /\
        nf_pint k P a4 /\ nf_pint k P a6 /\
        ~nf_pmult k P 1 (ec_disc (k,a1,a2,a3,a4,a6)) /\
        ~(ring_char (nf_residue_field k P) divides m) /\
        ec_curve (k,a1,a2,a3,a4,a6) Q1 /\ ec_curve (k,a1,a2,a3,a4,a6) Q2 /\
        group_pow (ec_group (k,a1,a2,a3,a4,a6)) Q1 m = NONE /\
        group_pow (ec_group (k,a1,a2,a3,a4,a6)) Q2 m = NONE /\
        nf_ec_reduce k P Q1 = nf_ec_reduce k P Q2
        ==> Q1 = Q2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`] NF_EC_REDUCE_GROUP_HOMOMORPHISM_GENERAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`] GWC_EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(k:A ring,a1,a2,a3,a4,a6)` THEN
  ABBREV_TAC `H = ec_group(nf_residue_field (k:A ring) P,nf_residue k P a1,
                           nf_residue k P a2,nf_residue k P a3,
                           nf_residue k P a4,nf_residue k P a6)` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(Q1:(A#A)option) IN group_carrier G /\
                (Q2:(A#A)option) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `Q1:(A#A)option`;
                 `Q2:(A#A)option`] GROUP_DIV_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:((A#A)option)group`; `Q1:(A#A)option`;
                 `Q2:(A#A)option`; `m:num`] GWC_GROUP_POW_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `R = group_div G Q1 (Q2:(A#A)option)` THEN
  SUBGOAL_THEN `(R:(A#A)option) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `nf_ec_reduce k P (R:(A#A)option) = NONE` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:((A#A)option)group`;
                   `H:(((A->bool)#(A->bool))option)group`;
                   `nf_ec_reduce (k:A ring) P`] GROUP_HOMOMORPHISM_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`Q1:(A#A)option`; `Q2:(A#A)option`]) THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`H:(((A->bool)#(A->bool))option)group`;
                   `nf_ec_reduce (k:A ring) P Q2`] GROUP_DIV_REFL) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,H) (nf_ec_reduce (k:A ring) P)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_curve(k:A ring,a1,a2,a3,a4,a6) R` ASSUME_TAC THENL
   [UNDISCH_TAC `(R:(A#A)option) IN group_carrier G` THEN
    ASM_REWRITE_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `R:(A#A)option`] NF_EC_REDUCE_EQ_NONE_GENERAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
                 `a6:A`; `R:(A#A)option`; `m:num`]
    NF_EC_FILT_COPRIME_MULT_GENERAL) THEN
  ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_nfredgen_iface;;
type_invention_error := ellport_nfredgen_tie;;
