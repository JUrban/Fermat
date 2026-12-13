(* ========================================================================= *)
(* Inputs of the Ihara avoidance head IHARA_AVOIDANCE_LEVEL_LOWERING         *)
(* (FLT/iaavoid.ml): the complete local ring hypothesis ia2_ca_hyp for       *)
(* the integral closure of a complete DVR (finite residue field, char 0,     *)
(* 2 a unit) in a finite extension of its fraction field and of Z_p          *)
(* (p odd) in a finite extension of Q_p; a V-ring valuation (vring.ml)       *)
(* on a complete DVR whose filtration is the m-adic one.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 3 theorems of this file is kept.     *)

needs "FLT/iaavoid.ml";;
needs "FLT/localfield_brauer.ml";;
needs "FLT/vring.ml";;

(* ------------------------------------------------------------------------- *)
(* A complete DVR is a V-ring for the valuation of principal ideals at m,    *)
(* with vfilt = the powers of m.                                             *)
(* ------------------------------------------------------------------------- *)

let VRING_DVR = prove
 (`!(r:A ring) (m:A->bool).
     DVR r /\ maximal_ideal r m /\ adically_complete r m
     ==> ?nu. vring r nu /\ !n. vfilt r nu n = ideal_pow r m n`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\x:A. ideal_valuation r (m:A->bool) (ideal_generated r {x})` THEN
  SUBGOAL_THEN
   `integral_domain(r:A ring) /\ dedekind_domain r /\ prime_ideal r m /\
    ~(m = {ring_0 r}) /\ ring_ideal r m`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; DVR_IMP_DEDEKIND;
                  MAXIMAL_IMP_PRIME_IDEAL; DVR_MAXIMAL_IDEAL_NONZERO;
                  MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. vfilt r (\x:A. ideal_valuation r m (ideal_generated r {x})) n =
        ideal_pow r m n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[vfilt; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier r` THENL
     [ALL_TAC;
      ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET]] THEN
    ASM_CASES_TAC `x = ring_0(r:A ring)` THENL
     [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; IN_RING_IDEAL_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[DEDEKIND_IN_IDEAL_POW_VALUATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n z:A. z IN ideal_pow r m n <=>
            z IN ring_carrier r /\
            (z = ring_0 r \/ n <= ideal_valuation r m (ideal_generated r {z}))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    REWRITE_TAC[vfilt; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[vring] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[integral_domain];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
      ASM_SIMP_TAC[IDEAL_VALUATION_PRINCIPAL_MUL]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add r x y IN
      ideal_pow r m (MIN (ideal_valuation r m (ideal_generated r {x:A}))
                         (ideal_valuation r m (ideal_generated r {y})))`
    MP_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] ADICALLY_COMPLETE) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[]]);;
