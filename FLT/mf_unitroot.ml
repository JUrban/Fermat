(* ========================================================================= *)
(* Unit roots of the Hecke polynomial at a point of the Gamma0(N) Hecke      *)
(* algebra: if alpha is a root of X^2 - rho(T_p) X + p in an integral        *)
(* domain of characteristic 0, p prime, p not dividing N, then alpha^2 <> 1. *)
(*                                                                           *)
(* From alpha^2 = 1 the relation gives                                       *)
(* rho(T_p) alpha = 1 + p, hence rho(T_p)^2 = (1 + p)^2, against             *)
(* GAMMA0_HECKE_ALGEBRA_POINT_T_SQ_NE_ONE_ADD_SQ. The carrier hypothesis     *)
(* alpha IN ring_carrier l is needed for the ring algebra; it follows from   *)
(* ring_unit l alpha at the use RUNG_DELTA_IDEAL_UNIT_ROOT (rungalg.ml).     *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 4 theorems of this file is kept.     *)

needs "FLT/mf_eigenbound.ml";;
needs "ANT/dedekind_struct.ml";;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism from a subring of the complex numbers into a ring     *)
(* of characteristic 0 does not kill a nonzero algebraic integer.            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ALGEBRAIC_INTEGER_RING_HOMOMORPHISM_NONZERO = prove
 (`!s (l:L ring) (hom:complex->L) z.
        ring_homomorphism (subring_generated complex_ring s,l) hom /\
        ring_char l = 0 /\
        z IN ring_carrier(subring_generated complex_ring s) /\
        complex_algebraic_integer z /\ ~(z = Cx(&0))
        ==> ~(hom z = ring_0 l)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `R = subring_generated complex_ring s` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. Cx(real_of_int m) IN ring_carrier(R:complex ring) /\
        (hom:complex->L)(Cx(real_of_int m)) = ring_of_int (l:L ring) m`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `Cx(real_of_int m) = ring_of_int (R:complex ring) m`
    SUBST1_TAC THENL
     [EXPAND_TAC "R" THEN
      REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED; COMPLEX_NUMBER_RING_OF_INT];
      ASM_SMT_TAC[RING_OF_INT; RING_HOMOMORPHISM_RING_OF_INT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (z:complex) pow k IN ring_carrier(R:complex ring) /\
        (hom:complex->L)(z pow k) = ring_pow (l:L ring) (hom z) k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(z:complex) pow k = ring_pow (R:complex ring) z k`
    SUBST1_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
      SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ring_pow; complex_pow; COMPLEX_RING_CLAUSES] THEN
      TRY(CONV_TAC COMPLEX_RING);
      ASM_SMT_TAC[RING_POW; RING_HOMOMORPHISM_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier(R:complex ring) /\ b IN ring_carrier R
          ==> (a:complex) + b IN ring_carrier R /\ a * b IN ring_carrier R /\
              (hom:complex->L)(a + b) = ring_add (l:L ring) (hom a) (hom b) /\
              hom(a * b) = ring_mul l (hom a) (hom b)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:complex) + b = ring_add (R:complex ring) a b /\ a * b = ring_mul R a b`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [EXPAND_TAC "R" THEN
      REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES];
      ASM_SMT_TAC[RING_ADD; RING_MUL; RING_HOMOMORPHISM_ADD;
                    RING_HOMOMORPHISM_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m (d:num->int).
      vsum(0..m) (\k. Cx(real_of_int(d k)) * (z:complex) pow k)
      IN ring_carrier(R:complex ring) /\
      (hom:complex->L)(vsum(0..m) (\k. Cx(real_of_int(d k)) * z pow k)) =
      ring_of_int (l:L ring) (d 0)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN GEN_TAC THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THENL
     [REWRITE_TAC[complex_pow; COMPLEX_MUL_RID] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `d:num->int`) THEN
      SUBGOAL_THEN
       `Cx(real_of_int(d(SUC m))) * (z:complex) pow SUC m
        IN ring_carrier(R:complex ring) /\
        (hom:complex->L)(Cx(real_of_int(d(SUC m))) * z pow SUC m) =
        ring_0 (l:L ring)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW_ZERO; NOT_SUC; RING_MUL_RZERO; RING_OF_INT];
        ASM_SIMP_TAC[RING_ADD_RZERO; RING_OF_INT]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (c:num->int).
      (z:complex) pow (SUC n) = vsum (0..n) (\k. Cx(real_of_int(c k)) * z pow k)
      ==> c 0 = &0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `hom:complex->L`) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; NOT_SUC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[RING_OF_INT_EQ_0_CHAR_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (c:num->int).
      ~((z:complex) pow (SUC n) =
        vsum (0..n) (\k. Cx(real_of_int(c k)) * z pow k))`
  (fun th -> UNDISCH_TAC `complex_algebraic_integer (z:complex)` THEN
             REWRITE_TAC[complex_algebraic_integer; th]) THEN
  INDUCT_TAC THEN X_GEN_TAC `c:num->int` THEN DISCH_THEN(LABEL_TAC "rel") THEN
  USE_THEN "rel" (fun th -> FIRST_ASSUM(ASSUME_TAC o C MATCH_MP th)) THENL
   [REMOVE_THEN "rel" MP_TAC THEN
    ASM_REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; int_of_num_th;
                    COMPLEX_MUL_LZERO; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (0..SUC n) (\k. Cx(real_of_int((c:num->int) k)) * (z:complex) pow k) =
    z * vsum (0..n) (\k. Cx(real_of_int(c(k + 1))) * z pow k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\k. Cx(real_of_int((c:num->int) k)) * (z:complex) pow k`;
                   `0:num`; `SUC n`] VSUM_CLAUSES_LEFT) THEN
    REWRITE_TAC[LE_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
    REWRITE_TAC[ADD1; VSUM_OFFSET] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM ADD1; complex_pow] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\k. (c:num->int)(k + 1)`) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`z:complex`; `(z:complex) pow SUC n`;
    `vsum (0..n) (\k. Cx(real_of_int((c:num->int)(k + 1))) *
                      (z:complex) pow k)`]
   COMPLEX_EQ_MUL_LCANCEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM(CONJUNCT2 complex_pow)] THEN ASM_REWRITE_TAC[]);;
