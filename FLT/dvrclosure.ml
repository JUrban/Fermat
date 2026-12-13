(* ========================================================================= *)
(* Integral closure of a complete DVR in a finite separable extension. Let r *)
(* be a DVR, complete for its maximal ideal m, with fraction field k, and l  *)
(* a finite separable extension of k. Then the integral closure S of r in l  *)
(* is a finite r-algebra and a DVR, complete for its maximal ideal           *)
(* (COMPLETE_DVR_INTEGRAL_CLOSURE_SEPARABLE). S is finite over r             *)
(* (INTEGRAL_CLOSURE_FINITE_SEPARABLE) and Dedekind                          *)
(* (DEDEKIND_INTEGRAL_CLOSURE); finite and torsion-free over the PID r, it   *)
(* is free, so S is complete for the ideal of a uniformizer t of r           *)
(* (ADICALLY_COMPLETE_FREE_BASIS), hence local                               *)
(* (DEDEKIND_ADICALLY_COMPLETE_LOCAL), not a field, a DVR, and complete for  *)
(* its maximal ideal, a power of which lies in t S. Unlike                   *)
(* COMPLETE_DVR_INTEGRAL_CLOSURE in FLT/dvrextension.ml, no basis of l over  *)
(* k and no condition on the degree are assumed.                             *)
(* ========================================================================= *)

needs "FLT/dvrextension.ml";;
needs "FLT/integralfinite.ml";;

let COMPLETE_DVR_INTEGRAL_CLOSURE_SEPARABLE = prove
 (`!(r:A ring) (k:B ring) (l:C ring) (h:A->B) (g:B->C) (m:A->bool).
     DVR r /\ maximal_ideal r m /\ adically_complete r m /\
     field_of_fractions (r,k) h /\
     finite_extension (k,l) g /\ separable_extension (k,l) g
     ==> finite_algebra
          (r,subring_generated l {y | integral_element (r,l) (g o h) y})
          (g o h) /\
         DVR (subring_generated l {y | integral_element (r,l) (g o h) y}) /\
         !n. maximal_ideal
               (subring_generated l {y | integral_element (r,l) (g o h) y}) n
             ==> adically_complete
                  (subring_generated l {y | integral_element (r,l) (g o h) y})
                  n`,
  let pid_free_basis = prove
   (`!(r:A ring) (s:B ring) (f:A->B).
          PID r /\ integral_domain s /\ ring_monomorphism(r,s) f /\
          finite_algebra (r,s) f
          ==> ?n w. free_basis (r,s) f n w`,
    REPEAT GEN_TAC THEN REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(algebra_module (r,s) (f:A->B))`;
                   `SND(algebra_module (r,s) (f:A->B))`]
      PID_TORSION_FREE_FREE) THEN
    ASM_SIMP_TAC[PAIR; MODULE_ALGEBRA_MODULE] THEN ANTS_TAC THENL
     [REWRITE_TAC[algebra_module; module_torsion; RING_ADDITIVE_GROUP] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `x:B` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN `(f:A->B) a IN ring_carrier s /\ ~(f a = ring_0 s)`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; ring_monomorphism;
                        RING_HOMOMORPHISM_IN_CARRIER];
          ASM_MESON_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
        EXISTS_TAC `ring_1 r:A` THEN
        ASM_SMT_TAC[RING_1; PID_IMP_INTEGRAL_DOMAIN; integral_domain;
                      RING_MUL_RZERO; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_1]];
      DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `b:B->bool`]
        FREE_BASIS_MODULE_BASIS) THEN
      ASM_MESON_TAC[]]) in
  let dvr_free_complete = prove
   (`!(r:A ring) (s:B ring) (f:A->B) (m:A->bool) (n:num) (w:num->B).
          DVR r /\ maximal_ideal r m /\ adically_complete r m /\
          ring_monomorphism(r,s) f /\ free_basis (r,s) f n w /\
          dedekind_domain s
          ==> DVR s /\ !M. maximal_ideal s M ==> adically_complete s M`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `PID(r:A ring)` THEN REWRITE_TAC[PID; principal_ideal] THEN
      ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(t:A = ring_0 r)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `m:A->bool`)) THEN
      ASM_REWRITE_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->B) t IN ring_carrier s /\ ~(f t = ring_0 s)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `n:num`; `w:num->B`;
                   `t:A`] ADICALLY_COMPLETE_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC `J = ideal_generated s {(f:A->B) t}` THEN
    SUBGOAL_THEN `ring_ideal s (J:B->bool) /\ ~(J = {ring_0 s})`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
        ALL_TAC] THEN
      DISCH_TAC THEN UNDISCH_TAC `~((f:A->B) t = ring_0 s)` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `(f:A->B) t IN J` MP_TAC THENL
       [EXPAND_TAC "J" THEN REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[IN_SING]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `J:B->bool`]
      DEDEKIND_ADICALLY_COMPLETE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_TAC `M:B->bool` o CONJUNCT1 o
      REWRITE_RULE[local_ring; EXISTS_UNIQUE_THM]) THEN
    SUBGOAL_THEN `(J:B->bool) SUBSET M` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`s:B ring`; `J:B->bool`]
        ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
      ASM_REWRITE_TAC[SUBSET; jacobson_radical; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~field(s:B ring)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `M = {ring_0 s:B}` ASSUME_TAC THENL
       [UNDISCH_TAC `field(s:B ring)` THEN
        REWRITE_TAC[FIELD_EQ_NO_PROPER_IDEALS] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL];
        UNDISCH_TAC `~(J = {ring_0 s:B})` THEN REWRITE_TAC[] THEN
        REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SING_SUBSET] THEN
        ASM_MESON_TAC[IN_RING_IDEAL_0]];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[DVR_IFF_LOCAL_DEDEKIND]; ALL_TAC] THEN
    X_GEN_TAC `N:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `N:B->bool = M` SUBST1_TAC THENL
     [ASM_SMT_TAC[local_ring; EXISTS_UNIQUE_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `M:B->bool`; `J:B->bool`]
      DEDEKIND_LOCAL_IDEAL_MAXIMAL_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_FROM_IDEAL_POW THEN EXISTS_TAC `e:num` THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(J:B->bool) SUBSET M` THEN ASM_REWRITE_TAC[IDEAL_POW_0] THEN
    ASM_SMT_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL; RING_1; SUBSET]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`]
    INTEGRAL_CLOSURE_FINITE_SEPARABLE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[dedekind_domain]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `l:C ring`; `h:A->B`; `g:B->C`]
    DEDEKIND_INTEGRAL_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(r:A ring,l:C ring) ((g:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `k:B ring` THEN
    ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
                  FIELD_EXTENSION_IMP_MONOMORPHISM; finite_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (r:A ring,
      subring_generated (l:C ring)
        {y | integral_element (r,l) ((g:B->C) o (h:A->B)) y})
     (g o h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUPSET_IMAGE THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subring_generated (l:C ring)
       {y | integral_element (r,l) ((g:B->C) o (h:A->B)) y}`;
    `(g:B->C) o (h:A->B)`] pid_free_basis) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[DVR; dedekind_domain]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_TAC `w:num->C`)) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `subring_generated (l:C ring)
       {y | integral_element (r,l) ((g:B->C) o (h:A->B)) y}`;
    `(g:B->C) o (h:A->B)`; `m:A->bool`; `d:num`; `w:num->C`]
    dvr_free_complete) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
