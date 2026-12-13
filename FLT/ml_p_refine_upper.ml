(* ========================================================================= *)
(* REFINE, the second antecedent of the rung at p (COHCARRIER_RUNG_AT_P,     *)
(* FLT/cohrungp.ml), at the instance of the anemic Hecke algebras of         *)
(* the levels N and N * p0: LEMMAS ON THE POINTS OF THE LOCAL HECKE ALGEBRA  *)
(* t1.                                                                       *)
(*                                                                           *)
(* Notation: S0 = p0 INSERT {q | prime q /\ q divides N}; L = (N * r) * p    *)
(* (p = p0 in the instance); a point is a homomorphism chp of t1 into a      *)
(* discrete valuation ring Ap, finite over O, with a field of fractions      *)
(* jf : Ap -> Fr.                                                            *)
(*                                                                           *)
(* Section 1 holds general lemmas: MLRM_POINT_FACTS (what a point gives:     *)
(* hAp is injective, p lies in the maximal ideal of Ap, the other primes     *)
(* are units of Ap), MLRM_SYSTEM_DATA and MLRM_POINT_NEWFORM (the newform    *)
(* of the point with values in Fr, MLPT_POINT_NEWFORM of                     *)
(* FLT/ml_aut_point.ml, as the data of a system at the level L) and          *)
(* MLRM_I_DEG_ONE_UQ (i_1 and U_q). Section 2 holds lemmas at the instance:  *)
(* the primes of the level (MLRM_UPPER_PRIMES) and the operators U_q, q^2    *)
(* dividing N, in the ring b1 (MLRM_UPPER_Q2).                               *)
(*                                                                           *)
(* The needs lines, with the reason for each, follow.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 7 theorems of this file is kept.     *)

let ml_p_refine_upper_saved_tie = !type_invention_error;;

(* Nothing of this file is cited by the text below; in its closure           *)
(* FLT/ml_p_refine_coh.ml (MLRC_MODULE_HOMOMORPHISM_FACTS) and               *)
(* FLT/ml_p_refine_trace.ml (DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE).          *)
type_invention_error := false;;
needs "FLT/ml_p_refine_trace.ml";;
needs "FLT/cohrungp.ml";;
needs "FLT/cohheckemf.ml";;
needs "FLT/iharacornergen.ml";;
needs "FLT/mf_genuslb.ml";;
needs "FLT/ml_p_refine_coh.ml";;

(* Nothing of this file is cited by the text below.                          *)
type_invention_error := false;;
needs "FLT/ml_p_castspan.ml";;
needs "FLT/ml_aut_lift.ml";;

(* USED: MLRR_I_DEG_ONE_EIGEN; in its closure FLT/ml_aut_point.ml            *)
(* (MLPT_POINT_NEWFORM).                                                     *)
type_invention_error := false;;
needs "FLT/ml_p_refine_sign.ml";;

(* Nothing of this file is cited by the text below.                          *)
type_invention_error := false;;
needs "FLT/ml_aut_dmult.ml";;

(* Nothing of this file is cited by the text below.                          *)
type_invention_error := false;;
needs "FLT/ml_p_dvrpoints.ml";;

let ml_p_refine_upper_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A point: a homomorphism hAp of a discrete valuation ring O with residue   *)
(* map pl and residue characteristic p into a discrete valuation ring Ap of  *)
(* characteristic 0 that reflects units, and a field of fractions jf of Ap.  *)
(* The facts used below, in one statement: hAp is injective, p lies in the   *)
(* maximal ideal jA of Ap, every other prime is a unit of Ap.                *)
(* ------------------------------------------------------------------------- *)

let MLRM_POINT_FACTS = prove
 (`!(O:B ring) (kf:K ring) pl p (Ap:C ring) hAp jA (Fr:Q ring) jf.
        DVR O /\ residue_map (O,kf) pl /\ prime p /\
        pl(ring_of_num O p) = ring_0 kf /\
        DVR Ap /\ maximal_ideal Ap jA /\ ring_char Ap = 0 /\
        ring_homomorphism (O,Ap) hAp /\
        (!c. c IN ring_carrier O /\ ring_unit Ap (hAp c) ==> ring_unit O c) /\
        field_of_fractions (Ap,Fr) jf
        ==> PID O /\ local_ring O /\ noetherian_ring O /\
            maximal_ideal O (ring_kernel (O,kf) pl) /\
            PID Ap /\ integral_domain Ap /\ local_ring Ap /\
            field Fr /\ ring_char Fr = 0 /\
            ring_homomorphism (Ap,Fr) jf /\ ring_monomorphism (Ap,Fr) jf /\
            ring_homomorphism (O,Fr) (jf o hAp) /\
            ring_of_num Ap p IN jA /\
            (!c. c IN ring_carrier O /\ hAp c = ring_0 Ap ==> c = ring_0 O) /\
            (!q. prime q /\ ~(q = p) ==> ring_unit Ap (ring_of_num Ap q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `PID (O:B ring) /\ local_ring O /\ PID (Ap:C ring) /\ local_ring Ap`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `ring_char (Fr:Q ring) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (O:B ring,kf:K ring) pl` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (kf:K ring) p = ring_0 kf` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_MAXIMAL_IDEAL) THEN
  SUBGOAL_THEN `ring_of_num (O:B ring) p IN ring_kernel (O,kf:K ring) pl`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `~ring_unit O (ring_of_num (O:B ring) p)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`;
                   `ring_of_num (O:B ring) p`] RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (Ap:C ring) p IN jA` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Ap:C ring`; `jA:C->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    MP_TAC(SPEC `p:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism (O:B ring,Ap:C ring) hAp`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    UNDISCH_TAC `~ring_unit O (ring_of_num (O:B ring) p)` THEN
    REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `Ap:C ring` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`O:B ring`; `Ap:C ring`; `ring_kernel (O:B ring,kf:K ring) pl`;
      `p:num`; `hAp:B->C`; `c:B`] DVR_HOMOMORPHISM_CHAR_ZERO_INJECTIVE) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPEC `q:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism (O:B ring,Ap:C ring) hAp`))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `O:B ring` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`;
                   `ring_of_num (O:B ring) q`] RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `q:num` (MATCH_MP RESIDUE_MAP_RING_OF_NUM_KERNEL
      (CONJ (ASSUME `residue_map (O:B ring,kf:K ring) pl`)
        (CONJ (ASSUME `prime p`)
              (ASSUME `ring_of_num (kf:K ring) p = ring_0 kf`))))) THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[DIVIDES_PRIME_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the parser's switch as they were.                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_refine_upper_saved_interface;;
type_invention_error := ml_p_refine_upper_saved_tie;;
