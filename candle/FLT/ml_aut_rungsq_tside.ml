(* ========================================================================= *)
(* Modularity lifting: ONE INSERT RUNG ON THE SIDE OF THE HECKE RINGS, in    *)
(* the letters of the R = T theorems (level N to N q^2 for a prime q that    *)
(* does not divide N; no condition at q).                                    *)
(*                                                                           *)
(* The R = T theorems for a chain of inserted primes ask, for                *)
(* every index kk of the chain, 56 clauses on the Hecke data of two          *)
(* neighbouring levels: the index SUC kk carries a level N, the index kk the *)
(* level N * qi kk EXP 2. This file proves the 56 clauses for the data of    *)
(* the automorphic side:                                                     *)
(*   ThI := hecke_local_algebra l (gamma0_hecke_algebra .. sp) k pl theta    *)
(*          with its structure map and its residue map;                      *)
(*   MoI := the localized module cohcarrier_ml_at of the level with the      *)
(*          action eT and the pairing bT of a corner realization;            *)
(*   rT  := a representation with the clauses of the conclusion of           *)
(*          ML_T1_RHO (flat family) or ML_T1_RHO_STRICT (strict family);     *)
(*   FrI := the Frobenius elements at the primes outside sp;                 *)
(*   piTI := points of the two local algebras that agree on the T_l;         *)
(*   imI, jmI := the maps of MLRSQ_RUNG_MAPS;                                *)
(*   dlI := hT (q - 1) * (hT ((q + 1)^2) - tq * tq), q = qi kk, for an       *)
(*          element tq of the local algebra of the level N that acts as T_q  *)
(*          and is the trace of rT at the Frobenius elements at q.           *)
(* All objects of the two levels are universally quantified; the maps are    *)
(* the two witnesses.                                                        *)
(*                                                                           *)
(* MAIN STATEMENTS                                                           *)
(*  MLRSQT_RUNG_CLAUSES: the 56 clauses of the rung from: the common         *)
(*    antecedent of MLRSQ_RUNG_MAPS (its                                     *)
(*    29 clauses on the two levels), two corner realizations, the clauses    *)
(*    of ML_T1_RHO at both levels, two compatible points that reduce to the  *)
(*    residual characters, the frame of the chain (the primes of N lie in    *)
(*    Smin or are later primes of the chain, the primes of Smin other than   *)
(*    p divide N exactly once, p does not divide N, a place over every       *)
(*    prime), and seven clauses on tq and on ranks: tq lies in the local     *)
(*    algebra, acts as T_q, is the trace of rT at the Frobenius elements at  *)
(*    q; (q - 1) ((piT tq)^2 - (q + 1)^2) is not 0; the eigenspace of the    *)
(*    upper point is not 0 and the rank clause of the upper level holds;     *)
(*    the rank of the upper eigenspace is at most the rank of the lower.     *)
(*  MLRSQT_RUNG_CLAUSES_STRICT: the same for the rung                        *)
(*    (levels with p exactly once): the clauses of ML_T1_RHO_STRICT, no      *)
(*    clause "p does not divide N"; clause 11 is galois_rep_strict_          *)
(*    ordinary_at.                                                           *)
(*                                                                           *)
(* HOW THE PROOFS GO. Both statements are built from the statements of the   *)
(* theorems they use (mlrsqt_core_build) and derived by rules (mlrsqt_core_  *)
(* prove): the clauses on the rings are ML_T1_RING at both levels (the       *)
(* module of the upper level is not zero by MLRSQ_MODULAR_LEVEL_SQ); the     *)
(* clauses on the representations are hypotheses or MLT1B_UNRAMIFIED_FORM,   *)
(* MLT1B_UNIPOTENT_FORM, MLT1_RHO_TRACES_GENERATE; the clauses on the points *)
(* are MLT1B_POINT_CLAUSES; the modules and pairings are the corner          *)
(* realizations; the maps, their adjointness, jm o im = dl and the image of  *)
(* the eigenspace are the clauses of MLRSQ_RUNG_MAPS. Proved here: the trace *)
(* of piT o rT at a Frobenius element at q is piT tq                         *)
(* (MLRSQT_TRACE_AT_FROBENIUS), so piT dl generates the ideal of (q - 1)     *)
(* (a^2 - (q + 1)^2) (MLRSQT_POINT_DELTA); and piT' o rT', piT o rT have     *)
(* equal traces on the whole Galois group, because they are adic with equal  *)
(* traces and determinants at the Frobenius elements outside sp              *)
(* (MLRSQT_TRACES_EQ, by GALOIS_REP_ADIC_TRACE_DET_EQ_OF_FROBENIUS_UNCOND).  *)
(*                                                                           *)
(* The file defines no constant, pins the numeral priorities after its needs *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

(* Loading. These files do not pin their numeral priorities. The
   needs lines below stand in an order, and with calls of prioritize_<type>
   between them, such that a fresh load of this file reads every file of its
   closure under the priorities of a fresh load of the needs line that
   brings it. Both lines are for theorems cited in the text (named at the
   line). *)

let ml_aut_rungsq_tside_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_T1_RING, ML_T1_RHO, MLT1_RHO_TRACES_GENERATE, MLT1_TTL (through the    *)
(* first file of the Hecke data of a level, FLT/ml_aut_t1.ml);               *)
(* ML_T1_RHO_STRICT, MLT1B_UNRAMIFIED_FORM, MLT1B_UNIPOTENT_FORM,            *)
(* MLT1B_POINT_CLAUSES.                                                      *)
needs "FLT/ml_aut_t1b.ml";;
(* MLRSQ_RUNG_MAPS, MLRSQ_MODULAR_LEVEL_SQ.                                  *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_rungsq.ml";;

let ml_aut_rungsq_tside_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. GENERAL LEMMAS.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Divisors of N q^2 for a prime q.                                          *)
(* ------------------------------------------------------------------------- *)

let MLRSQT_PRIME_DIVIDES_MUL_SQ = prove
 (`!N q t:num. prime q /\ prime t /\ t divides N * q EXP 2
               ==> t divides N \/ t = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:num`; `N:num`; `q EXP 2`] PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC] THEN
  MP_TAC(SPECL [`2`; `t:num`; `q:num`] PRIME_DIVEXP) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DIVIDES_PRIME_PRIME]);;

let MLRSQT_POW_DIVIDES_MUL_SQ = prove
 (`!N q t e:num.
        prime q /\ prime t /\ ~(t = q) /\ t EXP e divides N * q EXP 2
        ==> t EXP e divides N`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COPRIME_DIVPROD THEN
  EXISTS_TAC `q EXP 2` THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`t:num`; `q:num`] DISTINCT_PRIME_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[COPRIME_REXP; COPRIME_LEXP]]);;

let MLRSQT_LEVEL_SQ_NONZERO = prove
 (`!N q:num. ~(N = 0) /\ prime q ==> ~(N * q EXP 2 = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
  ASM_MESON_TAC[PRIME_0]);;

let MLRSQT_LEVEL_SQ_PRIMES = prove
 (`!N q (sp:num->bool).
        (!t. prime t /\ t divides N ==> t IN sp) /\ prime q /\ q IN sp
        ==> !t. prime t /\ t divides N * q EXP 2 ==> t IN sp`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `t:num`] MLRSQT_PRIME_DIVIDES_MUL_SQ) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let MLRSQT_LEVEL_SQ_NOT_DIVIDES = prove
 (`!N p q:num. prime p /\ prime q /\ ~(q = p) /\ ~(p divides N)
               ==> ~(p divides N * q EXP 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `p:num`] MLRSQT_PRIME_DIVIDES_MUL_SQ) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A representation r1 over a ring a whose trace at the Frobenius elements   *)
(* at a prime q is tq, and a point pt of a: at an element f of the           *)
(* decomposition group of a place (v,m) over q that acts as the q-th power   *)
(* modulo m on the integers, the trace of pt o r1 is pt tq.                  *)
(* ------------------------------------------------------------------------- *)

let MLRSQT_TRACE_AT_FROBENIUS = prove
 (`!(qb:A ring) (a:T ring) (l:L ring) (pt:T->L) (r1:(A->A)->T^2^2)
    q v m tq.
        ring_char qb = 0 /\
        galois_extension (subfield_generated qb {},qb) I /\
        prime q /\ valuation_lies_over qb (v,m) q /\
        ring_homomorphism (a,l) pt /\
        group_homomorphism
         (galois_group (subfield_generated qb {},qb) I,
          general_linear_group a) r1 /\
        (!v m f. valuation_lies_over qb (v,m) q /\
                 is_frobenius_at (subfield_generated qb {},qb) I (v,m) q f
                 ==> ring_matrix_trace a (r1 f) = tq)
        ==> !f. f IN group_carrier
                      (decomposition_group (subfield_generated qb {},qb) I
                         (m INTER ring_carrier (ring_of_integers qb))) /\
                (!x. x IN ring_carrier (ring_of_integers qb)
                     ==> ring_sub qb (f x) (ring_pow qb x q) IN m)
                ==> ring_matrix_trace l (ring_matrix_map pt (r1 f)) = pt tq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `q:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group (subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:A->A) IN group_carrier
        (decomposition_group (subfield_generated qb {},qb) I
           (m INTER ring_carrier (ring_of_integers qb)))` THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix a ((r1:(A->A)->T^2^2) f)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (galois_group (subfield_generated (qb:A ring) {},qb) I,
        general_linear_group a) (r1:(A->A)->T^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:T ring`; `l:L ring`; `pt:T->L`; `(r1:(A->A)->T^2^2) f`]
    RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two adic representations r1, r2 over rings a1, a2 with points pt1, pt2 to *)
(* one local noetherian ring l: if at the Frobenius elements outside a       *)
(* finite set the traces are t1 p, t2 p with pt1 (t1 p) = pt2 (t2 p) and the *)
(* determinants are p, then pt1 o r1 and pt2 o r2 have the same trace at     *)
(* every element of the Galois group (density of the Frobenius elements).    *)
(* ------------------------------------------------------------------------- *)

let MLRSQT_TRACES_EQ = prove
 (`!(qb:A ring) (a1:T ring) j1 (a2:U ring) j2 (l:L ring) jl
    (pt1:T->L) (pt2:U->L) (r1:(A->A)->T^2^2) (r2:(A->A)->U^2^2)
    (sx:num->bool) t1 t2.
        ring_char qb = 0 /\
        galois_extension (subfield_generated qb {},qb) I /\
        local_ring l /\ noetherian_ring l /\ proper_ideal l jl /\
        ring_ideal a1 j1 /\ ring_ideal a2 j2 /\
        galois_rep_adic (subfield_generated qb {},qb) I a1 j1 r1 /\
        galois_rep_adic (subfield_generated qb {},qb) I a2 j2 r2 /\
        ring_homomorphism (a1,l) pt1 /\ ring_homomorphism (a2,l) pt2 /\
        IMAGE pt1 j1 SUBSET jl /\ IMAGE pt2 j2 SUBSET jl /\
        FINITE sx /\
        (!p v m f. prime p /\ ~(p IN sx) /\ valuation_lies_over qb (v,m) p /\
                   is_frobenius_at (subfield_generated qb {},qb) I (v,m) p f
                   ==> ring_matrix_trace a1 (r1 f) = t1 p /\
                       ring_matrix_det a1 (r1 f) = ring_of_num a1 p) /\
        (!p v m f. prime p /\ ~(p IN sx) /\ valuation_lies_over qb (v,m) p /\
                   is_frobenius_at (subfield_generated qb {},qb) I (v,m) p f
                   ==> ring_matrix_trace a2 (r2 f) = t2 p /\
                       ring_matrix_det a2 (r2 f) = ring_of_num a2 p) /\
        (!p. prime p /\ ~(p IN sx) ==> pt1 (t1 p) = pt2 (t2 p))
        ==> !s. s IN group_carrier
                      (galois_group (subfield_generated qb {},qb) I)
                ==> ring_matrix_trace l (ring_matrix_map pt1 (r1 s)) =
                    ring_matrix_trace l (ring_matrix_map pt2 (r2 s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal (l:L ring) jl` ASSUME_TAC THENL
   [MATCH_MP_TAC PROPER_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `l:L ring`; `jl:L->bool`;
    `\s:A->A. ring_matrix_map (pt1:T->L) ((r1:(A->A)->T^2^2) s)`;
    `\s:A->A. ring_matrix_map (pt2:U->L) ((r2:(A->A)->U^2^2) s)`;
    `sx:num->bool`] GALOIS_REP_ADIC_TRACE_DET_EQ_OF_FROBENIUS_UNCOND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
      MAP_EVERY EXISTS_TAC [`a1:T ring`; `j1:T->bool`] THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
      MAP_EVERY EXISTS_TAC [`a2:U ring`; `j2:U->bool`] THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC];
    DISCH_THEN(fun th -> X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
                         MP_TAC(SPEC `s:A->A` th)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group (subfield_generated qb {},qb) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix a1 ((r1:(A->A)->T^2^2) f) /\
    ring_matrix a2 ((r2:(A->A)->U^2^2) f)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `galois_rep_adic (subfield_generated (qb:A ring) {},qb) I a1 j1
          (r1:(A->A)->T^2^2)`;
      UNDISCH_TAC
       `galois_rep_adic (subfield_generated (qb:A ring) {},qb) I a2 j2
          (r2:(A->A)->U^2^2)`] THEN
    REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a1:T ring`; `l:L ring`; `pt1:T->L`;
                 `(r1:(A->A)->T^2^2) f`] RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`a2:U ring`; `l:L ring`; `pt2:U->L`;
                 `(r2:(A->A)->U^2^2) f`] RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`a1:T ring`; `l:L ring`; `pt1:T->L`;
                 `(r1:(A->A)->T^2^2) f`] RING_MATRIX_DET_MAP) THEN
  MP_TAC(ISPECL [`a2:U ring`; `l:L ring`; `pt2:U->L`;
                 `(r2:(A->A)->U^2^2) f`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o
    SPECL [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`])) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`a1:T ring`; `l:L ring`; `pt1:T->L`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL [`a2:U ring`; `l:L ring`; `pt2:U->L`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th]))]);;

(* ------------------------------------------------------------------------- *)
(* Small facts in general letters: places over the primes outside a set, an  *)
(* adic representation is a homomorphism, the coefficient ring, the kernel   *)
(* of a residue map, a point that covers a residue map.                      *)
(* ------------------------------------------------------------------------- *)

let MLRSQT_PLACES = prove
 (`!(qb:A ring) (pv:num->A->bool) (pm:num->A->bool) (sp:num->bool).
        (!q. prime q ==> valuation_lies_over qb (pv q,pm q) q)
        ==> !p. prime p /\ ~(p IN sp)
                ==> ?v m. valuation_lies_over qb (v,m) p`,
  MESON_TAC[]);;

let MLRSQT_ADIC_HOMOMORPHISM = prove
 (`!(qb:A ring) (a:T ring) j (r1:(A->A)->T^2^2).
        galois_rep_adic (subfield_generated qb {},qb) I a j r1
        ==> group_homomorphism
             (galois_group (subfield_generated qb {},qb) I,
              general_linear_group a) r1`,
  SIMP_TAC[galois_rep_adic]);;

let MLRSQT_COEFF_FACTS = prove
 (`!(l:L ring) (k:K ring) pl.
        DVR l /\ residue_map (l,k) pl
        ==> local_ring l /\ noetherian_ring l /\
            proper_ideal l (ring_kernel (l,k) pl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DVR] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING] THEN
  MATCH_MP_TAC MAXIMAL_IMP_PROPER_IDEAL THEN
  MATCH_MP_TAC RESIDUE_MAP_MAXIMAL_IDEAL THEN ASM_REWRITE_TAC[]);;

let MLRSQT_KERNEL_IDEAL = prove
 (`!(a:T ring) (k:K ring) rs.
        residue_map (a,k) rs ==> ring_ideal a (ring_kernel (a,k) rs)`,
  MESON_TAC[RESIDUE_MAP_MAXIMAL_IDEAL; MAXIMAL_IMP_RING_IDEAL]);;

let MLRSQT_POINT_KERNEL = prove
 (`!(a:T ring) (l:L ring) (k:K ring) (rs:T->K) (pl:L->K) (pt:T->L).
        ring_homomorphism (a,l) pt /\
        (!t. t IN ring_carrier a ==> pl (pt t) = rs t)
        ==> IMAGE pt (ring_kernel (a,k) rs) SUBSET ring_kernel (l,k) pl`,
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* Section 2. Lemmas of the rung.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The frame of a chain of inserted primes at the level N q^2: the primes of *)
(* the level, the primes that divide it exactly once, a non-Eisenstein       *)
(* prime, and the clause "a prime whose square divides the level is an       *)
(* inserted prime with value 0" of the upper level.                          *)
(* ------------------------------------------------------------------------- *)

let MLRSQT_FRAME_UP_PRIMES = prove
 (`!N (Smin:num->bool) (qi:num->num) ix ni.
        ix < ni /\ prime (qi ix) /\
        (!q. prime q /\ q divides N
             ==> q IN Smin \/ (?j. SUC ix <= j /\ j < ni /\ q = qi j))
        ==> !q. prime q /\ q divides N * qi ix EXP 2
                ==> q IN Smin \/ (?j. ix <= j /\ j < ni /\ q = qi j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `(qi:num->num) ix`; `q:num`]
    MLRSQT_PRIME_DIVIDES_MUL_SQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL
     [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `SUC ix <= j` THEN ARITH_TAC];
    DISJ2_TAC THEN EXISTS_TAC `ix:num` THEN ASM_REWRITE_TAC[LE_REFL]]);;

let MLRSQT_FRAME_UP_ONCE = prove
 (`!N (Smin:num->bool) p q.
        prime q /\ ~(q IN Smin) /\
        (!t. t IN Smin /\ ~(t = p)
             ==> prime t /\ t divides N /\ ~(t EXP 2 divides N))
        ==> !t. t IN Smin /\ ~(t = p)
                ==> prime t /\ t divides N * q EXP 2 /\
                    ~(t EXP 2 divides N * q EXP 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN UNDISCH_TAC `~(t EXP 2 divides N)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MLRSQT_POW_DIVIDES_MUL_SQ THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]]);;

let MLRSQT_NONEIS_UP = prove
 (`!(k:K ring) (tb:num+int->K) (tb':num+int->K) l0 (sp:num->bool).
        (!t. prime t /\ ~(t IN sp) ==> tb' (INL t) = tb (INL t)) /\
        prime l0 /\ ~(l0 IN sp) /\
        ~(tb (INL l0) = ring_of_num k (l0 + 1))
        ==> ~(tb' (INL l0) = ring_of_num k (l0 + 1))`,
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let MLRSQT_LEVEL_UP_SQ = prove
 (`!N p q (k:K ring) (tb:num+int->K) (tb':num+int->K).
        prime q /\ ~(q divides N) /\ ~(q = p) /\
        (!t. prime t /\ t divides N ==> tb' (INL t) = tb (INL t)) /\
        tb' (INL q) = ring_0 k /\
        (!t. prime t /\ t EXP 2 divides N
             ==> ~(t EXP 3 divides N) /\ ~(t = p) /\ tb (INL t) = ring_0 k)
        ==> !t. prime t /\ t EXP 2 divides N * q EXP 2
                ==> ~(t EXP 3 divides N * q EXP 2) /\ ~(t = p) /\
                    tb' (INL t) = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `t:num = q` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `3 = SUC 2`; EXP] THEN
    MP_TAC(SPECL [`q:num`; `N:num`; `q EXP 2`] DIVIDES_RMUL2_EQ) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `t EXP 2 divides N` ASSUME_TAC THENL
   [MATCH_MP_TAC MLRSQT_POW_DIVIDES_MUL_SQ THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `t divides N` ASSUME_TAC THENL
   [MATCH_MP_TAC DIVIDES_EXP2 THEN EXISTS_TAC `2` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check (fun th ->
    can (find_term (fun u -> u = `3`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(t EXP 3 divides N)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MLRSQT_POW_DIVIDES_MUL_SQ THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The element (q - 1) ((q + 1)^2 - t^2) of an algebra a over l, t in a, and *)
(* its value at a point pt of a: the ideal of pt of it is the ideal of       *)
(* (q - 1) ((pt t)^2 - (q + 1)^2).                                           *)
(* ------------------------------------------------------------------------- *)

let MLRSQT_DELTA_IN_CARRIER = prove
 (`!(l:L ring) (a:T ring) (hs:L->T) q tq.
        ring_homomorphism (l,a) hs /\ tq IN ring_carrier a
        ==> ring_mul a (hs (ring_sub l (ring_of_num l q) (ring_1 l)))
              (ring_sub a
                (hs (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2))
                (ring_mul a tq tq)) IN ring_carrier a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]]] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:L ring` THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; RING_ADD; RING_OF_NUM; RING_1]);;

let MLRSQT_IDEAL_SING_SWAP = prove
 (`!(l:L ring) c d x.
        c IN ring_carrier l /\ d IN ring_carrier l /\ x IN ring_carrier l
        ==> ideal_generated l
              {ring_mul l c (ring_sub l d (ring_mul l x x))} =
            ideal_generated l
              {ring_mul l c (ring_sub l (ring_pow l x 2) d)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul l c (ring_sub l d (ring_mul l x x)):L =
    ring_neg l (ring_mul l c (ring_sub l (ring_pow l x 2) d))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `(c:L) IN ring_carrier l /\ d IN ring_carrier l /\ x IN ring_carrier l
      ==> ring_mul l c (ring_sub l d (ring_mul l x x)) =
          ring_neg l (ring_mul l c (ring_sub l (ring_pow l x 2) d))`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC IDEAL_GENERATED_SING_NEG THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW]]);;

let MLRSQT_POINT_DELTA = prove
 (`!(l:L ring) (a:T ring) (hs:L->T) (pt:T->L) q tq.
        ring_homomorphism (l,a) hs /\ ring_homomorphism (a,l) pt /\
        (!c. c IN ring_carrier l ==> pt (hs c) = c) /\
        tq IN ring_carrier a
        ==> ideal_generated l
             {pt (ring_mul a (hs (ring_sub l (ring_of_num l q) (ring_1 l)))
                   (ring_sub a
                     (hs (ring_pow l
                           (ring_add l (ring_of_num l q) (ring_1 l)) 2))
                     (ring_mul a tq tq)))} =
            ideal_generated l
             {ring_mul l (ring_sub l (ring_of_num l q) (ring_1 l))
               (ring_sub l (ring_pow l (pt tq) 2)
                 (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l (ring_of_num l q) (ring_1 l) IN ring_carrier (l:L ring) /\
    ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RING_SUB; RING_POW; RING_ADD; RING_OF_NUM; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(hs:L->T) (ring_sub l (ring_of_num l q) (ring_1 l)) IN ring_carrier a /\
    hs (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2)
    IN ring_carrier a /\
    (pt:T->L) tq IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `l:L ring`; EXISTS_TAC `l:L ring`; EXISTS_TAC `a:T ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul a (tq:T) tq IN ring_carrier a /\
    ring_sub a
     ((hs:L->T) (ring_pow l (ring_add l (ring_of_num l q) (ring_1 l)) 2))
     (ring_mul a tq tq) IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:T ring`; `l:L ring`; `pt:T->L`] RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`a:T ring`; `l:L ring`; `pt:T->L`] RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MLRSQT_IDEAL_SING_SWAP THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Section 3. Tools: terms by name, instances of theorems by the names of    *)
(* their variables, antecedents discharged from a pool of theorems.          *)
(* ========================================================================= *)

let mlrsqt_var (vs:term list) (s:string) =
  try find (fun x -> fst(dest_var x) = s) vs
  with Failure _ -> failwith ("mlrsqt_var: " ^ s);;

(* The bound variables named s get the name s' (an alpha-equivalent term). *)

let rec mlrsqt_rename_bound (s:string) (s':string) (tm:term) =
  match tm with
    Abs(v,b) ->
      let b' = mlrsqt_rename_bound s s' b in
      if fst(dest_var v) = s then
        let v' = variant (frees b') (mk_var(s',type_of v)) in
        mk_abs(v',vsubst [v',v] b')
      else mk_abs(v,b')
  | Comb(f,x) ->
      mk_comb(mlrsqt_rename_bound s s' f,mlrsqt_rename_bound s s' x)
  | _ -> tm;;

(* A term from a pool of theorems: up to alpha, conjunctions by parts. *)

let rec mlrsqt_from_pool (pool:thm list) (tm:term) =
  try find (fun th -> aconv (concl th) tm) pool
  with Failure _ ->
    if is_conj tm then
      let a,b = dest_conj tm in
      CONJ (mlrsqt_from_pool pool a) (mlrsqt_from_pool pool b)
    else
      (print_string "mlrsqt_from_pool: not in the pool: ";
       print_term tm; print_newline();
       failwith "mlrsqt_from_pool");;

let mlrsqt_mp (pool:thm list) (th:thm) =
  MP th (mlrsqt_from_pool pool (lhand(concl th)));;

(* th = |- !vs. P at the terms given for some of its variables by name; a   *)
(* variable that is not named gets the variable of the same name in dflt    *)
(* when the types match, and stays as it is otherwise.                      *)

let mlrsqt_spec (dflt:term list) (sub:(string*term) list) (th:thm) =
  let vs = fst(strip_forall(concl th)) in
  let target v =
    let s = fst(dest_var v) in
    try Some(assoc s sub) with Failure _ ->
    try let d = mlrsqt_var dflt s in
        if can (type_match (type_of v) (type_of d)) [] then Some d
        else None
    with Failure _ -> None in
  let tyin = itlist (fun v acc ->
    match target v with
      Some t -> type_match (type_of v) (type_of t) acc
    | None -> acc) vs [] in
  let th1 = INST_TYPE tyin th in
  let vs1 = fst(strip_forall(concl th1)) in
  let tms = map2 (fun v v1 ->
    match target v with Some t -> t | None -> v1) vs vs1 in
  SPECL tms th1;;

(* The same, then modus ponens with the pool; in the second form the      *)
(* instance is beta reduced first (for instances at lambda terms).          *)

let mlrsqt_use (dflt:term list) (pool:thm list) (sub:(string*term) list)
               (th:thm) =
  mlrsqt_mp pool (mlrsqt_spec dflt sub th);;

let mlrsqt_use_beta (dflt:term list) (pool:thm list)
                    (sub:(string*term) list) (th:thm) =
  mlrsqt_mp pool (BETA_RULE(mlrsqt_spec dflt sub th));;

(* ========================================================================= *)
(* Section 4. The statement. Letters: l the coefficient ring, k its residue  *)
(* field, pl the residue map; N the lower level, N * qi kk EXP 2 the upper   *)
(* level; theta, thetabar and theta', thetabar' the systems of the two       *)
(* levels; primed letters belong to the upper level.                         *)
(* ========================================================================= *)

(* The index kk of the chain (the letter of the R = T theorems): the       *)
(* variable is made here; the quotations write ix for it.                   *)

let mlrsqt_kk = mk_var("kk",`:num`);;
let mlrsqt_at_kk = vsubst [mlrsqt_kk,`ix:num`];;

let mlrsqt_th_n =
 `hecke_local_algebra (l:L ring) (gamma0_hecke_algebra N sp) (k:K ring) pl
    (theta:((complex->complex)->complex->complex)->K)`;;
let mlrsqt_ht_n =
 `hecke_local_structure (l:L ring) (gamma0_hecke_algebra N sp) (k:K ring) pl
    (theta:((complex->complex)->complex->complex)->K)`;;
let mlrsqt_pt_n =
 `hecke_local_residue (l:L ring) (gamma0_hecke_algebra N sp) (k:K ring) pl
    (theta:((complex->complex)->complex->complex)->K)`;;
let mlrsqt_pj_n =
 `hecke_local_projection (l:L ring) (gamma0_hecke_algebra N sp) (k:K ring)
    pl (theta:((complex->complex)->complex->complex)->K)`;;
let mlrsqt_ha_n = `gamma0_hecke_algebra N sp`;;
let mlrsqt_mo_n =
 `FST(cohcarrier_ml_at (l:L ring) N
       (group_carrier(unit_group(integer_mod_ring N))) sp (k:K ring) pl
       (thetabar:num+int->K))`;;

(* The passage to the upper level. *)

let mlrsqt_up =
  vsubst [mlrsqt_at_kk `N * (qi:num->num) ix EXP 2`,`N:num`;
          `theta':((complex->complex)->complex->complex)->K`,
          `theta:((complex->complex)->complex->complex)->K`;
          `thetabar':num+int->K`,`thetabar:num+int->K`];;

let mlrsqt_ty_th = hd(snd(dest_type(type_of mlrsqt_th_n)));;
let mlrsqt_ty_x = hd(snd(dest_type(type_of mlrsqt_mo_n)));;

(* The clauses on a point x of the local algebra a of the algebra ha with   *)
(* the structure map h, the projection pj and the residual character th.    *)

let mlrsqt_point_tpl =
 `ring_homomorphism ((a:T ring),(l:L ring)) (x:T->L) /\
  (!c. c IN ring_carrier l ==> x ((h:L->T) c) = c) /\
  (!t. t IN ring_carrier
              (ha:((complex->complex)->complex->complex)ring)
       ==> (pl:L->K)
           (x ((pj:((complex->complex)->complex->complex)->T) t)) =
           (th:((complex->complex)->complex->complex)->K) t)`;;

let mlrsqt_compat_tpl =
  mlrsqt_at_kk
 `!l1. prime l1 /\ ~(l1 IN (sp:num->bool))
       ==> (x':T->L)
           ((pj':((complex->complex)->complex->complex)->T)
            (heckerest (N * (qi:num->num) ix EXP 2) (hecke l1 2))) =
           (x:T->L)
           ((pj:((complex->complex)->complex->complex)->T)
            (heckerest N (hecke l1 2)))`;;

(* An element tq of a ring a that is the trace of a representation rr at    *)
(* the Frobenius elements at a prime q0.                                    *)

let mlrsqt_trace_tpl =
 `!v m f. valuation_lies_over (qb:A ring) (v,m) q0 /\
          is_frobenius_at (subfield_generated qb {},qb) (I:A->A) (v,m) q0 f
          ==> ring_matrix_trace (a:T ring) ((rr:(A->A)->T^2^2) f) = (tq:T)`;;

(* The clauses that tie the level N to the chain of the inserted primes;    *)
(* the flat family has all seven, the strict family has no clause on p and  *)
(* N.                                                                       *)

let mlrsqt_frame =
  map mlrsqt_at_kk
 [`ix < ni`;
  `(p:num) IN Smin`;
  `~((qi:num->num) ix IN Smin)`;
  `~(p divides N)`;
  `!q. prime q /\ q divides N
       ==> q IN Smin \/ (?j. SUC ix <= j /\ j < ni /\ q = (qi:num->num) j)`;
  `!q. q IN Smin /\ ~(q = p)
       ==> prime q /\ q divides N /\ ~(q EXP 2 divides N)`;
  `!q. prime q
       ==> valuation_lies_over (qb:A ring)
             ((Vq:num->A->bool) q,(M:num->A->bool) q) q`];;

let mlrsqt_frame_strict =
  filter (fun c -> not(c = `~(p divides N)`)) mlrsqt_frame;;

(* The set of the Frobenius elements at the primes outside sp. *)

let mlrsqt_frobset =
 `{f | ?p' v m. prime p' /\ ~(p' IN (sp:num->bool)) /\
                valuation_lies_over (qb:A ring) (v,m) p' /\
                is_frobenius_at (subfield_generated qb {},qb) (I:A->A)
                                (v,m) p' f}`;;

let mlrsqt_outer_names =
  ["qb"; "k"; "r"; "Smin"; "p"; "Vq"; "M"; "l"; "pl"; "ni"; "qi"; "kk";
   "N"; "sp"; "theta"; "thetabar"; "l0"; "theta'"; "thetabar'";
   "eT"; "bT"; "n"; "es"; "ms"; "i0"; "pik"; "e";
   "eT'"; "bT'"; "n'"; "es'"; "ms'"; "i0'"; "pik'"; "e'";
   "rT"; "rT'"; "piT"; "piT'"];;

(* ------------------------------------------------------------------------- *)
(* The 56 clauses of an insert rung in the letters of the R = T instance     *)
(* (the index is written ix in the quotation): the index kk carries the      *)
(* level with the square of the                                              *)
(* prime qi kk inserted, the index SUC kk the level below it. Clause 11 is   *)
(* the condition at p of the flat family; for the strict family it is        *)
(* galois_rep_strict_ordinary_at.                                            *)
(* ------------------------------------------------------------------------- *)

let mlrsqt_rung_text =
  mlrsqt_at_kk(snd(strip_forall
 `!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (Smin:num->bool) (p:num)
   (M:num->A->bool) (l:L ring) (pl:L->K) (ni:num) (qi:num->num)
   (ThI:num->T ring) (hTI:num->L->T) (pTI:num->T->K)
   (rT:num->(A->A)->T^2^2) (FrI:num->(A->A)->bool) (piTI:num->T->L)
   (MoI:num->X group) (eTI:num->T->X->X) (BI:num->X->X->L)
   (imI:num->X->X) (jmI:num->X->X) (dlI:num->T) (ix:num).
    residue_map (ThI ix,k) (pTI ix) /\
    ring_homomorphism (l,ThI ix) (hTI ix) /\
    (!c. c IN ring_carrier l ==> pTI ix (hTI ix c) = pl c) /\
    noetherian_ring (ThI ix) /\
    adically_complete (ThI ix) (ring_kernel (ThI ix,k) (pTI ix)) /\
    (?b.
         FINITE b /\
         module_basis l
         (ring_additive_group (ThI ix),(\c t. ring_mul (ThI ix) (hTI ix c) t))
         b) /\
    galois_rep_adic (subfield_generated qb {},qb) I (ThI ix)
    (ring_kernel (ThI ix,k) (pTI ix))
    (rT ix) /\
    (!q.
         prime q /\ ~(q IN Smin) /\ (!j. ix <= j /\ j < ni ==> ~(q = qi j))
         ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
             (general_linear_group (ThI ix))
             (rT ix)
             q) /\
    (!f.
         f IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> ring_matrix_map (pTI ix) (rT ix f) = r f) /\
    galois_rep_det_cyclotomic (subfield_generated qb {},qb) I (ThI ix)
    (ring_kernel (ThI ix,k) (pTI ix))
    (rT ix)
    p /\
    galois_rep_flat_at (subfield_generated qb {},qb) I (ThI ix)
    (ring_kernel (ThI ix,k) (pTI ix))
    (rT ix)
    p /\
    (!q.
         q IN Smin /\ ~(q = p)
         ==> galois_rep_unipotent_on_inertia_at (subfield_generated qb {},qb)
           I (ThI ix)
             (rT ix)
             q) /\
    ring_homomorphism (ThI ix,l) (piTI ix) /\
    (!c. c IN ring_carrier l ==> piTI ix (hTI ix c) = c) /\
    (!t. t IN ring_carrier (ThI ix) ==> pl (piTI ix t) = pTI ix t) /\
    ~(IMAGE (piTI ix)
      {a | a IN ring_carrier (ThI ix) /\
           (!b.
                b IN ring_kernel (ThI ix,l) (piTI ix)
                ==> ring_mul (ThI ix) a b = ring_0 (ThI ix))} =
      {ring_0 l}) /\
    module (ThI ix) (MoI ix,eTI ix) /\
    (?b. FINITE b /\ module_basis l (MoI ix,(\c x. eTI ix (hTI ix c) x)) b) /\
    (!x.
         x IN group_carrier (MoI ix)
         ==> module_homomorphism l ((MoI ix,(\c x. eTI ix (hTI ix c)
           x)),ring_module l)
             (BI ix x)) /\
    (!y.
         y IN group_carrier (MoI ix)
         ==> module_homomorphism l ((MoI ix,(\c x. eTI ix (hTI ix c)
           x)),ring_module l)
             (\x. BI ix x y)) /\
    (!a x y.
         a IN ring_carrier (ThI ix) /\
         x IN group_carrier (MoI ix) /\
         y IN group_carrier (MoI ix)
         ==> BI ix (eTI ix a x) y = BI ix x (eTI ix a y)) /\
    (!x.
         x IN group_carrier (MoI ix) /\
         (!y. y IN group_carrier (MoI ix) ==> BI ix x y = ring_0 l)
         ==> x = group_id (MoI ix)) /\
    (!h.
         module_homomorphism l ((MoI ix,(\c x. eTI ix (hTI ix c)
           x)),ring_module l) h
         ==> (?x.
                  x IN group_carrier (MoI ix) /\
                  (!y. y IN group_carrier (MoI ix) ==> BI ix x y = h y))) /\
    FrI ix SUBSET group_carrier (galois_group (subfield_generated qb {},qb)
      I) /\
    ring_carrier
    (subring_generated (ThI ix)
    (IMAGE (hTI ix) (ring_carrier l) UNION
     {ring_add (ThI ix) (rT ix s$1$1) (rT ix s$2$2) | s | s IN FrI ix})) =
    ring_carrier (ThI ix) /\
    ~({x | x IN group_carrier (MoI ix) /\
           (!a.
                a IN ring_kernel (ThI ix,l) (piTI ix) ==> eTI ix a x =
                  group_id (MoI ix))} =
      {group_id (MoI ix)}) /\
    module_dimension l (MoI ix,(\c x. eTI ix (hTI ix c) x)) =
    module_dimension l
    (subgroup_generated (MoI ix)
     {x | x IN group_carrier (MoI ix) /\
          (!a.
               a IN ring_kernel (ThI ix,l) (piTI ix) ==> eTI ix a x =
                 group_id (MoI ix))},
     (\c x. eTI ix (hTI ix c) x)) *
    module_dimension l
    (ring_additive_group (ThI ix),(\c t. ring_mul (ThI ix) (hTI ix c) t)) /\
    residue_map (ThI (SUC ix),k) (pTI (SUC ix)) /\
    ring_homomorphism (l,ThI (SUC ix)) (hTI (SUC ix)) /\
    (!c. c IN ring_carrier l ==> pTI (SUC ix) (hTI (SUC ix) c) = pl c) /\
    noetherian_ring (ThI (SUC ix)) /\
    adically_complete (ThI (SUC ix)) (ring_kernel (ThI (SUC ix),k) (pTI (SUC
      ix))) /\
    (?b.
         FINITE b /\
         module_basis l
         (ring_additive_group (ThI (SUC ix)),
          (\c t. ring_mul (ThI (SUC ix)) (hTI (SUC ix) c) t))
         b) /\
    galois_rep_adic (subfield_generated qb {},qb) I (ThI (SUC ix))
    (ring_kernel (ThI (SUC ix),k) (pTI (SUC ix)))
    (rT (SUC ix)) /\
    (!q.
         prime q /\ ~(q IN Smin) /\ (!j. SUC ix <= j /\ j < ni ==> ~(q = qi
           j))
         ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
             (general_linear_group (ThI (SUC ix)))
             (rT (SUC ix))
             q) /\
    (!f.
         f IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> ring_matrix_map (pTI (SUC ix)) (rT (SUC ix) f) = r f) /\
    ring_homomorphism (ThI (SUC ix),l) (piTI (SUC ix)) /\
    (!c. c IN ring_carrier l ==> piTI (SUC ix) (hTI (SUC ix) c) = c) /\
    (!t. t IN ring_carrier (ThI (SUC ix)) ==> pl (piTI (SUC ix) t) = pTI (SUC
      ix) t) /\
    ~(IMAGE (piTI (SUC ix))
      {a | a IN ring_carrier (ThI (SUC ix)) /\
           (!b.
                b IN ring_kernel (ThI (SUC ix),l) (piTI (SUC ix))
                ==> ring_mul (ThI (SUC ix)) a b = ring_0 (ThI (SUC ix)))} =
      {ring_0 l}) /\
    module (ThI (SUC ix)) (MoI (SUC ix),eTI (SUC ix)) /\
    (?b.
         FINITE b /\
         module_basis l (MoI (SUC ix),(\c x. eTI (SUC ix) (hTI (SUC ix) c)
           x)) b) /\
    (!x.
         x IN group_carrier (MoI (SUC ix))
         ==> module_homomorphism l
             ((MoI (SUC ix),(\c x. eTI (SUC ix) (hTI (SUC ix) c)
               x)),ring_module l)
             (BI (SUC ix) x)) /\
    (!y.
         y IN group_carrier (MoI (SUC ix))
         ==> module_homomorphism l
             ((MoI (SUC ix),(\c x. eTI (SUC ix) (hTI (SUC ix) c)
               x)),ring_module l)
             (\x. BI (SUC ix) x y)) /\
    (!a x y.
         a IN ring_carrier (ThI (SUC ix)) /\
         x IN group_carrier (MoI (SUC ix)) /\
         y IN group_carrier (MoI (SUC ix))
         ==> BI (SUC ix) (eTI (SUC ix) a x) y = BI (SUC ix) x (eTI (SUC ix) a
           y)) /\
    (!x.
         x IN group_carrier (MoI (SUC ix)) /\
         (!y. y IN group_carrier (MoI (SUC ix)) ==> BI (SUC ix) x y = ring_0
           l)
         ==> x = group_id (MoI (SUC ix))) /\
    (!h.
         module_homomorphism l
         ((MoI (SUC ix),(\c x. eTI (SUC ix) (hTI (SUC ix) c) x)),ring_module
           l)
         h
         ==> (?x.
                  x IN group_carrier (MoI (SUC ix)) /\
                  (!y. y IN group_carrier (MoI (SUC ix)) ==> BI (SUC ix) x y
                    = h y))) /\
    (!f.
         f IN
         group_carrier
         (decomposition_group (subfield_generated qb {},qb) I
         (M (qi ix) INTER ring_carrier (ring_of_integers qb))) /\
         (!x.
              x IN ring_carrier (ring_of_integers qb)
              ==> ring_sub qb (f x) (ring_pow qb x (qi ix)) IN M (qi ix))
         ==> ~(ring_mul l (ring_sub l (ring_of_num l (qi ix)) (ring_1 l))
               (ring_sub l
                (ring_pow l
                 (ring_matrix_trace l (ring_matrix_map (piTI (SUC ix)) (rT
                   (SUC ix) f)))
                2)
               (ring_pow l (ring_add l (ring_of_num l (qi ix)) (ring_1 l))
                 2)) =
               ring_0 l)) /\
    module_homomorphism l
    ((MoI (SUC ix),(\c x. eTI (SUC ix) (hTI (SUC ix) c) x)),
     MoI ix,
     (\c x. eTI ix (hTI ix c) x))
    (imI ix) /\
    module_homomorphism l
    ((MoI ix,(\c x. eTI ix (hTI ix c) x)),
     MoI (SUC ix),
     (\c x. eTI (SUC ix) (hTI (SUC ix) c) x))
    (jmI ix) /\
    (!y x.
         y IN group_carrier (MoI ix) /\ x IN group_carrier (MoI (SUC ix))
         ==> BI (SUC ix) (jmI ix y) x = BI ix y (imI ix x)) /\
    dlI ix IN ring_carrier (ThI (SUC ix)) /\
    (!x.
         x IN group_carrier (MoI (SUC ix)) ==> jmI ix (imI ix x) = eTI (SUC
           ix) (dlI ix) x) /\
    (!f.
         f IN
         group_carrier
         (decomposition_group (subfield_generated qb {},qb) I
         (M (qi ix) INTER ring_carrier (ring_of_integers qb))) /\
         (!x.
              x IN ring_carrier (ring_of_integers qb)
              ==> ring_sub qb (f x) (ring_pow qb x (qi ix)) IN M (qi ix))
         ==> ideal_generated l {piTI (SUC ix) (dlI ix)} =
             ideal_generated l
             {ring_mul l (ring_sub l (ring_of_num l (qi ix)) (ring_1 l))
              (ring_sub l
               (ring_pow l
                (ring_matrix_trace l (ring_matrix_map (piTI (SUC ix)) (rT
                  (SUC ix) f)))
               2)
              (ring_pow l (ring_add l (ring_of_num l (qi ix)) (ring_1 l))
                2))}) /\
    IMAGE (imI ix)
    {x | x IN group_carrier (MoI (SUC ix)) /\
         (!a.
              a IN ring_kernel (ThI (SUC ix),l) (piTI (SUC ix))
              ==> eTI (SUC ix) a x = group_id (MoI (SUC ix)))} =
    {x | x IN group_carrier (MoI ix) /\
         (!a.
              a IN ring_kernel (ThI ix,l) (piTI ix) ==> eTI ix a x = group_id
                (MoI ix))} /\
    (!s.
         s IN group_carrier (galois_group (subfield_generated qb {},qb) I)
         ==> ring_matrix_trace l (ring_matrix_map (piTI ix) (rT ix s)) =
             ring_matrix_trace l (ring_matrix_map (piTI (SUC ix)) (rT (SUC
               ix) s)))`));;

(* ------------------------------------------------------------------------- *)
(* THE BUILDER of the statement of this file. maps_tm = the statement of     *)
(* MLRSQ_RUNG_MAPS, rho_tm = the statement of ML_T1_RHO (flat family) or of  *)
(* ML_T1_RHO_STRICT (strict family). The hypotheses come in blocks: the      *)
(* setting; the common antecedent of MLRSQ_RUNG_MAPS (29 clauses); the two   *)
(* corner realizations (19 clauses each); the clauses of the conclusion of   *)
(* rho_tm on rT and on rT'; seven clauses on the points; the frame; and      *)
(* seven clauses on an element tq of the local algebra of the level N and on *)
(* the ranks. Result: the outer variables (tq last), the blocks, the two     *)
(* witnesses, the 56 clauses at the explicit element dl of the local         *)
(* algebra, the nine clauses of MLRSQ_RUNG_MAPS, and (the variable dl, the   *)
(* explicit element, the 56 clauses with the variable).                      *)
(* ------------------------------------------------------------------------- *)

let mlrsqt_core_build (strict:bool) (maps_tm:term) (rho_tm:term) =
  let kkv = mlrsqt_kk in
  let qk = mk_comb(`qi:num->num`,kkv) in
  let lv = `l:L ring` in
  let ren = mlrsqt_rename_bound "l" "l1" in
  let ringty tm s =
    hd(snd(dest_type(type_of(mlrsqt_var (fst(strip_forall tm)) s)))) in
  (* MLRSQ_RUNG_MAPS at O := l, q := qi kk *)
  let maps1 = inst [`:L`,ringty maps_tm "O"; `:K`,ringty maps_tm "k"]
                   maps_tm in
  let bvs,bbod = strip_forall maps1 in
  let bv = mlrsqt_var bvs in
  let bsub = vsubst [lv,bv "O"; qk,bv "q"] in
  let bcs = map (ren o bsub) (conjuncts(lhand bbod)) in
  if length bcs <> 67 then failwith "mlrsqt_core_build: the card" else
  let ant = map (fun i -> el i bcs) (0--28)
  and corner = map (fun i -> el i bcs) (29--47)
  and corner' = map (fun i -> el i bcs) (48--66) in
  let ims,rbody = strip_exists(ren(bsub(rand bbod))) in
  let im = el 0 ims and jm = el 1 ims in
  let rung = conjuncts rbody in
  if length rung <> 9 then failwith "mlrsqt_core_build: nine clauses" else
  (* the clauses on the representations *)
  let rho1 = inst [`:A`,ringty rho_tm "k"; `:L`,ringty rho_tm "O";
                   `:K`,ringty rho_tm "kf"] rho_tm in
  let rvs,rbod = strip_forall rho1 in
  let rv = mlrsqt_var rvs in
  let rT,rcl = dest_exists(rand rbod) in
  let rT' = mk_var("rT'",type_of rT) in
  let rsub = vsubst [`qb:A ring`,rv "k"; lv,rv "O"; `k:K ring`,rv "kf";
                     `r:(A->A)->K^2^2`,rv "rbar"; `p:num`,rv "lam"] in
  let rho = map ren (conjuncts(rsub rcl)) in
  let rho' = map (vsubst [rT',rT] o mlrsqt_up) rho in
  (* the points *)
  let piT = mk_var("piT",mk_fun_ty mlrsqt_ty_th `:L`)
  and piT' = mk_var("piT'",mk_fun_ty mlrsqt_ty_th `:L`) in
  let tpl tm = inst [mlrsqt_ty_th,`:T`] tm in
  let tv tm s = mlrsqt_var (frees tm) s in
  let pt0 = tpl mlrsqt_point_tpl in
  let pt = conjuncts(vsubst
    [mlrsqt_th_n,tv pt0 "a"; mlrsqt_ht_n,tv pt0 "h"; mlrsqt_pj_n,tv pt0 "pj";
     mlrsqt_ha_n,tv pt0 "ha";
     `theta:((complex->complex)->complex->complex)->K`,tv pt0 "th";
     piT,tv pt0 "x"] pt0) in
  let pt' = map (vsubst [piT',piT] o mlrsqt_up) pt in
  let cp0 = tpl mlrsqt_compat_tpl in
  let compat = vsubst
    [piT',tv cp0 "x'"; mlrsqt_up mlrsqt_pj_n,tv cp0 "pj'"; piT,tv cp0 "x";
     mlrsqt_pj_n,tv cp0 "pj"] cp0 in
  let points = [el 0 pt; el 0 pt'; el 1 pt; el 1 pt'; compat;
                el 2 pt; el 2 pt'] in
  (* the 56 clauses at the objects of the two levels; dl comes below *)
  let body1 = inst [mlrsqt_ty_th,`:T`; mlrsqt_ty_x,`:X`] mlrsqt_rung_text in
  let fv = mlrsqt_var (frees body1) in
  let suc = mk_comb(`SUC`,kkv) in
  let at nm ix = mk_comb(fv nm,ix) in
  let dl = mk_var("dl",mlrsqt_ty_th) in
  let up = mlrsqt_up in
  let sub =
    [up mlrsqt_th_n,at "ThI" kkv; mlrsqt_th_n,at "ThI" suc;
     up mlrsqt_ht_n,at "hTI" kkv; mlrsqt_ht_n,at "hTI" suc;
     up mlrsqt_pt_n,at "pTI" kkv; mlrsqt_pt_n,at "pTI" suc;
     rT',at "rT" kkv; rT,at "rT" suc;
     mlrsqt_frobset,at "FrI" kkv;
     piT',at "piTI" kkv; piT,at "piTI" suc;
     up mlrsqt_mo_n,at "MoI" kkv; mlrsqt_mo_n,at "MoI" suc;
     bv "eT'",at "eTI" kkv; bv "eT",at "eTI" suc;
     bv "bT'",at "BI" kkv; bv "bT",at "BI" suc;
     im,at "imI" kkv; jm,at "jmI" kkv; dl,at "dlI" kkv] in
  let clauses0 = conjuncts(subst sub body1) in
  if length clauses0 <> 56 then failwith "mlrsqt_core_build: 56" else
  let clauses1 =
    if strict then
      map (fun i -> if i = 10 then el 6 rho' else el i clauses0) (0--55)
    else clauses0 in
  (* the element tq, the rank clauses *)
  let r5 = el 5 rung and r8 = el 8 rung in
  let tq,r5b = dest_forall r5 in
  let tq1,tq2 = dest_conj(lhand r5b) in
  let dlx =
    rand(rator(rand(snd(dest_imp(snd(dest_forall(rand r5b))))))) in
  let tr0 = tpl mlrsqt_trace_tpl in
  let tq3 = vsubst [qk,tv tr0 "q0"; mlrsqt_th_n,tv tr0 "a"; rT,tv tr0 "rr";
                    tq,tv tr0 "tq"] tr0 in
  let f48,b48 = dest_forall(el 47 clauses1) in
  let neg48 = rand b48 in
  let trtm = find_term (fun t ->
    match t with
      Comb(Comb(Const("ring_matrix_trace",_),_),_) -> true
    | _ -> false) neg48 in
  let ne = subst [mk_comb(piT,tq),trtm] neg48 in
  if vfree_in f48 ne then failwith "mlrsqt_core_build: the inequality" else
  let rankle = el 5 (conjuncts(lhand(snd(strip_forall r8)))) in
  let extra = [tq1; tq2; tq3; ne; el 25 clauses1; el 26 clauses1; rankle] in
  let clauses = map (vsubst [dlx,dl]) clauses1 in
  let setting =
    [`qbar_setting (qb:A ring)`; `FINITE (sp:num->bool)`;
     `FINITE (ring_carrier (k:K ring))`] in
  let frame = if strict then mlrsqt_frame_strict else mlrsqt_frame in
  let blocks =
    [setting; ant; corner; corner'; rho; rho'; points; frame; extra] in
  let allv = freesl (flat blocks @ clauses) in
  let outer = map (mlrsqt_var allv) mlrsqt_outer_names @ [tq] in
  let left = subtract allv (outer @ [im; jm]) in
  if left <> [] then
    failwith ("mlrsqt_core_build: free " ^ fst(dest_var(hd left))) else
  outer,blocks,(im,jm),clauses,rung,(dl,dlx,clauses1);;

let mlrsqt_core_statement (outer,blocks,(im,jm),clauses,rung,dls) =
  list_mk_forall(outer,
    mk_imp(list_mk_conj(flat blocks),
           list_mk_exists([im; jm],list_mk_conj clauses)));;

(* ========================================================================= *)
(* Section 5. The proof: a derivation from the conjunction of the            *)
(* hypotheses. Every cited theorem is specialized at the letters by the      *)
(* names of its variables, and its antecedents are found, up to alpha,       *)
(* among the hypotheses and the facts derived so far.                        *)
(* ========================================================================= *)

(* |- !vs. ant ==> c1 /\ c2 gives |- !vs. ant ==> c1 *)

let mlrsqt_first_consequent (th:thm) =
  let vs = fst(strip_forall(concl th)) in
  let vs' = map (genvar o type_of) vs in
  let th1 = SPECL vs' th in
  GENL vs' (DISCH (lhand(concl th1)) (CONJUNCT1(UNDISCH th1)));;

(* The derived facts of the upper level and of the setting: the pool. *)

let mlrsqt_core_pool (strict:bool) (outer:term list) (blocks:term list list)
                     (pool0:thm list) =
  let ov = mlrsqt_var outer in
  let kkv = ov "kk" in
  let qk = mk_comb(ov "qi",kkv) in
  let n' = mlrsqt_up `N:num` in
  let use = mlrsqt_use outer in
  let hy i j = mlrsqt_from_pool pool0 (el j (el i blocks)) in
  let qbs = CONJUNCTS(REWRITE_RULE[qbar_setting] (hy 0 0)) in
  let pool1 = qbs @ pool0 in
  let d1 = use pool1 ["N",ov "N"; "q",qk] MLRSQT_LEVEL_SQ_NONZERO in
  let d2 = use pool1 ["N",ov "N"; "q",qk; "sp",ov "sp"]
               MLRSQT_LEVEL_SQ_PRIMES in
  let d3 = use pool1 ["k",ov "k"; "tb",ov "thetabar"; "tb'",ov "thetabar'";
                      "l0",ov "l0"; "sp",ov "sp"] MLRSQT_NONEIS_UP in
  let d7a = use pool1 ["N",ov "N"; "Smin",ov "Smin"; "qi",ov "qi"; "ix",kkv;
                       "ni",ov "ni"] MLRSQT_FRAME_UP_PRIMES in
  let d7b = use pool1 ["N",ov "N"; "Smin",ov "Smin"; "p",ov "p"; "q",qk]
                MLRSQT_FRAME_UP_ONCE in
  let d7c =
    if strict then [] else
    [use pool1 ["N",ov "N"; "p",ov "p"; "q",qk] MLRSQT_LEVEL_SQ_NOT_DIVIDES] in
  let place = MP (SPEC qk (hy 7 (if strict then 5 else 6)))
                 (mlrsqt_from_pool pool0 (mk_comb(`prime`,qk))) in
  let places = use pool1
    ["qb",ov "qb"; "pv",ov "Vq"; "pm",ov "M"; "sp",ov "sp"] MLRSQT_PLACES in
  let coeff = CONJUNCTS(use pool1 ["l",ov "l"; "k",ov "k"; "pl",ov "pl"]
                            MLRSQT_COEFF_FACTS) in
  let pool2 = [d1; d2; d3; d7a; d7b; place; places] @ d7c @ coeff @ pool1 in
  let d4 = use pool2 ["O",ov "l"; "q",qk] MLRSQ_MODULAR_LEVEL_SQ in
  let pool3 = d4 :: pool2 in
  let ring' = CONJUNCTS(use pool3
    ["N",n'; "O",ov "l"; "theta",ov "theta'"; "thetabar",ov "thetabar'"]
    ML_T1_RING)
  and ring = CONJUNCTS(use pool3 ["O",ov "l"] ML_T1_RING) in
  let hom = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (hy 4 0)
  and hom' = MATCH_MP MLRSQT_ADIC_HOMOMORPHISM (hy 5 0) in
  let tr' = mlrsqt_first_consequent (hy 5 2) in
  [hom; hom'; tr'] @ pool3,ring,ring';;

(* The clauses 48 and 54: a fact th0 that speaks of pt tq, turned into the  *)
(* clause cl = !f. frob f ==> (the same with the trace of pt o rT at f) by  *)
(* trf = |- !f. frob f ==> trace = pt tq.                                   *)

let mlrsqt_at_frobenius (trf:thm) (th0:thm) (cl:term) =
  let f,b = dest_forall cl in
  let f' = genvar(type_of f) in
  let frob = vsubst [f',f] (lhand b) in
  let eq = MP (SPEC f' trf) (ASSUME frob) in
  let th1 = GEN f' (DISCH frob (SUBS [SYM eq] th0)) in
  if aconv (concl th1) cl then th1
  else failwith "mlrsqt_at_frobenius";;

(* piT' (T_p) = piT (T_p) in the letters mlt1_ttl of the trace clauses. *)

let mlrsqt_compat_ttl (compat:thm) (n:term) (n':term) (sp:term) =
  let pv = genvar `:num` in
  let asm = mk_conj(mk_comb(`prime`,pv),
                    mk_neg(mk_comb(mk_comb(`(IN):num->(num->bool)->bool`,
                                           pv),sp))) in
  let tha = ASSUME asm in
  let e1 = MP (SPECL [n'; sp; pv] MLT1_TTL) tha
  and e2 = MP (SPECL [n; sp; pv] MLT1_TTL) tha in
  GEN pv (DISCH asm (SUBS [SYM e1; SYM e2] (MP (SPEC pv compat) tha)));;

(* Which of the derived clauses differ from the terms asked for. *)

let mlrsqt_report_clauses (clauses:term list) (ths:thm list) =
  print_string ("@@MLRSQT clauses: " ^ string_of_int ((length clauses)) ^ " asked, " ^ string_of_int ((length ths)) ^ " derived@@\n");
  let m = min (length clauses) (length ths) in
  do_list (fun i ->
    if not(aconv (el i clauses) (concl(el i ths))) then
      print_string ("@@MLRSQT clause " ^ string_of_int ((i + 1)) ^ " differs@@\n"))
    (0--(m - 1));;

(* THE DERIVATION of the statement built by mlrsqt_core_build. *)

let mlrsqt_core_prove (strict:bool) (maps_th:thm)
      ((outer,blocks,(im,jm),clauses,rung,dls) as parts) =
  let stm = mlrsqt_core_statement parts in
  let hyp_tm = list_mk_conj(flat blocks) in
  let pool0 = CONJUNCTS(ASSUME hyp_tm) in
  let pool,ring,ring' = mlrsqt_core_pool strict outer blocks pool0 in
  let ov = mlrsqt_var outer in
  let kkv = ov "kk" and l = ov "l" in
  let qk = mk_comb(ov "qi",kkv) in
  let n' = mlrsqt_up `N:num` in
  let th = mlrsqt_th_n and th' = mlrsqt_up mlrsqt_th_n in
  let use = mlrsqt_use outer in
  let hy i j = mlrsqt_from_pool pool0 (el j (el i blocks)) in
  let cl i = el (i - 1) clauses in
  let tq = last outer in
  (* MLRSQ_RUNG_MAPS *)
  let maps = use pool ["O",l; "q",qk] maps_th in
  let rbody = list_mk_conj rung in
  let rths = CONJUNCTS(ASSUME rbody) in
  (* the level N * qi kk EXP 2: clauses 1 to 27 *)
  let c8 = use pool ["qb",ov "qb"; "a",th'; "rT",ov "rT'"; "N",n'; "ix",kkv]
               MLT1B_UNRAMIFIED_FORM in
  let c11 =
    if strict then hy 5 6 else
    MP (hy 5 7) (mlrsqt_from_pool pool (lhand(el 7 (el 5 blocks)))) in
  let c12 = use pool ["qb",ov "qb"; "a",th'; "rT",ov "rT'"; "N",n']
                MLT1B_UNIPOTENT_FORM in
  let pc' = CONJUNCTS(use pool
    ["N",n'; "O",l; "theta",ov "theta'"; "piT",ov "piT'"]
    MLT1B_POINT_CLAUSES) in
  let gen' = CONJUNCTS(use pool
    ["N",n'; "k",ov "qb"; "O",l; "kf",ov "k"; "theta",ov "theta'";
     "rT",ov "rT'"] MLT1_RHO_TRACES_GENERATE) in
  let upper =
    map (fun i -> el i ring') (0--5) @
    [hy 5 0; c8; hy 5 1; hy 5 4; c11; c12; hy 6 1; hy 6 3] @ pc' @
    [hy 3 0; hy 3 1] @ map (hy 3) (14--18) @ gen' @ [hy 8 4; hy 8 5] in
  (* the level N: clauses 28 to 47 *)
  let c35 = use pool ["qb",ov "qb"; "a",th; "rT",ov "rT";
                      "ix",mk_comb(`SUC`,kkv)] MLT1B_UNRAMIFIED_FORM in
  let pc = CONJUNCTS(use pool ["O",l] MLT1B_POINT_CLAUSES) in
  let lower =
    map (fun i -> el i ring) (0--5) @
    [hy 4 0; c35; hy 4 1; hy 6 0; hy 6 2] @ pc @
    [hy 2 0; hy 2 1] @ map (hy 2) (14--18) in
  (* the rung: clauses 48 to 56 *)
  let hs = mlrsqt_ht_n in
  let pool5 = hy 8 0 :: hy 8 1 :: hy 8 2 :: el 1 ring :: pool in
  let trf = use pool5
    ["qb",ov "qb"; "a",th; "l",l; "pt",ov "piT"; "r1",ov "rT"; "q",qk;
     "v",mk_comb(ov "Vq",qk); "m",mk_comb(ov "M",qk); "tq",tq]
    MLRSQT_TRACE_AT_FROBENIUS in
  let c48 = mlrsqt_at_frobenius trf (hy 8 3) (cl 48) in
  let c52 = use pool5 ["l",l; "a",th; "hs",hs; "q",qk; "tq",tq]
                MLRSQT_DELTA_IN_CARRIER in
  let c53 = MP (SPEC tq (el 5 rths)) (CONJ (hy 8 0) (hy 8 1)) in
  let pd = use pool5 ["l",l; "a",th; "hs",hs; "pt",ov "piT"; "q",qk; "tq",tq]
               MLRSQT_POINT_DELTA in
  let c54 = mlrsqt_at_frobenius trf pd (cl 54) in
  let c55 = mlrsqt_mp (hy 8 6 :: pool)
                      (SPECL [ov "piT"; ov "piT'"] (el 8 rths)) in
  let kid = MATCH_MP MLRSQT_KERNEL_IDEAL (el 0 ring)
  and kid' = MATCH_MP MLRSQT_KERNEL_IDEAL (el 0 ring') in
  let pk = use (el 0 pc :: pool)
    ["a",th; "l",l; "k",ov "k"; "rs",mlrsqt_pt_n; "pl",ov "pl"; "pt",ov "piT"]
    MLRSQT_POINT_KERNEL
  and pk' = use (el 0 pc' :: pool)
    ["a",th'; "l",l; "k",ov "k"; "rs",mlrsqt_up mlrsqt_pt_n; "pl",ov "pl";
     "pt",ov "piT'"] MLRSQT_POINT_KERNEL in
  let ttl = mlrsqt_compat_ttl (hy 6 4) (ov "N") n' (ov "sp") in
  let lam_of th0 =
    let vs,bod = strip_forall(concl th0) in
    mk_abs(hd vs,rand(lhand(rand bod))) in
  let ker th0 = rand(rator(concl th0)) in
  let c56 = mlrsqt_use_beta outer ([kid; kid'; pk; pk'; ttl] @ pool)
    ["qb",ov "qb"; "a1",th'; "j1",ker (hy 5 0); "a2",th; "j2",ker (hy 4 0);
     "l",l; "jl",rand(concl pk); "pt1",ov "piT'"; "pt2",ov "piT";
     "r1",ov "rT'"; "r2",ov "rT"; "sx",ov "sp"; "t1",lam_of (hy 5 2);
     "t2",lam_of (hy 4 2)] MLRSQT_TRACES_EQ in
  (* the assembly *)
  let rung_cls =
    [c48; el 0 rths; el 1 rths; el 2 rths; c52; c53; c54; c55; c56] in
  let all = end_itlist CONJ (upper @ lower @ rung_cls) in
  let cbody = list_mk_conj clauses in
  if not(aconv (concl all) cbody) then
    (mlrsqt_report_clauses clauses (upper @ lower @ rung_cls);
     failwith "mlrsqt_core_prove: clauses") else
  let ex2 = mk_exists(jm,cbody) in
  let ex1 = mk_exists(im,ex2) in
  let th1 = EXISTS (ex1,im) (EXISTS (ex2,jm) (EQ_MP (ALPHA (concl all) cbody)
                                                    all)) in
  let th2 = CHOOSE (jm,ASSUME(mk_exists(jm,rbody))) th1 in
  let th3 = CHOOSE (im,maps) th2 in
  let th4 = GENL outer (DISCH hyp_tm th3) in
  if hyp th4 = [] && aconv (concl th4) stm then th4
  else failwith "mlrsqt_core_prove: the statement";;

(* ========================================================================= *)
(* Section 6. The two theorems.                                              *)
(* ========================================================================= *)

let mlrsqt_rung_clauses_parts =
  mlrsqt_core_build false (concl MLRSQ_RUNG_MAPS) (concl ML_T1_RHO);;

let MLRSQT_RUNG_CLAUSES =
  mlrsqt_core_prove false MLRSQ_RUNG_MAPS mlrsqt_rung_clauses_parts;;

the_interface := ml_aut_rungsq_tside_saved_interface;;
type_invention_error := ml_aut_rungsq_tside_saved_tie;;
