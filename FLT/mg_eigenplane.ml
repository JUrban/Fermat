(* ========================================================================= *)
(* For the eigenplane of a newform in the Tate module of J_0(M): a copy of a *)
(* complete discrete valuation ring on the type num->P, the Hecke operator   *)
(* at a prime of the level in the eigen-ideal, and the terms of the          *)
(* eigenplane statement.                                                     *)
(*                                                                           *)
(* 1. A complete discrete valuation ring oo with finite residue field, of    *)
(*    characteristic 0 and residue characteristic lam, has a copy b on the   *)
(*    type num->P with the same properties and a homomorphism from the       *)
(*    lam-adic integers (COMPLETE_DVR_COPY_PADIC): the ring b of the         *)
(*    eigenplane statement.                                                  *)
(* 2. At a prime q of the level the coefficient a_q of a normalized newform  *)
(*    is an integer a in {0,1,-1}, and X_q - a lies in the eigen-ideal       *)
(*    (NEWFORM_BAD_PRIME_EIGEN_IDEAL).                                       *)
(* 3. The terms of the eigenplane statement that FLT/                        *)
(*    mg_eigenplane_det.ml proves: the base change of the Tate module, the   *)
(*    Galois maps, the Hecke maps and the plane (the common eigenspace of    *)
(*    the Hecke operators at the good primes in fK (x) T, FLT/               *)
(*    mg_eigenplane_core.ml).                                                *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

type_invention_error := false;;
needs "FLT/mg_eigenplane_core.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/adicresidue.ml";;
type_invention_error := false;;
needs "ANT/local_fields.ml";;

let mg_eigenplane_saved_interface = !the_interface;;
let mg_eigenplane_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* 2. At a prime q of the level the coefficient a_q of the newform is an     *)
(* integer a in {0,1,-1}, and X_q - a lies in the eigen-ideal.               *)
(* ------------------------------------------------------------------------- *)

(* The algebraic half: the action on the eigenspace of the Tate module is    *)
(* not stated here.                                                          *)
let NEWFORM_BAD_PRIME_EIGEN_IDEAL = prove
 (`!M fm q.
        ~(M = 0) /\ normnew M 2 fm /\ prime q /\ q divides M
        ==> ?a:int. (a = &0 \/ a = &1 \/ a = -- &1) /\
                    qcoefficient (&1) fm q = Cx(real_of_int a) /\
                    hecke_gen q IN ring_carrier hecke_alg /\
                    ring_sub hecke_alg (hecke_gen q) (ring_of_int hecke_alg a)
                    IN eigen_ideal complex_ring (\l. qcoefficient (&1) fm l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?a:int. (a = &0 \/ a = &1 \/ a = -- &1) /\
            qcoefficient (&1) fm q = Cx(real_of_int a)`
  MP_TAC THENL
   [MP_TAC(SPECL [`M:num`; `fm:complex->complex`; `q:num`]
      NEWFORM_BAD_PRIME_COEFF) THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `q EXP 2 divides M` THEN
    ASM_REWRITE_TAC[] THENL
     [DISCH_TAC THEN EXISTS_TAC `&0:int` THEN
      ASM_REWRITE_TAC[int_of_num_th];
      REWRITE_TAC[COMPLEX_RING
       `x pow 2 = Cx(&1) <=> (x - Cx(&1)) * (x + Cx(&1)) = Cx(&0)`;
       COMPLEX_ENTIRE] THEN
      STRIP_TAC THENL
       [EXISTS_TAC `&1:int` THEN REWRITE_TAC[int_of_num_th] THEN
        POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING;
        EXISTS_TAC `-- &1:int` THEN
        REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
        POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "aq")) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `hecke_gen q IN ring_carrier hecke_alg` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hecke_alg; hecke_gen; POLY_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism (hecke_alg,complex_ring)
     (poly_extend (integer_ring,complex_ring) (ring_of_int complex_ring)
       (\l. qcoefficient (&1) fm l))`
  (LABEL_TAC "peh") THENL
   [REWRITE_TAC[hecke_alg] THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; COMPLEX_RING_CLAUSES;
                IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub hecke_alg (hecke_gen q) (ring_of_int hecke_alg a) IN
    ring_carrier hecke_alg`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_OF_INT]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEM_EIGEN_IDEAL_IFF] THEN
  USE_THEN "peh" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th; RING_OF_INT;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  SUBGOAL_THEN
   `poly_extend (integer_ring,complex_ring) (ring_of_int complex_ring)
     (\l. qcoefficient (&1) fm l) (hecke_gen q) = qcoefficient (&1) fm q`
  SUBST1_TAC THENL
   [REWRITE_TAC[hecke_gen] THEN
    MP_TAC(ISPECL
     [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
      `\l:num. qcoefficient (&1) fm l`; `q:num`] POLY_EXTEND_VAR) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; COMPLEX_RING_CLAUSES;
                IN_UNIV];
    ALL_TAC] THEN
  USE_THEN "aq" SUBST1_TAC THEN REWRITE_TAC[COMPLEX_RING_OF_INT] THEN
  MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* 3. The terms of the eigenplane statement of FLT/                          *)
(* mg_eigenplane_det.ml: the base change bc, the Galois maps galk, the Hecke *)
(* maps hekk and the plane wl (the common eigenspace of the Hecke operators  *)
(* at the good primes).                                                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_eigenplane_saved_interface;;
type_invention_error := mg_eigenplane_saved_tie;;
