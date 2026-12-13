(* ========================================================================= *)
(* Local conditions VII: the last clause of the datum with its local         *)
(* conditions. At every prime q not dividing M with q <> lam, the Frobenius  *)
(* elements of the datum's rT have one trace t in T_m and determinant q.     *)
(* With FLT/datumcond.ml this gives the whole statement. The file needs      *)
(* FLT/datumcond.ml and FLT/cyclochar.ml.                                    *)
(*                                                                           *)
(*   GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS and                                 *)
(*   GALOIS_REP_FROBENIUS_TRACE_DET_UNRAMIFIED: the determinant and the      *)
(*   trace at Frobenius elements at an unramified prime.                     *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_GALOIS_REP_DATUM_LOCAL_CONDITIONS_FROBENIUS: the    *)
(*   datum with all the clauses.                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

needs "FLT/datumcond.ml";;
needs "FLT/cyclochar.ml";;

(* ------------------------------------------------------------------------- *)
(* Frobenius at an unramified prime. GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS:    *)
(* over a local Noetherian ring, a representation whose determinant is       *)
(* cyclotomic at lam has det rT(f) = q at every Frobenius element f at a     *)
(* prime                                                                     *)
(* q <> lam. f acts on the lam^n-th roots of unity as x |-> x^q              *)
(* (QBAR_CYCLOTOMIC_FROBENIUS), so det rT(f) - q lies in (lam^n), inside     *)
(* mT^n, for every n, and so is 0 (KRULL_INTERSECTION_RING_LOCAL).           *)
(* GALOIS_REP_FROBENIUS_TRACE_DET_UNRAMIFIED: if moreover rT is unramified   *)
(* at q, all Frobenius elements at q have the same trace t, since their      *)
(* images are conjugate (GALOIS_REP_FROBENIUS_CONJUGATE,                     *)
(* RING_MATRIX_TRACE_CONJUGATE).                                             *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS = prove
 (`!(k:Q ring) (Tr:E ring) mT (rT:(Q->Q)->E^N^N) lam q v m f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = lam EXP n) /\
        local_ring Tr /\ noetherian_ring Tr /\ proper_ideal Tr mT /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          Tr mT rT lam /\
        prime lam /\ prime q /\ ~(q = lam) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_det Tr (rT f) = ring_of_num Tr q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:Q ring`; `q:num`; `v:Q->bool`; `m:Q->bool`; `q:num`;
                 `f:Q->Q`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:Q->Q) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:Q->Q) IN group_carrier
        (decomposition_group(subfield_generated (k:Q ring) {},k) I
          (m INTER ring_carrier(ring_of_integers k)))` THEN
    REWRITE_TAC[decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:Q ring`; `v:Q->bool`; `m:Q->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det Tr ((rT:(Q->Q)->E^N^N) f) IN ring_carrier Tr`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [galois_rep_det_cyclotomic]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`Tr:E ring`; `mT:E->bool`] KRULL_INTERSECTION_RING_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `ring_sub Tr (ring_matrix_det Tr ((rT:(Q->Q)->E^N^N) f))
       (ring_of_num Tr q)` o
    MATCH_MP (SET_RULE
      `INTERS s = {a:E} ==> !x. x IN INTERS s ==> x = a`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `z:Q` STRIP_ASSUME_TAC o SPEC `n:num` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_order:(Q)ring->Q->num`)) (concl th))) THEN
    MP_TAC(ISPECL [`k:Q ring`; `v:Q->bool`; `m:Q->bool`; `q:num`;
                   `lam EXP n`; `z:Q`; `f:Q->Q`]
      QBAR_CYCLOTOMIC_FROBENIUS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(q:num) divides lam` MP_TAC THENL
       [MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `n:num` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `f:Q->Q`; `q:num`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [galois_rep_det_cyclotomic]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:E) IN s ==> x IN t`) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; SING_SUBSET; EMPTY_SUBSET;
                RING_OF_NUM_EXP] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[proper_ideal];
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_OF_NUM]]);;

let GALOIS_REP_FROBENIUS_TRACE_DET_UNRAMIFIED = prove
 (`!(k:Q ring) (Tr:E ring) mT (rT:(Q->Q)->E^N^N) lam q.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = lam EXP n) /\
        local_ring Tr /\ noetherian_ring Tr /\ proper_ideal Tr mT /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group Tr) rT /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          Tr mT rT lam /\
        galois_rep_unramified_at (subfield_generated k {},k) I
          (general_linear_group Tr) rT q /\
        prime lam /\ prime q /\ ~(q = lam)
        ==> ?t. t IN ring_carrier Tr /\
                !v m f. valuation_lies_over k (v,m) q /\
                        is_frobenius_at (subfield_generated k {},k) I
                          (v,m) q f
                        ==> ring_matrix_trace Tr (rT f) = t /\
                            ring_matrix_det Tr (rT f) = ring_of_num Tr q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v m f. valuation_lies_over (k:Q ring) (v,m) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) q f
            ==> f IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                ring_matrix_det Tr ((rT:(Q->Q)->E^N^N) f) = ring_of_num Tr q`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:Q ring`; `q:num`; `v:Q->bool`; `m:Q->bool`; `q:num`;
                     `f:Q->Q`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[decomposition_group] THEN
      MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_FROBENIUS THEN
      MAP_EVERY EXISTS_TAC [`k:Q ring`; `mT:E->bool`; `lam:num`;
                            `v:Q->bool`; `m:Q->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?v0 m0 f0. valuation_lies_over (k:Q ring) (v0,m0) q /\
               is_frobenius_at (subfield_generated k {},k) I
                 (v0,m0) q f0` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v0:Q->bool` (X_CHOOSE_THEN `m0:Q->bool`
      (X_CHOOSE_THEN `f0:Q->Q` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `ring_matrix_trace Tr ((rT:(Q->Q)->E^N^N) f0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    MP_TAC(ISPECL [`k:Q ring`;
                   `general_linear_group(Tr:E ring):(E^N^N)group`;
                   `rT:(Q->Q)->E^N^N`; `q:num`; `v0:Q->bool`; `m0:Q->bool`;
                   `v:Q->bool`; `m:Q->bool`; `f0:Q->Q`; `f:Q->Q`]
      GALOIS_REP_FROBENIUS_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:Q->Q` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(f0:Q->Q) IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `inverse(h:Q->Q) IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group(subfield_generated (k:Q ring) {},k) I`;
        `h:Q->Q`] GROUP_INV) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f0:Q->Q) o inverse h IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group(subfield_generated (k:Q ring) {},k) I`;
        `f0:Q->Q`; `inverse(h:Q->Q)`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
          ==> ring_matrix Tr ((rT:(Q->Q)->E^N^N) g) /\
              ring_unit Tr (ring_matrix_det Tr (rT g))`
    ASSUME_TAC THENL
     [X_GEN_TAC `g:Q->Q` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `group_homomorphism
         (galois_group(subfield_generated (k:Q ring) {},k) I,
          general_linear_group Tr) (rT:(Q->Q)->E^N^N)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `g:Q->Q` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:Q ring) {},k) I`;
      `general_linear_group(Tr:E ring):(E^N^N)group`;
      `rT:(Q->Q)->E^N^N`] GROUP_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:Q ring) {},k) I`;
      `general_linear_group(Tr:E ring):(E^N^N)group`;
      `rT:(Q->Q)->E^N^N`] GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP;
                    CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_TRACE_CONJUGATE THEN ASM_SIMP_TAC[];
    EXISTS_TAC `ring_0 Tr:E` THEN REWRITE_TAC[RING_0] THEN
    ASM_MESON_TAC[]]);;
