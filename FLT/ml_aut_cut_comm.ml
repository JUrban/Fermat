(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE OPERATOR OF A LEVEL AND THE *)
(* IDEMPOTENT OF A CORNER THROUGH THE MAPS OF AN INSERT RUNG (level N to     *)
(* N q^2 at a prime q that does not divide N; up = mlrsq_up, down =          *)
(* mlrsq_down of FLT/ml_aut_rungsq.ml).                                      *)
(*                                                                           *)
(* 1. The operator of the central elements. For a finite set sq of primes    *)
(* not dividing N, m their product, and a prime q not dividing N and not in  *)
(* sq, at coefficients ring_module k and with u = CARD (ml_xi_units p q) *   *)
(* (q + 1):                                                                  *)
(*   ML_XI_LEVEL_UP_COMM, ML_XI_LEVEL_DOWN_COMM: the operator of sq passes   *)
(*     up and down (levels N m^2 and (N m^2) q^2);                           *)
(*   ML_XI_LEVEL_UP:   ml_xi_level k p N (q INSERT sq) (up v) =              *)
(*                     u up (ml_xi_level k p N sq v);                        *)
(*   ML_XI_LEVEL_DOWN: down (ml_xi_level k p N (q INSERT sq) z) =            *)
(*                     u ml_xi_level k p N sq (down z).                      *)
(*                                                                           *)
(* 2. The idempotents of the two corners. In the setting of the theorem on   *)
(* the corners of the levels N and N q^2 (two idempotent splittings of the   *)
(* operator subalgebras with residue maps whose systems agree away from q,   *)
(* any module of coefficients):                                              *)
(*   MLCSQ_UP_SEPARATION_GEN: es' i0' (up f) = es' i0' (up (es i0 f)),       *)
(*   MLCSQ_UP_CORNER_GEN:     es' i0' (up f) = up (es i0 f)                  *)
(* for every class f of the level N: up carries the corner of es i0 into     *)
(* the corner of es' i0' (the theorem quoted) and the complement of the      *)
(* first into the kernel of es' i0' (MLSEP_CORNER_SEPARATION of FLT/         *)
(* ml_aut_cut_sep.ml).                                                       *)
(*                                                                           *)
(* No new constant. The file pins the numeral priorities after its needs     *)
(* lines and restores the interface at its end.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_cut_comm_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_cut_sep.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_xi_levels.ml";;

let ml_aut_cut_comm_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE OPERATOR OF A LEVEL AND THE TWO MAPS OF THE RUNG, at coefficients  *)
(* ring_module k for any ring k. N a level, sq a finite set of primes not    *)
(* dividing N, m their product, q one more prime that does not divide N and  *)
(* is not in sq; up = mlrsq_up k (N m^2) q and down = mlrsq_down k (N m^2) q *)
(* between the levels N m^2 and (N m^2) q^2 = (N q^2) m^2.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The classes of the two levels: H^1 is a module at both, T_q preserves     *)
(* the lower one, i_d maps it up and j_d maps the upper one down (d = 1, q,  *)
(* q^2).                                                                     *)
(* ------------------------------------------------------------------------- *)

let MLCSQ_LEVEL_PARTS = prove
 (`!(k:A ring) M q.
     ~(M = 0) /\ prime q
     ==> module k (cohcarrier_h1 M
            (group_carrier(unit_group(integer_mod_ring M)))
            (ring_module k)) /\
         module k (cohcarrier_h1 (M * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
            (ring_module k)) /\
         (!z. z IN group_carrier(FST(cohcarrier_h1 M
                (group_carrier(unit_group(integer_mod_ring M)))
                (ring_module k)))
              ==> cohcarrier_hecke_t M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    q (ring_module k) z IN
                  group_carrier(FST(cohcarrier_h1 M
                    (group_carrier(unit_group(integer_mod_ring M)))
                    (ring_module k)))) /\
         (!d z. (d = 1 \/ d = q \/ d = q EXP 2) /\
                z IN group_carrier(FST(cohcarrier_h1 M
                  (group_carrier(unit_group(integer_mod_ring M)))
                  (ring_module k)))
                ==> cohcarrier_i_deg (M * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (M * q EXP 2)))) d z IN
                    group_carrier(FST(cohcarrier_h1 (M * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (M * q EXP 2)))) (ring_module k)))) /\
         (!d z. (d = 1 \/ d = q \/ d = q EXP 2) /\
                z IN group_carrier(FST(cohcarrier_h1 (M * q EXP 2)
                  (group_carrier(unit_group(integer_mod_ring
                    (M * q EXP 2)))) (ring_module k)))
                ==> cohcarrier_j_deg M
                      (group_carrier(unit_group(integer_mod_ring M)))
                      (M * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (M * q EXP 2)))) d (ring_module k) z IN
                    group_carrier(FST(cohcarrier_h1 M
                      (group_carrier(unit_group(integer_mod_ring M)))
                      (ring_module k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(M * q EXP 2 = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  REWRITE_TAC[ring_module] THEN
  ASSUME_TAC(REWRITE_RULE[ring_module]
    (ISPEC `k:A ring` MODULE_RING_MODULE)) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COHCARRIER_HECKE_T_IN_H1 THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SPEC_TAC(`z:int^2^2->A`,`z:int^2^2->A`) THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC COHCARRIER_I_DEG_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ; EXP_EQ_0; ARITH_EQ];
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC COHCARRIER_J_DEG_IN_H1 THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o check
      (is_disj o concl)) THEN
    ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ; EXP_EQ_0; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The operator of sq passes up and down: it passes every i_d and j_d        *)
(* (ML_XI_IDEG, ML_XI_JDEG at e = q^2) and T_q (q is prime to m), and up and *)
(* down are combinations of these.                                           *)
(* ------------------------------------------------------------------------- *)

let ML_XI_LEVEL_UP_COMM = prove
 (`!N sq (k:A ring) p q.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N)) /\
     prime q /\ ~(q divides N) /\ ~(q IN sq)
     ==> !v. v IN group_carrier(FST(cohcarrier_h1
                 (N * nproduct sq (\r. r) EXP 2)
                 (group_carrier(unit_group(integer_mod_ring
                   (N * nproduct sq (\r. r) EXP 2))))
                 (ring_module k)))
             ==> ml_xi_level k p (N * q EXP 2) sq
                   (mlrsq_up k (N * nproduct sq (\r. r) EXP 2) q
                      (ring_module k) v) =
                 mlrsq_up k (N * nproduct sq (\r. r) EXP 2) q
                   (ring_module k) (ml_xi_level k p N sq v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(q = 0) /\ ~(nproduct sq (\r:num. r) = 0) /\
    coprime(nproduct sq (\r. r),N * q EXP 2) /\
    coprime(q,nproduct sq (\r. r)) /\
    (!r. r IN sq ==> prime r /\ ~(r divides N * q EXP 2)) /\
    q divides q EXP 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_SMT_TAC[PRIME_COPRIME_EQ; PRIME_DIVPROD_EQ; PRIME_DIVEXP;
                    DIVIDES_PRIME_PRIME];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME];
      ASM_SMT_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
      REWRITE_TAC[EXP_2] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gmh")
    (CONJUNCTS_THEN2 (LABEL_TAC "xl")
      (CONJUNCTS_THEN2 (LABEL_TAC "xt") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`N * q EXP 2`; `sq:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "xql" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(LABEL_TAC "tor")] THEN
  SUBGOAL_THEN
   `!d z. d divides q EXP 2 /\
          z IN group_carrier(FST(cohcarrier_h1
                 (N * nproduct sq (\r. r) EXP 2)
                 (group_carrier(unit_group(integer_mod_ring
                   (N * nproduct sq (\r. r) EXP 2))))
                 (ring_module (k:A ring))))
          ==> ml_xi_level k p (N * q EXP 2) sq
                (cohcarrier_i_deg ((N * q EXP 2) * nproduct sq (\r. r) EXP 2)
                  (group_carrier(unit_group(integer_mod_ring
                    ((N * q EXP 2) * nproduct sq (\r. r) EXP 2)))) d z) =
              cohcarrier_i_deg ((N * q EXP 2) * nproduct sq (\r. r) EXP 2)
                (group_carrier(unit_group(integer_mod_ring
                  ((N * q EXP 2) * nproduct sq (\r. r) EXP 2)))) d
                (ml_xi_level k p N sq z)`
  (LABEL_TAC "ideg") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ml_xi_level] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ML_XI_IDEG THEN
    ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(N * q EXP 2) * nproduct sq (\r:num. r) EXP 2 =
    (N * nproduct sq (\r. r) EXP 2) * q EXP 2`
  (LABEL_TAC "leq") THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  USE_THEN "leq" (fun th ->
    REMOVE_THEN "ideg" (LABEL_TAC "ideg" o REWRITE_RULE[th]) THEN
    REMOVE_THEN "xql" (LABEL_TAC "xql" o REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL [`k:A ring`; `N * nproduct sq (\r:num. r) EXP 2`; `q:num`]
    MLCSQ_LEVEL_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "md")
    (CONJUNCTS_THEN2 (LABEL_TAC "md'")
      (CONJUNCTS_THEN2 (LABEL_TAC "tin")
        (CONJUNCTS_THEN2 (LABEL_TAC "iin") (K ALL_TAC))))) THEN
  X_GEN_TAC `v:int^2^2->A` THEN DISCH_THEN(LABEL_TAC "vin") THEN
  USE_THEN "tin" (fun th -> USE_THEN "vin" (fun vin ->
    LABEL_TAC "tv" (MATCH_MP th vin))) THEN
  USE_THEN "xl" (fun th -> USE_THEN "vin" (fun vin ->
    LABEL_TAC "xv" (MATCH_MP (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th)
      vin))) THEN
  REWRITE_TAC[mlrsq_up] THEN
  W(fun (asl,w) ->
    let l = lhs w in
    let cm = rator l and arg = rand l in
    let _,ar = strip_comb arg in
    let g' = el 0 ar and dv = el 1 ar and d = el 2 ar in
    let _,br = strip_comb dv in
    let sca = el 1 br and b = el 2 br in
    let s1c,a = dest_comb sca in
    let s1,c = dest_comb s1c in
    MP_TAC(ISPECL [`k:A ring`; g'; s1; g'; s1; cm; c; a; b; d]
      MLRSQ_COMB_MAP)) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [USE_THEN "xql" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "md'" (fun th -> REWRITE_TAC[th; RING_OF_NUM]) THEN
    REPEAT CONJ_TAC THEN USE_THEN "iin" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ideg" (fun th ->
    ASM_SIMP_TAC[th; DIVIDES_1; DIVIDES_REFL]));;

let ML_XI_LEVEL_DOWN_COMM = prove
 (`!N sq (k:A ring) p q.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N)) /\
     prime q /\ ~(q divides N) /\ ~(q IN sq)
     ==> !z. z IN group_carrier(FST(cohcarrier_h1
                 ((N * nproduct sq (\r. r) EXP 2) * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring
                   ((N * nproduct sq (\r. r) EXP 2) * q EXP 2))))
                 (ring_module k)))
             ==> mlrsq_down k (N * nproduct sq (\r. r) EXP 2) q
                   (ring_module k) (ml_xi_level k p (N * q EXP 2) sq z) =
                 ml_xi_level k p N sq
                   (mlrsq_down k (N * nproduct sq (\r. r) EXP 2) q
                      (ring_module k) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(q = 0) /\ ~(nproduct sq (\r:num. r) = 0) /\
    coprime(nproduct sq (\r. r),N * q EXP 2) /\
    coprime(q,nproduct sq (\r. r)) /\
    (!r. r IN sq ==> prime r /\ ~(r divides N * q EXP 2)) /\
    q divides q EXP 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_SMT_TAC[PRIME_COPRIME_EQ; PRIME_DIVPROD_EQ; PRIME_DIVEXP;
                    DIVIDES_PRIME_PRIME];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME];
      ASM_SMT_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
      REWRITE_TAC[EXP_2] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gmh")
    (CONJUNCTS_THEN2 (LABEL_TAC "xl")
      (CONJUNCTS_THEN2 (LABEL_TAC "xt") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`N * q EXP 2`; `sq:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "xql" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(LABEL_TAC "tor")] THEN
  MP_TAC(SPEC `sq:num->bool` MG_S_PRODUCT_TORUS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(LABEL_TAC "tor")] THEN
  SUBGOAL_THEN
   `!d z. d divides q EXP 2 /\
          z IN group_carrier(FST(cohcarrier_h1
                 ((N * q EXP 2) * nproduct sq (\r. r) EXP 2)
                 (group_carrier(unit_group(integer_mod_ring
                   ((N * q EXP 2) * nproduct sq (\r. r) EXP 2))))
                 (ring_module (k:A ring))))
          ==> cohcarrier_j_deg (N * nproduct sq (\r. r) EXP 2)
                (group_carrier(unit_group(integer_mod_ring
                  (N * nproduct sq (\r. r) EXP 2))))
                ((N * q EXP 2) * nproduct sq (\r. r) EXP 2)
                (group_carrier(unit_group(integer_mod_ring
                  ((N * q EXP 2) * nproduct sq (\r. r) EXP 2))))
                d (ring_module k) (ml_xi_level k p (N * q EXP 2) sq z) =
              ml_xi_level k p N sq
                (cohcarrier_j_deg (N * nproduct sq (\r. r) EXP 2)
                  (group_carrier(unit_group(integer_mod_ring
                    (N * nproduct sq (\r. r) EXP 2))))
                  ((N * q EXP 2) * nproduct sq (\r. r) EXP 2)
                  (group_carrier(unit_group(integer_mod_ring
                    ((N * q EXP 2) * nproduct sq (\r. r) EXP 2))))
                  d (ring_module k) z)`
  (LABEL_TAC "jdeg") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ml_xi_level] THEN
    MATCH_MP_TAC ML_XI_JDEG THEN
    ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(N * q EXP 2) * nproduct sq (\r:num. r) EXP 2 =
    (N * nproduct sq (\r. r) EXP 2) * q EXP 2`
  (LABEL_TAC "leq") THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  USE_THEN "leq" (fun th ->
    REMOVE_THEN "jdeg" (LABEL_TAC "jdeg" o REWRITE_RULE[th])) THEN
  MP_TAC(ISPECL [`k:A ring`; `N * nproduct sq (\r:num. r) EXP 2`; `q:num`]
    MLCSQ_LEVEL_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "md")
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (LABEL_TAC "tin")
        (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "jin"))))) THEN
  X_GEN_TAC `z:int^2^2->A` THEN DISCH_THEN(LABEL_TAC "vin") THEN
  USE_THEN "jin" (fun th -> USE_THEN "vin" (fun vin ->
    MAP_EVERY (fun d -> ASSUME_TAC
      (MP (REWRITE_RULE[] (SPECL [d; `z:int^2^2->A`] th)) vin))
     [`1`; `q EXP 2`]  THEN
    LABEL_TAC "jq"
      (MP (REWRITE_RULE[] (SPECL [`q:num`; `z:int^2^2->A`] th)) vin))) THEN
  USE_THEN "tin" (fun th -> USE_THEN "jq" (fun jq ->
    ASSUME_TAC(MATCH_MP th jq))) THEN
  REWRITE_TAC[mlrsq_down] THEN
  W(fun (asl,w) ->
    let l = rhs w in
    let cm = rator l and arg = rand l in
    let _,ar = strip_comb arg in
    let g' = el 0 ar and dv = el 1 ar and d = el 2 ar in
    let _,br = strip_comb dv in
    let sca = el 1 br and b = el 2 br in
    let s1c,a = dest_comb sca in
    let s1,c = dest_comb s1c in
    MP_TAC(ISPECL [`k:A ring`; g'; s1; g'; s1; cm; c; a; b; d]
      MLRSQ_COMB_MAP)) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [USE_THEN "xl" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "md" (fun th -> REWRITE_TAC[th; RING_OF_NUM]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "jdeg" (fun th ->
    ASM_SIMP_TAC[th; DIVIDES_1; DIVIDES_REFL]));;

(* ------------------------------------------------------------------------- *)
(* THE OPERATOR OF q INSERT sq AND THE TWO MAPS. With the scalar             *)
(* u = CARD (ml_xi_units p q) * (q + 1):                                     *)
(*   ml_xi_level k p N (q INSERT sq) (up v) = u up (ml_xi_level k p N sq v), *)
(*   down (ml_xi_level k p N (q INSERT sq) z) =                              *)
(*     u ml_xi_level k p N sq (down z).                                      *)
(* The operator of q INSERT sq is the operator of the prime q after that of  *)
(* sq at the level N q^2 (ML_XI_LEVEL_INSERT); the operator of sq passes up  *)
(* and down, and the operator of q is the scalar u after up and before down  *)
(* (ML_XI_PRIME_UP, ML_XI_DOWN).                                             *)
(* ------------------------------------------------------------------------- *)

let ML_XI_LEVEL_UP = prove
 (`!N sq (k:A ring) p q.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N)) /\
     prime q /\ ~(q divides N) /\ ~(q IN sq)
     ==> !v. v IN group_carrier(FST(cohcarrier_h1
                 (N * nproduct sq (\r. r) EXP 2)
                 (group_carrier(unit_group(integer_mod_ring
                   (N * nproduct sq (\r. r) EXP 2))))
                 (ring_module k)))
             ==> ml_xi_level k p N (q INSERT sq)
                   (mlrsq_up k (N * nproduct sq (\r. r) EXP 2) q
                      (ring_module k) v) =
                 SND(cohcarrier_h1
                      ((N * nproduct sq (\r. r) EXP 2) * q EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        ((N * nproduct sq (\r. r) EXP 2) * q EXP 2))))
                      (ring_module k))
                   (ring_of_num k (CARD(ml_xi_units p q) * (q + 1)))
                   (mlrsq_up k (N * nproduct sq (\r. r) EXP 2) q
                      (ring_module k) (ml_xi_level k p N sq v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(q = 0) /\ ~(nproduct sq (\r:num. r) = 0) /\
    coprime(nproduct sq (\r. r),N * q EXP 2) /\
    coprime(q,nproduct sq (\r. r)) /\
    (!r. r IN sq ==> prime r /\ ~(r divides N * q EXP 2)) /\
    q divides q EXP 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_SMT_TAC[PRIME_COPRIME_EQ; PRIME_DIVPROD_EQ; PRIME_DIVEXP;
                    DIVIDES_PRIME_PRIME];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME];
      ASM_SMT_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
      REWRITE_TAC[EXP_2] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(N * q EXP 2) * nproduct sq (\r:num. r) EXP 2 =
    (N * nproduct sq (\r. r) EXP 2) * q EXP 2`
  (LABEL_TAC "leq") THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(N * nproduct sq (\r:num. r) EXP 2 = 0) /\
    ~(q divides N * nproduct sq (\r. r) EXP 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    ASM_MESON_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`; `q:num`]
    ML_XI_LEVEL_INSERT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "leq" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "ins") THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "xin" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_additive_group (k:A ring)`; `ring_mul (k:A ring)`;
    `N * nproduct sq (\r:num. r) EXP 2`; `q:num`]
    MLRSQ_UP_HOMOMORPHISM) THEN
  REWRITE_TAC[GSYM ring_module] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MLRSQ_LEVEL_LE_SQ; MODULE_RING_MODULE]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "uph" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  X_GEN_TAC `v:int^2^2->A` THEN DISCH_THEN(LABEL_TAC "vin") THEN
  USE_THEN "uph" (fun th -> USE_THEN "vin" (fun vin ->
    USE_THEN "ins" (fun ins ->
      SUBST1_TAC(MATCH_MP ins (MATCH_MP th vin))))) THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`; `q:num`]
    ML_XI_LEVEL_UP_COMM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "vin" (fun vin ->
    SUBST1_TAC(MATCH_MP th vin))) THEN
  MATCH_MP_TAC ML_XI_PRIME_UP THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "xin" MATCH_MP_TAC THEN USE_THEN "vin" ACCEPT_TAC);;

let ML_XI_LEVEL_DOWN = prove
 (`!N sq (k:A ring) p q.
     ~(N = 0) /\ FINITE sq /\ (!r. r IN sq ==> prime r /\ ~(r divides N)) /\
     prime q /\ ~(q divides N) /\ ~(q IN sq)
     ==> !z. z IN group_carrier(FST(cohcarrier_h1
                 ((N * nproduct sq (\r. r) EXP 2) * q EXP 2)
                 (group_carrier(unit_group(integer_mod_ring
                   ((N * nproduct sq (\r. r) EXP 2) * q EXP 2))))
                 (ring_module k)))
             ==> mlrsq_down k (N * nproduct sq (\r. r) EXP 2) q
                   (ring_module k) (ml_xi_level k p N (q INSERT sq) z) =
                 SND(cohcarrier_h1 (N * nproduct sq (\r. r) EXP 2)
                      (group_carrier(unit_group(integer_mod_ring
                        (N * nproduct sq (\r. r) EXP 2))))
                      (ring_module k))
                   (ring_of_num k (CARD(ml_xi_units p q) * (q + 1)))
                   (ml_xi_level k p N sq
                     (mlrsq_down k (N * nproduct sq (\r. r) EXP 2) q
                        (ring_module k) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(q = 0) /\ ~(nproduct sq (\r:num. r) = 0) /\
    coprime(nproduct sq (\r. r),N * q EXP 2) /\
    coprime(q,nproduct sq (\r. r)) /\
    (!r. r IN sq ==> prime r /\ ~(r divides N * q EXP 2)) /\
    q divides q EXP 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0];
      MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_SMT_TAC[PRIME_COPRIME_EQ; PRIME_DIVPROD_EQ; PRIME_DIVEXP;
                    DIVIDES_PRIME_PRIME];
      ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN
      ASM_MESON_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME];
      ASM_SMT_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
      REWRITE_TAC[EXP_2] THEN MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(N * q EXP 2) * nproduct sq (\r:num. r) EXP 2 =
    (N * nproduct sq (\r. r) EXP 2) * q EXP 2`
  (LABEL_TAC "leq") THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(N * nproduct sq (\r:num. r) EXP 2 = 0) /\
    ~(q divides N * nproduct sq (\r. r) EXP 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    ASM_MESON_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`; `q:num`]
    ML_XI_LEVEL_INSERT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "leq" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "ins") THEN
  MP_TAC(ISPECL [`N * q EXP 2`; `sq:num->bool`; `k:A ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  USE_THEN "leq" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "xin" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    CONJUNCT1 o CONJUNCT2) THEN
  X_GEN_TAC `z:int^2^2->A` THEN DISCH_THEN(LABEL_TAC "zin") THEN
  USE_THEN "ins" (fun ins -> USE_THEN "zin" (fun zin ->
    SUBST1_TAC(MATCH_MP ins zin))) THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `k:A ring`; `p:num`; `q:num`]
    ML_XI_LEVEL_DOWN_COMM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "zin" (fun zin ->
    SUBST1_TAC(SYM(MATCH_MP th zin)))) THEN
  MATCH_MP_TAC ML_XI_DOWN THEN ASM_SIMP_TAC[MG_S_PAIRS_TORUS]);;

(* ========================================================================= *)
(* 2. THE UPPER IDEMPOTENT AFTER THE MAP UP FORGETS THE COMPLEMENT OF THE    *)
(* LOWER ONE. In the setting of the theorem on the corners of the levels N   *)
(* and N q^2 (MLRCOMB_LEVEL_RAISING_COMB_MEM_CORNER_SUBMODULE_OF_PRIME_GEN   *)
(* of FLT/ml_aut_raisecomb.ml, any module (W,e) of coefficients), with       *)
(* its conditions but for the last one: for every class f of the level N,    *)
(*   es' i0' (up f) = es' i0' (up (es i0 f)).                                *)
(* The statement is built from that theorem. The proof takes over its        *)
(* setup; then MLSEP_CORNER_SEPARATION at w = up: a generator T_l of the     *)
(* level N has the partner T_l of the level N q^2 (l is not q), with the     *)
(* same residue because the two systems agree at l, and a diamond has the    *)
(* partner 1, both with the residue 1.                                       *)
(* ========================================================================= *)

let mlcsq_sep_tm =
  let th = MLRCOMB_LEVEL_RAISING_COMB_MEM_CORNER_SUBMODULE_OF_PRIME_GEN in
  let vs,b = strip_forall(concl th) in
  let ants = conjuncts(lhand b) and c = rand b in
  let f = last vs and fin = last ants in
  let comb = rand(rator c) in
  let es0' = rand(rator(rand c)) in
  let es0 = rand(rator(rand fin)) and s = rand(rand fin) in
  let fin' = mk_comb(mk_comb(rator(rator fin),f),s) in
  if not(rand(rator fin) = f) then failwith "mlcsq: the shape of the card"
  else
  list_mk_forall(butlast vs,
    mk_imp(list_mk_conj(butlast ants),
      mk_forall(f,mk_imp(fin',
        mk_eq(mk_comb(es0',comb),
              mk_comb(es0',vsubst [mk_comb(es0,f),f] comb))))));;

let MLCSQ_UP_SEPARATION_GEN = prove
 (mlcsq_sep_tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * q EXP 2 = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  (* The two levels: modules, operators, commutation, diamonds *)
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`;
                 `sp:num->bool`] MLRCOMB_OP_FAMILY_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N * q EXP 2`;
                 `sp:num->bool`] MLRCOMB_OP_FAMILY_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The residues of 0 and 1 *)
  MP_TAC(ISPECL
   [`cohcarrier_heckedata_op_subalgebra r
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B)) (cohcarrier_gens N sp)
     (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `n:num`; `es:num->(int^2^2->B)->(int^2^2->B)`;
    `ms:num->((int^2^2->B)->(int^2^2->B))->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->B)->(int^2^2->B))->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`cohcarrier_heckedata_op_subalgebra r
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B)) (cohcarrier_gens (N * q EXP 2) sp)
     (cohcarrier_op_family (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `n':num`; `es':num->(int^2^2->B)->(int^2^2->B)`;
    `ms':num->((int^2^2->B)->(int^2^2->B))->bool`; `i0':num`; `k:K ring`;
    `pik':((int^2^2->B)->(int^2^2->B))->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The operations of the two subalgebras on vectors *)
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens N sp`;
    `cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N)))
     (W:B group,e:R->B->B)`]
   MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens (N * q EXP 2) sp`;
    `cohcarrier_op_family (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (W:B group,e:R->B->B)`]
   MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The map w = im *)
  ABBREV_TAC
   `(w:(int^2^2->B)->(int^2^2->B)) =
    \f:int^2^2->B.
       group_mul
       (FST(cohcarrier_h1 (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP
            2)))) (W:B group,e:R->B->B)))
       (group_div
        (FST(cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP
             2)))) (W:B group,e:R->B->B)))
        (SND(cohcarrier_h1 (N * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * q EXP
             2)))) (W:B group,e:R->B->B)) (ring_of_num r q)
         (cohcarrier_i_deg (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          1 f))
        (cohcarrier_i_deg (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         q
         (cohcarrier_hecke_t N
          (group_carrier(unit_group(integer_mod_ring N))) q
          (W:B group,e:R->B->B) f)))
       (cohcarrier_i_deg (N * q EXP 2)
        (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
        (q EXP 2) f)` THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
       (W:B group,e:R->B->B)),
      (cohcarrier_h1 (N * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
       (W:B group,e:R->B->B)))
     (w:(int^2^2->B)->(int^2^2->B))`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC MLRCOMB_COMB_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th) THEN
    ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_OF_ID
     (CONJUNCT1(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th)))) THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens N sp`;
    `cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N)))
     (W:B group,e:R->B->B)`;
    `FST
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens (N * q EXP 2) sp`;
    `cohcarrier_op_family (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (W:B group,e:R->B->B)`;
    `k:K ring`; `kappa:R->K`; `w:(int^2^2->B)->(int^2^2->B)`;
    `n:num`; `es:num->(int^2^2->B)->(int^2^2->B)`;
    `ms:num->((int^2^2->B)->(int^2^2->B))->bool`; `i0:num`;
    `pik:((int^2^2->B)->(int^2^2->B))->K`;
    `n':num`; `es':num->(int^2^2->B)->(int^2^2->B)`;
    `ms':num->((int^2^2->B)->(int^2^2->B))->bool`; `i0':num`;
    `pik':((int^2^2->B)->(int^2^2->B))->K`]
   MLSEP_CORNER_SEPARATION) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `gn:num+int` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MLRCOMB_GENS_CASES]) THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lcase"))))
     (X_CHOOSE_THEN `d:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))
    THENL
     [MP_TAC(SPECL [`N:num`; `q:num`; `sp:num->bool`; `l:num`]
        MLRCOMB_GENS_LEVEL_SQ_UP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      EXISTS_TAC
       `RESTRICTION
        (group_carrier
         (FST(cohcarrier_h1 (N * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * q EXP
              2)))) (W:B group,e:R->B->B))))
        (cohcarrier_op_family (N * q EXP 2)
         (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
         (W:B group,e:R->B->B) (INL l))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; COHCARRIER_OP_FAMILY] THEN
        CONV_TAC SYM_CONV THEN EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC MLRCOMB_COMB_HECKE_T_COMM THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[] THEN
        USE_THEN "lcase" MP_TAC THEN
        mlrcomb_asm
         `!l. prime l /\ ~(l IN sp) /\ ~(l divides N * q EXP 2)
              ==> (thetabar':num+int->K) (INL l) =
                  (thetabar:num+int->K) (INL l)` MP_TAC THEN
        mlrcomb_asm
         `!l. prime l /\ l divides N
              ==> (thetabar':num+int->K) (INL l) =
                  (thetabar:num+int->K) (INL l)` MP_TAC THEN
        mlrcomb_asm `prime l` MP_TAC THEN
        mlrcomb_asm `prime q` MP_TAC THEN
        mlrcomb_asm `~(l:num = q)` MP_TAC THEN
        SMT_TAC[PRIME_DIVPROD_EQ; PRIME_DIVEXP; DIVIDES_PRIME_PRIME]];
      EXISTS_TAC
       `ring_1
        (cohcarrier_heckedata_op_subalgebra r
         (cohcarrier_h1 (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (W:B group,e:R->B->B)) (cohcarrier_gens (N * q EXP 2) sp)
         (cohcarrier_op_family (N * q EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
          (W:B group,e:R->B->B)))` THEN
      REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:int^2^2->B` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`r:R ring`; `N:num`; `sp:num->bool`;
                       `W:B group`; `e:R->B->B`; `d:int`]
          COHCARRIER_OP_FAMILY_DIAMOND_EQ_RING_1) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
    MP_TAC(SPEC `f:int^2^2->B` th)) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN REWRITE_TAC[]);;

(* The same with the map up as mlrsq_up r N q (W,e).                         *)
let MLCSQ_UP_SEPARATION =
  REWRITE_RULE[GSYM mlrsq_up] MLCSQ_UP_SEPARATION_GEN;;

(* ------------------------------------------------------------------------- *)
(* With the theorem quoted: up (es i0 f) lies in the corner of es' i0',      *)
(* which es' i0' fixes (it is an idempotent of the algebra, whose product    *)
(* is the composition on the classes).                                       *)
(* ------------------------------------------------------------------------- *)

let mlcsq_s1_tm =
  let vs,b = strip_forall mlcsq_sep_tm in
  let f,c = dest_forall(rand b) in
  let eq = rand c in
  list_mk_forall(vs,
    mk_imp(lhand b,
      mk_forall(f,mk_imp(lhand c,mk_eq(lhs eq,rand(rhs eq))))));;

let MLCSQ_UP_CORNER_GEN = prove
 (mlcsq_s1_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hyp ->
    LABEL_TAC "sep" (MATCH_MP MLCSQ_UP_SEPARATION_GEN hyp) THEN
    STRIP_ASSUME_TAC hyp) THEN
  SUBGOAL_THEN `~(N * q EXP 2 = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  (* The two levels: modules, operators, commutation, diamonds *)
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N:num`;
                 `sp:num->bool`] MLRCOMB_OP_FAMILY_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `W:B group`; `e:R->B->B`; `N * q EXP 2`;
                 `sp:num->bool`] MLRCOMB_OP_FAMILY_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The residues of 0 and 1 *)
  MP_TAC(ISPECL
   [`cohcarrier_heckedata_op_subalgebra r
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B)) (cohcarrier_gens N sp)
     (cohcarrier_op_family N
      (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `n:num`; `es:num->(int^2^2->B)->(int^2^2->B)`;
    `ms:num->((int^2^2->B)->(int^2^2->B))->bool`; `i0:num`; `k:K ring`;
    `pik:((int^2^2->B)->(int^2^2->B))->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`cohcarrier_heckedata_op_subalgebra r
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B)) (cohcarrier_gens (N * q EXP 2) sp)
     (cohcarrier_op_family (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `n':num`; `es':num->(int^2^2->B)->(int^2^2->B)`;
    `ms':num->((int^2^2->B)->(int^2^2->B))->bool`; `i0':num`; `k:K ring`;
    `pik':((int^2^2->B)->(int^2^2->B))->K`] MLRCOMB_CORNER_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The operations of the two subalgebras on vectors *)
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens N sp`;
    `cohcarrier_op_family N
     (group_carrier(unit_group(integer_mod_ring N)))
     (W:B group,e:R->B->B)`]
   MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`;
    `FST
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `SND
     (cohcarrier_h1 (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
      (W:B group,e:R->B->B))`;
    `cohcarrier_gens (N * q EXP 2) sp`;
    `cohcarrier_op_family (N * q EXP 2)
     (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
     (W:B group,e:R->B->B)`]
   MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  X_GEN_TAC `f:int^2^2->B` THEN DISCH_TAC THEN
  USE_THEN "sep" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `W:B group`; `e:R->B->B`; `k:K ring`; `kappa:R->K`;
    `N:num`; `q:num`; `sp:num->bool`; `thetabar:num+int->K`;
    `thetabar':num+int->K`; `n:num`;
    `es:num->(int^2^2->B)->(int^2^2->B)`;
    `ms:num->((int^2^2->B)->(int^2^2->B))->bool`; `i0:num`;
    `pik:((int^2^2->B)->(int^2^2->B))->K`; `n':num`;
    `es':num->(int^2^2->B)->(int^2^2->B)`;
    `ms':num->((int^2^2->B)->(int^2^2->B))->bool`; `i0':num`;
    `pik':((int^2^2->B)->(int^2^2->B))->K`;
    `(es:num->(int^2^2->B)->(int^2^2->B)) i0 f`]
   MLRCOMB_LEVEL_RAISING_COMB_MEM_CORNER_SUBMODULE_OF_PRIME_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->B`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(fun th ->
    let hd,args = strip_comb(concl th) in
    if is_const hd && fst(dest_const hd) = "ihara_idempotent_splitting" &&
       el 1 args = `n':num`
    then
      let e0 = `(es':num->(int^2^2->B)->(int^2^2->B)) i0'` in
      SUBGOAL_THEN
       (mk_eq(list_mk_icomb "ring_mul" [el 0 args; e0; e0],e0))
       (MP_TAC o C AP_THM `y:int^2^2->B`) THENL
       [MP_TAC th THEN REWRITE_TAC[ihara_idempotent_splitting] THEN
        mlrcomb_asm `i0' < n'` MP_TAC THEN SMT_TAC[];
        ASM_SIMP_TAC[]]
    else failwith "not the splitting"));;

the_interface := ml_aut_cut_comm_saved_interface;;
type_invention_error := ml_aut_cut_comm_saved_tie;;
