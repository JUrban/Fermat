(* ========================================================================= *)
(* Modularity lifting, the frame: the character chi of the strict ladder.    *)
(*                                                                           *)
(* The R = T theorem of the strict ladder (the case in which no level prime  *)
(* to p carries the residual system) asks for a character chi of the         *)
(* decomposition group at p with values in the coefficient ring l that lifts *)
(* the cyclotomic character modulo p, is cyclotomic p-adically, and for      *)
(* which the residual representation satisfies strict_ordinary_condition     *)
(* (FLT/ordinary.ml): a line on which the decomposition group acts by        *)
(* chi times the character of the quotient, inertia acting trivially modulo  *)
(* the line. For a lift rw of r that has cyclotomic determinant and is       *)
(* strictly ordinary at p (galois_rep_strict_ordinary_at), chi = det rw      *)
(* does it:                                                                  *)
(*                                                                           *)
(*   ML_LIFT_DET_RESIDUE   the determinant of rw reduces to the cyclotomic   *)
(*                         character modulo p;                               *)
(*   ML_LIFT_CHI           the three clauses on chi.                         *)
(*                                                                           *)
(* The strict condition over the residue field: the base change of the       *)
(* predicate along the residue map (GALOIS_REP_STRICT_ORDINARY_AT_BASE_      *)
(* CHANGE of FLT/galrepcond.ml), in which p = 0 turns the congruence         *)
(* between the two characters into an equality, and STRICT_ORDINARY_         *)
(* CONDITION_OF_MATRIX_LINE of FLT/ml_rt_type.ml.                            *)
(* ========================================================================= *)

let ml_frame_lift_new_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/ml_rt_type.ml";;

let ml_frame_lift_new_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The determinant of a representation with cyclotomic determinant reduces   *)
(* to the cyclotomic character modulo p (GALOIS_REP_DET_CYCLOTOMIC_CHARACTER *)
(* of FLT/galrep.ml at the first level; the ideal of p lies in the           *)
(* kernel of the residue map).                                               *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_DET_RESIDUE = prove
 (`!(qb:A ring) p (k:K ring) (l:L ring) (pl:L->K) (rw:(A->A)->L^2^2) ga.
        ring_char qb = 0 /\ algebraically_closed_field qb /\ prime p /\
        ring_char k = p /\ ring_homomorphism (l,k) pl /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl) rw p /\
        ga IN group_carrier(galois_group(subfield_generated qb {},qb) I)
        ==> pl (ring_matrix_det l (rw ga)) =
            ring_of_int k (cyclotomic_character qb p ga)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `l:L ring`;
    `ring_kernel (l:L ring,k:K ring) pl`; `rw:(A->A)->L^2^2`; `p:num`]
   GALOIS_REP_DET_CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP n`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[DIVIDES_ZERO; EXP_EQ_0; PRIME_IMP_NZ] THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `ga:A->A`] o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[EXP_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ideal_generated (l:L ring) {ring_of_num l p} SUBSET
    ring_kernel (l,k:K ring) pl`
  MP_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; SING_SUBSET] THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (l:L ring,k:K ring) pl`)] THEN
    ASM_MESON_TAC[RING_OF_NUM_CHAR];
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th))] THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism (l:L ring,k:K ring) pl`);
               RING_MATRIX_DET; RING_OF_INT;
               MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
                (ASSUME `ring_homomorphism (l:L ring,k:K ring) pl`)] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
  REWRITE_TAC[RING_OF_INT] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* The character chi = det rw of the decomposition group at the place (v,m)  *)
(* over p, for a lift rw of r with cyclotomic determinant that is strictly   *)
(* ordinary at p: the three clauses of the R = T theorem of the strict       *)
(* ladder on chi.                                                            *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_CHI = prove
 (`!(qb:A ring) p (v:A->bool) (m:A->bool) (k:K ring) (r:(A->A)->K^2^2)
    (l:L ring) (pl:L->K) (rw:(A->A)->L^2^2).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ valuation_lies_over qb (v,m) p /\
        field k /\ ring_char k = p /\ ring_homomorphism (l,k) pl /\
        group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          general_linear_group l) rw /\
        (!ga. ga IN group_carrier(galois_group(subfield_generated qb {},qb) I)
             ==> ring_matrix_map pl (rw ga) = r ga) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl) rw p /\
        galois_rep_strict_ordinary_at (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl) rw p
        ==> ?chi:(A->A)->L.
              (!ga. ga IN group_carrier
                         (decomposition_group (subfield_generated qb {},qb) I
                           (m INTER ring_carrier (ring_of_integers qb)))
                   ==> chi ga IN ring_carrier l /\
                       pl (chi ga) =
                       ring_of_int k (cyclotomic_character qb p ga)) /\
              strict_ordinary_condition
               (group_carrier
                 (decomposition_group (subfield_generated qb {},qb) I
                   (m INTER ring_carrier (ring_of_integers qb))))
               (group_carrier
                 (inertia_group (subfield_generated qb {},qb) I
                   (subring_generated qb v) m))
               chi (k,pl,I) (matrix_action k r) /\
              (!f e c.
                 f IN group_carrier
                       (decomposition_group (subfield_generated qb {},qb) I
                         (m INTER ring_carrier (ring_of_integers qb))) /\
                 (!z. z IN ring_carrier qb /\
                      ring_pow qb z (p EXP e) = ring_1 qb
                      ==> f z = ring_pow qb z c)
                 ==> ring_sub l (chi f) (ring_of_num l c) IN
                     ideal_generated l {ring_of_num l (p EXP e)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `?chi:(A->A)->L.
        (!f. chi f IN ring_carrier l) /\
        (!f. f IN group_carrier
                   (galois_group(subfield_generated (qb:A ring) {},qb) I)
             ==> (pl:L->K) (chi f) =
                 ring_of_int k (cyclotomic_character qb p f)) /\
        (!f e c.
           f IN group_carrier(galois_group(subfield_generated qb {},qb) I) /\
           (!z. z IN ring_carrier qb /\ ring_pow qb z (p EXP e) = ring_1 qb
                ==> f z = ring_pow qb z c)
           ==> ring_sub l (chi f) (ring_of_num l c) IN
               ideal_generated l {ring_of_num l (p EXP e)})`
  (X_CHOOSE_THEN `chi:(A->A)->L` (CONJUNCTS_THEN2 (LABEL_TAC "chin")
    (CONJUNCTS_THEN2 (LABEL_TAC "chres") (LABEL_TAC "cyc")))) THENL
   [EXISTS_TAC
     `\f:A->A. ring_matrix_det (l:L ring) ((rw:(A->A)->L^2^2) f)` THEN
    REWRITE_TAC[RING_MATRIX_DET] THEN CONJ_TAC THENL
     [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC ML_LIFT_DET_RESIDUE THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`f:A->A`; `e:num`; `c:num`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`e:num`; `f:A->A`; `c:num`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [galois_rep_det_cyclotomic]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->A.
        f IN group_carrier
              (decomposition_group (subfield_generated (qb:A ring) {},qb) I
                (m INTER ring_carrier (ring_of_integers qb)))
        ==> f IN group_carrier(galois_group(subfield_generated qb {},qb) I)`
  (LABEL_TAC "dg") THENL
   [MATCH_ACCEPT_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS; ALL_TAC] THEN
  EXISTS_TAC `chi:(A->A)->L` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "chin" MATCH_ACCEPT_TAC;
      USE_THEN "chres" MATCH_MP_TAC THEN USE_THEN "dg" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC;
    MAP_EVERY X_GEN_TAC [`f:A->A`; `e:num`; `c:num`] THEN STRIP_TAC THEN
    USE_THEN "cyc" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "dg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC]] THEN
  MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `l:L ring`;
    `ring_kernel (l:L ring,k:K ring) pl`; `k:K ring`;
    `IMAGE (pl:L->K) (ring_kernel (l:L ring,k:K ring) pl)`;
    `pl:L->K`; `rw:(A->A)->L^2^2`; `p:num`]
   GALOIS_REP_STRICT_ORDINARY_AT_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_strict_ordinary_at] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`] o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:K^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "sn")
       (LABEL_TAC "sx")))))) THEN
  SUBGOAL_THEN
   `?z0. z0 IN ring_carrier (qb:A ring) /\ ring_order qb z0 = p EXP 1`
  (X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`qb:A ring`; `p EXP 1`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[DIVIDES_ZERO; EXP_EQ_0; PRIME_IMP_NZ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (k:K ring) (ring_of_num k p) 1 = ring_0 k`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EXP; EXP_1] THEN
    ASM_SMT_TAC[RING_OF_NUM_CHAR];
    ALL_TAC] THEN
  MATCH_MP_TAC STRICT_ORDINARY_CONDITION_OF_MATRIX_LINE THEN
  MAP_EVERY EXISTS_TAC
   [`\f:A->A. ring_matrix_map (pl:L->K) ((rw:(A->A)->L^2^2) f)`;
    `P:K^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_IMP_LOCAL_RING THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    BETA_TAC THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) IN
      group_carrier(galois_group(subfield_generated (qb:A ring) {},qb) I)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THENL
       [MATCH_ACCEPT_TAC ML_TYPE_DECOMPOSITION_IN_GALOIS;
        MATCH_ACCEPT_TAC ML_TYPE_INERTIA_IN_GALOIS];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `l:L ring` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb) I` THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[matrix_action] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC;
    BETA_TAC THEN USE_THEN "sn" ACCEPT_TAC] THEN
  BETA_TAC THEN X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  USE_THEN "dg" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  USE_THEN "sx" (MP_TAC o SPEC `f:A->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:K` (X_CHOOSE_THEN `z:K`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "cg"))))))) THEN
  SUBGOAL_THEN
   `?c0. !y. y IN ring_carrier (qb:A ring) /\
             ring_pow qb y (p EXP 1) = ring_1 qb
             ==> (f:A->A) y = ring_pow qb y c0`
  (X_CHOOSE_TAC `c0:num`) THENL
   [EXISTS_TAC
     `num_of_int(cyclotomic_character (qb:A ring) (p EXP 1) (f:A->A))` THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP 1`; `z0:A`; `f:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
        ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:K) = ring_mul k ((pl:L->K) ((chi:(A->A)->L) f)) z`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL
     [`l:L ring`; `k:K ring`; `pl:L->K`; `(chi:(A->A)->L) f`;
      `c0:num`; `p:num`; `1`]
     RING_HOMOMORPHISM_OF_NUM_CONG_NILPOTENT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "chin" MATCH_ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cyc" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cg" (MP_TAC o SPECL [`1`; `c0:num`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EXP; IDEAL_GENERATED_0; IN_SING] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  EXISTS_TAC `z:K` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

the_interface := ml_frame_lift_new_saved_interface;;
type_invention_error := ml_frame_lift_new_saved_tie;;
