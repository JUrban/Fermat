(* ========================================================================= *)
(* The Gauss ring of the field of the Hecke correspondence at q on X_1(M),   *)
(* q exactly once in M, has the residue field of the Gauss ring of X_1(M).   *)
(*                                                                           *)
(* F is the field of X_1(M) over a base (k,w) at q, F' the field of the      *)
(* group Gamma_1(M) INTER Gamma_0(M q), w0 and wa their Gauss rings, wa over *)
(* w0 along the inclusion. Every z of wa is z0 + q z1 with z0 in w0 and z1   *)
(* in wa (G6T_ALPHA_SPLIT): the place wa of F' is split over w0.             *)
(*                                                                           *)
(* The proof takes the residue map onto its image: for a base at q with the  *)
(* residue map (kf,pr), the image of pr is a subfield of kf and (k,w) is a   *)
(* base at q with the residue map onto it (GAUSS_Q_BASE_RESIDUE_IMAGE).      *)
(* For a residue map onto kf the residues of w0 are a subfield of kf((t))    *)
(* that holds the constants, so they are the whole function field of X_1(M)  *)
(* over kf (G6T_RESIDUE_ONTO, from G6_IG); the residues of wa lie in that    *)
(* field (G6T_RESIDUE_IN_IGUSA). So z has the residue of some z0 of w0, and  *)
(* z - z0 is a nonunit of wa, a multiple of q in wa.                         *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_g6_tq_alpha_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_tq_gauss.ml";;
type_invention_error := mg_g6_tq_alpha_saved_tie;;

let mg_g6_tq_alpha_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The image of a residue map.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The image of a residue map pr of (k,w) into a field kf is a subfield of   *)
(* kf (a nonzero residue is the residue of a unit of w, and the residue of   *)
(* its inverse is the inverse), and pr is a residue map of (k,w) onto it.    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_MAP_IMAGE = prove
 (`!(k:A ring) w (kf:C ring) pr.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr)
        ==> IMAGE pr w subfield_of kf /\
            ring_carrier (subring_generated kf (IMAGE pr w)) = IMAGE pr w /\
            valuation_residue_map (k,w)
              (subring_generated kf (IMAGE pr w),pr)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_residue_map] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")))) THEN
  SUBGOAL_THEN `field (k:A ring) /\ (w:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:A ring) w) = w`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (pr:A->C) w subring_of kf` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `subring_generated (k:A ring) w` THEN
    ASM_SIMP_TAC[SUBRING_OF_SUBRING_GENERATED; SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (subring_generated (kf:C ring) (IMAGE (pr:A->C) w)) =
    IMAGE pr w`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN w /\ ~((pr:A->C) a = ring_0 kf)
        ==> ring_inv k a IN w /\
            ring_mul kf (pr a) (pr (ring_inv k a)) = ring_1 kf`
  (LABEL_TAC "units") THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    USE_THEN "ker" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[valuation_nonunits; IN_ELIM_THM; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:A`; `ring_inv k (a:A)`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (subring_generated k w,kf) (pr:A->C)`)))
    THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`] FIELD_MUL_RINV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism (subring_generated k w,kf) (pr:A->C)`)) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (subring_generated (kf:C ring) (IMAGE (pr:A->C) w))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field; CONJUNCT2 SUBRING_GENERATED] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `ring_inv k (a:A)` THEN
    USE_THEN "units" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[subfield_of; valuation_residue_map;
                  CONJUNCT2 SUBRING_GENERATED] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ========================================================================= *)
(* Section 2. The residue field of the Gauss ring of the correspondence      *)
(* field.                                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A base at q with the residue map (kf,pr) is a base at q with the residue  *)
(* map onto the image of pr: the image is perfect because every residue is   *)
(* the q-th power of a residue.                                              *)
(* ------------------------------------------------------------------------- *)

let GAUSS_Q_BASE_RESIDUE_IMAGE = prove
 (`!q (k:A ring) w (kf:C ring) pr.
        gauss_q_base q (k,w) (kf,pr) /\ prime q
        ==> gauss_q_base q (k,w) (subring_generated kf (IMAGE pr w),pr) /\
            ring_carrier (subring_generated kf (IMAGE pr w)) = IMAGE pr w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o CONJUNCT2 o REWRITE_RULE[subfield_of])
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(GEN_REWRITE_RULE I [valuation_residue_map]
   (ASSUME `valuation_residue_map (k:A ring,w) (kf:C ring,pr)`)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [gauss_q_base]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "qth")))) THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:A ring) w) = w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[gauss_q_base; perfect_field; RING_CHAR_SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  USE_THEN "qth" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`b:A`; `q:num`]
   (MATCH_MP RING_HOMOMORPHISM_POW
     (ASSUME `ring_homomorphism (subring_generated k w,kf) (pr:A->C)`))) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* For a residue map onto kf, every element of the function field of X_1(M)  *)
(* over kf is the residue of an element of the Gauss ring w0: the residues   *)
(* of w0 are a subfield of kf((t)) that holds the constants, and that field  *)
(* is generated by the constants and these residues (G6_IG).                 *)
(* ------------------------------------------------------------------------- *)

let G6T_RESIDUE_ONTO = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) M q v.
        gauss_q_base q (k,w) (kf,pr) /\ IMAGE pr w = ring_carrier kf /\
        ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
        5 <= M DIV q /\
        v IN ring_carrier (qexp_function_field_c kf (congruence_subgroup_1 M))
        ==> ?u. u IN laurent_gauss_ring (k,w)
                      (qexp_function_field_c k (congruence_subgroup_1 M)) /\
                laurent_gauss_residue (k,w) (kf,pr) u = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [gauss_q_base]) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`] G6T_GV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
    `laurent_gauss_ring (k:A ring,w)
        (qexp_function_field_c k (congruence_subgroup_1 M))`;
    `laurent_field (kf:C ring)`;
    `laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)`]
   VALUATION_RESIDUE_MAP_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[valuation_residue_map; LAURENT_FIELD]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`;
                 `pr:A->C`; `M:num`; `q:num`] G6_IG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR; x1_function_field_c] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `ring_of_num (k:A ring) q`;
                 `kf:C ring`; `pr:A->C`; `congruence_subgroup_1 M`] G6_GV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]; ALL_TAC] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(LABEL_TAC "rc" o el 4 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!a. a IN w
        ==> laurent_const (k:A ring) a IN
            laurent_gauss_ring (k,w)
                (qexp_function_field_c k (congruence_subgroup_1 M))`
  (LABEL_TAC "cg") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                   `congruence_subgroup_1 M`; `a:A`] G6T_CONST_GAUSS) THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:g6d_lc) IN
    IMAGE (laurent_gauss_residue (k:A ring,w) (kf:C ring,pr))
          (laurent_gauss_ring (k,w)
           (qexp_function_field_c k (congruence_subgroup_1 M)))`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]] THEN
  MP_TAC(ISPECL
   [`laurent_field (kf:C ring)`;
    `IMAGE (laurent_gauss_residue (k:A ring,w) (kf:C ring,pr))
           (laurent_gauss_ring (k,w)
            (qexp_function_field_c k (congruence_subgroup_1 M)))`;
    `IMAGE (laurent_const (kf:C ring)) (ring_carrier kf) UNION
     IMAGE (laurent_gauss_residue (k:A ring,w) (kf,pr))
           (laurent_gauss_ring (k,w)
            (qexp_function_field_c k (congruence_subgroup_1 M)))`]
   SUBFIELD_GENERATED_MINIMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET; SUBSET_REFL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) &&
                rand(concl th) = `ring_carrier (kf:C ring)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `laurent_const (k:A ring) a` THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The split: every z of wa is z0 + q z1 with z0 in w0 and z1 in wa. With    *)
(* the residue map res onto the image of pr: res z lies in the function      *)
(* field of X_1(M) over that image (G6T_RESIDUE_IN_IGUSA), so it is res z0   *)
(* for some z0 of w0 (G6T_RESIDUE_ONTO); z - z0 is in the kernel of res on   *)
(* wa, the nonunits of wa, which are the multiples of q in wa (G6T_GV).      *)
(* ------------------------------------------------------------------------- *)

let G6T_ALPHA_SPLIT = prove
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) M q z.
     gauss_q_base q (k,w) (kf,pr) /\
     ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q /\
     z IN laurent_gauss_ring (k,w)
           (qexp_function_field_c k
            (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
     ==> ?z0 z1.
           z0 IN laurent_gauss_ring (k,w)
                  (qexp_function_field_c k (congruence_subgroup_1 M)) /\
           z1 IN laurent_gauss_ring (k,w)
                  (qexp_function_field_c k
                   (congruence_subgroup_1 M INTER
                    congruence_subgroup_0 (M * q))) /\
           z = ring_add (laurent_field k) z0
                (ring_mul (laurent_field k)
                  (laurent_const k (ring_of_num k q)) z1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    GAUSS_Q_BASE_RESIDUE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `kb = subring_generated (kf:C ring) (IMAGE (pr:A->C) w)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `w:A->bool`; `kb:C ring`;
                 `pr:A->C`; `M:num`; `q:num`; `z:g6d_la`]
    G6T_RESIDUE_IN_IGUSA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `w:A->bool`; `kb:C ring`;
                 `pr:A->C`; `M:num`; `q:num`;
                 `laurent_gauss_residue (k:A ring,w) (kb:C ring,pr) z`]
    G6T_RESIDUE_ONTO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:g6d_la` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kb:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)`]
                 G6T_GV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `congruence_subgroup_1 M` THEN
    REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `M:num`; `q:num`; `z0:g6d_la`]
    G6T_GAUSS_ALPHA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LAURENT_GAUSS_RING_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `w:A->bool`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  ABBREV_TAC
   `f2 =
       qexp_function_field_c (k:A ring)
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`
  THEN
  ABBREV_TAC `wa = laurent_gauss_ring (k:A ring,w) (f2:g6d_la ring)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "ker")))) THEN
  SUBGOAL_THEN `(wa:g6d_la->bool) subring_of f2` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (f2:g6d_la ring) wa) = wa`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:g6d_la) IN ring_carrier f2 /\ (z0:g6d_la) IN ring_carrier f2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub (f2:g6d_la ring) z z0 IN wa` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_gauss_residue (k:A ring,w) (kb:C ring,pr) (ring_sub f2 z z0) =
    ring_0 (laurent_field kb)`
  ASSUME_TAC THENL
   [USE_THEN "hom" (fun th ->
      MP_TAC(ISPECL [`z:g6d_la`; `z0:g6d_la`]
       (MATCH_MP RING_HOMOMORPHISM_SUB th))) THEN
    ASM_REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_ADD_RNEG THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated (f2:g6d_la ring) wa` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ker" (MP_TAC o SPEC `ring_sub (f2:g6d_la ring) z z0`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:g6d_la` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`z0:g6d_la`; `z1:g6d_la`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f2:g6d_la ring`; `z:g6d_la`; `z0:g6d_la`]
   (RING_RULE `!r x y:A. ring_add r y (ring_sub r x y) = x`)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add (f2:g6d_la ring) = ring_add (laurent_field (k:A ring)) /\
    ring_mul f2 = ring_mul (laurent_field k)`
   (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "f2" THEN REWRITE_TAC[G6T_FIELD_OPS]; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

the_interface := mg_g6_tq_alpha_saved_interface;;
type_invention_error := mg_g6_tq_alpha_saved_tie;;
