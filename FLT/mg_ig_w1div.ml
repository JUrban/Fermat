(* ========================================================================= *)
(* The divisor of a form of weight one on X_1(M), M >= 5, over the complex   *)
(* numbers: for a nonzero modular form w of weight 1 on Gamma_1(M) and the   *)
(* element v of the function field with v theta(j) = E(w)^2 there is a       *)
(* divisor D with 2 D = div(v) + the weight floor of weight 1                *)
(* (EXISTS_DIVISOR_TWO_MUL_EQ_ORD_ADD_WEIGHT_FLOOR_ONE).                     *)
(*                                                                           *)
(* At a place with j in it the order of v plus the weight floor is even, at  *)
(* a place at a pole of j the order of v plus the order of j is even         *)
(* (FLT/mg_ig_w1parity.ml); there j - 1728 has the order of j, so the        *)
(* weight floor is the order of j. The orders of v, j and j - 1728 vanish    *)
(* outside a finite set of places, so half of the sum is a divisor           *)
(* (CURVE_DIVISOR_OF_FINITE_SUPPORT of FLT/curveweightfloor.ml).             *)
(* ========================================================================= *)

let mg_ig_w1div_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_w1parity.ml";;
prioritize_int();; prioritize_complex();; prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveweightfloor.ml";;

let mg_ig_w1div_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* At a pole of j the function j - 1728 has the order of j.                  *)
(* ------------------------------------------------------------------------- *)

let W1_ORD_J1_AT_POLE = prove
 (`!M w.
     ~(M = 0) /\
     curve_place
      (complex_ring,qexp_function_field_c complex_ring
       (congruence_subgroup_1 M))
      (laurent_const complex_ring) w /\
     ~(modular_jq complex_ring IN w)
     ==> curve_ord
         (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
           (modular_jq complex_ring) < &0 /\
         curve_ord
             (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
           (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
              (ring_of_num (laurent_field complex_ring) 1728)) =
         curve_ord
             (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
           (modular_jq complex_ring)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "pp"; "jw"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `congruence_subgroup_1 M`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fe" (el 4 cs) THEN LABEL_TAC "jin" (el 5 cs)) THEN
  MP_TAC(ISPECL [`complex_ring`; `congruence_subgroup_1 M`] QEXP_FIELD_JQ_SUB)
  THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FIELD_COMPLEX_RING]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
  DISCH_THEN(LABEL_TAC "s1" o SPEC `1728` o CONJUNCT2) THEN
  ABBREV_TAC `fb =
      qexp_function_field_c complex_ring (congruence_subgroup_1 M)` THEN
  SUBGOAL_THEN
   `curve_ord fb w (modular_jq complex_ring) < &0` (LABEL_TAC "oj") THENL
   [USE_THEN "jw" MP_TAC THEN
    USE_THEN "pp" (fun th -> GEN_REWRITE_TAC
      (LAND_CONV o RAND_CONV o RAND_CONV)
      [MATCH_MP CURVE_PLACE_ORD_SET th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "jin" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "oj" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "s1" (SUBST1_TAC o SYM) THEN REWRITE_TAC[ring_sub] THEN
  USE_THEN "fe" (LABEL_TAC "lhom" o
    MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `laurent_const complex_ring (Cx(&1728)) IN ring_carrier fb /\
    ~(laurent_const complex_ring (Cx(&1728)) = ring_0 fb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `complex_ring` THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      USE_THEN "fe" (MP_TAC o CONJUNCT2 o CONJUNCT2 o
        GEN_REWRITE_RULE I [field_extension]) THEN
      REWRITE_TAC[RING_MONOMORPHISM_ALT_EQ] THEN
      DISCH_THEN(MP_TAC o SPEC `Cx(&1728)` o CONJUNCT2) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CX_INJ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`complex_ring`; `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
    `laurent_const complex_ring`;
    `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
   CURVE_ORD_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN CONJ_TAC THENL
   [DISCH_THEN(fun th -> USE_THEN "oj" (MP_TAC o REWRITE_RULE[th])) THEN
    REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    MP_TAC(ISPECL
     [`complex_ring`;
      `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
      `laurent_const complex_ring`;
      `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `laurent_const complex_ring (Cx(&1728))`] CURVE_ORD_NEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
      `laurent_const complex_ring`;
      `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `Cx(&1728)`] CURVE_ORD_CONST) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      DISCH_THEN SUBST1_TAC THEN USE_THEN "oj" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The divisor.                                                              *)
(* ------------------------------------------------------------------------- *)

let EXISTS_DIVISOR_TWO_MUL_EQ_ORD_ADD_WEIGHT_FLOOR_ONE = prove
 (`!M (wf:complex->complex) vf.
     ~(M = 0) /\ 5 <= M
     ==> let fb = laurent_base_change (rational_field,complex_ring) Cx
                   (qexp_function_field_c rational_field
                    (congruence_subgroup_1 M))
         and lf = laurent_field complex_ring
         and jq = modular_jq complex_ring in
         let j1 = ring_sub lf jq (ring_of_num lf 1728) in
         jq IN ring_carrier fb /\
         modular_form 1 (congruence_subgroup_1 M) wf /\
         ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
         vf IN ring_carrier fb /\
         ring_mul lf vf (laurent_theta complex_ring jq) =
         ring_pow lf
          (laurent_embed complex_ring
           (\i:1->num. qcoefficient (&1) wf (i one)))
          2
         ==> ?d. d IN group_carrier
                       (free_abelian_group
                         {w | curve_place (complex_ring,fb)
                                (laurent_const complex_ring) w}) /\
                 !w. curve_place (complex_ring,fb)
                       (laurent_const complex_ring) w
                     ==> &2 * dest_frag d w =
                         curve_ord fb w vf +
                         ((if &0 < curve_ord fb w jq
                           then (&2 * curve_ord fb w jq) div &3 else &0) +
                          (if &0 < curve_ord fb w j1
                           then curve_ord fb w j1 div &2 else &0) +
                          (if curve_ord fb w jq < &0
                           then curve_ord fb w jq else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`M:num`; `wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`]
   EVEN_ORD_ADD_WEIGHT_FLOOR_OF_MEM_LBC_GAMMA1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `5 <= M` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`M:num`; `wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`]
   EVEN_ORD_ADD_ORD_OF_NOT_MEM_LBC_GAMMA1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[W1_LBC_GAMMA1_EQ] THEN
  DISCH_THEN(LABEL_TAC "c18") THEN DISCH_THEN(LABEL_TAC "c20") THEN
  STRIP_TAC THEN
  REMOVE_THEN "c18" MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "c18")] THEN
  REMOVE_THEN "c20" MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "c20")] THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `congruence_subgroup_1 M`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fe" (el 4 cs) THEN LABEL_TAC "cur" (el 8 cs)) THEN
  SUBGOAL_THEN
   `ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
      (ring_of_num (laurent_field complex_ring) 1728) IN
    ring_carrier(qexp_function_field_c complex_ring (congruence_subgroup_1 M))`
  (LABEL_TAC "j1in") THENL
   [MP_TAC(ISPECL [`complex_ring`; `congruence_subgroup_1 M`]
           QEXP_FIELD_JQ_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[FIELD_COMPLEX_RING]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM o SPEC `1728` o CONJUNCT2) THEN
    MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `complex_ring` THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    USE_THEN "fe" (ACCEPT_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place
          (complex_ring,qexp_function_field_c complex_ring
           (congruence_subgroup_1 M))
          (laurent_const complex_ring) w
        ==> ?m.
          curve_ord
              (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
                  vf +
          ((if &0 <
            curve_ord
                (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
                    w
                      (modular_jq complex_ring)
            then (&2 *
                  curve_ord
                      (qexp_function_field_c complex_ring
                       (congruence_subgroup_1 M)) w
                    (modular_jq complex_ring)) div &3
            else &0) +
           (if &0 <
            curve_ord
                (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
                    w
                     (ring_sub (laurent_field complex_ring)
                        (modular_jq complex_ring)
                        (ring_of_num (laurent_field complex_ring) 1728))
            then curve_ord
                (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
                    w
                   (ring_sub (laurent_field complex_ring)
                      (modular_jq complex_ring)
                      (ring_of_num (laurent_field complex_ring) 1728)) div &2
            else &0) +
           (if curve_ord
            (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
                 (modular_jq complex_ring) < &0
            then curve_ord
                (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
                    w
                   (modular_jq complex_ring)
            else &0)) = &2 * m`
  (LABEL_TAC "par") THENL
   [X_GEN_TAC
     `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
    DISCH_TAC THEN
    ASM_CASES_TAC `modular_jq complex_ring IN w` THENL
     [USE_THEN "c20" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL
     [`M:num`;
      `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
      W1_ORD_J1_AT_POLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "oj") SUBST1_TAC) THEN
    USE_THEN "c18" (MP_TAC o SPEC
      `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:int` THEN
    USE_THEN "oj" (fun th -> REWRITE_TAC[th;
      MATCH_MP (INT_ARITH `(x:int) < &0 ==> ~(&0 < x)`) th]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `qexp_function_field_c complex_ring
    (congruence_subgroup_1 M)`;
    `laurent_const complex_ring`;
    `\w.
        (curve_ord
         (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w vf +
         ((if &0 <
           curve_ord
               (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
                     (modular_jq complex_ring)
           then (&2 *
                 curve_ord
                     (qexp_function_field_c complex_ring
                      (congruence_subgroup_1 M)) w
                   (modular_jq complex_ring)) div &3
           else &0) +
          (if &0 <
           curve_ord
               (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
                    (ring_sub (laurent_field complex_ring)
                       (modular_jq complex_ring)
                       (ring_of_num (laurent_field complex_ring) 1728))
           then curve_ord
               (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
                  (ring_sub (laurent_field complex_ring)
                     (modular_jq complex_ring)
                     (ring_of_num (laurent_field complex_ring) 1728)) div &2
           else &0) +
          (if curve_ord
           (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
                (modular_jq complex_ring) < &0
           then curve_ord
               (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
                  (modular_jq complex_ring)
           else &0))) div &2`]
   CURVE_DIVISOR_OF_FINITE_SUPPORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{w | curve_place
             (complex_ring,qexp_function_field_c complex_ring
              (congruence_subgroup_1 M))
             (laurent_const complex_ring) w /\
           ~(curve_ord
             (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
                 vf =
             &0)} UNION
      {w | curve_place
             (complex_ring,qexp_function_field_c complex_ring
              (congruence_subgroup_1 M))
             (laurent_const complex_ring) w /\
           ~(curve_ord
             (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
               (modular_jq complex_ring) = &0)} UNION
      {w | curve_place
             (complex_ring,qexp_function_field_c complex_ring
              (congruence_subgroup_1 M))
             (laurent_const complex_ring) w /\
           ~(curve_ord
             (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
               (ring_sub (laurent_field complex_ring)
                  (modular_jq complex_ring)
                  (ring_of_num (laurent_field complex_ring) 1728)) =
             &0)}` THEN
    REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC CURVE_ORD_SUPPORT_FINITE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC
     `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
    ASM_CASES_TAC
     `curve_place
        (complex_ring,qexp_function_field_c complex_ring
         (congruence_subgroup_1 M))
        (laurent_const complex_ring) w` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `curve_ord (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
         w vf =
      &0` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `curve_ord (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
         w
        (modular_jq complex_ring) = &0` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `curve_ord (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
         w
        (ring_sub (laurent_field complex_ring) (modular_jq complex_ring)
           (ring_of_num (laurent_field complex_ring) 1728)) = &0` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[INT_LT_REFL] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC
   `d:((((1->num)->complex)#((1->num)->complex)->bool)->bool)frag` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dv")) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
   `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
  DISCH_TAC THEN
  USE_THEN "dv" (fun th -> FIRST_ASSUM(fun pw ->
    REWRITE_TAC[MATCH_MP th pw])) THEN
  USE_THEN "par" (fun th -> FIRST_ASSUM(fun pw ->
    X_CHOOSE_THEN `m:int` SUBST1_TAC (MATCH_MP th pw))) THEN
  SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ]);;

the_interface := mg_ig_w1div_saved_interface;;
type_invention_error := mg_ig_w1div_saved_tie;;
