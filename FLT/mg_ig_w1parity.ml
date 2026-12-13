(* ========================================================================= *)
(* The divisor of the square of a form of weight one on X_1(M), M >= 5, over *)
(* the complex numbers: parity of its orders at every place.                 *)
(*                                                                           *)
(* Let w be a nonzero modular form of weight 1 on Gamma_1(M) and v the       *)
(* element of the function field of Gamma_1(M) over C with v theta(j) =      *)
(* E(w)^2, where E is the q-expansion and theta = q d/dq                     *)
(* (FLT/mg_ig_w1orders.ml has the orders of v at the places).                *)
(*                                                                           *)
(* At a place P over a point c of the j-line, E ord_P(j - c) = n and         *)
(* E ord_P(v) = 2 ord_t0(W) + 1 - n, W a slash of w and n the order of       *)
(* j - j(t0) at the point t0. For M >= 4 the orders of j and of j - 1728 at  *)
(* their zeros are 3 and 2, so E = 1 and ord_P(v) plus the weight floor is   *)
(* even.                                                                     *)
(*                                                                           *)
(* At a place P at a pole of j, with ord_P(j) = -h and e h = M,              *)
(* e ord_P(v) = 2 n + M, n the order of the q-expansion of W at width M,     *)
(* and the image of T^h fixes the translates. An element of SL2(Z) that      *)
(* fixes the image of the function field lies in +-Gamma_1(M); a conjugate   *)
(* of T^h does not lie in -Gamma_1(M) for M >= 5, so W has period h (the     *)
(* cusp is regular), e divides n, and ord_P(v) + ord_P(j) = 2 n / e is even. *)
(* ========================================================================= *)

let mg_ig_w1parity_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_ord32.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_w1orders.ml";;

let mg_ig_w1parity_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The field of level M with the image of SL2(Z) and the embedding of the    *)
(* function field of Gamma_1(M) over the complex numbers.                    *)
(* ------------------------------------------------------------------------- *)

let W1_GAMMA1_FRAME_EXISTS = prove
 (`!M. ~(M = 0)
       ==> ?(kn:((complex->complex)#(complex->complex)->bool)ring) f sg Ph.
             field_of_fractions (level_n_ring M,kn) f /\
             level_n_action M kn f sg /\
             ring_homomorphism
              (qexp_function_field_c complex_ring (congruence_subgroup_1 M),kn)
                  Ph /\
             (!u. u IN ring_carrier
                        (qexp_function_field_c complex_ring
                         (congruence_subgroup_1 M))
                  ==> level_n_qemb M kn f (Ph u) =
                      laurent_qexpand complex_ring M u) /\
             (!a. Ph (laurent_const complex_ring a) = f (level_n_const a)) /\
             Ph (modular_jq complex_ring) = f level_n_jgen /\
             (!g u. g IN congruence_subgroup_1 M /\
                    u IN ring_carrier
                          (qexp_function_field_c complex_ring
                           (congruence_subgroup_1 M))
                    ==> sg g (Ph u) = Ph u)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "fof" o MATCH_MP LEVEL_N_FIELD_OF_FRACTIONS) THEN
  USE_THEN "fof" (X_CHOOSE_THEN
   `sg:mat2->((complex->complex)#(complex->complex)->bool)
       ->(complex->complex)#(complex->complex)->bool`
   (LABEL_TAC "act") o MATCH_MP LEVEL_N_ACTION_EXISTS) THEN
  MP_TAC(ISPECL
   [`M:num`; `congruence_subgroup_1 M`; `fraction_ring (level_n_ring M)`;
    `ring_fractionate (level_n_ring M)
       {a | ring_regular (level_n_ring M) a}`]
   LEVEL_N_QEXP_FIELD_EMBEDDING_COMPLEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GAMMAN_SUBSET_GAMMA1]
    THEN
    REWRITE_TAC[GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `Ph:(((1->num)->complex)#((1->num)->complex)->bool)
       ->(complex->complex)#(complex->complex)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 (LABEL_TAC "fq")
     (CONJUNCTS_THEN2 (LABEL_TAC "pc") (LABEL_TAC "pj"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`fraction_ring (level_n_ring M)`;
    `ring_fractionate (level_n_ring M)
       {a | ring_regular (level_n_ring M) a}`;
    `sg:mat2->((complex->complex)#(complex->complex)->bool)
        ->(complex->complex)#(complex->complex)->bool`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)
        ->(complex->complex)#(complex->complex)->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:((1->num)->complex)#((1->num)->complex)->bool` THEN
    DISCH_TAC THEN
    USE_THEN "fq" (MP_TAC o SPEC
     `u:((1->num)->complex)#((1->num)->complex)->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`g:mat2`; `u:((1->num)->complex)#((1->num)->complex)->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "fq" (MP_TAC o SPEC
     `u:((1->num)->complex)#((1->num)->complex)->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[level_n_group_fixed] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`g:mat2`;
      `(sg:mat2->((complex->complex)#(complex->complex)->bool)
           ->(complex->complex)#(complex->complex)->bool) g`] o
      CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`M:num`; `fraction_ring (level_n_ring M)`;
      `ring_fractionate (level_n_ring M)
         {a | ring_regular (level_n_ring M) a}`;
      `sg:mat2->((complex->complex)#(complex->complex)->bool)
          ->(complex->complex)#(complex->complex)->bool`; `g:mat2`]
     LEVEL_N_ACTION_IN_GALOIS_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `M:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_1) THEN
      REWRITE_TAC[subgroup_of; SL2Z_GROUP; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Parity at the places over the points of the j-line, M >= 4.               *)
(* ------------------------------------------------------------------------- *)

let W1_PARITY_AT_POINT = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) sg Ph.
     ~(M = 0) /\ 4 <= M /\
     field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\
     ring_homomorphism
      (qexp_function_field_c complex_ring (congruence_subgroup_1 M),kn) Ph /\
     (!u. u IN
      ring_carrier(qexp_function_field_c complex_ring
                   (congruence_subgroup_1 M))
          ==> level_n_qemb M kn f (Ph u) =
              laurent_qexpand complex_ring M u) /\
     (!a. Ph (laurent_const complex_ring a) = f (level_n_const a)) /\
     Ph (modular_jq complex_ring) = f level_n_jgen
     ==> !wf vf w.
           modular_form 1 (congruence_subgroup_1 M) wf /\
           ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
           vf IN ring_carrier
                  (qexp_function_field_c complex_ring
                   (congruence_subgroup_1 M)) /\
           ring_mul (laurent_field complex_ring) vf
             (laurent_theta complex_ring (modular_jq complex_ring)) =
           ring_pow (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\i:1->num. qcoefficient (&1) wf (i one))) 2 /\
           curve_place
            (complex_ring,qexp_function_field_c complex_ring
             (congruence_subgroup_1 M))
            (laurent_const complex_ring) w /\
           modular_jq complex_ring IN w
           ==> ?m. curve_ord
               (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
                     w vf +
                   ((if &0 < curve_ord
                              (qexp_function_field_c complex_ring
                               (congruence_subgroup_1 M))
                              w (modular_jq complex_ring)
                     then (&2 * curve_ord
                                 (qexp_function_field_c complex_ring
                                    (congruence_subgroup_1 M))
                                 w (modular_jq complex_ring)) div &3
                     else &0) +
                    (if &0 < curve_ord
                              (qexp_function_field_c complex_ring
                               (congruence_subgroup_1 M))
                              w (ring_sub (laurent_field complex_ring)
                                   (modular_jq complex_ring)
                                   (ring_of_num (laurent_field complex_ring)
                                      1728))
                     then curve_ord
                           (qexp_function_field_c complex_ring
                            (congruence_subgroup_1 M))
                           w (ring_sub (laurent_field complex_ring)
                                (modular_jq complex_ring)
                                (ring_of_num (laurent_field complex_ring)
                                   1728)) div &2
                     else &0) +
                    (if curve_ord
                         (qexp_function_field_c complex_ring
                          (congruence_subgroup_1 M))
                         w (modular_jq complex_ring) < &0
                     then curve_ord
                           (qexp_function_field_c complex_ring
                            (congruence_subgroup_1 M))
                           w (modular_jq complex_ring)
                     else &0)) = &2 * m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "m4"; "fof"; "act"; "hom"; "qe"; "pc"; "pj"]
        (CONJUNCTS th))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["mf"; "nz"; "vin"; "rel"; "pp"; "jw"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,complex_ring) Cx`
  (LABEL_TAC "hcx") THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `congruence_subgroup_1 M`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fe" (el 4 cs) THEN LABEL_TAC "jin" (el 5 cs) THEN
    LABEL_TAC "tr" (el 6 cs) THEN LABEL_TAC "cur" (el 8 cs)) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    ORD_EQ_THREE_TWO_LBC_GAMMA1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `laurent_base_change (rational_field,complex_ring) Cx
      (qexp_function_field_c rational_field (congruence_subgroup_1 M)) =
    qexp_function_field_c complex_ring (congruence_subgroup_1 M)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  ANTS_TAC THENL [USE_THEN "jin" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "o3") (LABEL_TAC "o2")) THEN
  MP_TAC(ISPECL [`complex_ring`; `congruence_subgroup_1 M`] QEXP_FIELD_JQ_SUB)
  THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FIELD_COMPLEX_RING]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s0")
   (LABEL_TAC "s1" o SPEC `1728`)) THEN
  ABBREV_TAC `fb =
      qexp_function_field_c complex_ring (congruence_subgroup_1 M)` THEN
  POP_ASSUM(LABEL_TAC "dfb") THEN
  USE_THEN "cur" (MP_TAC o SPEC
    `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` o
    CONJUNCT1 o CONJUNCT2 o REWRITE_RULE[curve_over]) THEN
  ANTS_TAC THENL [USE_THEN "pp" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "deg")] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
    `laurent_const complex_ring`;
    `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
    `modular_jq complex_ring`] CURVE_PLACE_RESIDUE_CONSTANT_ALGCLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING]; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "cm")) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
    `laurent_const complex_ring`; `modular_jq complex_ring`; `c:complex`]
   TRANSCENDENTAL_OVER_SUB_CONST_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "ynz")) THEN
  SUBGOAL_THEN
   `!c'. laurent_const complex_ring c' IN ring_carrier fb`
  (LABEL_TAC "cin") THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `complex_ring` THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    USE_THEN "fe" (ACCEPT_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c'. &0 < curve_ord fb w
               (ring_sub fb (modular_jq complex_ring)
                            (laurent_const complex_ring c')) <=>
         ring_sub fb (modular_jq complex_ring)
                     (laurent_const complex_ring c') IN w /\
         (ring_sub fb (modular_jq complex_ring)
                      (laurent_const complex_ring c') = ring_0 fb \/
          ~(ring_inv fb
              (ring_sub fb (modular_jq complex_ring)
                           (laurent_const complex_ring c')) IN w))`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `c':complex` THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
      `laurent_const complex_ring`;
      `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `modular_jq complex_ring`; `c':complex`] CURVE_HAS_VALUE_ORD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "jw" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
      `laurent_const complex_ring`; `modular_jq complex_ring`;
      `c':complex`] TRANSCENDENTAL_OVER_SUB_CONST_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_CASES_TAC
     `modular_jq complex_ring = laurent_const complex_ring c'` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "cin" (fun th ->
      REWRITE_TAC[MATCH_MP RING_SUB_REFL (SPEC `c':complex` th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord fb w
          (ring_sub fb (modular_jq complex_ring)
                       (laurent_const complex_ring c))`
  (LABEL_TAC "oc") THENL
   [USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "cm" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c'. &0 < curve_ord fb w
               (ring_sub fb (modular_jq complex_ring)
                            (laurent_const complex_ring c'))
         ==> c' = c`
  (LABEL_TAC "uniq") THENL
   [X_GEN_TAC `c':complex` THEN
    USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`complex_ring`;
      `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
      `laurent_const complex_ring`;
      `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
      `modular_jq complex_ring`; `c':complex`; `c:complex`]
     CURVE_PLACE_RESIDUE_CONST_UNIQUE) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&0 < curve_ord fb w (modular_jq complex_ring) <=> c = Cx(&0)) /\
    (&0 < curve_ord fb w
            (ring_sub (laurent_field complex_ring)
               (modular_jq complex_ring)
               (ring_of_num (laurent_field complex_ring) 1728)) <=>
     c = Cx(&1728)) /\
    ~(curve_ord fb w (modular_jq complex_ring) < &0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "p0") (CONJUNCTS_THEN2 (LABEL_TAC "p1")
    (LABEL_TAC "p2"))) THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "s0" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM th]) THEN
      EQ_TAC THENL
       [DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "uniq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "oc" ACCEPT_TAC];
      USE_THEN "s1" (fun th -> REWRITE_TAC[GSYM th]) THEN
      EQ_TAC THENL
       [DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "uniq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "oc" ACCEPT_TAC];
      MP_TAC(ISPECL
       [`complex_ring`;
        `fb:(((1->num)->complex)#((1->num)->complex)->bool)ring`;
        `laurent_const complex_ring`;
        `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
        `modular_jq complex_ring`] CURVE_PLACE_ORD_NONNEG) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; INT_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `congruence_subgroup_1 M`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`;
    `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`;
    `c:complex`] W1_ORDER_AT_POINT) THEN
  USE_THEN "dfb" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL]; ALL_TAC]
   THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:num` (X_CHOOSE_THEN `a:num`
   (X_CHOOSE_THEN `n:num` (fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
     (zip ["epos"; "n1"; "n3"; "c1728"; "c0"; "cgen"; "eoc"; "eov"]
          (CONJUNCTS th)))))) THEN
  USE_THEN "p0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "p2" (fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC `&a:int` THEN
  ASM_CASES_TAC `c = Cx(&0)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "c0" (SUBST_ALL_TAC o REWRITE_RULE[]) THEN
    USE_THEN "p0" (ASSUME_TAC o REWRITE_RULE[]) THEN
    USE_THEN "o3" (MP_TAC o SPEC
     `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "oj3")] THEN
    SUBGOAL_THEN `ee = 1` SUBST_ALL_TAC THENL
     [USE_THEN "eoc" MP_TAC THEN USE_THEN "s0" SUBST1_TAC THEN
      USE_THEN "oj3" SUBST1_TAC THEN
      REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "eov" MP_TAC THEN
    USE_THEN "oj3" (fun th ->
      REWRITE_TAC[th; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]) THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `c = Cx(&1728)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "c1728" (SUBST_ALL_TAC o REWRITE_RULE[]) THEN
    USE_THEN "p1" (ASSUME_TAC o REWRITE_RULE[]) THEN
    USE_THEN "o2" (MP_TAC o SPEC
     `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "o12")] THEN
    SUBGOAL_THEN `ee = 1` SUBST_ALL_TAC THENL
     [USE_THEN "eoc" MP_TAC THEN USE_THEN "s1" SUBST1_TAC THEN
      USE_THEN "o12" SUBST1_TAC THEN
      REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "eov" MP_TAC THEN
    USE_THEN "o12" (fun th ->
      REWRITE_TAC[th; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]) THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "cgen" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL
   [`ee:num`;
    `curve_ord fb w
      (ring_sub fb (modular_jq complex_ring)
                   (laurent_const complex_ring c))`; `1`]
   INT_DIVISOR_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_ord fb w
      (ring_sub fb (modular_jq complex_ring)
                   (laurent_const complex_ring c)) = &1`
  (LABEL_TAC "oc1") THENL
   [POP_ASSUM MP_TAC THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ee = 1` SUBST_ALL_TAC THENL
   [USE_THEN "eoc" MP_TAC THEN USE_THEN "oc1" SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "eov" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Parity at the places at the poles of j, M >= 5: the cusps of Gamma_1(M)   *)
(* are regular.                                                              *)
(* ------------------------------------------------------------------------- *)

let W1_PARITY_AT_POLE = prove
 (`!M (kn:B ring) (f:(complex->complex)->B) sg Ph.
     ~(M = 0) /\ 5 <= M /\
     field_of_fractions (level_n_ring M,kn) f /\
     level_n_action M kn f sg /\
     ring_homomorphism
      (qexp_function_field_c complex_ring (congruence_subgroup_1 M),kn) Ph /\
     (!u. u IN
      ring_carrier(qexp_function_field_c complex_ring
                   (congruence_subgroup_1 M))
          ==> level_n_qemb M kn f (Ph u) =
              laurent_qexpand complex_ring M u) /\
     (!a. Ph (laurent_const complex_ring a) = f (level_n_const a)) /\
     Ph (modular_jq complex_ring) = f level_n_jgen /\
     (!g u. g IN congruence_subgroup_1 M /\
            u IN
                ring_carrier(qexp_function_field_c complex_ring
                             (congruence_subgroup_1 M))
            ==> sg g (Ph u) = Ph u)
     ==> !wf vf w.
           modular_form 1 (congruence_subgroup_1 M) wf /\
           ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
           vf IN ring_carrier
                  (qexp_function_field_c complex_ring
                   (congruence_subgroup_1 M)) /\
           ring_mul (laurent_field complex_ring) vf
             (laurent_theta complex_ring (modular_jq complex_ring)) =
           ring_pow (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\i:1->num. qcoefficient (&1) wf (i one))) 2 /\
           curve_place
            (complex_ring,qexp_function_field_c complex_ring
             (congruence_subgroup_1 M))
            (laurent_const complex_ring) w /\
           ~(modular_jq complex_ring IN w)
           ==> ?m. curve_ord
               (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
                     w vf +
                   curve_ord
                       (qexp_function_field_c complex_ring
                        (congruence_subgroup_1 M))
                     w (modular_jq complex_ring) = &2 * m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["m0"; "m5"; "fof"; "act"; "hom"; "qe"; "pc"; "pj"; "gfix"]
        (CONJUNCTS th))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["mf"; "nz"; "vin"; "rel"; "pp"; "jw"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,complex_ring) Cx`
  (LABEL_TAC "hcx") THENL
   [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`; `congruence_subgroup_1 M`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                    SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fe" (el 4 cs) THEN LABEL_TAC "jin" (el 5 cs)) THEN
  SUBGOAL_THEN
   `curve_ord (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
      (modular_jq complex_ring) < &0`
  (LABEL_TAC "ojneg") THENL
   [USE_THEN "jw" MP_TAC THEN
    USE_THEN "pp" (fun th -> GEN_REWRITE_TAC
      (LAND_CONV o RAND_CONV o RAND_CONV)
      [MATCH_MP CURVE_PLACE_ORD_SET th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    USE_THEN "jin" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `congruence_subgroup_1 M`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`;
    `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
   W1_ORDER_AT_POLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SUBSET_REFL]; ALL_TAC]
   THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` (X_CHOOSE_THEN `e:num`
   (X_CHOOSE_THEN `h:num` (X_CHOOSE_THEN
     `sW:((1->num)->complex)#((1->num)->complex)->bool`
     (fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
       (zip ["gm"; "ehM"; "oj"; "qW"; "sWnz"; "ev"; "fix"]
            (CONJUNCTS th))))))) THEN
  SUBGOAL_THEN
   `mat2_adj gm IN group_carrier modular_group /\
       ring_matrix_det integer_ring gm = &1 /\
    ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (mat2_adj gm)
         (ring_mat2 (&1) (&h) (&0) (&1):mat2)) gm IN
             group_carrier modular_group`
  (CONJUNCTS_THEN2 (LABEL_TAC "a") (CONJUNCTS_THEN2 (LABEL_TAC "det")
    (LABEL_TAC "dl"))) THENL
   [ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z; MAT2_MUL_IN_SL2Z; MODULAR_GROUP_TRANSLATION]
    THEN
    USE_THEN "gm" MP_TAC THEN SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_INVERSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sid") (LABEL_TAC "sinv")) THEN
  SUBGOAL_THEN
   `!u. u IN
       ring_carrier(qexp_function_field_c complex_ring
                    (congruence_subgroup_1 M))
        ==> (sg:mat2->B->B)
              (ring_matrix_mul integer_ring
               (ring_matrix_mul integer_ring (mat2_adj gm)
                (ring_mat2 (&1) (&h) (&0) (&1):mat2)) gm)
              ((Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) u) =
            Ph u`
  (LABEL_TAC "dfix") THENL
   [X_GEN_TAC `u:((1->num)->complex)#((1->num)->complex)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
      `gm:mat2`;
      `ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring (mat2_adj gm)
           (ring_mat2 (&1) (&h) (&0) (&1):mat2)) gm`]
     LEVEL_N_ACTION_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`M:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
      `(ring_mat2 (&1) (&h) (&0) (&1):mat2)`; `gm:mat2`] LEVEL_N_ACTION_MUL)
      THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring gm
         (ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring (mat2_adj gm)
           (ring_mat2 (&1) (&h) (&0) (&1):mat2)) gm) =
      ring_matrix_mul integer_ring (ring_mat2 (&1) (&h) (&0) (&1):mat2) gm`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; INTEGER_MATRIX_MUL_LID];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `(Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B) u`) THEN
    USE_THEN "fix" (fun th -> FIRST_ASSUM(fun uin ->
      REWRITE_TAC[MATCH_MP th uin])) THEN
    DISCH_THEN(MP_TAC o AP_TERM `(sg:mat2->B->B) (mat2_adj gm)`) THEN
    USE_THEN "gm" (fun gm -> USE_THEN "sinv" (fun th ->
      REWRITE_TAC[REWRITE_RULE[FUN_EQ_THM; o_THM; I_THM]
                   (MATCH_MP th gm)])) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cs) THEN LABEL_TAC "gal" (el 1 cs) THEN
    LABEL_TAC "gi" (el 2 cs) THEN LABEL_TAC "ghom" (el 3 cs)) THEN
  USE_THEN "fof"
   (LABEL_TAC "ext" o MATCH_MP LEVEL_N_CONST_FIELD_EXTENSION) THEN
  USE_THEN "fof" (LABEL_TAC "trj" o MATCH_MP LEVEL_N_JGEN_TRANSCENDENTAL) THEN
  SUBGOAL_THEN `(sg:mat2->B->B) (mat2_neg (ring_matrix_1 integer_ring)) =
      I` (LABEL_TAC "sneg")
  THENL
   [MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`; `(ring_matrix_1 integer_ring:mat2)`]
                   LEVEL_N_ACTION_NEG) THEN
    ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `M:num`; `kn:B ring`;
    `(f:(complex->complex)->B) o level_n_const`;
    `(f:(complex->complex)->B) level_n_jgen`; `sg:mat2->B->B`;
    `\a:complex. a`;
    `Ph:(((1->num)->complex)#((1->num)->complex)->bool)->B`;
    `ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (mat2_adj gm)
         (ring_mat2 (&1) (&h) (&0) (&1):mat2)) gm`]
   LEVEL_N_DESCENT_FIXER_LE) THEN
  REWRITE_TAC[o_THM; ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
              RING_CHAR_COMPLEX_RING; RING_HOMOMORPHISM_ID;
              COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "dpm") THEN
  SUBGOAL_THEN
   `ring_matrix_mul integer_ring
       (ring_matrix_mul integer_ring (mat2_adj gm)
        (ring_mat2 (&1) (&h) (&0) (&1):mat2)) gm IN congruence_subgroup_1 M`
  (LABEL_TAC "dg") THENL
   [MP_TAC(SPECL [`M:num`; `mat2_adj gm`; `&h:int`]
      CONJ_T_ZPOW_MEM_GAMMA1_OF_MEM_SUP_ZPOWERS_NEG_ONE) THEN
    REWRITE_TAC[MAT2_ADJ_ADJ] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "a" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      USE_THEN "m5" MP_TAC THEN ARITH_TAC;
      MP_TAC(ISPECL
       [`congruence_subgroup_1 M`;
        `ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (mat2_adj gm)
             (ring_mat2 (&1) (&h) (&0) (&1):mat2)) gm`]
       MEM_SUP_ZPOWERS_NEG_ONE_IFF) THEN
      ANTS_TAC THENL
      [ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "dpm" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> modular_slash (&1) (mat2_adj gm) wf (z + Cx(&h)) =
            modular_slash (&1) (mat2_adj gm) wf z`
  (LABEL_TAC "per") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `modular_slash (&1)
         (ring_matrix_mul integer_ring (mat2_adj gm)
          (ring_mat2 (&1) (&h) (&0) (&1):mat2)) (wf:complex->complex) z` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SLASH_MUL_SL2Z; MODULAR_GROUP_TRANSLATION] THEN
      REWRITE_TAC[SLASH_TPOW; int_of_num_th];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring (mat2_adj gm)
         (ring_mat2 (&1) (&h) (&0) (&1):mat2) =
      ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring
           (ring_matrix_mul integer_ring (mat2_adj gm)
            (ring_mat2 (&1) (&h) (&0) (&1):mat2)) gm)
               (mat2_adj gm)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; INTEGER_MATRIX_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SLASH_MUL_SL2Z] THEN
    GEN_REWRITE_TAC LAND_CONV [SLASH_APPLY] THEN
    GEN_REWRITE_TAC RAND_CONV [SLASH_APPLY] THEN AP_TERM_TAC THEN
    USE_THEN "mf" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[MODULAR_FORM]) THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `sW:((1->num)->complex)#((1->num)->complex)->bool`;
    `modular_slash (&1) (mat2_adj gm) (wf:complex->complex)`; `h:num`]
   LAURENT_QSUMS_PERIOD_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (LABEL_TAC "nk")) THEN
  SUBGOAL_THEN `~(e = 0) /\ ~(h = 0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "enz") (LABEL_TAC "hnz")) THENL
   [USE_THEN "ehM" (fun th -> USE_THEN "m0"
      (MP_TAC o REWRITE_RULE[GSYM th])) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_ord complex_ring sW = &e * k` (LABEL_TAC "ne") THENL
   [MP_TAC(ISPECL [`laurent_ord complex_ring sW`; `&e * k:int`; `&h:int`]
      INT_EQ_MUL_RCANCEL) THEN
    USE_THEN "hnz" (fun th -> REWRITE_TAC[INT_OF_NUM_EQ; th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "nk" SUBST1_TAC THEN USE_THEN "ehM" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `k:int` THEN
  SUBGOAL_THEN
   `curve_ord (qexp_function_field_c complex_ring (congruence_subgroup_1 M)) w
       vf =
    &2 * k + &h`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`&e:int`;
      `curve_ord (qexp_function_field_c complex_ring (congruence_subgroup_1 M))
          w vf`;
      `&2 * k + &h:int`] INT_EQ_MUL_LCANCEL) THEN
    USE_THEN "enz" (fun th -> REWRITE_TAC[INT_OF_NUM_EQ; th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "ev" SUBST1_TAC THEN USE_THEN "ne" SUBST1_TAC THEN
    USE_THEN "ehM" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
    USE_THEN "oj" SUBST1_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The two parity statements for X_1(M) in the form of the function field    *)
(* as a base change from the rationals.                                      *)
(* ------------------------------------------------------------------------- *)

let W1_LBC_GAMMA1_EQ = prove
 (`!M. laurent_base_change (rational_field,complex_ring) Cx
         (qexp_function_field_c rational_field (congruence_subgroup_1 M)) =
       qexp_function_field_c complex_ring (congruence_subgroup_1 M)`,
  GEN_TAC THEN MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; ring_homomorphism; RATIONAL_FIELD_CLAUSES;
              COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
              CX_MUL]);;

let EVEN_ORD_ADD_WEIGHT_FLOOR_OF_MEM_LBC_GAMMA1 = prove
 (`!M (wf:complex->complex) vf.
     ~(M = 0) /\ 4 <= M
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
         ==> !w. curve_place (complex_ring,fb)
                   (laurent_const complex_ring) w /\
                 jq IN w
                 ==> ?m. curve_ord fb w vf +
                         ((if &0 < curve_ord fb w jq
                           then (&2 * curve_ord fb w jq) div &3 else &0) +
                          (if &0 < curve_ord fb w j1
                           then curve_ord fb w j1 div &2 else &0) +
                          (if curve_ord fb w jq < &0
                           then curve_ord fb w jq else &0)) = &2 * m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[W1_LBC_GAMMA1_EQ] THEN
  STRIP_TAC THEN
  X_GEN_TAC `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP W1_GAMMA1_FRAME_EXISTS) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (LABEL_TAC "fr")) THEN
  USE_THEN "fr" (fun fr -> MP_TAC(MATCH_MP W1_PARITY_AT_POINT
   (end_itlist CONJ
     ([ASSUME `~(M = 0)`; ASSUME `4 <= M`] @ butlast(CONJUNCTS fr))))) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`;
    `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

let EVEN_ORD_ADD_ORD_OF_NOT_MEM_LBC_GAMMA1 = prove
 (`!M (wf:complex->complex) vf.
     ~(M = 0) /\ 5 <= M
     ==> let fb = laurent_base_change (rational_field,complex_ring) Cx
                   (qexp_function_field_c rational_field
                    (congruence_subgroup_1 M))
         and lf = laurent_field complex_ring
         and jq = modular_jq complex_ring in
         jq IN ring_carrier fb /\
         modular_form 1 (congruence_subgroup_1 M) wf /\
         ~(!z. z IN upper_halfplane ==> wf z = Cx(&0)) /\
         vf IN ring_carrier fb /\
         ring_mul lf vf (laurent_theta complex_ring jq) =
         ring_pow lf
          (laurent_embed complex_ring
           (\i:1->num. qcoefficient (&1) wf (i one)))
          2
         ==> !w. curve_place (complex_ring,fb)
                   (laurent_const complex_ring) w /\
                 ~(jq IN w)
                 ==> ?m. curve_ord fb w vf + curve_ord fb w jq = &2 * m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[W1_LBC_GAMMA1_EQ] THEN
  STRIP_TAC THEN
  X_GEN_TAC `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP W1_GAMMA1_FRAME_EXISTS) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (LABEL_TAC "fr")) THEN
  USE_THEN "fr" (fun fr -> MP_TAC(MATCH_MP W1_PARITY_AT_POLE
   (end_itlist CONJ
     ([ASSUME `~(M = 0)`; ASSUME `5 <= M`] @ CONJUNCTS fr)))) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`wf:complex->complex`;
    `vf:((1->num)->complex)#((1->num)->complex)->bool`;
    `w:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

the_interface := mg_ig_w1parity_saved_interface;;
type_invention_error := mg_ig_w1parity_saved_tie;;
