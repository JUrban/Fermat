(* ========================================================================= *)
(* The diamond operators on the Jacobian of X_H(M) are multiplicative.       *)
(*                                                                           *)
(* A slash automorphism of the rational function field of X_H(M) is          *)
(* determined by its matrix of Gamma_0(M) on the ratios of forms with        *)
(* integral q-expansions; since every element of the field is such a ratio,  *)
(* the automorphism of the product gb ga is the composite of those of ga     *)
(* and gb (SLASH_AUT_XH_COMPOSE). A diamond automorphism over k covers the   *)
(* rational slash automorphism of any matrix with upper left entry d, and    *)
(* an automorphism over k is determined by the rational one it covers: so    *)
(* the diamond automorphisms multiply (DIAMOND_AUT_H_BAR_MUL) and the        *)
(* operators on divisor classes do (DIAMOND_H_BAR_MUL).                      *)
(* ========================================================================= *)

let mg_ops_diamond_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ops_inputs_h.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_joins.ml";;
type_invention_error := true;;

let mg_ops_diamond_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* A variant of prove without its test on the hypotheses of the result (the  *)
(* theorems that are proved with it have none).                              *)

let mg_ops_diamond_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_ops_diamond_prove: justification generated wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* Products in Gamma_0(M).                                                   *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_MUL_MAT2_A_CONG = prove
 (`!M ga gb d d'.
     ga IN congruence_subgroup_0 M /\ gb IN congruence_subgroup_0 M /\
     (ga$1$1 == &d) (mod &M) /\ (gb$1$1 == &d') (mod &M)
     ==> ring_matrix_mul integer_ring gb ga IN congruence_subgroup_0 M /\
         ((ring_matrix_mul integer_ring gb ga)$1$1 == &(d * d')) (mod &M)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING;
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE;
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Slash automorphisms of the rational function field of X_H(M) compose.     *)
(* ------------------------------------------------------------------------- *)

let SLASH_AUT_XH_COMPOSE = mg_ops_diamond_prove
 (`!M (H:num->bool) ga gb
    (sa:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)) sb sc.
     ~(M = 0) /\ zmod_unit_subgroup M H /\
     ga IN congruence_subgroup_0 M /\ gb IN congruence_subgroup_0 M /\
     sa IN group_carrier
            (galois_group
              (rational_field,
               qexp_function_field_c rational_field (gammaH M H))
              (laurent_const rational_field)) /\
     sb IN group_carrier
            (galois_group
              (rational_field,
               qexp_function_field_c rational_field (gammaH M H))
              (laurent_const rational_field)) /\
     sc IN group_carrier
            (galois_group
              (rational_field,
               qexp_function_field_c rational_field (gammaH M H))
              (laurent_const rational_field)) /\
     (!w f gg pf pg.
        modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) gg /\
        is_integral_qexp f pf /\ is_integral_qexp gg pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sa (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) ga f)
                (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) ga gg)
                (m one)))) /\
     (!w f gg pf pg.
        modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) gg /\
        is_integral_qexp f pf /\ is_integral_qexp gg pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sb (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gb f)
                (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) (modular_slash (&w) gb gg)
                (m one)))) /\
     (!w f gg pf pg.
        modular_form w (gammaH M H) f /\ modular_form w (gammaH M H) gg /\
        is_integral_qexp f pf /\ is_integral_qexp gg pg /\
        ~(int_series_c rational_field pg =
          ring_0 (laurent_field rational_field))
        ==> laurent_coeffmap (rational_field,complex_ring) Cx
             (sc (ring_div (laurent_field rational_field)
                   (int_series_c rational_field pf)
                   (int_series_c rational_field pg))) =
            ring_div (laurent_field complex_ring)
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1)
                (modular_slash (&w) (ring_matrix_mul integer_ring gb ga) f)
                    (m one)))
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1)
                (modular_slash (&w) (ring_matrix_mul integer_ring gb ga) gg)
                    (m one))))
     ==> sc = sa o sb`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ra")
   (CONJUNCTS_THEN2 (LABEL_TAC "rb") (LABEL_TAC "rc"))) THEN
  SUBGOAL_THEN `1 IN (H:num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (ring_mat2 (&1) n (&0) (&1):mat2) IN
      gammaH M H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAT2_TPOW_IN_GAMMAH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gammaH M H subgroup_of modular_group /\ sl2_t IN gammaH M H`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP; GSYM MAT2_TPOW_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ga IN group_carrier modular_group /\ gb IN group_carrier modular_group /\
       &0 < ring_matrix_det integer_ring ga /\
           &0 < ring_matrix_det integer_ring gb`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GAMMA0_IN_SL2Z; GAMMA0_DET_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field rational_field) /\
    field(laurent_field complex_ring) /\
    ring_homomorphism(rational_field,complex_ring) Cx`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
                CX_NEG; CX_ADD; CX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w s (f:complex->complex).
       s IN congruence_subgroup_0 M /\ modular_form w (gammaH M H) f
       ==> modular_form w (gammaH M H) (modular_slash (&w) s f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_const rational_field`;
    `sc:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
    `(sa:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool)) o
     (sb:(((1->num)->real)#((1->num)->real)->bool)->
         (((1->num)->real)#((1->num)->real)->bool))`;
    `rational_field`;
    `qexp_function_field_c rational_field (gammaH M H)`;
    `int_form_ratios_c rational_field (gammaH M H)`]
   GALOIS_GROUP_EQ_ON_GENERATORS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED_IDEMPOT];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC(REWRITE_RULE[el 3 (CONJUNCTS GALOIS_GROUP)]
     (ISPEC `galois_group
              (rational_field,
               qexp_function_field_c rational_field (gammaH M H))
              (laurent_const rational_field)` GROUP_MUL)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `gg:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!v (fa:complex->complex) (fb:complex->complex) pa pb.
       modular_form v (gammaH M H) fa /\ modular_form v (gammaH M H) fb /\
       is_integral_qexp fa pa /\ is_integral_qexp fb pb /\
       ~(int_series_c rational_field pb =
         ring_0 (laurent_field rational_field))
       ==> ring_div (laurent_field rational_field)
             (int_series_c rational_field pa)
             (int_series_c rational_field pb) IN
           ring_carrier
            (qexp_function_field_c rational_field (gammaH M H))`
  (LABEL_TAC "rin") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `gammaH M H`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET; INT_FORM_RATIOS_C] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`v:num`; `fa:complex->complex`;
      `fb:complex->complex`; `pa:(1->num)->int`; `pb:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `xr = ring_div (laurent_field rational_field)
           (int_series_c rational_field pf)
           (int_series_c rational_field pg)` THEN
  SUBGOAL_THEN
   `xr IN ring_carrier(qexp_function_field_c rational_field (gammaH M H))`
  ASSUME_TAC THENL
   [EXPAND_TAC "xr" THEN USE_THEN "rin" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `f:complex->complex`;
                          `gg:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sb:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)) xr IN
    int_form_ratios_c rational_field (gammaH M H)`
  MP_TAC THENL
   [MP_TAC(SPECL
     [`gammaH M H`;
      `(sb:(((1->num)->real)#((1->num)->real)->bool)->
           (((1->num)->real)#((1->num)->real)->bool)) xr`]
     MEM_QEXP_FIELD_RAT_IFF_MEM_INT_FORM_RATIOS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:num` (X_CHOOSE_THEN `f2:complex->complex`
   (X_CHOOSE_THEN `g2:complex->complex` (X_CHOOSE_THEN `p2:(1->num)->int`
   (X_CHOOSE_THEN `q2:(1->num)->int` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`f:complex->complex`; `gg:complex->complex`;
                 `pf:(1->num)->int`; `pg:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  MP_TAC(ISPECL [`f2:complex->complex`; `g2:complex->complex`;
                 `p2:(1->num)->int`; `q2:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(qexp_function_field_c rational_field (gammaH M H))
        ==> y IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; GSYM SUBSET;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field)
      (int_series_c rational_field p2) (int_series_c rational_field q2) IN
    ring_carrier(qexp_function_field_c rational_field (gammaH M H))`
  ASSUME_TAC THENL
   [USE_THEN "rin" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`w2:num`; `f2:complex->complex`;
                          `g2:complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1) (modular_slash (&w) gb (gg:complex->complex)) n =
      Cx(&0))
       /\
    ~(!n. qcoefficient (&1) (modular_slash (&w2) ga (g2:complex->complex)) n =
      Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN
    EXISTS_TAC `gammaH M H` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1)
      (modular_slash (&w) ga (modular_slash (&w) gb (gg:complex->complex))) n =
          Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO THEN
    EXISTS_TAC `gammaH M H` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING];
    DISCH_THEN MATCH_MP_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field complex_ring)
     (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f2 (m one)))
     (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g2 (m one))) =
    ring_div (laurent_field complex_ring)
     (laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gb f) (m one)))
     (laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gb gg) (m one)))`
  ASSUME_TAC THENL
   [USE_THEN "rb" (MP_TAC o SPECL [`w:num`; `f:complex->complex`;
      `gg:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,complex_ring) Cx
     ((sc:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool)) xr) =
    ring_div (laurent_field complex_ring)
     (laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1)
        (modular_slash (&w) (ring_matrix_mul integer_ring gb (ga:mat2)) f)
            (m one)))
     (laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1)
        (modular_slash (&w) (ring_matrix_mul integer_ring gb ga) gg) (m one)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "xr" THEN USE_THEN "rc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,complex_ring) Cx
     ((sa:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool))
      (ring_div (laurent_field rational_field)
        (int_series_c rational_field p2)
        (int_series_c rational_field q2))) =
    ring_div (laurent_field complex_ring)
     (laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (modular_slash (&w2) ga f2) (m one)))
     (laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (modular_slash (&w2) ga g2) (m one)))`
  SUBST1_TAC THENL
   [USE_THEN "ra" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1)
       (modular_slash (&w) (ring_matrix_mul integer_ring gb ga)
        (f:complex->complex)) =
    qcoefficient (&1) (modular_slash (&w) ga (modular_slash (&w) gb f)) /\
    qcoefficient (&1)
        (modular_slash (&w) (ring_matrix_mul integer_ring gb ga)
         (gg:complex->complex)) =
    qcoefficient (&1) (modular_slash (&w) ga (modular_slash (&w) gb gg))`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SLASH_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FORM_RATIO_SLASH_WELLDEFINED THEN
  EXISTS_TAC `gammaH M H` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphisms and the diamond operators multiply.             *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_H_BAR_MUL = mg_ops_diamond_prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d d'.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
     zmod_unit_subgroup M {n | &n IN H} /\ coprime(d,M) /\ coprime(d',M)
     ==> diamond_aut_h_bar k h M H (d * d') =
         diamond_aut_h_bar k h M H d o diamond_aut_h_bar k h M H d'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `coprime(d * d':num,M)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COPRIME_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `1 IN {n | &n IN (H:int->bool)}` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. coprime(c,M)
        ==> diamond_aut_h_bar k h M H c IN
            group_carrier
             (galois_group
               (k,laurent_base_change (rational_field,k) (h:real->B)
                    (xh_function_field M H))
               (laurent_const k)) /\
            is_diamond_aut_h_bar k h M H c (diamond_aut_h_bar k h M H c)`
  (LABEL_TAC "dia") THENL
   [X_GEN_TAC `c:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR THEN
    MATCH_MP_TAC EXISTS_IS_DIAMOND_AUT_H_BAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  MP_TAC(SPECL [`M:num`; `d':num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gb:mat2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `ga:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`M:num`; `ga:mat2`; `gb:mat2`; `d:num`; `d':num`]
    GAMMA0_MUL_MAT2_A_CONG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`; `ga:mat2`]
    EXISTS_SLASH_AUT_XH_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sa:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ra"))) THEN
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`; `gb:mat2`]
    EXISTS_SLASH_AUT_XH_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sb:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rb"))) THEN
  MP_TAC(ISPECL
         [`M:num`; `{n | &n IN (H:int->bool)}`; `ring_matrix_mul integer_ring
          (gb:mat2) (ga:mat2)`]
    EXISTS_SLASH_AUT_XH_RATIO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sc:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rc"))) THEN
  SUBGOAL_THEN
   `(sc:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)) =
    (sa:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)) o sb`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SLASH_AUT_XH_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`M:num`; `{n | &n IN (H:int->bool)}`; `ga:mat2`; `gb:mat2`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    FIRST [USE_THEN "ra" ACCEPT_TAC; USE_THEN "rb" ACCEPT_TAC;
           USE_THEN "rc" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(xh_function_field M H)
        ==> (sb:(((1->num)->real)#((1->num)->real)->bool)->
                (((1->num)->real)#((1->num)->real)->bool)) y IN
            ring_carrier(xh_function_field M H)`
  ASSUME_TAC THENL
   [REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    ASM_SMT_TAC[GALOIS_GROUP_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_base_change_aut_of (k:B ring) (h:real->B) (xh_function_field M H)
      (sa:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool))
      (diamond_aut_h_bar k h M H d) /\
    is_base_change_aut_of k h (xh_function_field M H)
      (sb:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool))
      (diamond_aut_h_bar k h M H d') /\
    is_base_change_aut_of k h (xh_function_field M H)
      (sc:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool))
      (diamond_aut_h_bar k h M H (d * d'))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC DIAMOND_AUT_H_BAR_COVERS_SLASH_AUT THENL
     [MAP_EVERY EXISTS_TAC [`d:num`; `ga:mat2`];
      MAP_EVERY EXISTS_TAC [`d':num`; `gb:mat2`];
      MAP_EVERY EXISTS_TAC
      [`d * d':num`; `ring_matrix_mul integer_ring (gb:mat2) (ga:mat2)`]] THEN
    ASM_SIMP_TAC[] THEN
    FIRST [USE_THEN "ra" ACCEPT_TAC; USE_THEN "rb" ACCEPT_TAC;
           USE_THEN "rc" ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC BASE_CHANGE_AUT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`k:B ring`; `h:real->B`; `xh_function_field M H`;
    `sc:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[el 3 (CONJUNCTS GALOIS_GROUP)]
     (ISPEC `galois_group
              (k:B ring,
               laurent_base_change (rational_field,k) (h:real->B)
                 (xh_function_field M H))
              (laurent_const k)` GROUP_MUL)) THEN
    ASM_SIMP_TAC[];
    UNDISCH_TAC
     `(sc:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool)) =
      (sa:(((1->num)->real)#((1->num)->real)->bool)->
          (((1->num)->real)#((1->num)->real)->bool)) o sb` THEN
    DISCH_THEN SUBST1_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[is_base_change_aut_of]) THEN
    REWRITE_TAC[is_base_change_aut_of; o_THM] THEN ASM_SIMP_TAC[]]);;

let DIAMOND_H_BAR_MUL = mg_ops_diamond_prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) d d' x.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     coprime(d,M) /\ coprime(d',M) /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> diamond_h_bar k h M H (d * d') x =
         diamond_h_bar k h M H d (diamond_h_bar k h M H d' x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                 `d:num`; `d':num`] DIAMOND_AUT_H_BAR_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[diamond_h_bar; GSYM IMAGE_o;
                  GSYM FRAG_EXTEND_IMAGE_COMPOSE]);;

the_interface := mg_ops_diamond_saved_interface;;
type_invention_error := mg_ops_diamond_saved_tie;;
