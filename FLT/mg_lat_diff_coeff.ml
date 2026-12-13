(* ========================================================================= *)
(* The Hecke correspondences of X_1(M) on q-expansions of differentials over *)
(* an algebraically closed field k with a homomorphism from the rationals    *)
(* (for instance the complex numbers), and the q-expansion of a regular      *)
(* differential at the cusp infinity.                                        *)
(*                                                                           *)
(* For a prime l and a differential om of the function field of X_1(M) over  *)
(* k, with a_n the n-th coefficient of the q-expansion (modular_diff_qexp)   *)
(* and T om the Hecke correspondence at l applied to om                      *)
(* (curve_differential_correspondence along hecke_beta_one_bar and           *)
(* hecke_alpha_one_bar):                                                     *)
(*   a_n(T om) = a_(n l)(om)                                   (l | M),      *)
(*   a_n(T om) = a_(n l)(om) + l a_(n/l)(<l> om)               (l not | M),  *)
(* the second term only for l | n, <l> the diamond correspondence at l.      *)
(* These are the theorems COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_   *)
(* DVD and _OF_NOT_DVD of FLT/mg_diff_trace.ml and FLT/mg_diff_hecke.ml,     *)
(* which are stated for k algebraic over the rationals; their proofs use     *)
(* that hypothesis only to have the homomorphism. Here the five theorems of  *)
(* that chain are proved again with the homomorphism as the hypothesis (the  *)
(* same proofs): the exchange automorphism of X_H(M;l) and of X_1(M;l) over  *)
(* every field with a homomorphism from the rationals, the two fields of the *)
(* correspondence, and the two formulas.                                     *)
(*                                                                           *)
(* A regular differential of X_1(M) has a_n = 0 for n <= 0: at the q-adic    *)
(* place j has a simple pole, so dj has order -2 there, the coefficient f of *)
(* a regular differential f dj has order at least 2, and theta(j) has order  *)
(* -1 (REGULAR_DIFFERENTIALS_X1_QEXP_COEFF_NONPOS, for every field with a    *)
(* homomorphism from the rationals).                                         *)
(*                                                                           *)
(*   EXISTS_ALGEQUIV_ATKIN_LEHNER_HECKE_ALPHA_BETA_H_BAR_FIELD               *)
(*   EXISTS_ALGEQUIV_X1X0_FUNCTION_FIELD_C_ATKIN_LEHNER_FIELD                *)
(*   X1_HECKE_ONE_BAR_FIELDS_ALGCLOSED                                       *)
(*   COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_DVD_ALGCLOSED           *)
(*   COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_NOT_DVD_AUT, _ALGCLOSED *)
(*   X1_FUNCTION_FIELD_BAR_FINITE_OVER_JQ, LAURENT_ORD_THETA_MODULAR_JQ      *)
(*   REGULAR_DIFFERENTIALS_X1_QEXP_COEFF_NONPOS                              *)
(* ========================================================================= *)

let mg_lat_diff_coeff_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_diff_basis.ml";;
type_invention_error := true;;

let mg_lat_diff_coeff_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgld_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The exchange automorphism of X_H(M;l), l a prime not dividing M, over     *)
(* every field k with a homomorphism from the rationals: the statement and   *)
(* the proof of EXISTS_ALGEQUIV_ATKIN_LEHNER_HECKE_ALPHA_BETA_H_BAR of       *)
(* FLT/mg_ops_exchange.ml without "algebraically closed" and "algebraic      *)
(* over the rationals" (its ingredients hold in this generality).            *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ALGEQUIV_ATKIN_LEHNER_HECKE_ALPHA_BETA_H_BAR_FIELD = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     prime l /\ ~(l divides M)
     ==> ?w. w IN group_carrier
                   (galois_group
                     (k,laurent_base_change (rational_field,k) h
                          (xh_top_function_field_c rational_field M H
                             (M * l)))
                     (laurent_const k)) /\
             (!x. x IN ring_carrier
                        (laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                  ==> w (hecke_alpha_h_bar k M H l x) =
                      hecke_beta_h_bar k M H l x) /\
             (!x. x IN ring_carrier
                        (laurent_base_change (rational_field,k) h
                           (xh_function_field M H))
                  ==> w (hecke_beta_h_bar k M H l x) =
                      hecke_alpha_h_bar k M H l
                        (diamond_aut_h_bar k h M H l x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ coprime(l:num,M)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `?t d0:int. &l * d0 - &M * t = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(l:num,M)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    HECKE_INPUTS_H_ALONG_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [hecke_inputs_h_along] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 2 cs; el 3 cs]) THEN
  SUBGOAL_THEN
   `hecke_beta_h_bar (k:B ring) M H l = laurent_qexpand k l /\
    hecke_alpha_h_bar (k:B ring) M H l = I`
   (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_beta_h_bar; hecke_beta_h_bar_of;
                    hecke_beta_h_bar_ring_hom_of; hecke_alpha_h_bar; I_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o
    REWRITE_RULE[xh_function_field; xh_function_field_c;
                 xh_top_function_field_c] o
    GEN_REWRITE_RULE I [hecke_beta_h_defined]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[xh_function_field; xh_function_field_c;
                              xh_top_function_field_c]) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c;
              xh_top_function_field_c; I_THM] THEN
  ABBREV_TAC `H' = {n | &n IN (H:int->bool)}` THEN
  ABBREV_TAC
   `FK = laurent_base_change (rational_field,k) (h:real->B)
           (qexp_function_field_c rational_field (gammaH M H'))` THEN
  ABBREV_TAC
   `KK = laurent_base_change (rational_field,k) (h:real->B)
           (qexp_function_field_c rational_field
              (gammaH M H' INTER congruence_subgroup_0 (M * l)))` THEN
  SUBGOAL_THEN `1 IN (H':num->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[zmod_unit_subgroup]; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `H':num->bool`; `l:num`;
                 `(ring_mat2 (&1) t (&M) (&l * d0):mat2)`]
                 EXISTS_EXCHANGE_AUT_XH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sgf"))) THEN
  MP_TAC(ISPECL [`M:num`; `H':num->bool`; `(ring_mat2 (&l) t (&M) d0:mat2)`]
    EXISTS_SLASH_AUT_XH_RATIO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN CONJ_TAC THENL
     [UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sdf"))) THEN
  MP_TAC(ISPECL
   [`M:num`; `H':num->bool`; `l:num`; `t:int`; `d0:int`;
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
    `sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
   EXCHANGE_AUT_XH_PROPERTIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pq")] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `gammaH M H' INTER congruence_subgroup_0 (M * l)`;
    `sg:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`]
   QEXP_FUNCTION_FIELD_C_BASE_CHANGE_AUT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`
    (CONJUNCTS_THEN2
      (fun th -> ASSUME_TAC th THEN
                 STRIP_ASSUME_TAC(REWRITE_RULE
                  [GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] th))
      (LABEL_TAC "wcov" o REWRITE_RULE[is_base_change_aut_of]))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    EXISTS_IS_DIAMOND_AUT_H_BAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> ASSUME_TAC th THEN
               STRIP_ASSUME_TAC(REWRITE_RULE
                [GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] th))
    ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
    `(ring_mat2 (&l) t (&M) d0:mat2)`;
    `sd:(((1->num)->real)#((1->num)->real)->bool)->
        (((1->num)->real)#((1->num)->real)->bool)`;
    `diamond_aut_h_bar (k:B ring) h M H l`]
   DIAMOND_AUT_H_BAR_COVERS_SLASH_AUT) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MAT2_COMPONENT; IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [UNDISCH_TAC `&l * d0 - &M * t:int = &1` THEN CONV_TAC INT_RING;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  REWRITE_TAC[is_base_change_aut_of] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier
               (qexp_function_field_c rational_field (gammaH M H'))
         ==> y IN ring_carrier
                   (qexp_function_field_c rational_field
                      (gammaH M H' INTER congruence_subgroup_0 (M * l)))) /\
    (!y. y IN ring_carrier
               (qexp_function_field_c rational_field (gammaH M H'))
         ==> y IN ring_carrier(laurent_field rational_field))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN CONJ_TAC THENL
     [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C;
                  RING_CARRIER_SUBFIELD_GENERATED_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (FK,KK)
      (I:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) /\
    ring_homomorphism (FK,KK) (laurent_qexpand (k:B ring) l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]);
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finite_extension])] THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (FK,KK)
      (w:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) /\
    ring_homomorphism (FK,KK)
      (\x. (w:(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->B)#((1->num)->B)->bool))
           (laurent_qexpand (k:B ring) l x)) /\
    ring_homomorphism (FK,KK) (diamond_aut_h_bar (k:B ring) h M H l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`FK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`]
       RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[I_O_ID];
      MP_TAC(ISPECL
       [`FK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `laurent_qexpand (k:B ring) l`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`]
       RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[o_DEF];
      MP_TAC(ISPECL
       [`FK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `FK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `diamond_aut_h_bar (k:B ring) h M H l`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`]
       RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[I_O_ID]];
    ALL_TAC] THEN
  EXISTS_TAC
   `w:(((1->num)->B)#((1->num)->B)->bool)->
      (((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`;
      `qexp_function_field_c rational_field (gammaH M H')`;
      `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `w:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)`;
      `laurent_qexpand (k:B ring) l`]
     LAURENT_BASE_CHANGE_HOMS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD]];
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`;
      `qexp_function_field_c rational_field (gammaH M H')`;
      `KK:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `\x. (w:(((1->num)->B)#((1->num)->B)->bool)->
              (((1->num)->B)#((1->num)->B)->bool))
           (laurent_qexpand (k:B ring) l x)`;
      `diamond_aut_h_bar (k:B ring) h M H l`]
     LAURENT_BASE_CHANGE_HOMS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`; `l:num`;
                     `y:((1->num)->real)#((1->num)->real)->bool`]
        LAURENT_COEFFMAP_QEXPAND) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The case of the trivial subgroup: the exchange automorphism of X_1(M;l)   *)
(* (EXISTS_ALGEQUIV_X1X0_FUNCTION_FIELD_C_ATKIN_LEHNER of                    *)
(* FLT/mg_ops_exchange.ml in the same generality).                           *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ALGEQUIV_X1X0_FUNCTION_FIELD_C_ATKIN_LEHNER_FIELD = prove
 (`!(k:B ring) (h:real->B) M l.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ prime l /\ ~(l divides M) /\
     hecke_beta_one_defined M l /\
     (?s. s IN group_carrier
                (galois_group (rational_field,x1_function_field M)
                              (laurent_const rational_field)) /\
          is_diamond_aut M l s) /\
     (?s'. s' IN group_carrier
                  (galois_group (k,x1_function_field_bar k h M)
                                (laurent_const k)) /\
           is_base_change_aut_of k h (x1_function_field M)
             (diamond_aut M l) s')
     ==> ?w. w IN group_carrier
                   (galois_group
                     (k,laurent_base_change (rational_field,k) h
                          (x1x0_function_field_c rational_field M (M * l)))
                     (laurent_const k)) /\
             (!x. x IN ring_carrier(x1_function_field_bar k h M)
                  ==> w (hecke_beta_one_bar k M l x) =
                      hecke_alpha_one_bar k M l x) /\
             (!x. x IN ring_carrier(x1_function_field_bar k h M)
                  ==> w (hecke_alpha_one_bar k M l x) =
                      hecke_beta_one_bar k M l
                        (group_inv
                          (galois_group (k,x1_function_field_bar k h M)
                                        (laurent_const k))
                          (diamond_aut_bar k h M l) x))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ex")) THEN
  SUBGOAL_THEN `~(l = 0) /\ coprime(l:num,M)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `{n | &n IN {&1:int}} = {1}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    DIAMOND_AUT_H_BAR_TRIVIAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `{&1:int}`; `l:num`]
    HECKE_BETA_H_DEFINED_OF_NE_ZERO) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL] THEN DISCH_TAC THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE
   [GALOIS_GROUP; IN_ELIM_THM; x1_function_field_bar; x1_function_field;
    x1_function_field_c]
   (ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
     DIAMOND_AUT_BAR_IN_GALOIS_GROUP))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `{&1:int}`; `l:num`]
    EXISTS_ALGEQUIV_ATKIN_LEHNER_HECKE_ALPHA_BETA_H_BAR_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC
   [hecke_alpha_h_bar; hecke_beta_h_bar; hecke_beta_h_bar_of;
    hecke_beta_h_bar_ring_hom_of; hecke_alpha_one_bar; hecke_beta_one_bar;
    hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of;
    xh_function_field; xh_function_field_c; xh_top_function_field_c;
    x1_function_field_bar; x1_function_field; x1_function_field_c;
    x1x0_function_field_c; GAMMAH_TRIVIAL;
    el 2 (CONJUNCTS GALOIS_GROUP)] THEN
  ABBREV_TAC
   `FK = laurent_base_change (rational_field,k) (h:real->B)
           (qexp_function_field_c rational_field (congruence_subgroup_1 M))`
           THEN
  DISCH_THEN(X_CHOOSE_THEN
    `w5:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "w2")))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES o CONJUNCT1 o
    REWRITE_RULE[GALOIS_GROUP; IN_ELIM_THM]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. diamond_aut_bar (k:B ring) h M l
          (inverse (diamond_aut_bar k h M l) x) = x`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES th]);
    ALL_TAC] THEN
  EXISTS_TAC
   `inverse (w5:(((1->num)->B)#((1->num)->B)->bool)->
               (((1->num)->B)#((1->num)->B)->bool))` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_INV) THEN
    REWRITE_TAC[el 2 (CONJUNCTS GALOIS_GROUP)];
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "w1" (MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `inverse (diamond_aut_bar (k:B ring) h M l) x IN
      ring_carrier(FK:(((1->num)->B)#((1->num)->B)->bool)ring)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`inverse (diamond_aut_bar (k:B ring) h M l)`;
        `ring_carrier(FK:(((1->num)->B)#((1->num)->B)->bool)ring)`;
        `x:((1->num)->B)#((1->num)->B)->bool`] PERMUTES_IN_IMAGE) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC PERMUTES_INVERSE THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "w2" (MP_TAC o SPEC
      `inverse (diamond_aut_bar (k:B ring) h M l)
         (x:((1->num)->B)#((1->num)->B)->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two fields of the Hecke correspondence of X_1(M) at a prime l over an *)
(* algebraically closed field with a homomorphism from the rationals         *)
(* (X1_HECKE_ONE_BAR_FIELDS of FLT/mg_diff_trace.ml in this generality).     *)
(* ------------------------------------------------------------------------- *)

let X1_HECKE_ONE_BAR_FIELDS_ALGCLOSED = prove
 (`!(k:B ring) (h:real->B) M l.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\ prime l
        ==> ring_char k = 0 /\
            (?z. z IN ring_carrier k /\ ring_order k z = l) /\
            x1_function_field_bar k h M =
            qexp_function_field_c k (congruence_subgroup_1 M) /\
            laurent_base_change (rational_field,k) h
              (x1x0_function_field_c rational_field M (M * l)) =
            qexp_function_field_c k
                (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l))
                    /\
            hecke_alpha_one_bar k M l = I /\
            hecke_beta_one_bar k M l = laurent_qexpand k l /\
            (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l))
                subgroup_of modular_group /\
            FINITE(group_cosets modular_group
                   (congruence_subgroup_1 M INTER
                    congruence_subgroup_0 (M * l))) /\
            sl2_t IN
                congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l) /\
            ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))
                SUBSET
            ring_carrier
             (qexp_function_field_c k
              (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l))) /\
            finite_extension
             (qexp_function_field_c k (congruence_subgroup_1 M),
              qexp_function_field_c k
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * l)))
             (laurent_qexpand k l) /\
            extension_degree
             (qexp_function_field_c k (congruence_subgroup_1 M),
              qexp_function_field_c k
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * l)))
             (laurent_qexpand k l) = (if l divides M then l else l + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_beta_one_defined M l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_BETA_ONE_DEFINED_OF_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_alpha_one_bar (k:B ring) M l = I /\
    hecke_beta_one_bar (k:B ring) M l = laurent_qexpand k l`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_alpha_one_bar; hecke_beta_one_bar;
                    hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of;
                    I_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[x1_function_field_bar; x1_function_field;
              x1_function_field_c; x1x0_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `l:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[DIVIDES_ZERO];
    SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
             SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    MATCH_MP_TAC FINITE_SL2Z_COSETS_OF_GAMMAN_SUBSET THEN
    EXISTS_TAC `M * l:num` THEN
    ASM_SIMP_TAC[MULT_EQ_0; GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0;
                 SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    REWRITE_TAC[IN_INTER; GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION;
                CONGRUENCE_SUBGROUP_0_TRANSLATION];
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_QEXPAND THEN
    MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`; `M * l:num`] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 GAMMAN_SUBSET_GAMMA1; GAMMAN_SUBSET_GAMMA1_INTER_GAMMA0;
                 MULT_EQ_0; GSYM MAT2_TPOW_1; IN_INTER;
                 CONGRUENCE_SUBGROUP_1_TRANSLATION;
                 CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
    X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMA1_INTER_GAMMA0_STRETCH THEN
    ASM_REWRITE_TAC[IN_INTER];
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
      FINRANK_ALONG_HECKE_BETA_ONE_BAR) THEN
    ASM_REWRITE_TAC[x1_function_field; x1_function_field_c;
                    x1x0_function_field_c] THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at a prime l dividing M: a_n |-> a_(n l).        *)
(* ------------------------------------------------------------------------- *)

let COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_DVD_ALGCLOSED =
 prove
 (`!(k:B ring) (h:real->B) M l om n.
       algebraically_closed_field k /\
       ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
       prime l /\ l divides M /\
       om IN group_carrier
              (FST(kahler_module (k,x1_function_field_bar k h M)
                                 (laurent_const k)))
       ==> laurent_coeff k n
             (modular_diff_qexp k (x1_function_field_bar k h M)
                (curve_differential_correspondence
                   (k,x1_function_field_bar k h M,
                    laurent_base_change (rational_field,k) h
                      (x1x0_function_field_c rational_field M (M * l)))
                   (laurent_const k) (laurent_const k)
                   (hecke_beta_one_bar k M l) (hecke_alpha_one_bar k M l)
                   om)) =
           laurent_coeff k (n * &l)
             (modular_diff_qexp k (x1_function_field_bar k h M) om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    X1_HECKE_ONE_BAR_FIELDS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `om IN group_carrier
           (FST(kahler_module (k:B ring,x1_function_field_bar k h M)
                              (laurent_const k)))` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC COEFF_DIFF_QEXP_CORRESPONDENCE_QEXPAND_INCLUSION THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_LAURENT_SUBFIELD) THEN
  MP_TAC(ISPECL
         [`k:B ring`; `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * l)`]
    QEXP_FIELD_LAURENT_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at a prime l not dividing M:                     *)
(* a_n |-> a_(n l) + l a_(n/l) of the diamond correspondence at l. First     *)
(* with the hypotheses of the original on the diamond automorphism, then     *)
(* without them (they hold: DIAMOND_AUT_INPUTS_FIELD).                       *)
(* ------------------------------------------------------------------------- *)

let COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_NOT_DVD_AUT =
 prove
 (`!(k:B ring) (h:real->B) M l om n.
       algebraically_closed_field k /\
       ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
       prime l /\ ~(l divides M) /\ hecke_beta_one_defined M l /\
       (?s. s IN group_carrier
                  (galois_group (rational_field,x1_function_field M)
                                (laurent_const rational_field)) /\
            is_diamond_aut M l s) /\
       (?s'. s' IN group_carrier
                    (galois_group (k,x1_function_field_bar k h M)
                                  (laurent_const k)) /\
             is_base_change_aut_of k h (x1_function_field M)
               (diamond_aut M l) s') /\
       om IN group_carrier
              (FST(kahler_module (k,x1_function_field_bar k h M)
                                 (laurent_const k)))
       ==> laurent_coeff k n
             (modular_diff_qexp k (x1_function_field_bar k h M)
                (curve_differential_correspondence
                   (k,x1_function_field_bar k h M,
                    laurent_base_change (rational_field,k) h
                      (x1x0_function_field_c rational_field M (M * l)))
                   (laurent_const k) (laurent_const k)
                   (hecke_beta_one_bar k M l) (hecke_alpha_one_bar k M l)
                   om)) =
           ring_add k
             (laurent_coeff k (n * &l)
                (modular_diff_qexp k (x1_function_field_bar k h M) om))
             (ring_mul k (ring_of_num k l)
                (if &l divides n
                 then laurent_coeff k (n div &l)
                        (modular_diff_qexp k (x1_function_field_bar k h M)
                           (curve_differential_correspondence
                              (k,x1_function_field_bar k h M,
                               x1_function_field_bar k h M)
                              (laurent_const k) (laurent_const k)
                              (diamond_aut_bar k h M l) I om))
                 else ring_0 k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    EXISTS_ALGEQUIV_X1X0_FUNCTION_FIELD_C_ATKIN_LEHNER_FIELD) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM MP_TAC THEN
    SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:mgld_lb->mgld_lb` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    DIAMOND_AUT_BAR_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `sg = diamond_aut_bar (k:B ring) h M l` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    X1_HECKE_ONE_BAR_FIELDS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `om:(mgld_lb->mgld_lb)->bool` (concl th) ||
    free_in `W:mgld_lb->mgld_lb` (concl th) ||
    free_in `sg:mgld_lb->mgld_lb` (concl th) && is_binary "IN" (concl th))))
  THEN
  ASM_REWRITE_TAC[I_THM; GALOIS_GROUP; IN_ELIM_THM; ring_automorphism] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_LAURENT_SUBFIELD) THEN
  MP_TAC(ISPECL
         [`k:B ring`; `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * l)`]
    QEXP_FIELD_LAURENT_SUBFIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_DIFF_QEXP_SETTING) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `l0 =
      qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)` THEN
  ABBREV_TAC
   `l1 = qexp_function_field_c (k:B ring)
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * l))` THEN
  SUBGOAL_THEN
   `(sg:mgld_lb->mgld_lb) IN
    group_carrier(galois_group (k:B ring,l0) (laurent_const k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier (l0:mgld_lb ring)
         ==> inverse (sg:mgld_lb->mgld_lb) x IN ring_carrier l0) /\
    inverse sg (modular_jq (k:B ring)) = modular_jq k /\
    ring_homomorphism (l1:mgld_lb ring,l1) (W:mgld_lb->mgld_lb)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `(sg:mgld_lb->mgld_lb) permutes ring_carrier (l0:mgld_lb ring)` THEN
      MESON_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE];
      UNDISCH_TAC
       `(sg:mgld_lb->mgld_lb) permutes ring_carrier (l0:mgld_lb ring)` THEN
      UNDISCH_TAC
       `(sg:mgld_lb->mgld_lb) (modular_jq (k:B ring)) = modular_jq k` THEN
      MESON_TAC[PERMUTES_INVERSES];
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_diff_qexp (k:B ring) l0
      (curve_differential_correspondence (k,l0,l0)
         (laurent_const k) (laurent_const k) (sg:mgld_lb->mgld_lb) I om) =
    ring_mul (laurent_field k)
      (inverse sg
        (curve_kahler_coeff (k,l0) (laurent_const k) (modular_jq k) om))
      (laurent_theta k (modular_jq k))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `l0:mgld_lb ring`; `laurent_const (k:B ring)`;
      `modular_jq (k:B ring)`; `sg:mgld_lb->mgld_lb`;
      `om:(mgld_lb->mgld_lb)->bool`]
     CURVE_DIFFERENTIAL_CORRESPONDENCE_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULAR_DIFF_QEXP_SMUL_D THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:B ring`; `l0:mgld_lb ring`; `laurent_const (k:B ring)`;
      `modular_jq (k:B ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC COEFF_DIFF_QEXP_CORRESPONDENCE_QEXPAND_EXCHANGE THEN
  EXISTS_TAC `W:mgld_lb->mgld_lb` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(EXISTS_TAC `z:B`) THEN ASM_SIMP_TAC[]);;

let COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_NOT_DVD_ALGCLOSED =
 prove
 (`!(k:B ring) (h:real->B) M l om n.
       algebraically_closed_field k /\
       ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
       prime l /\ ~(l divides M) /\
       om IN group_carrier
              (FST(kahler_module (k,x1_function_field_bar k h M)
                                 (laurent_const k)))
       ==> laurent_coeff k n
             (modular_diff_qexp k (x1_function_field_bar k h M)
                (curve_differential_correspondence
                   (k,x1_function_field_bar k h M,
                    laurent_base_change (rational_field,k) h
                      (x1x0_function_field_c rational_field M (M * l)))
                   (laurent_const k) (laurent_const k)
                   (hecke_beta_one_bar k M l) (hecke_alpha_one_bar k M l)
                   om)) =
           ring_add k
             (laurent_coeff k (n * &l)
                (modular_diff_qexp k (x1_function_field_bar k h M) om))
             (ring_mul k (ring_of_num k l)
                (if &l divides n
                 then laurent_coeff k (n div &l)
                        (modular_diff_qexp k (x1_function_field_bar k h M)
                           (curve_differential_correspondence
                              (k,x1_function_field_bar k h M,
                               x1_function_field_bar k h M)
                              (laurent_const k) (laurent_const k)
                              (diamond_aut_bar k h M l) I om))
                 else ring_0 k))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC
    COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_NOT_DVD_AUT THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(l = 0) /\ coprime(l:num,M)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKE_BETA_ONE_DEFINED_OF_NE_ZERO] THEN
  MATCH_MP_TAC DIAMOND_AUT_INPUTS_FIELD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function field of X_1(M) over a field k with a homomorphism from the  *)
(* rationals is finite over k(j)                                             *)
(* (FINITE_AND_FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX at the group of         *)
(* X_1(M)).                                                                  *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_BAR_FINITE_OVER_JQ = prove
 (`!(k:B ring) (h:real->B) M.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0)
        ==> finite_extension
             (subfield_generated (x1_function_field_bar k h M)
                (modular_jq k INSERT
                 IMAGE (laurent_const k) (ring_carrier k)),
              x1_function_field_bar k h M) I`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR] THEN
  MP_TAC(ISPECL
         [`k:B ring`; `congruence_subgroup_1 M`; `congruence_subgroup_1 M`]
    FINITE_AND_FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1;
               SUBSET_REFL; FFK_JQ_IN_QEXP_FUNCTION_FIELD_C;
               GAMMA1_SUBSET_SL2Z]);;

(* ------------------------------------------------------------------------- *)
(* theta(j) = q dj/dq = -1/q + .. has order -1, over every field.            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_ORD_THETA_MODULAR_JQ = prove
 (`!(k:A ring).
        field k
        ==> laurent_ord k (laurent_theta k (modular_jq k)) = -- &1`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LRF_ORD_UNIQUE THEN
  ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ] THEN CONJ_TAC THENL
   [CONV_TAC(DEPTH_CONV INT_RED_CONV) THEN
    REWRITE_TAC[NUM_OF_INT_OF_NUM; MODULAR_JNUM_0; RING_OF_INT_NEG;
                RING_OF_INT_OF_NUM; RING_OF_NUM_1] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_NEG; RING_1; RING_NEG_EQ_0;
                 FIELD_NONTRIVIAL];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(&0 <= (i:int) + &1)` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `(i:int) < -- &1` THEN INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_INT]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of a regular differential of X_1(M) at the cusp infinity  *)
(* has no terms of exponent <= 0. The q-adic place of the function field     *)
(* (LAURENT_QADIC_PLACE) has curve_ord = laurent_ord; j has order -1 there,  *)
(* so dj has order -2 against the differential of a uniformizer              *)
(* (CURVE_ORD_DIFF_D_AT_VALUE) and the coefficient x of a regular            *)
(* differential x dj has order at least 2 (CURVE_ORD_REGULAR_SMUL_D_NONNEG); *)
(* the q-expansion is x * theta(j) and theta(j) has order -1.                *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_QEXP_COEFF_NONPOS = prove
 (`!(k:B ring) (h:real->B) M om n.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        om IN curve_regular_differentials
               (k,x1_function_field_bar k h M) (laurent_const k) /\
        n <= &0
        ==> laurent_coeff k n
             (modular_diff_qexp k (x1_function_field_bar k h M) om) =
            ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE RAND_CONV [curve_regular_differentials]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "reg")) THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_JQ_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FINITE_OVER_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) SUBSET
    ring_carrier(x1_function_field_bar (k:B ring) h M)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x1_function_field_bar (k:B ring) h M`;
    `ring_carrier(x1_function_field_bar (k:B ring) h M)`;
    `modular_jq (k:B ring)`] LAURENT_QADIC_PLACE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LAURENT_ORD_MODULAR_JQ] THEN
    REWRITE_TAC[x1_function_field_bar; laurent_base_change;
                SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `fl = x1_function_field_bar (k:B ring) h M` THEN
  ABBREV_TAC
   `W = {x | x IN ring_carrier (fl:mgld_lb ring) /\
             (x = ring_0(laurent_field (k:B ring)) \/
              &0 <= laurent_ord k x)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ordW")) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `fl:mgld_lb ring`; `laurent_const (k:B ring)`;
    `modular_jq (k:B ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `om:(mgld_lb->mgld_lb)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[modular_diff_qexp] THEN
  ABBREV_TAC
   `x = curve_kahler_coeff (k:B ring,fl:mgld_lb ring) (laurent_const k)
          (modular_jq k) om` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `x IN ring_carrier(laurent_field (k:B ring)) /\
    ring_0 (fl:mgld_lb ring) = ring_0(laurent_field k) /\
    laurent_theta k (modular_jq k) IN ring_carrier(laurent_field k) /\
    ~(laurent_theta k (modular_jq k) = ring_0(laurent_field k)) /\
    field(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ; LAURENT_THETA_MODULAR_JQ;
                 LAURENT_FIELD] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_SUBFIELD_INCLUSION_CARRIER THEN
      EXISTS_TAC `fl:mgld_lb ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`fl:mgld_lb ring`; `laurent_field (k:B ring)`; `I:mgld_lb->mgld_lb`]
       RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[I_THM]];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:mgld_lb = ring_0(laurent_field k)` THENL
   [ASM_SIMP_TAC[RING_MUL_LZERO; LRF_COEFF_0]; ALL_TAC] THEN
  USE_THEN "reg" (MP_TAC o SPEC `W:mgld_lb->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:mgld_lb` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `fl:mgld_lb ring`; `laurent_const (k:B ring)`;
    `modular_jq (k:B ring)`; `W:mgld_lb->bool`; `x:mgld_lb`; `f:mgld_lb`]
   CURVE_ORD_REGULAR_SMUL_D_NONNEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `fl:mgld_lb ring`; `laurent_const (k:B ring)`;
    `modular_jq (k:B ring)`; `W:mgld_lb->bool`; `ring_0 (k:B ring)`]
   CURVE_ORD_DIFF_D_AT_VALUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `curve_ord (fl:mgld_lb ring) W (modular_jq k) = -- &1 /\
    curve_ord fl W x = laurent_ord k x`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [USE_THEN "ordW" (fun th -> ASM_SIMP_TAC[th; LAURENT_ORD_MODULAR_JQ]);
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `-- &1 < (&0:int)`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `x:mgld_lb`; `laurent_theta k (modular_jq (k:B ring))`]
   LAURENT_ORD_MUL) THEN
  ASM_SIMP_TAC[LAURENT_ORD_THETA_MODULAR_JQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `ring_mul (laurent_field k) x (laurent_theta k (modular_jq (k:B ring)))`]
   LAURENT_ORD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

remove_type_abbrev "mgld_lb";;
the_interface := mg_lat_diff_coeff_saved_interface;;
type_invention_error := mg_lat_diff_coeff_saved_tie;;
