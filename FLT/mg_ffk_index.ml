(* ========================================================================= *)
(* The q-expansion function field of a subgroup G of finite index in SL2(Z) *)
(* is finite over k(j), of degree at most the index of a supergroup G' with *)
(* G' = G.{+-1}, over every field k; the instances over algebraically       *)
(* closed fields.                                                            *)
(*                                                                           *)
(*   RING_OF_INT_FRAC_OPS, RAT_LOCALIZED_AT_HOM_EXISTS   fractions of        *)
(*       integers with unit denominators, and the homomorphism from the      *)
(*       integers localized at a prime l to a ring in which the integers     *)
(*       prime to l are units (the local lemmas l951_frac_ops, l951_zl_hom   *)
(*       of FLT/twochartconnected.ml).                                       *)
(*   MODULAR_JQ_INT_RATIO   j as a ratio of integer series.                  *)
(*   FINITE_AND_FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX   the main statement   *)
(*       over every field: characteristic zero by base change from the       *)
(*       rationals, characteristic p by reduction from the integers          *)
(*       localized at p.                                                     *)
(*   FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX_OF_ALGCLOSED,                     *)
(*   EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED   instances.       *)
(* ========================================================================= *)

needs "FLT/mg_ffk_finrank.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "Algebra/hopf.ml";;
needs "FLT/integralfinite.ml";;
needs "FLT/fibreproducts.ml";;
needs "FLT/exterior.ml";;
needs "FLT/twochart.ml";;
needs "FLT/curveintmodel.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/freebasischarpoly_state.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/dvrclosure.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/valuationsuptop.ml";;
needs "FLT/valuationroots_state.ml";;
needs "FLT/dvrcharpolyslope.ml";;
needs "FLT/modcurve_jinvadjoin.ml";;

let mg_ffk_index_saved_interface = !the_interface;;

(* The two local lemmas of FLT/twochartconnected.ml, read under the          *)
(* numeral priorities of that file.                                          *)

prioritize_complex();; prioritize_int();; prioritize_real();;
prioritize_num();;

let RING_OF_INT_FRAC_OPS = prove
 (`!(t:D ring) a b c d.
     ring_unit t (ring_of_int t b) /\ ring_unit t (ring_of_int t d)
     ==> (ring_div t (ring_of_int t a) (ring_of_int t b) =
          ring_div t (ring_of_int t c) (ring_of_int t d) <=>
          ring_of_int t (a * d) = ring_of_int t (c * b)) /\
         ring_add t (ring_div t (ring_of_int t a) (ring_of_int t b))
                    (ring_div t (ring_of_int t c) (ring_of_int t d)) =
         ring_div t (ring_of_int t (a * d + c * b)) (ring_of_int t (b * d)) /\
         ring_mul t (ring_div t (ring_of_int t a) (ring_of_int t b))
                    (ring_div t (ring_of_int t c) (ring_of_int t d)) =
         ring_div t (ring_of_int t (a * c)) (ring_of_int t (b * d)) /\
         ring_unit t (ring_of_int t (b * d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_ADD; ring_div] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN
  SUBGOAL_THEN `ring_unit (t:D ring)
     (ring_mul t (ring_of_int t b) (ring_of_int t d))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`t:D ring`; t] RING_MUL_RINV))
   [`ring_of_int (t:D ring) b`; `ring_of_int (t:D ring) d`;
    `ring_mul (t:D ring) (ring_of_int t b) (ring_of_int t d)`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`t:D ring`; t] RING_INV))
   [`ring_of_int (t:D ring) b`; `ring_of_int (t:D ring) d`;
    `ring_mul (t:D ring) (ring_of_int t b) (ring_of_int t d)`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`ring_inv (t:D ring) (ring_mul t (ring_of_int t b) (ring_of_int t
    d))`,
           `w:D`) THEN
  SPEC_TAC(`ring_inv (t:D ring) (ring_of_int t d)`,`v:D`) THEN
  SPEC_TAC(`ring_inv (t:D ring) (ring_of_int t b)`,`u:D`) THEN
  MP_TAC(ISPECL [`t:D ring`; `a:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`t:D ring`; `c:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`t:D ring`; `b:int`] RING_OF_INT) THEN
  MP_TAC(ISPECL [`t:D ring`; `d:int`] RING_OF_INT) THEN
  SPEC_TAC(`ring_of_int (t:D ring) a`,`a':D`) THEN
  SPEC_TAC(`ring_of_int (t:D ring) b`,`b':D`) THEN
  SPEC_TAC(`ring_of_int (t:D ring) c`,`c':D`) THEN
  SPEC_TAC(`ring_of_int (t:D ring) d`,`d':D`) THEN
  REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
  SUBGOAL_THEN `(u:D) IN ring_carrier t /\ (v:D) IN ring_carrier t /\
                (w:D) IN ring_carrier t` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_imp o concl))) THEN
  REPEAT CONJ_TAC THENL [EQ_TAC; ALL_TAC; ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC);;

let RAT_LOCALIZED_AT_HOM_EXISTS = prove
 (`!(k0:A ring) l (s:D ring).
     field k0 /\ ring_char k0 = 0 /\ prime l /\
     (!b. ~(&l divides b) ==> ring_unit s (ring_of_int s b))
     ==> ?g. ring_homomorphism(subring_generated k0 (rat_localized_at k0 l),s)
       g /\
             !a b. ~(&l divides b)
                   ==> g(ring_div k0 (ring_of_int k0 a) (ring_of_int k0 b)) =
                       ring_div s (ring_of_int s a) (ring_of_int s b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!b. ~(&l divides b) ==> ring_unit (k0:A ring) (ring_of_int k0
    b)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_INT; RING_OF_INT_EQ_0; INTEGER_RULE
     `!x:int. &0 divides x <=> x = &0`] THEN
    GEN_TAC THEN REWRITE_TAC[TAUT `~p ==> ~q <=> q ==> p`] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!b d. ~(&l divides b) /\ ~(&l divides d) ==> ~(&l divides b *
    d)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b c d. ~(&l divides b) /\ ~(&l divides d) /\
              ring_div (k0:A ring) (ring_of_int k0 a) (ring_of_int k0 b) =
              ring_div k0 (ring_of_int k0 c) (ring_of_int k0 d)
              ==> ring_div (s:D ring) (ring_of_int s a) (ring_of_int s b) =
                  ring_div s (ring_of_int s c) (ring_of_int s d)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:D ring`; `a:int`; `b:int`; `c:int`; `d:int`]
      RING_OF_INT_FRAC_OPS) THEN
    MP_TAC(ISPECL [`k0:A ring`; `a:int`; `b:int`; `c:int`; `d:int`]
      RING_OF_INT_FRAC_OPS) THEN
    ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[RING_OF_INT_EQ] THEN
    SIMP_TAC[INTEGER_RULE `!x y:int. (x == y) (mod &0) <=> x = y`] THEN
    REPEAT DISCH_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ABBREV_TAC
   `g = \x. @y. ?a b. ~(&l divides b) /\
                      x = ring_div (k0:A ring) (ring_of_int k0 a) (ring_of_int
                        k0 b) /\
                      y = ring_div (s:D ring) (ring_of_int s a) (ring_of_int s
                        b)` THEN
  SUBGOAL_THEN
   `!a b. ~(&l divides b)
          ==> (g:A->D) (ring_div (k0:A ring) (ring_of_int k0 a) (ring_of_int
            k0 b)) =
              ring_div (s:D ring) (ring_of_int s a) (ring_of_int s b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(prove
     (`!P (z:D). (?y. P y) /\ (!y. P y ==> y = z) ==> (@) P = z`,
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC SELECT_AX THEN ASM_MESON_TAC[])) THEN
    BETA_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:D` THEN DISCH_THEN(X_CHOOSE_THEN `a':int`
      (X_CHOOSE_THEN `b':int` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `g:A->D` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k0:A ring`; `l:num`] RAT_LOCALIZED_AT_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  REWRITE_TAC[rat_localized_at; SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC;
              IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  SUBGOAL_THEN `~(&l divides &1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  (let th = prove
   (`!(t:E ring). ring_div t (ring_of_int t (&0)) (ring_of_int t (&1)) =
     ring_0 t /\
                ring_div t (ring_of_int t (&1)) (ring_of_int t (&1)) = ring_1
                  t`,
    GEN_TAC THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; RING_OF_NUM_1; ring_div;
                RING_INV_1] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_MUL_RID; RING_1; RING_0]) in
   ASSUME_TAC(INST_TYPE [`:A`,`:E`] th) THEN
   ASSUME_TAC(INST_TYPE [`:D`,`:E`] th)) THEN
  (let th = prove
   (`!(t:E ring) a b. ring_neg t (ring_div t (ring_of_int t a) (ring_of_int t
     b)) =
                    ring_div t (ring_of_int t (--a)) (ring_of_int t b)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INT_NEG; ring_div] THEN
    SIMP_TAC[RING_MUL_LNEG; RING_OF_INT; RING_INV]) in
   ASSUME_TAC(INST_TYPE [`:A`,`:E`] th) THEN
   ASSUME_TAC(INST_TYPE [`:D`,`:E`] th)) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[ring_div] THEN
    SIMP_TAC[RING_MUL; RING_INV; RING_OF_INT];
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [GSYM(CONJUNCT1(SPEC `k0:A ring` th))]) THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [GSYM(CONJUNCT2(SPEC `k0:A ring` th))]) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `a:int`; `b:int`; `a':int`; `b':int`]
      RING_OF_INT_FRAC_OPS) THEN
    MP_TAC(ISPECL [`s:D ring`; `a:int`; `b:int`; `a':int`; `b':int`]
      RING_OF_INT_FRAC_OPS) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `a:int`; `b:int`; `a':int`; `b':int`]
      RING_OF_INT_FRAC_OPS) THEN
    MP_TAC(ISPECL [`s:D ring`; `a:int`; `b:int`; `a':int`; `b':int`]
      RING_OF_INT_FRAC_OPS) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* j as a ratio of integer series.                                           *)

let MODULAR_JQ_INT_RATIO = prove
 (`!k:A ring.
        modular_jq k =
        ring_div (laurent_field k) (int_series_c k modular_jnum)
                 (int_series_c k (poly_var integer_ring one))`,
  GEN_TAC THEN REWRITE_TAC[modular_jq; INT_SERIES_C; laurent_t] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  REWRITE_TAC[poly_var] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[INTEGER_RING; RING_OF_INT_OF_NUM; RING_OF_NUM_1;
                  RING_OF_NUM_0]);;

(* Over a field that receives the rationals.                                 *)

let QEXP_FIELD_JQ_INDEX_OF_RAT_HOM = prove
 (`!(k:A ring) (h:real->A) G G'.
        field k /\ ring_homomorphism (rational_field,k) h /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G /\
        G' subgroup_of modular_group /\ G SUBSET G' /\
        (!x. x IN G' ==> x IN G \/ mat2_neg x IN G)
        ==> finite_extension
             (subfield_generated (qexp_function_field_c k G)
               (modular_jq k INSERT
                IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I /\
            extension_degree
             (subfield_generated (qexp_function_field_c k G)
               (modular_jq k INSERT
                IMAGE (laurent_const k) (ring_carrier k)),
              qexp_function_field_c k G) I <=
                  CARD (group_cosets modular_group G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(G:mat2->bool) SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `G subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `G:mat2->bool`; `G':mat2->bool`]
    FINRANK_ADJOIN_JQ_LBC_QEXP_FIELD_LE_INDEX) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `G:mat2->bool`]
    TRANSCENDENTAL_AND_FINITE_ADJOIN_JQ_LBC_QEXP_FIELD) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               FFK_JQ_IN_QEXP_FUNCTION_FIELD_C] THEN
  SIMP_TAC[]);;

(* Over every field.                                                         *)

let FINITE_AND_FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX = prove
 (`!(k:A ring) G G'.
      field k /\
      G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
          sl2_t IN G /\
      G' subgroup_of modular_group /\ G SUBSET G' /\
      (!x. x IN G' ==> x IN G \/ mat2_neg x IN G) /\
      modular_jq k IN ring_carrier(qexp_function_field_c k G)
      ==> finite_extension
           (subfield_generated (qexp_function_field_c k G)
              (modular_jq k INSERT
               IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k G) I /\
          extension_degree
           (subfield_generated (qexp_function_field_c k G)
              (modular_jq k INSERT
               IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k G) I <=
                CARD (group_cosets modular_group G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_char (k:A ring) = 0` THENL
   [SUBGOAL_THEN `?h:real->A. ring_homomorphism(rational_field,k) h`
    STRIP_ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
      MATCH_MP_TAC PRIME_SUBFIELD_HOMOMORPHISM_EXISTS THEN
      ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR];
      MATCH_MP_TAC QEXP_FIELD_JQ_INDEX_OF_RAT_HOM THEN
      EXISTS_TAC `h:real->A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `p = ring_char (k:A ring)` THEN
  SUBGOAL_THEN `prime p` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(G:mat2->bool) SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `G subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `p:num`; `k:A ring`]
    RAT_LOCALIZED_AT_HOM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FFK_RING_CHAR_RATIONAL_FIELD] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_INT; RING_OF_INT_EQ_0];
    DISCH_THEN(X_CHOOSE_THEN `pr:real->A` (ASSUME_TAC o CONJUNCT1))] THEN
  MP_TAC(ISPECL [`rational_field`; `I:real->real`; `G:mat2->bool`;
                 `G':mat2->bool`]
    FINRANK_ADJOIN_JQ_LBC_QEXP_FIELD_LE_INDEX) THEN
  MP_TAC(ISPECL [`rational_field`; `I:real->real`; `G:mat2->bool`]
    TRANSCENDENTAL_AND_FINITE_ADJOIN_JQ_LBC_QEXP_FIELD) THEN
  MP_TAC(ISPECL
   [`rational_field`; `I:real->real`; `rat_localized_at rational_field p`;
    `k:A ring`; `pr:real->A`; `G:mat2->bool`; `modular_jnum`;
    `poly_var integer_ring one:(1->num)->int`]
   FINRANK_ADJOIN_QEXP_FIELD_LE_OF_VALUATION_SUBRING) THEN
  REWRITE_TAC[GSYM MODULAR_JQ_INT_RATIO] THEN
  ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; RING_HOMOMORPHISM_I;
               LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               FFK_JQ_IN_QEXP_FUNCTION_FIELD_C;
               RAT_LOCALIZED_AT_VALUATION_SUBRING;
               QEXP_FIELD_MODULAR_JQ_TRANSCENDENTAL] THEN
  DISCH_THEN(fun th ->
    DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_TAC THEN MP_TAC th) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `modular_jq rational_field` THEN
    ASM_SIMP_TAC[QEXP_FIELD_MODULAR_JQ_TRANSCENDENTAL; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] LE_TRANS)) THEN
  ASM_REWRITE_TAC[]);;

(* The instances over algebraically closed fields.                           *)

let FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX_OF_ALGCLOSED = prove
 (`!(k:A ring) G G'.
      algebraically_closed_field k /\
      G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
          sl2_t IN G /\
      G' subgroup_of modular_group /\ G SUBSET G' /\
      (!x. x IN G' ==> x IN G \/ mat2_neg x IN G) /\
      modular_jq k IN ring_carrier(qexp_function_field_c k G)
      ==> finite_extension
           (subfield_generated (qexp_function_field_c k G)
              (modular_jq k INSERT
               IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k G) I /\
          extension_degree
           (subfield_generated (qexp_function_field_c k G)
              (modular_jq k INSERT
               IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k G) I <=
                CARD (group_cosets modular_group G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_AND_FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]);;

let EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED = prove
 (`!(k:A ring) G.
      algebraically_closed_field k /\
      G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
          sl2_t IN G
      ==> modular_jq k IN ring_carrier(qexp_function_field_c k G) /\
          transcendental_over (k,qexp_function_field_c k G)
            (laurent_const k) (modular_jq k) /\
          finite_extension
           (subfield_generated (qexp_function_field_c k G)
              (modular_jq k INSERT
               IMAGE (laurent_const k) (ring_carrier k)),
            qexp_function_field_c k G) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(G:mat2->bool) SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `G subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FFK_JQ_IN_QEXP_FUNCTION_FIELD_C;
               QEXP_FIELD_MODULAR_JQ_TRANSCENDENTAL] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `G:mat2->bool`]
    FINITE_AND_FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX) THEN
  ASM_SIMP_TAC[SUBSET_REFL; FFK_JQ_IN_QEXP_FUNCTION_FIELD_C]);;

the_interface := mg_ffk_index_saved_interface;;
