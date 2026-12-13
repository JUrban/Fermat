(* ========================================================================= *)
(* The field of the level M over an algebraically closed field kf of         *)
(* characteristic p not dividing M (5 <= M) as a function field in j:        *)
(*                                                                           *)
(*  - j lies in it and is transcendental over kf, and the field is finite    *)
(*    and separable over kf(j) (X1_FUNCTION_FIELD_C_FUNCTION_FIELD);         *)
(*  - its degree over kf(j) is the index of the group of the x with x or -x  *)
(*    in Gamma_1(M) (FINRANK_ADJOIN_X1_EQ_INDEX_OF_ALGCLOSED);               *)
(*  - its genus is the genus of the field of the level M over an algebraic   *)
(*    closure of the rationals (GENUS_X1_EQ_GENUS_LBC_GAMMA1);               *)
(*  - the genus formula with the three counts of double cosets               *)
(*    (TWO_MUL_GENUS_X1_CHAR_P).                                             *)
(*                                                                           *)
(* The passage from characteristic 0 to kf: the residue field of an          *)
(* algebraic closure of the rationals at a valuation over p is an algebraic  *)
(* closure of the prime field and embeds into kf                             *)
(* (RESIDUE_FIELD_EMBEDS_ALGCLOSED_GEN); degree and genus over the residue   *)
(* field are carried to kf by the coefficient map.                           *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on; the *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_ig_x1ff_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_good_end.ml";;
type_invention_error := false;;
needs "FLT/mg_ram_degree.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_genus.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_defs.ml";;
type_invention_error := false;;
needs "FLT/ecautstab.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_x1base.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ffk_sep.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationtr28.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeqcoeffap.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mf_gamma0counts.ml";;
type_invention_error := false;;
needs "FLT/mg_ig_exactfloor.ml";;
type_invention_error := mg_ig_x1ff_saved_tie;;

let mg_ig_x1ff_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let X1_FUNCTION_FIELD_C_FUNCTION_FIELD = prove
 (`!p (kf:C ring) M.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M)
     ==> let fn = x1_function_field_c kf M in
         modular_jq kf IN ring_carrier fn /\
         transcendental_over (kf,fn) (laurent_const kf) (modular_jq kf) /\
         finite_extension
          (subfield_generated fn
             (modular_jq kf INSERT IMAGE (laurent_const kf)
                                         (ring_carrier kf)),fn) I /\
         separable_extension
          (subfield_generated fn
             (modular_jq kf INSERT IMAGE (laurent_const kf)
                                         (ring_carrier kf)),fn) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[x1_function_field_c] THEN
  MATCH_MP_TAC SEPARABLE_ADJOIN_JQ_QEXP_FIELD_GAMMA1 THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_c]);;

(* ------------------------------------------------------------------------- *)
(* The residue field of an algebraic closure of the rationals at a valuation *)
(* over p is an algebraic closure of the prime field and embeds into every   *)
(* algebraically closed field of characteristic p.                           *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_FIELD_EMBEDS_ALGCLOSED_GEN = prove
 (`!(k:B ring) h (kf:C ring) p.
        prime p /\ algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        algebraically_closed_field kf /\ ring_char kf = p
        ==> ?v m s.
              valuation_lies_over k (v,m) p /\
              algebraically_closed_field
               (quotient_ring (subring_generated k v) m) /\
              ring_char (quotient_ring (subring_generated k v) m) = p /\
              ring_homomorphism
               (quotient_ring (subring_generated k v) m,kf) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD) THEN
  SUBGOAL_THEN `field (k:B ring) /\ field (kf:C ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `p:num`] VALUATION_LIES_OVER_EXISTS)
  THEN ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `v:B->bool`; `m:B->bool`; `p:num`]
   VALUATION_LIES_OVER_RESIDUE_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `k0 = quotient_ring (subring_generated (k:B ring) v) m` THEN
  SUBGOAL_THEN `field (k0:(B->bool) ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:(B->bool) ring`; `kf:C ring`]
    PRIME_SUBFIELD_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:(B->bool)->C`) THEN
  MP_TAC(ISPECL
   [`subfield_generated (k0:(B->bool) ring) {}`;
    `k0:(B->bool) ring`; `kf:C ring`;
    `I:(B->bool)->(B->bool)`; `g:(B->bool)->C`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->C` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`v:B->bool`; `m:B->bool`; `s:(B->bool)->C`] THEN
  ASM_REWRITE_TAC[]);;

let RESIDUE_FIELD_EMBEDS_ALGCLOSED = prove
 (`!(kf:C ring) p.
        prime p /\ algebraically_closed_field kf /\ ring_char kf = p
        ==> ?(k:(real#num) ring) h v m s.
              algebraically_closed_field k /\
              algebraic_extension (rational_field,k) h /\
              valuation_lies_over k (v,m) p /\
              algebraically_closed_field
               (quotient_ring (subring_generated k v) m) /\
              ring_char (quotient_ring (subring_generated k v) m) = p /\
              ring_homomorphism
               (quotient_ring (subring_generated k v) m,kf) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:(real#num) ring`; `h:real->real#num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:(real#num) ring`; `h:real->real#num`; `kf:C ring`;
                 `p:num`] RESIDUE_FIELD_EMBEDS_ALGCLOSED_GEN) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`v:real#num->bool`; `m:real#num->bool`; `s:(real#num->bool)->C`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`k:(real#num) ring`; `h:real->real#num`; `v:real#num->bool`;
    `m:real#num->bool`; `s:(real#num->bool)->C`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Gamma_1(M) with its negatives is the group gammaH M of the classes +-1.   *)
(* ------------------------------------------------------------------------- *)

let GAMMAH_PLUS_MINUS_ONE = prove
 (`!M. ~(M = 0)
       ==> gammaH M {u | ?t. t IN {1} /\
                             ((&u:int == &t) (mod &M) \/
                              (&u:int == -- &t) (mod &M))} =
           {x | x IN congruence_subgroup_1 M \/
            mat2_neg x IN congruence_subgroup_1 M}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_GAMMAH; IN_ELIM_THM; IN_GAMMA1;
              mat2_neg; IN_SING; UNWIND_THM2; INT_DIVIDES_RNEG;
              INT_ARITH `--a * --d - --b * --c:int = a * d - b * c`] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `~(M = 0)`)) THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(POP_ASSUM MP_TAC) THEN
    CONV_TAC INTEGER_RULE;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      EXISTS_TAC `M - 1` THEN
      SUBGOAL_THEN `&(M - 1):int = &M - &1` SUBST1_TAC THENL
       [MATCH_MP_TAC(GSYM INT_OF_NUM_SUB) THEN
        UNDISCH_TAC `~(M = 0)` THEN ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [DISJ2_TAC THEN CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `(--d:int == &1) (mod &M)` THEN
        CONV_TAC INTEGER_RULE]]]);;

(* ------------------------------------------------------------------------- *)
(* The degree of the field of the level M over kf(j) is the index of         *)
(* Gamma_1(M) with its negatives: at most by the bound over every            *)
(* algebraically closed field, at least by the bound over the residue field  *)
(* of a valuation over p, carried to kf by the coefficient map.              *)
(* ------------------------------------------------------------------------- *)

let FINRANK_ADJOIN_X1_EQ_INDEX_OF_ALGCLOSED = prove
 (`!p (kf:C ring) M.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     modular_jq kf IN ring_carrier(x1_function_field_c kf M)
     ==> extension_degree
          (subfield_generated (x1_function_field_c kf M)
             (modular_jq kf INSERT IMAGE (laurent_const kf)
                                         (ring_carrier kf)),
           x1_function_field_c kf M) I =
         CARD
             (group_cosets modular_group
              {x | x IN congruence_subgroup_1 M \/
               mat2_neg x IN congruence_subgroup_1 M})`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp ac ck m0 m5 pm jK" THEN
  USE_THEN "ac" (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)
  THEN
  SUBGOAL_THEN `sl2_t IN congruence_subgroup_1 M` ASSUME_TAC THENL
   [REWRITE_TAC[sl2_t; IN_GAMMA1] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`kf:C ring`; `congruence_subgroup_1 M`;
      `{x | x IN congruence_subgroup_1 M \/
        mat2_neg x IN congruence_subgroup_1 M}`]
     FINRANK_ADJOIN_JQ_QEXP_FIELD_LE_INDEX_OF_ALGCLOSED) THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                    FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
                    GAMMA1_PLUS_MINUS_SUBGROUP;
                    GSYM x1_function_field_c] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1] THEN
      SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:C ring`; `p:num`] RESIDUE_FIELD_EMBEDS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:(real#num) ring`; `h:real->real#num`; `v:real#num->bool`;
    `m:real#num->bool`; `s:(real#num->bool)->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:(real#num) ring`; `h:real->real#num`; `M:num`; `{1}`; `p:num`;
    `v:real#num->bool`; `m:real#num->bool`]
   INDEX_GAMMAH_LE_FINRANK_ADJOIN_JQ_QEXP_FIELD_RESIDUE_FIELD) THEN
  ABBREV_TAC
   `k0 = quotient_ring (subring_generated (k:(real#num) ring) v) m` THEN
  SUBGOAL_THEN `field (k0:(real#num->bool) ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
  ASM_SIMP_TAC[GAMMAH_PLUS_MINUS_ONE; FFK_JQ_IN_QEXP_FUNCTION_FIELD_C;
               GAMMA1_SUBSET_SL2Z] THEN
  REWRITE_TAC[x1_function_field_c] THEN
  MATCH_MP_TAC(ARITH_RULE `b <= c ==> a <= b ==> a <= c`) THEN
  MP_TAC(ISPECL
   [`k0:(real#num->bool) ring`; `kf:C ring`; `s:(real#num->bool)->C`;
    `congruence_subgroup_1 M`; `modular_jq (k0:(real#num->bool) ring)`]
   FINITE_DIMENSIONAL_AND_FINRANK_ADJOIN_LE_OF_EQ_COEFFMAP) THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               QEXP_FIELD_MODULAR_JQ_TRANSCENDENTAL; GAMMA1_SUBSET_SL2Z] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`kf:C ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  USE_THEN "ac" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "m0" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[x1_function_field_c] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The genus of the field of the level M in characteristic p is the genus    *)
(* in characteristic 0: the genus over the residue field of a valuation over *)
(* p, carried to kf by the embedding of the residue field.                   *)
(* ------------------------------------------------------------------------- *)

let GENUS_X1_EQ_GENUS_LBC_GAMMA1 = prove
 (`!p (kf:C ring) (k:B ring) (h:real->B) M.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M) /\
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h
     ==> curve_genus (kf,x1_function_field_c kf M) (laurent_const kf) =
         curve_genus
          (k,laurent_base_change (rational_field,k) h
               (qexp_function_field_c rational_field
                (congruence_subgroup_1 M)))
          (laurent_const k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp ac ck m0 m5 pm kc kh" THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `kf:C ring`; `p:num`]
    RESIDUE_FIELD_EMBEDS_ALGCLOSED_GEN) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`v:B->bool`; `m:B->bool`; `s:(B->bool)->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `{1}`; `p:num`;
    `v:B->bool`; `m:B->bool`]
   GENUS_GAMMAH_RESIDUE_FIELD_EQ_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `k0 = quotient_ring (subring_generated (k:B ring) v) m` THEN
  REWRITE_TAC[x1_function_field_c] THEN
  MATCH_MP_TAC GENUS_QEXP_FIELD_EQ_OF_RINGHOM THEN
  EXISTS_TAC `s:(B->bool)->C` THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  EXISTS_TAC `modular_jq (k0:(B->bool) ring)` THEN
  MP_TAC(ISPECL [`k0:(B->bool) ring`; `M:num`] X1_FIELD_FUNCTION_FIELD) THEN
  ASM_REWRITE_TAC[x1_function_field_c] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The genus formula of the level M in characteristic p.                     *)
(* ------------------------------------------------------------------------- *)

let TWO_MUL_GENUS_X1_CHAR_P = prove
 (`!p (kf:C ring) M.
     prime p /\ algebraically_closed_field kf /\ ring_char kf = p /\
     ~(M = 0) /\ 5 <= M /\ ~(p divides M)
     ==> 2 * curve_genus (kf,x1_function_field_c kf M) (laurent_const kf) +
         CARD {group_setmul modular_group
                 (right_coset modular_group (congruence_subgroup_1 M) x)
                 {group_zpow modular_group
                  (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN (:int)} |
               x IN group_carrier modular_group} +
         CARD {group_setmul modular_group
                 (right_coset modular_group (congruence_subgroup_1 M) x)
                 {group_zpow modular_group sl2_s n | n IN (:int)} |
               x IN group_carrier modular_group} +
         CARD {group_setmul modular_group
                 (right_coset modular_group (congruence_subgroup_1 M) x)
                 {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                  y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
               x IN group_carrier modular_group} =
         CARD
             (group_cosets modular_group
              {x | x IN congruence_subgroup_1 M \/
               mat2_neg x IN congruence_subgroup_1 M}) + 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `rational_field` ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k:(real#num) ring`; `h:real->real#num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `kf:C ring`; `k:(real#num) ring`;
                 `h:real->real#num`; `M:num`]
    GENUS_X1_EQ_GENUS_LBC_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:(real#num) ring`; `h:real->real#num`; `M:num`]
    TWELVE_MUL_GENUS_LBC_GAMMA1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `M:num`
INDEX_GAMMA1_SUP_ZPOWERS_NEG_ONE_EQ_THREE_MUL_NATCARD_DOUBLECOSET_AND_EQ_TWO_MUL
  ) THEN
  ASM_REWRITE_TAC[GAMMA1_PLUS_MINUS_GENERATED] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING; SL2Z_GROUP;
           MAT2_ST_IN_SL2Z; MAT2_S_IN_SL2Z] THEN
  ARITH_TAC);;

the_interface := mg_ig_x1ff_saved_interface;;
type_invention_error := mg_ig_x1ff_saved_tie;;
