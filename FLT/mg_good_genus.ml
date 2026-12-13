(* ========================================================================= *)
(* The genus of the q-expansion function field of Gamma_H(M) in              *)
(* characteristic l not dividing M against the genus over the algebraic      *)
(* closure of Q.                                                             *)
(*                                                                           *)
(* The genus does not grow under reduction (GENUS_QEXP_FIELD_RESIDUE_FIELD_  *)
(* LE_OF_FINRANK_LE, GENUS_GAMMAH_RESIDUE_FIELD_LE): reduction of the        *)
(* coefficients at a valuation ring v over l is a regular prolongation of v  *)
(* whose residue degree over j is the full degree, and the genus of the      *)
(* residue field of such a prolongation is at most the genus                 *)
(* (REGULAR_PROLONGATION_GENUS_LE, FLT/curveprolonggenus1.ml).               *)
(* The genus in characteristic l is the same over every algebraically        *)
(* closed field (GENUS_QEXP_FIELD_EQ_OF_CHAR_EQ: all receive the algebraic   *)
(* closure of Z/l).                                                          *)
(*                                                                           *)
(* The opposite inequality, genus over Q-bar <= genus in characteristic l    *)
(* (this file does not prove it: the count of the places over j = 0, 1728    *)
(* and infinity against Riemann-Hurwitz), is an ANTECEDENT of the last       *)
(* three theorems: with it the genera are equal                              *)
(* (GENUS_XH_FUNCTION_FIELD_C_EQ_OF_GENUS_BAR_LE,                            *)
(* GENUS_GAMMAH_RESIDUE_FIELD_EQ_OF_GENUS_BAR_LE) and the reduction inputs   *)
(* hold for Gamma_H(M) at every valuation ring over l                        *)
(* (EXISTS_TRANSCENDENTAL_AND_REDUCTION_INPUTS_OF_GENUS_BAR_LE).             *)
(* ========================================================================= *)

let mg_good_genus_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_good_inputs.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/valuation_dim.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
needs "Elliptic/ecfrob.ml";;
needs "Elliptic/supersing.ml";;
needs "Elliptic/velu.ml";;
needs "Elliptic/veluiso.ml";;
needs "Elliptic/kohel.ml";;
needs "Elliptic/ecdual.ml";;
needs "Elliptic/tatemod.ml";;
needs "Elliptic/frobtate.ml";;
needs "Elliptic/ecgalrep.ml";;
needs "Elliptic/diophantine.ml";;
needs "Elliptic/nfdioph.ml";;
needs "Elliptic/nfheight.ml";;
needs "Elliptic/descent2.ml";;
needs "Elliptic/mordellweil.ml";;
needs "Elliptic/nfmw.ml";;
needs "Elliptic/nfcanheight.ml";;
needs "Elliptic/mordell3.ml";;
needs "Elliptic/sylvester.ml";;
needs "Elliptic/kodaira.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Elliptic/nfredgen.ml";;
needs "Elliptic/ecgalfrob.ml";;
needs "Elliptic/ectaterep.ml";;
needs "Elliptic/nftate.ml";;
needs "Elliptic/nftamagawa.ml";;
needs "Elliptic/nfminimal.ml";;
needs "Elliptic/tate.ml";;
needs "Elliptic/ecgalq.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_red.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_laurentfamily.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ffk_finrank.ml";;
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
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/mg_ffk_index.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/dsgalimage.ml";;
needs "FLT/qbarclosure.ml";;
needs "FLT/curveprolonggenus1.ml";;
type_invention_error := true;;

let mg_good_genus_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The genus does not grow under reduction: if the degree of the field of G  *)
(* over k(j) is at most the degree over the residue field, the genus over    *)
(* the residue field is at most the genus over k (the reduction of           *)
(* coefficients is a regular prolongation of full residue degree; the        *)
(* residue curve over the image of the residue map has the genus it has      *)
(* over the residue field).                                                  *)
(* ------------------------------------------------------------------------- *)

let GENUS_QEXP_FIELD_RESIDUE_FIELD_LE_OF_FINRANK_LE = prove
 (`!(k:B ring) (h:real->B) v m G.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
     G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
         sl2_t IN G /\
     extension_degree
      (subfield_generated (qexp_function_field_c k G)
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       qexp_function_field_c k G) I <=
     extension_degree
      (subfield_generated
         (qexp_function_field_c (quotient_ring (subring_generated k v) m) G)
         (modular_jq (quotient_ring (subring_generated k v) m) INSERT
          IMAGE (laurent_const (quotient_ring (subring_generated k v) m))
                (ring_carrier (quotient_ring (subring_generated k v) m))),
       qexp_function_field_c (quotient_ring (subring_generated k v) m) G)
      I
     ==> curve_genus
          (quotient_ring (subring_generated k v) m,
           qexp_function_field_c (quotient_ring (subring_generated k v) m) G)
          (laurent_const (quotient_ring (subring_generated k v) m)) <=
         curve_genus (k,qexp_function_field_c k G) (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `G SUBSET group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `G subgroup_of modular_group` THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated (k:B ring) v,
      quotient_ring (subring_generated k v) m)
     (ring_coset (subring_generated k v) m)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated (k:B ring) v) m` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD o
    check (fun th -> concl th =
      `algebraically_closed_field (kb:(B->bool) ring)`)) THEN
  SUBGOAL_THEN
   `field_extension (k:B ring,qexp_function_field_c k G) (laurent_const k) /\
    field_extension (kb:(B->bool) ring,qexp_function_field_c kb G)
                    (laurent_const kb)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FIELD_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field(qexp_function_field_c (kb:(B->bool) ring) G)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    TRANSCENDENTAL_AND_FINITE_ADJOIN_JQ_LBC_QEXP_FIELD) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               FFK_JQ_IN_QEXP_FUNCTION_FIELD_C] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `G:mat2->bool`]
   EXISTS_TRANSCENDENTAL_FINITE_DIM_QEXP_FUNCTION_FIELD_C_RESIDUE_FIELD) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SL2Z_COSET_REPS_OF_FINITE_COSETS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)))) THEN
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated (qexp_function_field_c (k:B ring) G)
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
      qexp_function_field_c k G) I =
    extension_degree
     (subfield_generated (qexp_function_field_c (kb:(B->bool) ring) G)
        (modular_jq kb INSERT IMAGE (laurent_const kb) (ring_carrier kb)),
      qexp_function_field_c kb G) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `modular_jq (k:B ring)`) THEN
    ASM_SIMP_TAC[FFK_JQ_IN_QEXP_FUNCTION_FIELD_C];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `v:B->bool`; `m:B->bool`;
    `qexp_function_field_c (kb:(B->bool) ring) G`;
    `laurent_const (kb:(B->bool) ring)`]
   VALUATION_SUBRING_QUOTIENT_COMPOSE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  ABBREV_TAC
   `s = laurent_const (kb:(B->bool) ring) o
        ring_coset (subring_generated (k:B ring) v) m` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`kb:(B->bool) ring`; `qexp_function_field_c (kb:(B->bool) ring) G`;
    `laurent_const (kb:(B->bool) ring)`] CURVE_CONSTANT_FIELD_RANGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ks = subfield_generated (qexp_function_field_c (kb:(B->bool) ring) G)
           (IMAGE (laurent_const kb) (ring_carrier kb))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `transcendental_over
     (ks,qexp_function_field_c (kb:(B->bool) ring) G) I (modular_jq kb)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_const (kb:(B->bool) ring)`; `kb:(B->bool) ring`;
      `qexp_function_field_c (kb:(B->bool) ring) G`;
      `modular_jq (kb:(B->bool) ring)`] TRANSCENDENTAL_OVER_RANGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_over (k:B ring,qexp_function_field_c k G) (laurent_const k) /\
    curve_over (kb:(B->bool) ring,qexp_function_field_c kb G)
               (laurent_const kb) /\
    curve_over (ks,qexp_function_field_c (kb:(B->bool) ring) G) I`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THENL
     [EXISTS_TAC `modular_jq (k:B ring)`;
      EXISTS_TAC `modular_jq (kb:(B->bool) ring)`;
      EXISTS_TAC `modular_jq (kb:(B->bool) ring)`] THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT; IMAGE_I] THEN
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT THEN
    MP_TAC(ISPECL
     [`kb:(B->bool) ring`;
      `ks:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)ring`;
      `laurent_const (kb:(B->bool) ring)`]
     ALGEBRAICALLY_CLOSED_FIELD_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w. curve_place (k:B ring,qexp_function_field_c k G) (laurent_const k) w
         ==> ~(curve_place_degree (k,qexp_function_field_c k G)
                                  (laurent_const k) w = 0)) /\
    (!w. curve_place (kb:(B->bool) ring,qexp_function_field_c kb G)
                     (laurent_const kb) w
         ==> ~(curve_place_degree (kb,qexp_function_field_c kb G)
                                  (laurent_const kb) w = 0))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_over (kb:(B->bool) ring,qexp_function_field_c kb G)
                 (laurent_const kb)` THEN
    UNDISCH_TAC
     `curve_over (k:B ring,qexp_function_field_c k G) (laurent_const k)` THEN
    SIMP_TAC[curve_over];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `G:mat2->bool`]
   EXISTS_REGULAR_PROLONGATION_LBC_QEXP_FIELD) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
   (X_CHOOSE_THEN
     `r:(((1->num)->B)#((1->num)->B)->bool)->
        ((1->num)->(B->bool))#((1->num)->(B->bool))->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (LABEL_TAC "red"))))) THEN
  SUBGOAL_THEN
   `modular_jq (k:B ring) IN w /\
    r (modular_jq k) = modular_jq (kb:(B->bool) ring)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "red" (MP_TAC o SPEC `modular_jq (k:B ring)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FFK_JQ_IN_QEXP_FUNCTION_FIELD_C; MODULAR_JQ] THEN
      GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_INT; IN_SUBRING_0];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULAR_JQ_COEFFMAP_INTEGRAL THEN
      EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`; `v:B->bool`;
    `qexp_function_field_c (kb:(B->bool) ring) G`;
    `s:B->((1->num)->(B->bool))#((1->num)->(B->bool))->bool`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r:(((1->num)->B)#((1->num)->B)->bool)->
       ((1->num)->(B->bool))#((1->num)->(B->bool))->bool`;
    `modular_jq (k:B ring)`]
   REGULAR_PROLONGATION_GENUS_LE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An algebraically closed field algebraic over Q has a valuation ring over  *)
(* every prime l, and its residue field has characteristic l.                *)
(* ------------------------------------------------------------------------- *)

let VALUATION_LIES_OVER_EXISTS_ALGEBRAIC_RATIONAL = prove
 (`!(k:B ring) (h:real->B) l.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ prime l
        ==> ?v m. valuation_lies_over k (v,m) l`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] RATIONAL_FIELD_HOMOMORPHISM_IMAGE)
    THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_extension (subfield_generated (k:B ring) {},k) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_extension;
                    FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real->B`; `rational_field`; `k:B ring`; `x:B`]
      ALGEBRAIC_OVER_RANGE) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES;
                    SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k) (h:real->B)` THEN
    REWRITE_TAC[algebraic_extension] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `l:num`]
    QBAR_VALUATION_LIES_OVER_FROBENIUS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(REWRITE_RULE[qbar_setting]
     (ISPEC `k:B ring` QBAR_SETTING_ALGEBRAIC)) THEN
    ASM_REWRITE_TAC[];
    SMT_TAC[]]);;

let VALUATION_LIES_OVER_QUOTIENT_RING_CHAR = prove
 (`!(k:B ring) v m l.
        valuation_lies_over k (v,m) l /\ prime l
        ==> ring_char (quotient_ring (subring_generated k v) m) = l`,
  REWRITE_TAC[valuation_lies_over] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated (k:B ring) v) m)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:B ring) v) m`; `l:num`]
   RING_CHAR_DIVIDES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:B ring) v`;
    `quotient_ring (subring_generated (k:B ring) v) m`;
    `ring_coset (subring_generated (k:B ring) v) m`]
   RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
               CARRIER_SUBRING_GENERATED_SUBRING; IN_SUBRING_NUM] THEN
  ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The genus of the q-expansion function field of G over an algebraically    *)
(* closed field of characteristic l depends on l only: both fields receive   *)
(* the algebraic closure of Z/l.                                             *)
(* ------------------------------------------------------------------------- *)

let GENUS_QEXP_FIELD_EQ_OF_CHAR_EQ = prove
 (`!(k1:A ring) (k2:B ring) l G.
      prime l /\ algebraically_closed_field k1 /\ ring_char k1 = l /\
      algebraically_closed_field k2 /\ ring_char k2 = l /\
      G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
          sl2_t IN G
      ==> curve_genus (k1,qexp_function_field_c k1 G) (laurent_const k1) =
          curve_genus (k2,qexp_function_field_c k2 G) (laurent_const k2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `integer_mod_ring l` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; algebraic_closure] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(int#num)ring`
   (X_CHOOSE_THEN `j:int->int#num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring l`; `c:(int#num)ring`; `k1:A ring`;
    `j:int->int#num`; `ring_of_int (k1:A ring)`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring l`; `c:(int#num)ring`; `k2:B ring`;
    `j:int->int#num`; `ring_of_int (k2:B ring)`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                  DIVIDES_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:int#num->B` (ASSUME_TAC o CONJUNCT1)) THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:int#num->A` (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`c:(int#num)ring`; `G:mat2->bool`]
    EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`c:(int#num)ring`; `k1:A ring`; `f1:int#num->A`; `G:mat2->bool`]
   GENUS_QEXP_FIELD_EQ_OF_RINGHOM) THEN
  MP_TAC(ISPECL
   [`c:(int#num)ring`; `k2:B ring`; `f2:int#num->B`; `G:mat2->bool`]
   GENUS_QEXP_FIELD_EQ_OF_RINGHOM) THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [EXISTS_TAC `modular_jq (c:(int#num)ring)` THEN ASM_REWRITE_TAC[];
     DISCH_THEN SUBST1_TAC]) THEN
  (ANTS_TAC THENL
    [EXISTS_TAC `modular_jq (c:(int#num)ring)` THEN ASM_REWRITE_TAC[];
     DISCH_THEN SUBST1_TAC]) THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* For Gamma_H(M) and l not dividing M: the genus over the residue field of  *)
(* a valuation ring over l is at most the genus over the algebraic closure   *)
(* of Q.                                                                     *)
(* ------------------------------------------------------------------------- *)

let GENUS_GAMMAH_RESIDUE_FIELD_LE = prove
 (`!(k:B ring) (h:real->B) M (H:num->bool) l v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M H /\
     prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l
     ==> curve_genus
          (quotient_ring (subring_generated k v) m,
           qexp_function_field_c (quotient_ring (subring_generated k v) m)
             (gammaH M H))
          (laurent_const (quotient_ring (subring_generated k v) m)) <=
         curve_genus
          (k,laurent_base_change (rational_field,k) h
               (qexp_function_field_c rational_field (gammaH M H)))
          (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring (k:B ring) v /\
    maximal_ideal (subring_generated k v) m`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[valuation_lies_over]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring (subring_generated k v) m:(B->bool)ring)`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gammaH M (H:num->bool) subgroup_of modular_group /\
    FINITE(group_cosets modular_group (gammaH M H)) /\ sl2_t IN gammaH M H /\
    gammaH M H SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP; GAMMAH_SUBSET_SL2Z] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GAMMAH_SL2Z_ARITHMETIC];
      MATCH_MP_TAC MAT2_T_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC GENUS_QEXP_FIELD_RESIDUE_FIELD_LE_OF_FINRANK_LE THEN
  EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `H:num->bool`; `l:num`; `v:B->bool`;
    `m:B->bool`] FINRANK_GAMMAH_LE_FINRANK_GAMMAH_RESIDUE_FIELD_OF_NOT_DVD)
      THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               FFK_JQ_IN_QEXP_FUNCTION_FIELD_C]);;

(* ------------------------------------------------------------------------- *)
(* The genus in characteristic l is the genus over the algebraic closure of  *)
(* Q, GIVEN the inequality "genus over Q-bar <= genus in characteristic l"   *)
(* (the Riemann-Hurwitz count of the places over j = 0, 1728, infinity) as   *)
(* an antecedent: the other inequality is the one above, and the genus in    *)
(* characteristic l does not depend on the algebraically closed field.       *)
(* ------------------------------------------------------------------------- *)

let GENUS_XH_FUNCTION_FIELD_C_EQ_OF_GENUS_BAR_LE = prove
 (`!(kq:B ring) (h:real->B) M (H:int->bool) l (k:A ring).
       algebraically_closed_field kq /\
       algebraic_extension (rational_field,kq) h /\
       ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
       prime l /\ ~(l divides M) /\
       algebraically_closed_field k /\ ring_char k = l /\
       curve_genus
        (kq,laurent_base_change (rational_field,kq) h
              (xh_function_field M H))
        (laurent_const kq) <=
       curve_genus (k,xh_function_field_c k M H) (laurent_const k)
       ==> curve_genus (k,xh_function_field_c k M H) (laurent_const k) =
           curve_genus
            (kq,laurent_base_change (rational_field,kq) h
                  (xh_function_field M H))
            (laurent_const kq)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`kq:B ring`; `h:real->B`; `l:num`]
    VALUATION_LIES_OVER_EXISTS_ALGEBRAIC_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->bool`
   (X_CHOOSE_THEN `m:B->bool` ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`kq:B ring`; `v:B->bool`; `m:B->bool`; `l:num`]
    VALUATION_LIES_OVER_QUOTIENT_RING_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `algebraically_closed_field (quotient_ring (subring_generated
    (kq:B ring) v) m)` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED THEN
    ASM_SMT_TAC[valuation_lies_over];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gammaH M {n | &n IN (H:int->bool)} subgroup_of modular_group /\
    FINITE(group_cosets modular_group (gammaH M {n | &n IN H})) /\
    sl2_t IN gammaH M {n | &n IN H}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GAMMAH_SL2Z_ARITHMETIC];
      MATCH_MP_TAC MAT2_T_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kq:B ring`; `h:real->B`; `M:num`; `{n | &n IN (H:int->bool)}`; `l:num`;
    `v:B->bool`; `m:B->bool`] GENUS_GAMMAH_RESIDUE_FIELD_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (kq:B ring) v) m`; `k:A ring`; `l:num`;
     `gammaH M {n | &n IN (H:int->bool)}`]
   GENUS_QEXP_FIELD_EQ_OF_CHAR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GSYM LE_ANTISYM]);;

(* ------------------------------------------------------------------------- *)
(* The same at the residue field of a valuation ring over l, and the         *)
(* reduction inputs for Gamma_H(M) at l, from the same antecedent at the     *)
(* residue field.                                                            *)
(* ------------------------------------------------------------------------- *)

let GENUS_GAMMAH_RESIDUE_FIELD_EQ_OF_GENUS_BAR_LE = prove
 (`!(k:B ring) (h:real->B) M (H:num->bool) l v m.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M H /\
     prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l /\
     curve_genus
      (k,laurent_base_change (rational_field,k) h
           (qexp_function_field_c rational_field (gammaH M H)))
      (laurent_const k) <=
     curve_genus
      (quotient_ring (subring_generated k v) m,
       qexp_function_field_c (quotient_ring (subring_generated k v) m) (gammaH
         M H))
      (laurent_const (quotient_ring (subring_generated k v) m))
     ==> curve_genus
          (quotient_ring (subring_generated k v) m,
           qexp_function_field_c (quotient_ring (subring_generated k v) m)
             (gammaH M H))
          (laurent_const (quotient_ring (subring_generated k v) m)) =
         curve_genus
          (k,laurent_base_change (rational_field,k) h
               (qexp_function_field_c rational_field (gammaH M H)))
          (laurent_const k)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM LE_ANTISYM] THEN
  MATCH_MP_TAC GENUS_GAMMAH_RESIDUE_FIELD_LE THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]);;

let EXISTS_TRANSCENDENTAL_AND_REDUCTION_INPUTS_OF_GENUS_BAR_LE =
 prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l v m.
       algebraically_closed_field k /\
       algebraic_extension (rational_field,k) h /\
       ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
       prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l /\
       curve_genus
        (k,laurent_base_change (rational_field,k) h (xh_function_field M H))
        (laurent_const k) <=
       curve_genus
        (quotient_ring (subring_generated k v) m,xh_function_field_c
          (quotient_ring (subring_generated k v) m) M H)
        (laurent_const (quotient_ring (subring_generated k v) m))
       ==> (?x. transcendental_over
                 (quotient_ring (subring_generated k v) m,xh_function_field_c
                   (quotient_ring (subring_generated k v) m) M H)
                 (laurent_const (quotient_ring (subring_generated k v) m)) x /\
                finite_extension
                 (subfield_generated (xh_function_field_c (quotient_ring
                   (subring_generated k v) m) M H)
                    (x INSERT
                     IMAGE (laurent_const (quotient_ring (subring_generated k
                       v) m)) (ring_carrier (quotient_ring (subring_generated
                       k v) m))),
                  xh_function_field_c (quotient_ring (subring_generated k v)
                    m) M H) I) /\
           reduction_inputs_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring (k:B ring) v /\
    maximal_ideal (subring_generated k v) m`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_lies_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gammaH M {n | &n IN (H:int->bool)} subgroup_of modular_group /\
    FINITE(group_cosets modular_group (gammaH M {n | &n IN H})) /\
    sl2_t IN gammaH M {n | &n IN H} /\
    gammaH M {n | &n IN H} SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GAMMAH_SUBGROUP; GAMMAH_SUBSET_SL2Z] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[GAMMAH_SL2Z_ARITHMETIC];
      MATCH_MP_TAC MAT2_T_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
    `gammaH M {n | &n IN (H:int->bool)}`]
   EXISTS_TRANSCENDENTAL_FINITE_DIM_QEXP_FUNCTION_FIELD_C_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SL2Z_COSET_REPS_OF_FINITE_COSETS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)))) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `modular_jq (quotient_ring (subring_generated k v)
     m:(B->bool)ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REDUCTION_INPUTS_QEXP_MOD_L_OF_FINRANK_LE_OF_GENUS_EQ THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINRANK_GAMMAH_LE_FINRANK_GAMMAH_RESIDUE_FIELD_OF_NOT_DVD THEN
    EXISTS_TAC `l:num` THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 FFK_JQ_IN_QEXP_FUNCTION_FIELD_C];
    MATCH_MP_TAC GENUS_GAMMAH_RESIDUE_FIELD_EQ_OF_GENUS_BAR_LE THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_good_genus_saved_interface;;
type_invention_error := mg_good_genus_saved_tie;;
