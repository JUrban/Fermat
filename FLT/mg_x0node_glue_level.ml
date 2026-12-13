(* ========================================================================= *)
(* The first prolongation of a prolongation tuple at the level N.            *)
(*                                                                           *)
(* A prolongation tuple at the level N q has two regular prolongations       *)
(* (w1,r1), (w2,r2) of the valuation subring v of k0 to the function field   *)
(* of level N q over k0, and the map iota of the residue field into          *)
(* x0_function_field k N. The functions of level N form a subfield of those  *)
(* of level N q (MODULAR_FUNCTION_FIELD_BAR_LEVEL_EXTENSION), and            *)
(*   X0NQ_TUPLE_FST_RESTRICT_LEVEL                                           *)
(* says: the functions of level N that lie in w1, with the residue map       *)
(* iota o r1, are a regular prolongation of v to the function field of       *)
(* level N with residue field x0_function_field k N; a function of level N   *)
(* with coefficients in v lies in it and its residue is its coefficientwise  *)
(* reduction. This is the form in which the theorem                          *)
(* MODULAR_FIBREMODEL_PROLONGATION_RESIDUE_EQ_PIFIN of the fibre models      *)
(* takes a prolongation. The residues fill x0_function_field k N because     *)
(* they form a subfield that holds the constants, j and j(q^N)               *)
(* (REGULAR_PROLONGATION_SUBFIELD_GENERATED).                                *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_glue_level_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_base3.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0node_base2.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_prolong_restrict.ml";;
type_invention_error := true;;

let mg_x0node_glue_level_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The levels n and n m over a field l                                       *)
(* ------------------------------------------------------------------------- *)

(* The function field of level n over l is a subfield of the function field  *)
(* of level n m (the first degeneracy map is the inclusion).                 *)
let MODULAR_FUNCTION_FIELD_BAR_LEVEL_EXTENSION = prove
 (`!(l:B ring) (h:real->B) n m.
     field l /\ ring_homomorphism(rational_field,l) h
     ==> field_extension
          (modular_function_field_bar l h n,
           modular_function_field_bar l h (n * m)) I`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_function_field_bar] THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD] THEN
  REWRITE_TAC[x0_function_field_full; field_extension; ring_monomorphism;
              ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED; I_THM;
              IMAGE_I] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  MATCH_MP_TAC(SET_RULE
   `(b:D->bool) SUBSET c ==> a UNION b SUBSET a UNION c`) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[DIVIDES_RMUL]);;

(* The assumption with the label lab at the variables of its own names, its  *)
(* antecedent discharged by rewriting with the assumptions and ths.          *)
let mg_x0node_glue_level_inst lab ths =
  USE_THEN lab (fun th -> MP_TAC(SPEC_ALL th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC ths; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The restriction of the first prolongation to the level N                  *)
(* ------------------------------------------------------------------------- *)

(* The functions of level N in w1 with the residue map iota o r1: a regular  *)
(* prolongation of v to the function field of level N with residue field     *)
(* x0_function_field k N; on the functions of level N with coefficients in   *)
(* v the residue is the coefficientwise reduction. The residues fill the     *)
(* residue field: they hold laurent_const k b for b in k (b = red a, the     *)
(* residue of the constant a), modular_jq k and its q^N-expansion (the       *)
(* reductions of the same series over k0, whose coefficients are integers).  *)
let X0NQ_TUPLE_FST_RESTRICT_LEVEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ field k /\
     field kr /\ ~(N = 0) /\ ~(q = 0) /\ valuation_subring k0 v /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\ IMAGE red v = ring_carrier k /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2))
     ==> regular_prolongation
           (k0,modular_function_field_bar k0 hq N) (laurent_const k0) v
           (x0_function_field k N,laurent_const k o red)
           ({y | y IN ring_carrier(modular_function_field_bar k0 hq N) /\
                 y IN w1},iota o r1) /\
         (!y. y IN ring_carrier(modular_function_field_bar k0 hq N) /\
              (!i. laurent_coeff k0 i y IN v)
              ==> y IN {y | y IN ring_carrier
                                  (modular_function_field_bar k0 hq N) /\
                            y IN w1} /\
                  (iota o r1) y = laurent_coeffmap (k0,k) red y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:B. a IN v ==> a IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier k ==> ?a:B. a IN v /\ (red:B->A) a = b`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `IMAGE (red:B->A) v = ring_carrier k`) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL X0NQ_TUPLE_REGULAR_PROLONGATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!y. y IN laurent_integral_coeffs k0 v /\
        y IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))
        ==> y IN w1 /\
            (iota o
             (r1:(((1->num)->B)#((1->num)->B)->bool)->
                 (((1->num)->C)#((1->num)->C)->bool))) y =
            laurent_coeffmap (k0,k) (red:B->A) y`
  (LABEL_TAC "ir") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL X0NQ_TUPLE_INTEGRAL_RESIDUE) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    MODULAR_FUNCTION_FIELD_BAR_LEVEL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)
        ==> y IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            y IN ring_carrier(laurent_field k0)`
  (LABEL_TAC "inc") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism;
                    RING_HOMOMORPHISM_IN_CARRIER; I_THM];
      UNDISCH_TAC
       `y IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)` THEN
      REWRITE_TAC[modular_function_field_bar] THEN
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE;
                   FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[x0_function_field_full] THEN
      SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:B. c IN ring_carrier k0
          ==> laurent_const k0 c IN
              ring_carrier(modular_function_field_bar k0 (hq:real->B) N)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_ASSUM(fun rp -> MP_TAC(MATCH_MP REGULAR_PROLONGATION_MUL_FACTS
    (CONJ (ASSUME `valuation_subring (k0:B ring) v`) rp))) THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(LABEL_TAC "hc" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `modular_jq (k0:B ring) IN
    ring_carrier(modular_function_field_bar k0 (hq:real->B) N) /\
    laurent_qexpand k0 N (modular_jq k0) IN
    ring_carrier(modular_function_field_bar k0 hq N)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_JNBAR_IN_BASE_CHANGE) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_JBAR_IN_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[MODULAR_JBAR; MODULAR_JNBAR;
                    GSYM modular_function_field_bar] THEN
    ASM_SIMP_TAC[LAURENT_COEFFEMB_QEXPAND; MODULAR_JQ; FIELD_RATIONAL_FIELD;
                 MODULAR_JQ_COEFFEMB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k0:B ring) IN laurent_integral_coeffs k0 v /\
    laurent_qexpand k0 N (modular_jq k0) IN laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_INT; IN_SUBRING_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REGULAR_PROLONGATION_SUBFIELD_GENERATED THEN
    MAP_EVERY EXISTS_TAC
     [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `IMAGE (laurent_const k) (ring_carrier k) UNION
       {modular_jq (k:A ring), laurent_qexpand k N (modular_jq k)}`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[x0_function_field; FIELD_SUBFIELD_GENERATED;
                   LAURENT_FIELD];
      REWRITE_TAC[x0_function_field; SUBFIELD_GENERATED_IDEMPOT];
      REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
        UNDISCH_TAC
         `!b:A. b IN ring_carrier k ==> ?a:B. a IN v /\ (red:B->A) a = b` THEN
        DISCH_THEN(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `laurent_const k0 (a:B)` THEN ASM_SIMP_TAC[o_THM];
        EXISTS_TAC `modular_jq (k0:B ring)` THEN
        USE_THEN "ir" (MP_TAC o SPEC `modular_jq (k0:B ring)`) THEN
        (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC MODULAR_JQ_COEFFMAP_INTEGRAL THEN
        EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `laurent_qexpand k0 N (modular_jq (k0:B ring))` THEN
        USE_THEN "ir" (MP_TAC o
          SPEC `laurent_qexpand k0 N (modular_jq (k0:B ring))`) THEN
        (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL THEN
        EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]]];
    GEN_TAC THEN STRIP_TAC THEN
    mg_x0node_glue_level_inst "inc" [] THEN STRIP_TAC THEN
    mg_x0node_glue_level_inst "ir" [LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; o_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_glue_level_saved_interface;;
type_invention_error := mg_x0node_glue_level_saved_tie;;
