(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the two prolongations  *)
(* of a prolongation tuple as regular prolongations with the residue field   *)
(* x0_function_field k N, the two reductions of a place of level N q, the    *)
(* places of the residue curve over the image of the constants, and two      *)
(* facts on annuli. Facts with no hypothesis on the model beyond the typing  *)
(* of its parts.                                                             *)
(*                                                                           *)
(* An annulus over an algebraically closed field whose valuation ring is the *)
(* unit ball of an absolute value has two places with values of its          *)
(* parameter of different absolute value (CURVE_ANNULUS_TWO_VALUES). A       *)
(* regular prolongation is transported along an isomorphism of its residue   *)
(* field (REGULAR_PROLONGATION_RESIDUE_ISOMORPHISM); the reduction of the    *)
(* coefficients maps x0_function_field kr N onto x0_function_field k N       *)
(* (X0_FUNCTION_FIELD_COEFFMAP_SURJECTIVE); the map iota of a tuple is an    *)
(* isomorphism onto x0_function_field k N (X0NQ_TUPLE_IOTA_SURJECTIVE), so   *)
(* (w1,iota o r1) and (w2,iota o r2) are regular prolongations with the      *)
(* residue field (x0_function_field k N,laurent_const k o red)               *)
(* (X0NQ_TUPLE_REGULAR_PROLONGATION); the first and the second reduction of  *)
(* a place of level N q are places of x0_function_field k N                  *)
(* (X0NQ_REDUCE_FST_PLACE, X0NQ_REDUCE_SND_PLACE); the modulus vpi^(ew eK)   *)
(* of the annuli at a node has the absolute value of q^ew                    *)
(* (X0NQ_NODE_MODULUS_ABS); the places of x0_function_field k N over the     *)
(* image of the constants are its places over k                              *)
(* (X0NQ_RESIDUE_CURVE_PLACES).                                              *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_base3_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_base.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigensum.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigendesc.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_qcoeffwidth.ml";;
type_invention_error := false;;
needs "FLT/mf_sigmatransport.ml";;
type_invention_error := false;;
needs "FLT/mf_zcyclo.ml";;
type_invention_error := false;;
needs "FLT/mf_ellcurve.ml";;
type_invention_error := false;;
needs "FLT/mf_ecgroup.ml";;
type_invention_error := false;;
needs "FLT/mf_ecclass.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_fricke.ml";;
type_invention_error := false;;
needs "FLT/mf_wpqexp.ml";;
type_invention_error := false;;
needs "FLT/mf_levelnstruct.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorsqn.ml";;
type_invention_error := false;;
needs "FLT/mf_heckemodp.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgred.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgeigen.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeintegral.ml";;
type_invention_error := false;;
needs "FLT/mf_wptorspkg.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeint.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclorational.ml";;
type_invention_error := false;;
needs "FLT/mf_esinj.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_jqintegral.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqfield.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
type_invention_error := false;;
needs "FLT/mf_deltadiag.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_basechangefix.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sharpmonic.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfield.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesfull.ml";;
type_invention_error := true;;

let mg_x0node_base3_saved_interface = !the_interface;;
prioritize_num();;
(* ------------------------------------------------------------------------- *)
(* Two values of the parameter of an annulus                                 *)
(* ------------------------------------------------------------------------- *)

(* An annulus over an algebraically closed field whose valuation ring is the *)
(* unit ball of an absolute value has two places at which its parameter      *)
(* takes values of different absolute value: the values d and d^2 for a cube *)
(* root d of the modulus q. (The annuli of a covering are not thin.)         *)
let CURVE_ANNULUS_TWO_VALUES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v dom t q abv.
     field k /\ algebraically_closed_field k /\ valuation_subring k v /\
     absolute_value k abv /\
     (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
     curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k)
     ==> ?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                 ~(abv(curve_eval (k,l) h Q1 t) =
                   abv(curve_eval (k,l) h Q2 t))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk ac vs av ball ann q0" THEN
  USE_THEN "ann" (MP_TAC o GEN_REWRITE_RULE I [curve_annulus]) THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT1(funpow 5 CONJUNCT2 th)) THEN
    MP_TAC(CONJUNCT1(funpow 3 CONJUNCT2 th)) THEN
    MP_TAC(CONJUNCT1(funpow 2 CONJUNCT2 th))) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "qv; qi; ex" THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` (LABEL_TAC "vc") THENL
   [USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SIMP_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier k` (LABEL_TAC "qk") THENL
   [USE_THEN "vc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` (LABEL_TAC "nt") THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A. c IN ring_carrier k /\ &0 < abv c /\ abv c < &1
          ==> c IN v /\ ~(ring_inv k c IN v) /\ ~(c = ring_0 k)`
  (LABEL_TAC "open") THENL
   [X_GEN_TAC `c:A` THEN INTRO_TAC "ck c0 c1" THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `c:A`] ABSOLUTE_VALUE_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    mg_x0node_use "ball" [`c:A`] [] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ball" (MP_TAC o SPEC `ring_inv k (c:A)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "c1" MP_TAC THEN REAL_ARITH_TAC;
      MP_TAC(SPEC `(abv:A->real) c` REAL_INV_1_LT) THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_0) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "c0" MP_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (abv:A->real) q /\ abv q < &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `q:A`] ABSOLUTE_VALUE_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "ball" (MP_TAC o SPEC `ring_inv k (q:A)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    mg_x0node_use "ball" [`q:A`] [] THEN
    USE_THEN "av" (MP_TAC o SPEC `q:A` o CONJUNCT1 o
                   GEN_REWRITE_RULE I [absolute_value]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `(abv:A->real) q` REAL_INV_LE_1) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A`; `3`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A`
    (CONJUNCTS_THEN2 (LABEL_TAC "dk") (LABEL_TAC "d3"))) THEN
  ABBREV_TAC `r = (abv:A->real) d` THEN
  SUBGOAL_THEN `&0 < r /\ r < &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `d:A`; `3`]
      ABSOLUTE_VALUE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "av" (MP_TAC o SPEC `d:A` o CONJUNCT1 o
                   GEN_REWRITE_RULE I [absolute_value]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`3`; `r:real`] REAL_POW_LE_1) THEN
    MP_TAC(SPECL [`r:real`; `3`] REAL_POW_EQ_0) THEN
    UNDISCH_TAC `&0 < (abv:A->real) q` THEN
    UNDISCH_TAC `(abv:A->real) q < &1` THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k d d IN ring_carrier k /\
    (abv:A->real) (ring_mul k d d) = r * r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `d:A`; `d:A`]
      ABSOLUTE_VALUE_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r * r /\ r * r < &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`r:real`; `&1`; `r:real`; `&1`] REAL_LT_MUL2) THEN
      ASM_SIMP_TAC[REAL_MUL_LID; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k d (ring_mul k d d) = q:A` (LABEL_TAC "q3") THENL
   [REMOVE_THEN "d3" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  mg_x0node_use "open" [`d:A`] [] THEN INTRO_TAC "dv di d0" THEN
  mg_x0node_use "open" [`ring_mul k (d:A) d`] [] THEN
  INTRO_TAC "ddv ddi dd0" THEN
  USE_THEN "ex" (MP_TAC o SPEC `ring_mul k (d:A) d`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `d:A` THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC];
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q1:B->bool` STRIP_ASSUME_TAC o CONJUNCT1)] THEN
  USE_THEN "ex" (MP_TAC o SPEC `d:A`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_mul k (d:A) d` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q2:B->bool` STRIP_ASSUME_TAC o CONJUNCT1)] THEN
  MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`r:real`; `r - &1`] REAL_ENTIRE) THEN
  UNDISCH_TAC `&0 < r` THEN UNDISCH_TAC `r < &1` THEN REAL_ARITH_TAC);;
(* A regular prolongation transported along an isomorphism io of its         *)
(* residue field.                                                            *)
let REGULAR_PROLONGATION_RESIDUE_ISOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v (fa:C ring) (sa:A->C) (fb:D ring)
    (sb:A->D) (io:C->D) w r.
     regular_prolongation (k,l) h v (fa,sa) (w,r) /\
     ring_monomorphism (fa,fb) io /\
     IMAGE io (ring_carrier fa) = ring_carrier fb /\
     (!a. a IN v ==> io (sa a) = sb a)
     ==> regular_prolongation (k,l) h v (fb,sb) (w,io o r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation] THEN
  INTRO_TAC "(vw hw rh rim rker rc rex) mono onto sab" THEN
  SUBGOAL_THEN `!y:B. y IN w ==> (r:B->C) y IN ring_carrier fa`
  (LABEL_TAC "rcar") THENL
   [REMOVE_THEN "rim" (SUBST1_TAC o SYM) THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:C. y IN ring_carrier fa ==> ((io:C->D) y = ring_0 fb <=> y = ring_0 fa)`
  (LABEL_TAC "io0") THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `fa:C ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_REWRITE_TAC[IMAGE_o];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    mg_x0node_use "rex" [`f:B`] [] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The residue maps of a prolongation tuple in x0_function_field k N         *)
(* ------------------------------------------------------------------------- *)

(* The reduction of the coefficients along a ring homomorphism f of a field  *)
(* kr onto a field k maps x0_function_field kr N onto x0_function_field k N. *)
let X0_FUNCTION_FIELD_COEFFMAP_SURJECTIVE = prove
 (`!(kr:C ring) (k:A ring) (f:C->A) N.
     field kr /\ field k /\ ~(N = 0) /\ ring_homomorphism (kr,k) f /\
     IMAGE f (ring_carrier kr) = ring_carrier k
     ==> IMAGE (laurent_coeffmap (kr,k) f)
               (ring_carrier(x0_function_field kr N)) =
         ring_carrier(x0_function_field k N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[x0_function_field] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const kr) (ring_carrier kr) UNION
    {modular_jq kr, laurent_qexpand kr N (modular_jq (kr:C ring))} SUBSET
    ring_carrier(laurent_field kr)`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; INSERT_SUBSET;
                EMPTY_SUBSET] THEN
    ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ; LAURENT_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (kr:C ring)`; `laurent_field (k:A ring)`;
    `laurent_coeffmap (kr:C ring,k:A ring) f`;
    `IMAGE (laurent_const kr) (ring_carrier kr) UNION
     {modular_jq kr, laurent_qexpand kr N (modular_jq (kr:C ring))}`]
   SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[LAURENT_FIELD; RING_HOMOMORPHISM_LAURENT_COEFFMAP;
                 FIELD_IMP_NONTRIVIAL_RING];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[IMAGE_UNION; IMAGE_CLAUSES] THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; MODULAR_JQ_COEFFMAP_QEXPAND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_THEN `IMAGE (f:C->A) (ring_carrier kr) = ring_carrier k`
   (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:C. x IN s ==> (f:C->D) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SIMP_TAC[o_THM; LAURENT_COEFFMAP_CONST]);;
(* The map iota of a prolongation tuple is a field isomorphism of            *)
(* x0_function_field_full kr N onto x0_function_field k N, when the          *)
(* reduction red is onto k (as for a place specialization:                   *)
(* PLACE_SPECIALIZATION_RED_SURJECTIVE_OF_LEVEL).                            *)
let X0NQ_TUPLE_IOTA_SURJECTIVE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
     field k /\ field kr /\ ~(N = 0) /\ IMAGE res v = ring_carrier kr /\
     (!b. b IN ring_carrier k ==> ?a. a IN v /\ red a = b) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2))
     ==> ring_monomorphism
           (x0_function_field_full kr N,x0_function_field k N) iota /\
         IMAGE iota (ring_carrier(x0_function_field_full kr N)) =
         ring_carrier(x0_function_field k N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROLONGATION_TUPLE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(x0_function_field_full (kr:C ring) N) /\
    field(x0_function_field (k:A ring) N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[x0_function_field_full; x0_function_field;
                 FIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism
       (x0_function_field_full (kr:C ring) N,x0_function_field (k:A ring) N)
       iota` THEN
    SIMP_TAC[ring_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:C ring`; `k:A ring`; `redbar:C->A`; `N:num`]
    X0_FUNCTION_FIELD_COEFFMAP_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [UNDISCH_TAC `ring_homomorphism (kr,k) (redbar:C->A)` THEN
      SIMP_TAC[ring_homomorphism];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(res:B->C) a` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ASM SET_TAC[]]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:((1->num)->C)#((1->num)->C)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `y:((1->num)->C)#((1->num)->C)->bool` THEN
  MP_TAC(ISPECL [`kr:C ring`; `N:num`] X0_FUNCTION_FIELD_SUBSET_FULL) THEN
  ASM_REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `y:((1->num)->C)#((1->num)->C)->bool`) THEN
  ASM_SIMP_TAC[]);;

(* The two prolongations of a tuple with the residue field                   *)
(* (x0_function_field k N, laurent_const k o red): the two charts.           *)
let X0NQ_TUPLE_REGULAR_PROLONGATION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
     field k /\ field kr /\ ~(N = 0) /\ IMAGE res v = ring_carrier kr /\
     (!b. b IN ring_carrier k ==> ?a. a IN v /\ red a = b) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2))
     ==> regular_prolongation
           (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) v
           (x0_function_field k N,laurent_const k o red) (w1,iota o r1) /\
         regular_prolongation
           (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) v
           (x0_function_field k N,laurent_const k o red) (w2,iota o r2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP X0NQ_TUPLE_IOTA_SURJECTIVE) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  REWRITE_TAC[PROLONGATION_TUPLE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:B. a IN v
          ==>
              (iota:(((1->num)->C)#((1->num)->C)->bool)->
              (((1->num)->A)#((1->num)->A)->bool)) ((laurent_const kr o
              (res:B->C)) a) =
              (laurent_const k o (red:B->A)) a`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(res:B->C) a IN ring_carrier kr` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_const kr ((res:B->C) a) IN
      ring_carrier(x0_function_field_full kr N)`
    ASSUME_TAC THENL
     [REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
      ASM_SIMP_TAC[MC_X0_FULL_GENS; IN_UNION] THEN DISJ1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REGULAR_PROLONGATION_RESIDUE_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`x0_function_field_full (kr:C ring) N`;
    `laurent_const kr o (res:B->C)`] THEN
  ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The two reductions of a place of level N q; supersingular places          *)
(* ------------------------------------------------------------------------- *)

(* The first reduction of a place of level N q is a place of                 *)
(* x0_function_field k N (the restriction along the first degeneracy map,    *)
(* which is finite for q prime, then the place map).                         *)
let X0NQ_REDUCE_FST_PLACE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\ place_specialization k k0 hq N q v m red sp sppic /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
         k0) W
     ==> curve_place (k,x0_function_field k N) (laurent_const k)
         (place_spec_reduce_fst k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[place_specialization] THEN STRIP_TAC THEN
  REWRITE_TAC[place_spec_reduce_fst] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
    `W:((((1->num)->B)#((1->num)->B)->bool)->bool)`] CURVE_PLACE_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
      ASM_SIMP_TAC[FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME];
      UNDISCH_TAC `curve_place ((k0:B ring),modular_function_field_bar k0 hq (N
          * q)) (laurent_const k0) W` THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar]];
    REWRITE_TAC[]]);;

(* The same for the second reduction (the second degeneracy map is the       *)
(* q-expansion, which fixes the constants).                                  *)
let X0NQ_REDUCE_SND_PLACE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\ place_specialization k k0 hq N q v m red sp sppic /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const
         k0) W
     ==> curve_place (k,x0_function_field k N) (laurent_const k)
         (place_spec_reduce_snd k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[place_specialization] THEN STRIP_TAC THEN
  REWRITE_TAC[place_spec_reduce_snd] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
    `W:((((1->num)->B)#((1->num)->B)->bool)->bool)`] CURVE_PLACE_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
      ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME];
      UNDISCH_TAC `curve_place ((k0:B ring),modular_function_field_bar k0 hq (N
          * q)) (laurent_const k0) W` THEN
      REWRITE_TAC[curve_place; o_THM; hecke_beta_bar] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; PRIME_IMP_NZ]];
    REWRITE_TAC[]]);;
(* ------------------------------------------------------------------------- *)
(* The modulus of the annuli at a node                                       *)
(* ------------------------------------------------------------------------- *)

(* The modulus vpi^(ew eK) of the annuli at a node is not 0 and has the      *)
(* absolute value of q^ew: q = vpi^eK eps with a unit eps of the coefficient *)
(* ring, and a unit of a subring of the unit ball has absolute value 1.      *)
let X0NQ_NODE_MODULUS_ABS = prove
 (`!(k0:B ring) (hq:real->B) q v m Kf vpi eK eps abv ew.
     field k0 /\ algebraic_extension(rational_field,k0) hq /\ prime q /\
     valuation_lies_over k0 (v,m) q /\ vpi IN coeff_subring v Kf /\
     ring_unit (subring_generated k0 (coeff_subring v Kf)) eps /\
     ring_of_num k0 q = ring_mul k0 (ring_pow k0 vpi eK) eps /\
     absolute_value k0 abv /\
     (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1))
     ==> ~(ring_pow k0 vpi (ew * eK) = ring_0 k0) /\
         abv(ring_pow k0 vpi (ew * eK)) = abv(ring_of_num k0 q) pow ew`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk alg pq vl vp ue qe av ball" THEN
  USE_THEN "vl" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [valuation_lies_over]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` (LABEL_TAC "vsub") THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) SUBSET ring_carrier k0` (LABEL_TAC "vc") THENL
   [USE_THEN "vsub" MP_TAC THEN SIMP_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated k0 (coeff_subring v Kf)) SUBSET
    (v:B->bool)`
  (LABEL_TAC "cv") THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[coeff_subring; INTER_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(vpi:B) IN ring_carrier k0` (LABEL_TAC "vk") THENL
   [USE_THEN "vc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    USE_THEN "vp" MP_TAC THEN SIMP_TAC[coeff_subring; IN_INTER];
    ALL_TAC] THEN
  USE_THEN "ue" (MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ec") (X_CHOOSE_THEN `ei:B`
    (CONJUNCTS_THEN2 (LABEL_TAC "eic") (LABEL_TAC "eei")))) THEN
  SUBGOAL_THEN `(eps:B) IN v /\ (ei:B) IN v` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "cv" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(eps:B) IN ring_carrier k0 /\ (ei:B) IN ring_carrier k0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "vc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k0:B = ring_0 k0)` (LABEL_TAC "nt") THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(abv:B->real) eps = &1` (LABEL_TAC "ae") THENL
   [MP_TAC(ISPECL [`k0:B ring`; `abv:B->real`; `eps:B`; `ei:B`]
      ABSOLUTE_VALUE_MUL) THEN
    MP_TAC(ISPECL [`k0:B ring`; `abv:B->real`] ABSOLUTE_VALUE_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    mg_x0node_use "ball" [`eps:B`] [] THEN
    mg_x0node_use "ball" [`ei:B`] [] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "av" (MP_TAC o SPEC `eps:B` o CONJUNCT1 o
                   GEN_REWRITE_RULE I [absolute_value]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(SPECL [`(abv:B->real) eps`; `(abv:B->real) ei`; `&1`]
      REAL_LE_LMUL) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k0:B ring) q = ring_0 k0)` (LABEL_TAC "q0")
  THENL
   [SUBGOAL_THEN `ring_char (k0:B ring) = 0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
        RING_CHAR_MONOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [USE_THEN "alg" MP_TAC THEN
        SIMP_TAC[algebraic_extension; field_extension];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                  REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "pq" MP_TAC THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:B->real) (ring_of_num k0 q) = abv vpi pow eK`
  (LABEL_TAC "aq") THENL
   [USE_THEN "qe" SUBST1_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `abv:B->real`; `ring_pow k0 (vpi:B) eK`;
                   `eps:B`] ABSOLUTE_VALUE_MUL) THEN
    MP_TAC(ISPECL [`k0:B ring`; `abv:B->real`; `vpi:B`; `eK:num`]
      ABSOLUTE_VALUE_POW) THEN
    ASM_SIMP_TAC[RING_POW; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abv:B->real) (ring_pow k0 vpi (ew * eK)) =
    abv (ring_of_num k0 q) pow ew`
  (LABEL_TAC "am") THENL
   [MP_TAC(ISPECL [`k0:B ring`; `abv:B->real`; `vpi:B`; `ew * eK`]
      ABSOLUTE_VALUE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN
    MATCH_ACCEPT_TAC MULT_SYM;
    ALL_TAC] THEN
  REMOVE_THEN "aq" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "am" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "av" (fun th -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th]) THEN
  REWRITE_TAC[REAL_ARITH `&0 = x <=> x = &0`; REAL_POW_EQ_0] THEN
  USE_THEN "av" (MP_TAC o SPEC `ring_of_num (k0:B ring) q` o CONJUNCT1 o
                 GEN_REWRITE_RULE I [absolute_value]) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN SIMP_TAC[]);;
(* The places of x0_function_field k N over the image of v under the         *)
(* constants laurent_const k o red are its places over k, when red maps v    *)
(* onto k.                                                                   *)
let X0NQ_RESIDUE_CURVE_PLACES = prove
 (`!(k:A ring) N (v:B->bool) (red:B->A).
     field k /\ ~(N = 0) /\ IMAGE red v = ring_carrier k
     ==> !u. curve_place
               (subfield_generated (x0_function_field k N) (IMAGE
                   (laurent_const k o red) v),
                x0_function_field k N) I u <=>
             curve_place (k,x0_function_field k N) (laurent_const k) u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[curve_place] THEN
  MATCH_MP_TAC(TAUT `(b <=> b') ==> (a /\ b /\ c <=> a /\ b' /\ c)`) THEN
  ASM_REWRITE_TAC[IMAGE_o] THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`; `laurent_const
      (k:A ring)`;
                 `ring_carrier (k:A ring)`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER; SUBSET_REFL] THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER; FORALL_IN_IMAGE; I_THM]);;


(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_base3_saved_interface;;
type_invention_error := mg_x0node_base3_saved_tie;;
