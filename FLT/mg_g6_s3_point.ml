(* ========================================================================= *)
(* The good points and the bundle of a divisor on the two-chart model of     *)
(* X_1(M) over a base (k,w) at q with residue map pr onto kf.                *)
(*                                                                           *)
(* Let fk be the function field of X_1(M) over k, a1 and a2 the chart        *)
(* algebras at j and 1/j, W0 the Gauss ring with its residue map res into    *)
(* the Igusa field ig over kf, and (ea,eb,m) model elements                  *)
(* (g6_model_elements of FLT/mg_g6_s3_defs.ml).                              *)
(*                                                                           *)
(* G6S_X1_SETTING: these data are a setting g6_point_setting of              *)
(* FLT/mg_g6_s3_place.ml (the datum by LIFT_DATUM_X1_GAUSS_BASE, the         *)
(* vertical valuations by S3B_VERT_GAUSS and S3B_VERT_CHARTS of              *)
(* FLT/mg_g6_s3_base.ml, the fractions at a place by S3E_CLOC of             *)
(* FLT/mg_g6_s3_curve.ml, the residue field by S3E_RESIDUE_FIELD).           *)
(* S3E_GOOD_POINT: a place of ig that holds the residue jb of j and where    *)
(* the residue of ea is a unit is a good point of the first chart, with an   *)
(* element whose residue has order 1 there (G6S_GOOD_POINT).                 *)
(* S3E_DIVISOR_BUNDLE: a divisor of ig with support in such places has a     *)
(* bundle on the model whose modules lie in every vertical valuation, with   *)
(* the orders of the residues bounded by the divisor at the places of each   *)
(* chart, and with elements that are 1 modulo q and the square of ea (of     *)
(* eb) (G6S_DIVISOR_BUNDLE of FLT/mg_g6_s3_divisor.ml).                      *)
(*                                                                           *)
(* The three theorems rest on the theorem S3E_RESIDUE_FIELD of               *)
(* FLT/mg_g6_s3_resfield2.ml (the residue field of the Gauss ring).          *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 4 theorems of this file are kept.    *)

let mg_g6_s3_point_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_s3_divisor.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_base.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_curve.ml";;
type_invention_error := false;;
needs "FLT/mg_lift_bundle7.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_s3_resfield2.ml";;

let mg_g6_s3_point_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* The variant of "prove" for the theorems that rest on S3E_RESIDUE_FIELD:   *)
(* it returns the theorem with the given text.                               *)
let G6S_PROVE (t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ -> failwith "G6S_PROVE: wrong theorem";;

(* The zero of the Igusa field is that of the Laurent field.                 *)
let G6S_RING_0_X1 = prove
 (`!(kf:C ring) M.
        ring_0 (x1_function_field_c kf M) = ring_0 (laurent_field kf)`,
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
              SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The setting of the two-chart model of X_1(M) over a base.                 *)
(* ------------------------------------------------------------------------- *)

let G6S_X1_SETTING = G6S_PROVE
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M ea eb m.
     gauss_q_base q (k,w) (kf,pr) /\ IMAGE pr w = ring_carrier kf /\
     ring_homomorphism (rational_field,k) h /\
     ring_adic_limits (subring_generated k w)
                      (ring_of_num (subring_generated k w) q) /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q /\
     g6_model_elements q (k,w) (kf,pr) h M (ea,eb,m)
     ==> let fk = x1_function_field_bar k h M
         and rr = subring_generated k w and jf = modular_jq k in
         g6_point_setting (rr,fk) (laurent_const k) (ring_of_num rr q)
          (jf,ring_inv fk jf)
          (ring_carrier
            (two_chart_chart_alg (rr,fk) (laurent_const k) {jf}),
           ring_carrier
            (two_chart_chart_alg (rr,fk) (laurent_const k)
              {ring_inv fk jf}),
           ring_carrier
            (two_chart_chart_alg (rr,fk) (laurent_const k)
              {jf,ring_inv fk jf}))
          (laurent_gauss_ring (k,w) fk)
          (vertical_valuation (k,w) fk jf)
          (kf,x1_function_field_c kf M) (laurent_const kf)
          (laurent_gauss_residue (k,w) (kf,pr)) (modular_jq kf)
          (ea,eb,m)`,
  let fa : tactic = ASM_REWRITE_TAC[]
  and ex (lbl:string) : tactic =
    USE_THEN lbl (CHOOSE_THEN (fun th ->
      EXISTS_TAC (lhand(lhand(concl th))) THEN
      REWRITE_TAC[CONJUNCT1 th; SYM(CONJUNCT2 th)])) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `M:num`] LIFT_DATUM_X1_GAUSS_BASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
   LIFT_DATUM_X1_GAUSS_BASE_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `M:num`] S3E_RESIDUE_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `M:num`] S3B_VERT_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(w:A->bool) subring_of k /\
    ring_of_num k q IN valuation_nonunits k w /\
    ring_homomorphism (subring_generated k w,kf) (pr:A->C)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `gauss_q_base q (k:A ring,w) (kf:C ring,pr)` THEN
    REWRITE_TAC[gauss_q_base; gauss_base; valuation_residue_map;
                valuation_subring] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `ring_1 k:A` THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID; RING_OF_NUM];
    ALL_TAC] THEN
  UNDISCH_TAC `g6_model_elements q (k:A ring,w) (kf:C ring,pr) h M
                                 (ea,eb,m)` THEN
  REWRITE_TAC[g6_model_elements] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM(ISPECL [`kf:C ring`; `M:num`] G6S_RING_0_X1)] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 1 l; SYM(el 2 l); el 3 l] THEN
    LABEL_TAC "m5" (el 4 l) THEN LABEL_TAC "m6" (el 5 l) THEN
    MAP_EVERY ASSUME_TAC (tl(tl(tl(tl(tl(tl l))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_SUBRING_GENERATED]) THEN
  REWRITE_TAC[g6_point_setting; RING_OF_NUM_SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [fa; fa; fa; fa; fa;
    X_GEN_TAC `c:A` THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_TAC THEN EXISTS_TAC `(pr:A->C) c` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subring_generated k (w:A->bool)`; `kf:C ring`; `pr:A->C`]
       RING_HOMOMORPHISM_RULES) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ASM_SIMP_TAC[]];
    X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    UNDISCH_TAC `IMAGE (pr:A->C) w = ring_carrier kf` THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `b:C`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:A` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    fa; fa;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC S3E_CLOC THEN ASM_REWRITE_TAC[];
    fa;
    GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC_ALL S3B_VERT_CHARTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [vertical_valuation]) THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    fa; fa; fa; fa; ex "m5"; ex "m6"; fa; fa; fa; fa; fa]);;

(* ------------------------------------------------------------------------- *)
(* The bundle of a divisor with support in the good places.                  *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_s3_point_saved_interface;;
type_invention_error := mg_g6_s3_point_saved_tie;;
