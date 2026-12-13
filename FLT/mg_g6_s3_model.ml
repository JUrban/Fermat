(* ========================================================================= *)
(* The model elements of the two-chart model of X_1(M) over a base (k,w) at  *)
(* q with residue map onto kf exist (S3E_MODEL_ELEMENT): elements ea of the  *)
(* chart algebra at j and eb = ea (1/j)^m of the chart algebra at 1/j with   *)
(* the properties of g6_model_elements (FLT/mg_g6_s3_defs.ml).               *)
(*                                                                           *)
(* The proof. The chart algebras a1, a2 are noetherian subrings of the Gauss *)
(* ring w0 of the function field (LIFT_DATUM_X1_GAUSS_BASE, S3B_VERT_GAUSS,  *)
(* S3B_VERT_CHARTS), w0 is the ring of fractions of a1 with denominators of  *)
(* residue not 0 and its nonunits are its multiples of q (S3B_S1), and the   *)
(* residue map is a homomorphism of w0 onto the function field of X_1(M)     *)
(* over kf, which is finite over kf(j) (S3E_RESIDUE_FIELD of                 *)
(* FLT/mg_g6_s3_resfield2.ml).                                               *)
(* These are the hypotheses of CHART_RESIDUE_MODEL_PAIR                      *)
(* (FLT/mg_g6_s3_chart.ml), which gives ea, eb and m with all clauses        *)
(* but the one on the other vertical valuations. For such a valuation ring   *)
(* vw there is b in a1, a nonunit of w0 and a unit of vw                     *)
(* (S3B_VERT_DISTINCT); ea b is a multiple of q in a1, so a nonunit of vw,   *)
(* and b is a unit of vw: ea is a nonunit of vw, and so is its multiple eb   *)
(* (CHART_RESIDUE_OTHER_NONUNITS).                                           *)
(* ========================================================================= *)

let mg_g6_s3_model_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* The files that this file needs, in the order of a fresh load: the file    *)
(* of the general lemmas first, so that the files it brings are read as in   *)
(* its own fresh load.                                                       *)
needs "FLT/mg_g6_s3_chart.ml";;
type_invention_error := false;;
needs "FLT/mg_lift_bundle7.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_base.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_resfield2.ml";;

let mg_g6_s3_model_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The other valuation rings: an element of the first chart that carries the *)
(* kernel of the residue map into the multiples of pq is a nonunit of every  *)
(* valuation ring over both charts in which pq is a nonunit and some element *)
(* of that kernel is a unit                                                  *)
(* ------------------------------------------------------------------------- *)

let CHART_RESIDUE_OTHER_NONUNITS = prove
 (`!(f:B ring) (ig:D ring) a1 a2 (res:B->D) pq w vw ea eb b m.
        valuation_subring f vw /\ a2 subring_of f /\
        a1 SUBSET vw /\ a2 SUBSET vw /\
        pq IN valuation_nonunits f vw /\ w IN a2 /\
        ea IN a1 /\ b IN a1 /\ res b = ring_0 ig /\
        ~(b IN valuation_nonunits f vw) /\
        (!t. t IN a1 /\ res t = ring_0 ig
             ==> ?s. s IN a1 /\ ring_mul f ea t = ring_mul f pq s) /\
        eb = ring_mul f (ring_pow f w m) ea
        ==> ea IN valuation_nonunits f vw /\
            eb IN valuation_nonunits f vw`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A1") (LABEL_TAC "EB")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP VALUATION_NONUNITS_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(ea:B) IN vw /\ (b:B) IN vw` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(ea:B) IN ring_carrier f /\ (b:B) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  REMOVE_THEN "A1" (MP_TAC o SPEC `b:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "EQ"))) THEN
  SUBGOAL_THEN `(s:B) IN vw` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul f ea b:B IN valuation_nonunits f vw`
  ASSUME_TAC THENL
   [REMOVE_THEN "EQ" SUBST1_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "EQ" (K ALL_TAC) THEN
  SUBGOAL_THEN `~(b:B = ring_0 f) /\ ring_inv f b IN vw`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(ea:B) IN valuation_nonunits f vw` ASSUME_TAC THENL
   [SUBGOAL_THEN `ea:B = ring_mul f (ring_mul f ea b) (ring_inv f b)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
                   RING_MUL_RID];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f w m:B IN vw` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET; IN_SUBRING_POW]; ALL_TAC] THEN
  REMOVE_THEN "EB" SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The model elements                                                        *)
(* ------------------------------------------------------------------------- *)

let S3E_MODEL_ELEMENT =
  let fk = `x1_function_field_bar (k:A ring) h M`
  and ig = `x1_function_field_c (kf:C ring) M`
  and res = `laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)`
  and w0 = `laurent_gauss_ring (k:A ring,w) (x1_function_field_bar k h M)`
  and a1 =
   `ring_carrier
     (two_chart_chart_alg
       (subring_generated (k:A ring) w,x1_function_field_bar k h M)
       (laurent_const k) {modular_jq k})`
  and a2 =
   `ring_carrier
     (two_chart_chart_alg
       (subring_generated (k:A ring) w,x1_function_field_bar k h M)
       (laurent_const k)
       {ring_inv (x1_function_field_bar k h M) (modular_jq k)})`
  and pq = `laurent_const (k:A ring) (ring_of_num k q)`
  and hc = `laurent_const (kf:C ring)`
  and jf = `modular_jq (k:A ring)`
  and jw = `ring_inv (x1_function_field_bar (k:A ring) h M) (modular_jq k)`
  and jb = `modular_jq (kf:C ring)`
  and args = [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`;
              `pr:A->C`; `q:num`; `M:num`] in
  let pair_th =
    ISPECL [fk; ig; `kf:C ring`; a1; a2; w0; pq; res; hc; jf; jw; jb]
      CHART_RESIDUE_MODEL_PAIR in
  let hyps = conjuncts(lhand(concl pair_th)) in
  let v_ea,v_eb,v_m =
    match fst(strip_exists(rand(concl pair_th))) with
      [ea;eb;m] -> ea,eb,m
    | _ -> failwith "S3E_MODEL_ELEMENT" in
  let v_vw = mk_var("vw",type_of w0)
  and v_b = mk_var("b",type_of jf) in
  let nu_th =
    ISPECL [fk; ig; a1; a2; res; pq; jw; v_vw; v_ea; v_eb; v_b; v_m]
      CHART_RESIDUE_OTHER_NONUNITS in
  let nu_hyps = conjuncts(lhand(concl nu_th)) in
  prove
   (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M.
       gauss_q_base q (k,w) (kf,pr) /\ IMAGE pr w = ring_carrier kf /\
       ring_homomorphism (rational_field,k) h /\
       ring_adic_limits (subring_generated k w)
                        (ring_of_num (subring_generated k w) q) /\
       ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
       5 <= M DIV q
       ==> ?ea eb m. g6_model_elements q (k,w) (kf,pr) h M (ea,eb,m)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ONTO") STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `valuation_subring (k:A ring) w /\ perfect_field (kf:C ring) /\
      ring_of_num k q IN valuation_nonunits k w`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `gauss_q_base q (k:A ring,w) (kf:C ring,pr)` THEN
      REWRITE_TAC[gauss_q_base; gauss_base] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_1 k:A` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[valuation_subring; subring_of];
        SIMP_TAC[RING_MUL_RID; RING_OF_NUM]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier (subring_generated (k:A ring) w) = w`
    (LABEL_TAC "CAR") THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_SMT_TAC[valuation_subring];
      ALL_TAC] THEN
    MP_TAC(ISPECL args S3E_RESIDUE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "R3") (CONJUNCTS_THEN2 (LABEL_TAC "R4")
       STRIP_ASSUME_TAC)))) THEN
    MP_TAC(ISPECL args S3B_VERT_GAUSS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL (args @ [w0]) S3B_VERT_CHARTS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL args S3B_S1) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "S1A") (LABEL_TAC "S1B")) THEN
    MP_TAC(ISPECL args LIFT_DATUM_X1_GAUSS_BASE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS(MATCH_MP LIFT_CHARTS_RESIDUE_FACTS
                 (MATCH_MP LIFT_DATUM_IMP_CHARTS th)) in
      MAP_EVERY ASSUME_TAC cs THEN
      LABEL_TAC "C1" (el 3 cs) THEN LABEL_TAC "C2" (el 4 cs)) THEN
    SUBGOAL_THEN (el 5 hyps) ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [vertical_valuation]) THEN
      SIMP_TAC[valuation_subring];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 8 hyps) ASSUME_TAC THENL
     [USE_THEN "C1" (MP_TAC o SPEC `ring_of_num (k:A ring) q`) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL [`subring_generated (k:A ring) w`; `q:num`]
          RING_OF_NUM) THEN
        REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED];
        ALL_TAC] THEN
      UNDISCH_TAC (el 1 hyps) THEN REWRITE_TAC[subring_of; SUBSET] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 11 hyps) ASSUME_TAC THENL
     [REMOVE_THEN "S1A" (fun s1a -> USE_THEN "R3" (fun r3 ->
        MP_TAC(REWRITE_RULE[s1a; IN_ELIM_THM] r3))) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "S1A" (K ALL_TAC) THEN
    SUBGOAL_THEN (el 12 hyps) ASSUME_TAC THENL
     [USE_THEN "S1B" MP_TAC THEN USE_THEN "R3" MP_TAC THEN
      UNDISCH_TAC (el 6 hyps) THEN UNDISCH_TAC (el 5 hyps) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 17 hyps) ASSUME_TAC THENL
     [USE_THEN "C1" MP_TAC THEN USE_THEN "R4" MP_TAC THEN
      USE_THEN "ONTO" (MP_TAC o REWRITE_RULE[IN_IMAGE] o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      USE_THEN "CAR" (fun car -> REWRITE_TAC[IN_IMAGE; car]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 18 hyps) ASSUME_TAC THENL
     [USE_THEN "C2" MP_TAC THEN USE_THEN "R4" MP_TAC THEN
      USE_THEN "ONTO" (MP_TAC o REWRITE_RULE[IN_IMAGE] o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      USE_THEN "CAR" (fun car -> REWRITE_TAC[IN_IMAGE; car]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC pair_th THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN v_ea (X_CHOOSE_THEN v_eb (X_CHOOSE_THEN v_m
      (fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
         (zip ["T1"; "T2"; "T3"; "T4"; "T5"; "T6"; "T7"; "T8"; "T9"; "T10"]
              (CONJUNCTS th)))))) THEN
    MAP_EVERY EXISTS_TAC [v_ea; v_eb; v_m] THEN
    REWRITE_TAC[g6_model_elements] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN
     `ring_0 (laurent_field (kf:C ring)) =
      ring_0 (x1_function_field_c kf M)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
                  CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC v_vw THEN STRIP_TAC THEN
    MP_TAC(ISPECL (args @ [v_vw; w0]) S3B_VERT_DISTINCT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(X_CHOOSE_THEN v_b STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL (args @ [v_vw]) S3B_VERT_CHARTS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [vertical_valuation]) THEN
    SUBGOAL_THEN (el 8 nu_hyps) ASSUME_TAC THENL
     [USE_THEN "R3" (MP_TAC o SPEC v_b) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC (el 6 hyps) THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN (el 4 nu_hyps) ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC nu_th THEN ASM_REWRITE_TAC[]);;

the_interface := mg_g6_s3_model_saved_interface;;
type_invention_error := mg_g6_s3_model_saved_tie;;
