(* ========================================================================= *)
(* What the frame of the statements on the model of X_0(N q) gives by        *)
(* itself: a field k0 that is algebraically closed and algebraic over the    *)
(* rationals, a valuation subring v of k0 over a prime q with a              *)
(* homomorphism red into a field k of characteristic q, a place              *)
(* specialization at level N, and a prolongation tuple.                      *)
(*                                                                           *)
(* COMPENSATION BY POWERS. The value group of a regular prolongation of v    *)
(* to the function field of level n is that of v, a subgroup of the          *)
(* rationals; so for a nonzero u that is not a unit of the prolongation and  *)
(* every nonzero f some product f^m u^j with m > 0 is a unit. This is        *)
(* REGULAR_PROLONGATION_POW_MUL_ZPOW_RESIDUE_NONZERO (FLT/curveprolong.ml)   *)
(* at the fields of the modular curves:                                      *)
(*   X0NQ_REGULAR_PROLONGATION_COMPENSATION   for any regular prolongation   *)
(*       with residue field the full function field over kr;                 *)
(*   X0NQ_POWER_TIMES_UNIT_POWER_SND_INTEGER  for the second ring of a       *)
(*       prolongation tuple;                                                 *)
(*   X0NQ_POWER_TIMES_UNIT_POWER_FST_INTEGER  for the first ring.            *)
(* CUSPIDAL PLACES. A place W of level N q is cuspidal (j - a has order at   *)
(* most 0 at W for every a in v) iff its first reduction is not an affine    *)
(* place of X_0(N) over k:                                                   *)
(*   X0NQ_CUSPIDAL_IFF_REDUCE_FST_NOT_AFFINE,                                *)
(*   X0NQ_REDUCE_FST_NOT_AFFINE_OF_CUSPIDAL,                                 *)
(*   X0NQ_CUSPIDAL_OF_REDUCE_FST_NOT_AFFINE.                                 *)
(* (If the first reduction is affine, the pole law of the specialization     *)
(* gives an a in v with j - a of positive order at the restriction of W to   *)
(* the level N, hence at W; conversely the law d0_j carries a zero of j - a  *)
(* at W to a zero of j - red a at the first reduction, where j is then       *)
(* regular, and a place of X_0(N) at which j is regular is affine.)          *)
(* THE RESIDUE FIELD. For a place specialization red maps v onto k, it is    *)
(* zero exactly at the nonunits of v, and k is algebraically closed:         *)
(*   X0NQ_PLACE_SPECIALIZATION_RESIDUE_FIELD,                                *)
(*   X0NQ_PLACE_SPECIALIZATION_FRAME (the first and the last clause, with    *)
(*       the antecedents of the statements on cuspidal places).              *)
(* (Every c in k is the value of j at a place of X_0(N) over k, which is     *)
(* the image of a place of level N where j has a value a in v, and red a =   *)
(* c: PLACE_SPECIALIZATION_RED_SURJECTIVE_OF_LEVEL; the residue field of a   *)
(* valuation ring of an algebraically closed field is algebraically closed.) *)
(*                                                                           *)
(* There is no general lemma in this file: every step is a theorem of the    *)
(* files named above or of FLT/modcurve_placespecord.ml,                     *)
(* FLT/modcurve_affineorjneg.ml, FLT/placespecredlevel.ml,                   *)
(* FLT/mg_x0model_sides.ml, FLT/mg_x0model_chartbase.ml,                     *)
(* FLT/mg_x0node_glue_sep.ml.                                                *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_frame_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_sep.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_chartbase.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespecord.ml";;
type_invention_error := false;;
needs "FLT/modcurve_affineorjneg.ml";;
type_invention_error := false;;
needs "FLT/placespecredlevel.ml";;
type_invention_error := true;;

let mg_x0model_frame_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Compensation by powers in a regular prolongation                          *)
(* ------------------------------------------------------------------------- *)

(* Let (w,r) be a regular prolongation of v to the function field of level   *)
(* n over k0, with residue field the full function field of level N over a   *)
(* field kr and with constants reduced by res, a homomorphism of v into kr   *)
(* that is zero exactly at the nonunits. If u is not zero and has residue    *)
(* zero whenever it lies in w, then for every f other than zero some         *)
(* f^m u^j with m not zero lies in w and has nonzero residue.                *)
let X0NQ_REGULAR_PROLONGATION_COMPENSATION = prove
 (`!(k0:B ring) (hq:real->B) n v (kr:C ring) (res:B->C) N w r u f.
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        valuation_subring k0 v /\ field kr /\
        ring_homomorphism(subring_generated k0 v,kr) res /\
        (!a. a IN v
             ==> (res a = ring_0 kr <=>
                  a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        regular_prolongation (k0,modular_function_field_bar k0 hq n)
          (laurent_const k0) v
          (x0_function_field_full kr N,laurent_const kr o res) (w,r) /\
        u IN ring_carrier(modular_function_field_bar k0 hq n) /\
        ~(u = ring_0(modular_function_field_bar k0 hq n)) /\
        (u IN w ==> r u = ring_0(x0_function_field_full kr N)) /\
        f IN ring_carrier(modular_function_field_bar k0 hq n) /\
        ~(f = ring_0(modular_function_field_bar k0 hq n))
        ==> ?m j. ~(m = 0) /\
                  ring_mul (modular_function_field_bar k0 hq n)
                    (ring_pow (modular_function_field_bar k0 hq n) f m)
                    (group_zpow
                      (unit_group (modular_function_field_bar k0 hq n)) u j)
                  IN w /\
                  ~(r(ring_mul (modular_function_field_bar k0 hq n)
                        (ring_pow (modular_function_field_bar k0 hq n) f m)
                        (group_zpow
                          (unit_group (modular_function_field_bar k0 hq n))
                          u j)) =
                    ring_0(x0_function_field_full kr N))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ALGEBRAIC_EXTENSION_RATIONAL_CHAR_0) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`kr:C ring`; `N:num`] X0_FULL_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq n`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field_full (kr:C ring) N`;
    `laurent_const (kr:C ring) o (res:B->C)`]
   REGULAR_PROLONGATION_POW_MUL_ZPOW_RESIDUE_NONZERO) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `algebraic_extension (subfield_generated (k0:B ring) {},k0) I` THEN
    REWRITE_TAC[algebraic_extension] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `kr:C ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(res:B->C) a IN ring_carrier kr` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated (k0:B ring) v` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`kr:C ring`; `x0_function_field_full (kr:C ring) N`;
      `laurent_const (kr:C ring)`; `(res:B->C) a`]
     RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two rings of a prolongation tuple                                     *)
(* ------------------------------------------------------------------------- *)

(* Both rings of a prolongation tuple are regular prolongations of v with    *)
(* residue field the full function field of level N over kr; the frame of    *)
(* the statement gives the other antecedents of the lemma above.             *)
let mg_x0frame_comp_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `v:B->bool`; `kr:C ring`;
    `res:B->C`; `N:num`] X0NQ_REGULAR_PROLONGATION_COMPENSATION) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];;

(* For a nonzero f0 whose second residue is zero whenever it lies in the     *)
(* second ring, and f other than zero: some f^n f0^j with n not zero lies    *)
(* in the second ring and has nonzero second residue.                        *)
let X0NQ_POWER_TIMES_UNIT_POWER_SND_INTEGER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f0 f.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ f0 IN
       ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ ~(f0 =
       ring_0(modular_function_field_bar k0 hq (N * q))) /\
   (f0 IN w2 ==> r2 f0 = ring_0(x0_function_field_full kr N)) /\
   f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ ~(f =
       ring_0(modular_function_field_bar k0 hq (N * q)))
   ==> ?n j. ~(n = 0) /\
             ring_mul (modular_function_field_bar k0 hq (N * q)) (ring_pow
                 (modular_function_field_bar k0 hq (N * q)) f n)
               (group_zpow (unit_group (modular_function_field_bar k0 hq (N
                   * q))) f0 j) IN w2 /\
             ~(r2(ring_mul (modular_function_field_bar k0 hq (N * q))
                 (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                    (group_zpow (unit_group (modular_function_field_bar k0
                        hq (N * q))) f0 j)) = ring_0(x0_function_field_full
                        kr N))`,
  mg_x0frame_comp_tac);;

(* The same for the first ring and the first residue.                        *)
let X0NQ_POWER_TIMES_UNIT_POWER_FST_INTEGER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f0 f.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\ f0 IN
       ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ ~(f0 =
       ring_0(modular_function_field_bar k0 hq (N * q))) /\
   (f0 IN w1 ==> r1 f0 = ring_0(x0_function_field_full kr N)) /\
   f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\ ~(f =
       ring_0(modular_function_field_bar k0 hq (N * q)))
   ==> ?n j. ~(n = 0) /\
             ring_mul (modular_function_field_bar k0 hq (N * q)) (ring_pow
                 (modular_function_field_bar k0 hq (N * q)) f n)
               (group_zpow (unit_group (modular_function_field_bar k0 hq (N
                   * q))) f0 j) IN w1 /\
             ~(r1(ring_mul (modular_function_field_bar k0 hq (N * q))
                 (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
                    (group_zpow (unit_group (modular_function_field_bar k0
                        hq (N * q))) f0 j)) = ring_0(x0_function_field_full
                        kr N))`,
  mg_x0frame_comp_tac);;

(* ------------------------------------------------------------------------- *)
(* Cuspidal places and the first reduction                                   *)
(* ------------------------------------------------------------------------- *)

(* The variables of a place of level N q and of the two maps of a place      *)
(* specialization, with their types.                                         *)
let mg_x0frame_vw = `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;;
let mg_x0frame_vsp =
 `sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool)`;;
let mg_x0frame_vsppic =
 `sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)`;;
let mg_x0frame_ru =
 `place_spec_reduce_fst (k0:B ring) hq N q
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) W`;;

(* A place W of level N q is cuspidal iff its first reduction under a place  *)
(* specialization is not an affine place of X_0(N) over k.                   *)
let X0NQ_CUSPIDAL_IFF_REDUCE_FST_NOT_AFFINE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> (prolong_tuple_is_cuspidal k0 hq N q v W <=>
             ~is_affine_geom_place k N
               (place_spec_reduce_fst k0 hq N q sp W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; mg_x0frame_vw]
   X0NQ_REDUCE_FST_RESTRICTION_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [place_specialization]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `curve_place (k:A ring,x0_function_field k N) (laurent_const k)
      (place_spec_reduce_fst (k0:B ring) hq N q sp W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[place_spec_reduce_fst] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[PROLONG_TUPLE_IS_CUSPIDAL] THEN EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "cusp") THEN
    REWRITE_TAC[IS_AFFINE_GEOM_PLACE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `red:B->A`; mg_x0frame_vsp; mg_x0frame_vw]
     PLACE_SPEC_EXISTS_ORD_J_FUN_SUB_POS_REDUCE_FST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` MP_TAC) THEN
    REMOVE_THEN "cusp" (MP_TAC o SPEC `a:B`) THEN
    ASM_CASES_TAC `(a:B) IN v` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_TAC THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `red:B->A`; mg_x0frame_vsp; mg_x0frame_vw; `a:B`]
     PLACE_SPEC_ORD_J_GEOM_GEN_SUB_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `modular_jq (k:A ring) IN
      place_spec_reduce_fst (k0:B ring) hq N q sp W`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`k:A ring`; `x0_function_field (k:A ring) N`;
        `laurent_const (k:A ring)`] CURVE_PLACE_MEM_OF_ORD_SUB_CONST_POS) THEN
      EXISTS_TAC `(red:B->A) a` THEN
      ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
                   MODULAR_JQ_IN_X0_FUNCTION_FIELD] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated (k0:B ring) v` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`; mg_x0frame_ru]
      IS_AFFINE_GEOM_PLACE_OR_ORD_JQ_LT_ZERO) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `x0_function_field (k:A ring) N`;
      `laurent_const (k:A ring)`; mg_x0frame_ru; `modular_jq (k:A ring)`]
     CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* The equivalence in the frame of a place specialization over an            *)
(* algebraic extension k0 of the rationals with a valuation subring over q.  *)
let mg_x0frame_cusp_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`; mg_x0frame_vsp; mg_x0frame_vsppic;
    mg_x0frame_vw] X0NQ_CUSPIDAL_IFF_REDUCE_FST_NOT_AFFINE) THEN
  ASM_REWRITE_TAC[] THEN TRY(DISCH_THEN ACCEPT_TAC);;

(* The first reduction of a cuspidal place is not an affine place.           *)
let X0NQ_REDUCE_FST_NOT_AFFINE_OF_CUSPIDAL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\
       curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) W /\ prolong_tuple_is_cuspidal k0 hq N q v W
   ==> ~is_affine_geom_place k N (place_spec_reduce_fst k0 hq N q sp W)`,
  mg_x0frame_cusp_tac);;

(* A place whose first reduction is not an affine place is cuspidal.         *)
let X0NQ_CUSPIDAL_OF_REDUCE_FST_NOT_AFFINE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\
       curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) W /\ ~is_affine_geom_place k N
       (place_spec_reduce_fst k0 hq N q sp W)
   ==> prolong_tuple_is_cuspidal k0 hq N q v W`,
  mg_x0frame_cusp_tac);;

(* ------------------------------------------------------------------------- *)
(* The residue field of a place specialization                               *)
(* ------------------------------------------------------------------------- *)

(* For a place specialization at a level N other than zero: red maps v onto  *)
(* k, it is zero exactly at the nonunits of v, and k is algebraically        *)
(* closed.                                                                   *)
let X0NQ_PLACE_SPECIALIZATION_RESIDUE_FIELD = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic.
        algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        place_specialization k k0 hq N q v m red sp sppic
        ==> IMAGE red v = ring_carrier k /\
            (!a. a IN v
                 ==> (red a = ring_0 k <=>
                      a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
            algebraically_closed_field k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`] X0NQ_RED_ZERO_IFF_NONUNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`; mg_x0frame_vsp; mg_x0frame_vsppic]
   PLACE_SPECIALIZATION_RED_SURJECTIVE_OF_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (red:B->A) v = ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated (k0:B ring) v` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER]);;

(* In the frame of the statements on a place specialization: red maps v      *)
(* onto k and k is algebraically closed.                                     *)
let X0NQ_PLACE_SPECIALIZATION_FRAME = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)).
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic
   ==> IMAGE red v = ring_carrier k /\ algebraically_closed_field k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`; mg_x0frame_vsp; mg_x0frame_vsppic]
   X0NQ_PLACE_SPECIALIZATION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

the_interface := mg_x0model_frame_saved_interface;;
type_invention_error := mg_x0model_frame_saved_tie;;
