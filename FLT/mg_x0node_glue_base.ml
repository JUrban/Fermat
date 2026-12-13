(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the finite chart of    *)
(* the level N lies in the node integers at every affine place, and the      *)
(* separation of the places of the residue curve.                            *)
(*                                                                           *)
(* Let w be an affine place of the residue curve X_0(N) over k, sp a place   *)
(* specialization that reduces divisors, and x0n_chart_fin k0 hq N v the     *)
(* finite chart of the level N (the functions integral over v[j]).           *)
(*   X0NQ_BFIN_NODE_INTEGERS  the finite chart lies in the node integers at  *)
(*       w (the functions in both valuation rings w1, w2 of a prolongation   *)
(*       tuple and in every place of level N q whose first reduction is w),  *)
(*       and the first residue iota o r1 is there the reduction of the       *)
(*       localized modular ring. (The chart is integral over v[j]; j lies in *)
(*       w2 because the second prolongation is the first after the           *)
(*       Atkin-Lehner involution, and in the places over w by the pole law   *)
(*       of the specialization.)                                             *)
(*   X0NQ_NODE_SEPARATION     let P0 be a place of level N q whose first     *)
(*       reduction is w. A place xp of the residue curve that holds the      *)
(*       first residues of the node integers at w, and at which the first    *)
(*       residue of f is a nonunit whenever the value of f at P0 is a        *)
(*       nonunit of v, is w (the theorem                                     *)
(*       MODULAR_FIBREMODEL_SPPLACE_EQ_OF_BFIN_NONUNITS at the restriction   *)
(*       of P0 to the level N).                                              *)
(*                                                                           *)
(* The two theorems rest on the existence of an Atkin-Lehner automorphism of *)
(* the function field of X_0(N q) over the rationals (the theorem            *)
(* EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD of                    *)
(* FLT/modcurve_atkinlehnerexists.ml; it enters through                      *)
(* X0NQ_TUPLE_RESIDUE_JQ).                                                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_glue_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_sep.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_width_legs.ml";;
type_invention_error := true;;

let mg_x0node_glue_base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The finite chart lies in the node integers                                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_BFIN_NODE_INTEGERS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 w b.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     hecke_alpha_bar_integral k0 hq N q /\
     hecke_beta_bar_integral k0 hq N q /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\
     (!a. a IN v
          ==> (res a = ring_0 kr <=>
               a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     algebraically_closed_field k /\ ~(q divides N) /\
     place_spec_reduces_divisors k k0 hq N v red sp /\
     IMAGE red v = ring_carrier k /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
     is_affine_geom_place k N w /\ b IN x0n_chart_fin k0 hq N v
     ==> b IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
         iota(r1 b) = modular_red_loc_hom (k0,k) v red N b`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires kres pt " ^
    "ack nd rd ired cw aff bin") THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hq") THENL
   [USE_THEN "alg" MP_TAC THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring k0 (v:B->bool)` (LABEL_TAC "vs") THENL
   [USE_THEN "vl" MP_TAC THEN SIMP_TAC[valuation_lies_over]; ALL_TAC] THEN
  (* the finite chart lies in the localized modular ring of the level N *)
  SUBGOAL_THEN
   `(b:((1->num)->B)#((1->num)->B)->bool) IN
    modular_localized (k0,k) v (red:B->A) N`
  (LABEL_TAC "bw") THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
      VALUATION_SUBRING_EPIMORPHISM_KERNEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "ps" (ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [place_specialization]) THEN
    mg_x0node_vars ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"]
     (fun vs -> MP_TAC(ISPECL vs X0N_GAUSS_CHARTS)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o
      SPEC `b:((1->num)->B)#((1->num)->B)->bool` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "q"; "N"; "v"; "red"; "kr"; "res"; "redbar"; "iota";
    "w1"; "r1"; "w2"; "r2"; "b"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_BFIN_FST_RESIDUE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "q"; "N"; "v"; "red"; "kr"; "res"; "redbar"; "iota";
    "w1"; "r1"; "w2"; "r2"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_TUPLE_RESIDUE_JQ)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "pt" (MP_TAC o el 5 o CONJUNCTS o
    REWRITE_RULE[PROLONGATION_TUPLE]) THEN
  REWRITE_TAC[regular_prolongation] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `(b:((1->num)->B)#((1->num)->B)->bool) IN w2`
  ASSUME_TAC THENL
   [mg_x0node_vars
     ["k0"; "hq"; "N"; "q"; "v"; "w2"; "b"]
     (fun vs -> MP_TAC(ISPECL vs X0NQ_BFIN_IN_VALUATION_SUBRING)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier k0` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
  X_GEN_TAC `U:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN STRIP_TAC THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "w"; "U";
    "b"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_BFIN_IN_PLACE_OVER_AFFINE)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The separation of the places of the residue curve at an affine place      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NODE_SEPARATION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 w P0 xp.
     field k0 /\ algebraically_closed_field k0 /\
     algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
     valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     hecke_alpha_bar_integral k0 hq N q /\
     hecke_beta_bar_integral k0 hq N q /\
     place_specialization k k0 hq N q v m red sp sppic /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\
     (!a. a IN v
          ==> (res a = ring_0 kr <=>
               a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     algebraically_closed_field k /\ ~(q divides N) /\
     IMAGE red v = ring_carrier k /\
     place_spec_reduces_divisors k k0 hq N v red sp /\
     curve_place (k,x0_function_field k N) (laurent_const k) w /\
     is_affine_geom_place k N w /\
     curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) P0 /\
     place_spec_reduce_fst k0 hq N q sp P0 = w /\
     curve_place (k,x0_function_field k N) (laurent_const k) xp /\
     (!f. f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w
          ==> iota(r1 f) IN xp) /\
     (!f. f IN prolong_tuple_node_integers k0 hq q N sp w1 w2 w /\
          (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) P0 f = ring_0 k0 \/
           ~(ring_inv k0
              (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0) P0 f) IN v))
          ==> iota(r1 f) = ring_0(x0_function_field k N) \/
              ~(ring_inv (x0_function_field k N) (iota(r1 f)) IN xp))
     ==> xp = w`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   ("fk0 ac0 alg pq nz vl fk ch hred ha hb ps fkr hres ires kres pt " ^
    "ack nd ired rd cw aff cp0 red0 cxp hA hB") THEN
  REMOVE_THEN "red0"
   (LABEL_TAC "red0" o REWRITE_RULE[place_spec_reduce_fst]) THEN
  USE_THEN "aff" (STRIP_ASSUME_TAC o REWRITE_RULE[IS_AFFINE_GEOM_PLACE]) THEN
  USE_THEN "cxp" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hq") THENL
   [USE_THEN "alg" MP_TAC THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `valuation_subring k0 (v:B->bool)` (LABEL_TAC "vs") THENL
   [USE_THEN "vl" MP_TAC THEN SIMP_TAC[valuation_lies_over]; ALL_TAC] THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"; "kr"; "res";
    "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "w"]
   (fun vs -> MP_TAC(ISPECL vs X0NQ_BFIN_NODE_INTEGERS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "t7") THEN
  ABBREV_TAC
   `PV = {x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
              hecke_alpha_bar k0 N q x IN P0}` THEN
  SUBGOAL_THEN
   `curve_place (k0:B ring,modular_function_field_bar k0 hq N)
      (laurent_const k0) PV`
  (LABEL_TAC "cpv") THENL
   [EXPAND_TAC "PV" THEN MATCH_MP_TAC X0NQ_REDUCE_FST_RESTRICTION_PLACE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    VALUATION_SUBRING_EPIMORPHISM_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "kred")] THEN
  USE_THEN "ps" (LABEL_TAC "ty" o CONJUNCT1 o
    GEN_REWRITE_RULE I [place_specialization]) THEN
  mg_x0node_vars
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "PV"; "xp"]
   (fun vs -> MP_TAC(ISPECL vs
      MODULAR_FIBREMODEL_SPPLACE_EQ_OF_BFIN_NONUNITS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN MATCH_MP_TAC th) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `b:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    mg_x0node_vars ["b"]
     (fun vs -> mg_x0node_use "t7" vs [] THEN STRIP_TAC THEN
                mg_x0node_use "hA" vs []) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `b:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    mg_x0node_vars ["b"]
     (fun vs -> mg_x0node_use "t7" vs [] THEN STRIP_TAC) THEN
    mg_x0node_vars ["k0"; "hq"; "N"; "q"; "P0"; "b"]
     (fun vs -> MP_TAC(ISPECL vs X0NQ_RESTRICTION_NONUNIT_EVAL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    mg_x0node_vars ["b"] (fun vs -> mg_x0node_use "hB" vs []) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_UNIT_INV_EQ] THEN CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_glue_base_saved_interface;;
type_invention_error := mg_x0node_glue_base_saved_tie;;
