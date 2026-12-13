(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the laws of a          *)
(* prolongation tuple over a place specialization that reduces divisors.     *)
(*                                                                           *)
(* k0 is an algebraic closure of the rationals, v a valuation ring of k0     *)
(* over q with residue map red onto k, and Ws the set of the supersingular   *)
(* places of the function field of level N over k.                           *)
(*                                                                           *)
(* X0NQ_REGULARITY_LAW_OF_ORDER_LAW: a prolongation tuple with the order law *)
(* at the fixed places over a place specialization that reduces divisors has *)
(* the regularity law.                                                       *)
(*                                                                           *)
(* X0NQ_MODEL_LAWS_OF_FIBREMODEL: over a place specialization that reduces   *)
(* divisors, a prolongation tuple over any presentation (kr,res) of the      *)
(* residue field is a model and has the regularity law, the node value law   *)
(* and the order law at the fixed places. The level N is any level not       *)
(* divisible by q.                                                           *)
(*                                                                           *)
(* The proofs: the order law at the fixed places follows from the reduction  *)
(* of the norm, the regularity at the fixed ordinary places from the order   *)
(* law (X0NQ_FIXED_ORD_OF_ORDER_LAW), and the first divisor law at the       *)
(* places that are not fixed by the square of Frobenius is                   *)
(* X0NQ_DIVISOR_LAW_FST_OF_FIBREMODEL of FLT/mg_x0model_strict.ml. The cusp  *)
(* law at infinity is X0NQ_CUSP_LAW_INFTY of FLT/mg_x0model_cusplaw3.ml.     *)
(* The other laws are those of FLT/mg_x0model_assembly.ml, with its          *)
(* tactics for the two clauses of the regularity law.                        *)
(* ========================================================================= *)

let mg_x0model_laws_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_explicit.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_strict.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_charts.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_fst.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_fullcharts.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frobaffine.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_x0model_nodevalue.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_coords.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_spplaced7inf_state.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesjq.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesord.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_unit.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_fixedord.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_cusplaw3.ml";;
type_invention_error := true;;

let mg_x0model_laws_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The regularity law and the laws of a model                                *)
(* ------------------------------------------------------------------------- *)

(* The regularity law of a prolongation tuple with the order law at the      *)
(* fixed places over a place specialization that reduces divisors: at the    *)
(* supersingular places from the values of the node integers, at the other   *)
(* fixed affine places from the two-sided regularity under the order law     *)
(* (X0NQ_FIXED_ORD_OF_ORDER_LAW).                                            *)
let X0NQ_REGULARITY_LAW_OF_ORDER_LAW = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 Ws.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\ ~(q divides N) /\
        IMAGE red v = ring_carrier k /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        prolong_tuple_order_law_fixed k k0 hq q N sp kr
            (redbar,iota,(w1,r1),(w2,r2)) /\
        (!w. w IN Ws <=> w IN ss_places q N k)
        ==> prolong_tuple_regularity_law k k0 hq q N sp kr
            (redbar,iota,(w1,r1),(w2,r2)) Ws`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`v:B->bool`; `k:A ring`; `red:B->A`] X0NQ_RED_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `field_extension (k0,modular_function_field_bar (k0:B ring) hq (N * q))
                    (laurent_const k0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool) SUBSET
    ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  (ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
    REWRITE_TAC[regular_prolongation; valuation_subring] THEN
    SIMP_TAC[SUBRING_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:((1->num)->B)#((1->num)->B)->bool) U.
        f IN w1 /\ curve_place (k0,modular_function_field_bar k0 hq (N * q))
            (laurent_const k0) (U) /\
        &0 <= curve_ord (modular_function_field_bar k0 hq (N * q)) U f
        ==> f IN U`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`;
          `U:(((1->num)->B)#((1->num)->B)->bool)->bool`;
          `f:((1->num)->B)#((1->num)->B)->bool`]
     CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[PROLONG_TUPLE_REGULARITY_LAW] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:((1->num)->B)#((1->num)->B)->bool`;
       `w:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:(((1->num)->A)#((1->num)->A)->bool)->bool) IN ss_places q
        N k` ASSUME_TAC THENL
     [UNDISCH_TAC `(w:(((1->num)->A)#((1->num)->A)->bool)->bool) IN Ws` THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k:A ring,x0_function_field k N) (laurent_const k) w`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(w:(((1->num)->A)#((1->num)->A)->bool)->bool) IN ss_places q
         N k` THEN
      SIMP_TAC[SS_PLACES; IN_ELIM_THM];
      ALL_TAC] THEN
    M4_NODE_CLAUSE_TAC;
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`f:((1->num)->B)#((1->num)->B)->bool`;
        `u:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
    STRIP_TAC THEN M4_FIXED_CLAUSE_TAC X0NQ_FIXED_ORD_OF_ORDER_LAW]);;

(* All the laws of a prolongation tuple over a place specialization that     *)
(* reduces divisors. (The regularity law is the one above and the first      *)
(* divisor law that of FLT/mg_x0model_strict.ml: no local semicontinuity is  *)
(* used.)                                                                    *)
let X0NQ_MODEL_LAWS_OF_FIBREMODEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
     (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
     ((((1->num)->A)#((1->num)->A)->bool)->bool))
     (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
     (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
     (res:B->C) redbar iota w1 r1 w2 r2 Ws.
        field k0 /\ algebraically_closed_field k0 /\
            algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
            valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
            ring_homomorphism(subring_generated k0 v,k) red /\
            hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
            N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field
            kr /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res
            v = ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a =
            ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq
            q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
        algebraically_closed_field k /\ ~(q divides N) /\
        IMAGE red v = ring_carrier k /\
        place_spec_reduces_divisors k k0 hq N v red sp /\
        FINITE Ws /\ (!w. w IN Ws <=> w IN ss_places q N k)
        ==> prolong_tuple_is_model k k0 hq q N v red sp kr
            (redbar,iota,(w1,r1),(w2,r2)) /\
            prolong_tuple_regularity_law k k0 hq q N sp kr
                (redbar,iota,(w1,r1),(w2,r2)) Ws /\
            prolong_tuple_node_value_law k k0 hq q N sp kr
                (redbar,iota,(w1,r1),(w2,r2)) Ws /\
            prolong_tuple_order_law_fixed k k0 hq q N sp kr
                (redbar,iota,(w1,r1),(w2,r2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  M4_HAVE(m4_at X0NQ_ORDER_LAW_FIXED) THEN
  M4_HAVE(m4_at X0NQ_DIVISOR_LAW_FST_OF_FIBREMODEL) THEN
  M4_HAVE(m4_at X0NQ_CUSP_LAW_INFTY) THEN
  M4_HAVE(m4_at X0NQ_IS_MODEL_OF_DIVISOR_LAW_FST_OF_CUSP_LAW_INFTY) THEN
  M4_HAVE(m4_at X0NQ_REGULARITY_LAW_OF_ORDER_LAW) THEN
  M4_HAVE(m4_at X0NQ_NODE_VALUE_LAW_OF_REGULARITY_LAW) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_x0model_laws_saved_interface;;
type_invention_error := mg_x0model_laws_saved_tie;;
