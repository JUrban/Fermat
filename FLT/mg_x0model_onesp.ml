(* ========================================================================= *)
(* ONE PLACE MAP FOR THE MODEL OF X_0(N q) AND FOR THE COVERING OF X_0(N)    *)
(* WITH ONE COMPONENT, AT A PRIME q NOT DIVIDING N.                          *)
(*                                                                           *)
(* The model of X_0(N q) at q speaks of a place map sp from the places of    *)
(* X_0(N) over an algebraically closed field k0 algebraic over the rationals *)
(* to the places of X_0(N) over the residue field k of a valuation ring v    *)
(* over q; the covering of X_0(N) with one component (the localized modular  *)
(* ring with the reduction of coefficients as its chart) asks of the same    *)
(* map two more laws: it reduces principal divisors and it has coordinates.  *)
(*                                                                           *)
(*  X0NQ_EXISTS_MODEL_ONE_SP: there are a place specialization and a         *)
(*     prolongation tuple that is a model with its three laws, such that     *)
(*     the place map reduces divisors and has coordinates.                   *)
(*                                                                           *)
(* It is the theorem X0NQ_MODEL_AT_FIBREMODEL of FLT/mg_x0model_end.ml:      *)
(* the place map there is one that reduces divisors, which exists because    *)
(* X_0(N) has good reduction at q, for every level N not divisible by q.     *)
(*                                                                           *)
(* The text is priority-robust (numerals read as natural numbers); the       *)
(* interface and type_invention_error are restored at the end.               *)
(* ========================================================================= *)

let mg_x0model_onesp_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_cover_one.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_gauss_chart.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_end.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/mg_genus_level.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relfinrankpsi.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
type_invention_error := true;;

let mg_x0model_onesp_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* ONE PLACE MAP FOR THE MODEL OF X_0(N q) AND THE COVERING OF X_0(N).       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a prime q not dividing N there are a place specialization and a       *)
(* prolongation tuple with residue field (k,red) that is a model with its    *)
(* three laws, such that the place map moreover reduces divisors and has     *)
(* coordinates (the two laws that make the localized modular ring of the     *)
(* level N a covering with one component at this place map).                 *)
(* ------------------------------------------------------------------------- *)

let X0NQ_EXISTS_MODEL_ONE_SP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) Ws.
    field k0 /\ algebraically_closed_field k0 /\
    algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
    ~(q divides N) /\
    valuation_lies_over k0 (v,m) q /\ hecke_alpha_bar_integral k0 hq N q /\
    hecke_beta_bar_integral k0 hq N q /\
    field k /\ ring_homomorphism(subring_generated k0 v,k) red /\
    IMAGE red v = ring_carrier k /\
    (!a. a IN v ==> (red a = ring_0 k <=>
                     a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
    FINITE Ws /\ (!w. w IN Ws <=> w IN ss_places q N k)
    ==> ?(sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
             ((((1->num)->A)#((1->num)->A)->bool)->bool))
         (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
         redbar iota w1 r1 w2 r2.
          place_specialization k k0 hq N q v m red sp sppic /\
          prolongation_tuple k k0 hq q N v red (k,red)
              (redbar,iota,(w1,r1),(w2,r2)) /\
          prolong_tuple_is_model k k0 hq q N v red sp k
              (redbar,iota,(w1,r1),(w2,r2)) /\
          prolong_tuple_regularity_law k k0 hq q N sp k
              (redbar,iota,(w1,r1),(w2,r2)) Ws /\
          prolong_tuple_node_value_law k k0 hq q N sp k
              (redbar,iota,(w1,r1),(w2,r2)) Ws /\
          prolong_tuple_order_law_fixed k k0 hq q N sp k
              (redbar,iota,(w1,r1),(w2,r2)) /\
          place_spec_reduces_divisors k k0 hq N v red sp /\
          place_spec_has_coordinates k k0 hq N v red sp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL X0NQ_MODEL_AT_FIBREMODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_onesp_saved_interface;;
type_invention_error := mg_x0model_onesp_saved_tie;;
