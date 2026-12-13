(* ========================================================================= *)
(* The Atkin-Lehner involution of the function field of level N q, q a prime *)
(* not dividing N, exchanges the two maps of the level N; hence it exchanges *)
(* the two reductions of a place of level N q under a place specialization,  *)
(* and the image of a place is of strict first kind iff the place is of      *)
(* strict second kind.                                                       *)
(*                                                                           *)
(* X0NQ_ATKIN_LEHNER_BAR_SWAPS_LEGS: for a function x of level N the         *)
(*   involution maps x to x(T^q) and x(T^q) to x. (The involution over the   *)
(*   rationals is a choice: an Atkin-Lehner automorphism of the full         *)
(*   function field of level N q if one exists, else the identity. When one  *)
(*   exists the chosen one is one, and its base change exchanges the two     *)
(*   degeneracy maps: GEOM_AUT_ATKIN_LEHNER_COMP_LEGS.)                      *)
(* X0NQ_REDUCE_SND_ATKIN_LEHNER: the second reduction of the image of a      *)
(*   place W is the first reduction of W.                                    *)
(* X0NQ_STRICT_FST_ATKIN_LEHNER_IFF: the image of W is of strict first kind  *)
(*   iff W is of strict second kind.                                         *)
(* The last two are the conclusions of X0NQ_ATKIN_LEHNER_REDUCE_SWAP         *)
(* (FLT/mg_x0model_atkinlehner.ml), whose antecedent is the first.           *)
(*                                                                           *)
(* The three theorems rest on the existence of an Atkin-Lehner automorphism  *)
(* of the function field of X_0(N q) over the rationals, the theorem         *)
(* EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD of                    *)
(* FLT/modcurve_atkinlehnerexists.ml: the involution being a choice,         *)
(* nothing is known of it without that theorem.                              *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_atkinlehner_legs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner.ml";;
type_invention_error := true;;

let mg_x0model_atkinlehner_legs_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The involution exchanges the two maps of the level N                      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ATKIN_LEHNER_BAR_SWAPS_LEGS = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N)
        ==> (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
                 ==> atkin_lehner_bar k0 hq N q (hecke_alpha_bar k0 N q x) =
                     hecke_beta_bar k0 N q x) /\
            (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
                 ==> atkin_lehner_bar k0 hq N q (hecke_beta_bar k0 N q x) =
                     hecke_alpha_bar k0 N q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    MATCH_MP IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
    `atkin_lehner_involution_full N q`] GEOM_AUT_ATKIN_LEHNER_COMP_LEGS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; ATKIN_LEHNER_INVOLUTION_FULL_GALOIS] THEN
  REWRITE_TAC[GSYM modular_function_field_bar; GSYM ATKIN_LEHNER_BAR]);;

(* ------------------------------------------------------------------------- *)
(* The reductions and the strict kinds of the image of a place               *)
(* ------------------------------------------------------------------------- *)

(* The conclusions of X0NQ_ATKIN_LEHNER_REDUCE_SWAP in the frame of a place  *)
(* specialization at a prime q not dividing N, as rewrite rules.             *)
let mg_x0alegs_swap_tac : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,(k0:B ring)) hq`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_SWAPS_LEGS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_REDUCE_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);;

(* The second reduction of the image of a place under the involution is the  *)
(* first reduction of the place.                                             *)
let X0NQ_REDUCE_SND_ATKIN_LEHNER = prove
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
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ ~(q
       divides N) /\ curve_place (k0,modular_function_field_bar k0 hq (N *
       q)) (laurent_const k0) W
   ==> place_spec_reduce_snd k0 hq N q sp (IMAGE (atkin_lehner_bar k0 hq N
       q) W) = place_spec_reduce_fst k0 hq N q sp W`,
  mg_x0alegs_swap_tac);;

(* The image of a place under the involution is of strict first kind iff the *)
(* place is of strict second kind.                                           *)
let X0NQ_STRICT_FST_ATKIN_LEHNER_IFF = prove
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
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ ~(q
       divides N) /\ curve_place (k0,modular_function_field_bar k0 hq (N *
       q)) (laurent_const k0) W
   ==> (place_spec_strict_fst k k0 hq N q sp (IMAGE (atkin_lehner_bar k0 hq
       N q) W) <=> place_spec_strict_snd k k0 hq N q sp W)`,
  mg_x0alegs_swap_tac);;

the_interface := mg_x0model_atkinlehner_legs_saved_interface;;
type_invention_error := mg_x0model_atkinlehner_legs_saved_tie;;
