(* ========================================================================= *)
(* Langlands-Tunnell at 3: the statement G1_BC. It is LT_BASE_CHANGE_TOWER   *)
(* of FLT/cbd_tower_bc.ml with the bundle cbd_cyclic_extension of            *)
(* FLT/cbd_defs.ml as hypothesis in the place of its one clause that is      *)
(* used (hq is a ring homomorphism of Qr into K), and with an exceptional    *)
(* set s0 of primes, which is empty.                                         *)
(*                                                                           *)
(* Loading: FLT/cbd_defs.ml first (its chain in its own order), then         *)
(* FLT/cbd_tower_bc.ml: its needs lines are inside the closure of            *)
(* cbd_defs.ml and its text has no variable that is a constant there, so it  *)
(* loads after cbd_defs.ml as it is.                                         *)
(* ========================================================================= *)

let cbd_tower_bc_join_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_tower_bc.ml";;
type_invention_error := true;;

let cbd_tower_bc_join_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

let G1_BC = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> !hq sgq Nq aq bq N2 a2 b2.
               cbd_cyclic_extension
                (subfield_generated real_ring {},
                 subfield_generated L (fixed_field L (lt_det_ker L e)))
                hq sgq /\
               agrees_away_from_finite
                (subfield_generated L (fixed_field L (lt_det_ker L e)))
                (formal_base_change
                  (subfield_generated real_ring {},
                   subfield_generated L (fixed_field L (lt_det_ker L e)))
                  hq complex_ring (Nq,aq,bq))
                (N2,a2,b2) /\
               agrees_away_from_finite
                (subfield_generated L (fixed_field L (lt_quat_h L e)))
                (formal_base_change
                  (subfield_generated L (fixed_field L (lt_det_ker L e)),
                   subfield_generated L (fixed_field L (lt_quat_h L e)))
                  I complex_ring (N2,a2,b2))
                (eigensystem_map lt_iota
                  (lt_lift_trace_seed L e (lt_quat_h L e)))
               ==> ?N a b.
                     hecke_eigensystem (subfield_generated L {})
                                       complex_ring (N,a,b) /\
                     agrees_away_from_finite
                      (subfield_generated L (fixed_field L (lt_quat_h L e)))
                      (formal_base_change
                        (subfield_generated L {},
                         subfield_generated L
                           (fixed_field L (lt_quat_h L e)))
                        I complex_ring (N,a,b))
                      (eigensystem_map lt_iota
                        (lt_lift_trace_seed L e (lt_quat_h L e))) /\
                     ?s0. FINITE s0 /\
                          !p. prime p /\ ~(p IN s0)
                              ==> aq(lt_rat_prime real_ring p) =
                                  a(lt_rat_prime L p) /\
                                  bq(lt_rat_prime real_ring p) =
                                  b(lt_rat_prime L p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`L:A ring`; `e:(A->A)->int^2^2`] LT_BASE_CHANGE_TOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`hq:real->A`; `Nq:real->bool`; `aq:(real->bool)->complex`;
    `bq:(real->bool)->complex`; `N2:A->bool`; `a2:(A->bool)->complex`;
    `b2:(A->bool)->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:A->bool`
   (X_CHOOSE_THEN `a:(A->bool)->complex`
     (X_CHOOSE_THEN `b:(A->bool)->complex` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `{}:num->bool` THEN
  ASM_SIMP_TAC[FINITE_EMPTY; NOT_IN_EMPTY]);;

the_interface := cbd_tower_bc_join_saved_interface;;
type_invention_error := cbd_tower_bc_join_saved_tie;;
