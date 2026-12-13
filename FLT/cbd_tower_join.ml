(* ========================================================================= *)
(* Langlands-Tunnell at 3: the statement G1_TOWER. It is                     *)
(* LT_TOWER_CYCLIC_STEPS of FLT/cbd_tower.ml with the two bundles of         *)
(* FLT/cbd_defs.ml folded: cbd_cyclic_extension (number fields, a            *)
(* Galois extension of prime degree and a generator of its group) for K6     *)
(* over K and for K over Qr through hq, and cbd_arch_kind (the first         *)
(* disjunct for (K,K6): no real place of K and an embedding of K6 into the   *)
(* infinite adeles of K; the second for (Qr,K): one infinite place of Qr,    *)
(* real, degree 2, no real place of K).                                      *)
(*                                                                           *)
(* Loading: FLT/cbd_tower.ml and FLT/cbd_defs.ml. The needs lines            *)
(* of cbd_tower.ml use eta as a variable (FLT/complexaux.ml,                 *)
(* mf_alcoeff.ml), and eta is a constant once cbd_defs.ml is loaded: so      *)
(* cbd_tower.ml is loaded first, with eta hidden in case cbd_defs.ml has     *)
(* been loaded before this file.                                             *)
(* ========================================================================= *)

let cbd_tower_join_saved_tie = !type_invention_error;;
let cbd_tower_join_eta_hidden = is_hidden "eta";;
hide_constant "eta";;
type_invention_error := false;;
needs "FLT/cbd_tower.ml";;
if not cbd_tower_join_eta_hidden then unhide_constant "eta";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := true;;

let cbd_tower_join_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

let G1_TOWER = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> number_field (subfield_generated L {}) /\
            number_field
             (subfield_generated L (fixed_field L (lt_det_ker L e))) /\
            number_field
             (subfield_generated L (fixed_field L (lt_quat_h L e))) /\
            number_field (subfield_generated real_ring {}) /\
            real_infinite_places
             (subfield_generated L (fixed_field L (lt_det_ker L e))) = {} /\
            real_infinite_places
             (subfield_generated L (fixed_field L (lt_quat_h L e))) = {} /\
            cbd_arch_kind
             (subfield_generated L (fixed_field L (lt_det_ker L e)),
              subfield_generated L (fixed_field L (lt_quat_h L e))) I /\
            ?sg3 hq sgq.
                cbd_cyclic_extension
                 (subfield_generated L (fixed_field L (lt_det_ker L e)),
                  subfield_generated L (fixed_field L (lt_quat_h L e)))
                 I sg3 /\
                cbd_cyclic_extension
                 (subfield_generated real_ring {},
                  subfield_generated L (fixed_field L (lt_det_ker L e)))
                 hq sgq /\
                cbd_arch_kind
                 (subfield_generated real_ring {},
                  subfield_generated L (fixed_field L (lt_det_ker L e)))
                 hq /\
                extension_degree
                 (subfield_generated L (fixed_field L (lt_det_ker L e)),
                  subfield_generated L (fixed_field L (lt_quat_h L e))) I =
                3 /\
                extension_degree
                 (subfield_generated real_ring {},
                  subfield_generated L (fixed_field L (lt_det_ker L e)))
                 hq = 2 /\
                sgq IN group_carrier
                 (galois_group
                   (subfield_generated L {},
                    subfield_generated L (fixed_field L (lt_det_ker L e)))
                   I) /\
                (!x. x IN ring_carrier (subfield_generated real_ring {})
                     ==> hq x IN ring_carrier (subfield_generated L {}))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`L:A ring`; `e:(A->A)->int^2^2`] LT_TOWER_CYCLIC_STEPS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cbd_cyclic_extension; cbd_arch_kind] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[EQT_ELIM(PRIME_CONV `prime 3`);
                  EQT_ELIM(PRIME_CONV `prime 2`)] THEN
  CONJ_TAC THENL
   [DISJ1_TAC THEN EXISTS_TAC `iota:A->(A->complex)->complex` THEN
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY EXISTS_TAC [`sg3:A->A`; `hq:real->A`; `sgq:A->A`] THEN
    ASM_REWRITE_TAC[EQT_ELIM(PRIME_CONV `prime 3`);
                    EQT_ELIM(PRIME_CONV `prime 2`)] THEN
    DISJ2_TAC THEN EXISTS_TAC `v:real->real` THEN ASM_REWRITE_TAC[]]);;

the_interface := cbd_tower_join_saved_interface;;
type_invention_error := cbd_tower_join_saved_tie;;
