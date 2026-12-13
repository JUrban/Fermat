(* ========================================================================= *)
(* The reduction of q-expansions is onto on the classes of degree zero.      *)
(*                                                                           *)
(* k an algebraic closure of the rationals, v a valuation ring of k with     *)
(* maximal ideal m, G a subgroup of finite index of SL2(Z) that contains     *)
(* the translation. Under the reduction inputs every class of degree zero    *)
(* of the q-expansion function field of G over the residue field is the      *)
(* reduction of a class of the field over k                                  *)
(* (REDUCTION_QEXP_MOD_L_SURJECTIVE): the reduction is the map of classes    *)
(* of a constant reduction                                                   *)
(* (EXISTS_CONSTANT_REDUCTION_PIC0_MAP_EQ_REDUCTION_QEXP_MOD_L,              *)
(* FLT/mg_red_const.ml), and such a map is onto                              *)
(* (CURVE_CONSTANT_REDUCTION_PIC0_SURJECTIVE, FLT/curvebcreduction.ml).      *)
(*                                                                           *)
(* Where the q-expansion function field of G over a field k is the full      *)
(* function field of level n, the classes of degree zero and the             *)
(* pushforward and the pullback along f(q) -> f(q^l) are those of            *)
(* FLT/jzerofrobmodl.ml (QEXP_FROBENIUS_MOD_L_EQ_OF_FIELD_EQ).               *)
(* ========================================================================= *)

let mg_red_surj_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_const.ml";;
type_invention_error := false;;
needs "FLT/mg_red_galois.ml";;
type_invention_error := false;;
needs "FLT/jzerofrobmodl.ml";;

let mg_red_surj_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Where the q-expansion function field of G over k is the full function     *)
(* field of level n, the classes of degree zero and the pushforward and the  *)
(* pullback along f(q) -> f(q^l) are those of FLT/jzerofrobmodl.ml: the      *)
(* definitions agree word for word.                                          *)
(* ------------------------------------------------------------------------- *)

let QEXP_FROBENIUS_MOD_L_EQ_OF_FIELD_EQ = prove
 (`!(k:A ring) (G:mat2->bool) n l.
        qexp_function_field_c k G = x0_function_field_full k n
        ==> curve_pic0 (k,qexp_function_field_c k G) (laurent_const k) =
            jzero_c k n /\
            qexp_frobenius_pushforward_mod_l k G l =
            frobenius_pushforward_modl k n l /\
            qexp_frobenius_pullback_mod_l k G l =
            frobenius_pullback_modl k n l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[qexp_frobenius_pushforward_mod_l;
                  qexp_frobenius_pullback_mod_l;
                  frobenius_pushforward_modl; frobenius_pullback_modl;
                  qexp_frobenius_inputs_mod_l; frobenius_inputs_modl;
                  jzero_c]);;

(* The variables of the classes of J_0(N) over a field on the type B, of a   *)
(* valuation ring of the field of functions and of its residue map.          *)

let mg_j0_x =
  mk_var("x",
   `:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;

let mg_j0_w =
  mk_var("w",`:(((1->num)->B)#((1->num)->B)->bool)->bool`);;

let mg_j0_r =
  mk_var("r",
   `:(((1->num)->B)#((1->num)->B)->bool)->
     (((1->num)->(B->bool))#((1->num)->(B->bool))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* The reduction of q-expansions is onto on the classes of degree zero:      *)
(* under the reduction inputs it is the map of classes of a constant         *)
(* reduction (EXISTS_CONSTANT_REDUCTION_PIC0_MAP_EQ_REDUCTION_QEXP_MOD_L),   *)
(* and such a map is onto (CURVE_CONSTANT_REDUCTION_PIC0_SURJECTIVE,         *)
(* FLT/curvebcreduction.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

let REDUCTION_QEXP_MOD_L_SURJECTIVE =
  let onto = prove
   (`!(f:A->B) s t. IMAGE f s = t ==> !u. u IN t ==> ?y. y IN s /\ f y = u`,
    SET_TAC[]) in
  prove
 (`!(k:B ring) (h:real->B) v m G.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G /\
        reduction_inputs_qexp_mod_l k h (v,m) G
        ==> !y. y IN group_carrier
                      (curve_pic0
                        (quotient_ring (subring_generated k v) m,
                         qexp_function_field_c
                           (quotient_ring (subring_generated k v) m) G)
                        (laurent_const
                          (quotient_ring (subring_generated k v) m)))
                ==> ?x. x IN group_carrier
                              (curve_pic0
                                (k,laurent_base_change (rational_field,k) h
                                     (qexp_function_field_c rational_field G))
                                (laurent_const k)) /\
                        reduction_qexp_mod_l k h (v,m) G x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_QUOTIENT_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
                 `G:mat2->bool`] QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `field (qexp_function_field_c (k:B ring) G)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `field_extension (k:B ring,qexp_function_field_c k G)
        (laurent_const k)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_has_principal_divisors (k:B ring,qexp_function_field_c k G)
      (laurent_const k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_over (k:B ring,qexp_function_field_c k G) (laurent_const k)` THEN
    SIMP_TAC[curve_over];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `G:mat2->bool`]
    EXISTS_CONSTANT_REDUCTION_PIC0_MAP_EQ_REDUCTION_QEXP_MOD_L) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN mg_j0_w (X_CHOOSE_THEN mg_j0_r
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(fun th ->
    let cj = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] th) in
    ASSUME_TAC(el 0 cj) THEN ASSUME_TAC(el 2 cj) THEN
    ASSUME_TAC(MATCH_MP onto (el 3 cj))) THEN
  MATCH_MP_TAC CURVE_CONSTANT_REDUCTION_PIC0_SURJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [mg_j0_w; mg_j0_r;
    `place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m) G`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

the_interface := mg_red_surj_saved_interface;;
type_invention_error := mg_red_surj_saved_tie;;
