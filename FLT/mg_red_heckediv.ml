(* ========================================================================= *)
(* The Hecke correspondence T_l of X_H(M) on the divisor of a function.      *)
(*                                                                           *)
(* Over an algebraically closed field k algebraic over the rationals, for a  *)
(* prime l not dividing M: if d is the divisor of a function y of the field  *)
(* of X_H(M), then T_l d (the pushforward along alpha of the pullback along  *)
(* beta) is the divisor of the norm along alpha of beta y                    *)
(* (HECKE_DIV_H_BAR_PRINCIPAL_NORM): the pullback of the divisor of y is     *)
(* the divisor of beta y, and the extension along alpha is finite of degree  *)
(* l + 1 and separable (characteristic 0), so the pushforward of a           *)
(* principal divisor is the divisor of the norm.                             *)
(* ========================================================================= *)

let mg_red_heckediv_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_hecke.ml";;
type_invention_error := true;;

let mg_red_heckediv_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

let HECKE_DIV_H_BAR_PRINCIPAL_NORM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l
     (y:((1->num)->B)#((1->num)->B)->bool) d.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        prime l /\ ~(l divides M) /\
        hecke_diamond_inputs_h_all k h M H /\
        y IN ring_carrier (laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) /\
        d IN group_carrier (free_abelian_group {w | curve_place
            (k,laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) (laurent_const (k:B ring)) w}) /\
        (!w. curve_place (k,laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) (laurent_const (k:B ring)) w
             ==> dest_frag d w = curve_ord (laurent_base_change
                 (rational_field,k) (h:real->B) (xh_function_field M H)) w y)
        ==> !v. curve_place (k,laurent_base_change (rational_field,k)
            (h:real->B) (xh_function_field M H)) (laurent_const (k:B ring)) v
                ==> dest_frag (hecke_div_h_bar k h M H l d) v =
                    curve_ord (laurent_base_change (rational_field,k)
                        (h:real->B) (xh_function_field M H)) v (algebra_norm
                        (laurent_base_change (rational_field,k) (h:real->B)
                        (xh_function_field M H),laurent_base_change
                        (rational_field,k) (h:real->B) (xh_top_function_field_c
                        rational_field M H (M * l))) (hecke_alpha_h_bar (k:B
                        ring) M H l) (hecke_beta_h_bar (k:B ring) M H l y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_FUNCTION_FIELD_BAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (map (fun i -> el i (CONJUNCTS th)) [0;1;2])) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    HECKE_DIAMOND_INPUTS_H_ALL_HECKE_INPUTS_H_ALONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [hecke_inputs_h_along] th) in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 5 cs]) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    FINRANK_ALONG_HECKE_ALPHA_H_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[hecke_div_h_bar] THEN
  ABBREV_TAC `XB:(((1->num)->B)#((1->num)->B)->bool)ring = laurent_base_change
      (rational_field,k) (h:real->B) (xh_function_field M H)` THEN
  ABBREV_TAC `XT:(((1->num)->B)#((1->num)->B)->bool)ring = laurent_base_change
      (rational_field,k) (h:real->B) (xh_top_function_field_c rational_field M
      H (M * l))` THEN
  SUBGOAL_THEN `field (XB:(((1->num)->B)#((1->num)->B)->bool)ring)` ASSUME_TAC
      THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension
      (XB:(((1->num)->B)#((1->num)->B)->bool)ring,XT:(((1->num)->B)#((1->num)->
      B)->bool)ring) (hecke_alpha_h_bar (k:B ring) M H l)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`hecke_alpha_h_bar (k:B ring) M H l`;
       `XB:(((1->num)->B)#((1->num)->B)->bool)ring`;
       `XT:(((1->num)->B)#((1->num)->B)->bool)ring`] EXTENSION_DEGREE_EQ_0)
       THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC ALGEBRAIC_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `separable_extension
      (XB:(((1->num)->B)#((1->num)->B)->bool)ring,XT:(((1->num)->B)#((1->num)->
      B)->bool)ring) (hecke_alpha_h_bar (k:B ring) M H l)` ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `XB:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `laurent_const (k:B ring)`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                 FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k ==> hecke_alpha_h_bar (k:B ring) M H l
       (laurent_const (k:B ring) c) = hecke_beta_h_bar (k:B ring) M H l
       (laurent_const (k:B ring) c)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hecke_alpha_h_bar; hecke_beta_h_bar; hecke_beta_h_bar_of;
                    hecke_beta_h_bar_ring_hom_of] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k:B ring,XT:(((1->num)->B)#((1->num)->B)->bool)ring)
       (hecke_alpha_h_bar (k:B ring) M H l o laurent_const (k:B ring)) w <=>
        curve_place (k:B ring,XT:(((1->num)->B)#((1->num)->B)->bool)ring)
            (hecke_beta_h_bar (k:B ring) M H l o laurent_const (k:B ring)) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_place; o_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `XB:(((1->num)->B)#((1->num)->B)->bool)ring`;
       `XT:(((1->num)->B)#((1->num)->B)->bool)ring`; `laurent_const (k:B
       ring)`; `hecke_beta_h_bar (k:B ring) M H l`;
       `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `XB:(((1->num)->B)#((1->num)->B)->bool)ring`;
       `XT:(((1->num)->B)#((1->num)->B)->bool)ring`; `laurent_const (k:B
       ring)`; `hecke_alpha_h_bar (k:B ring) M H l`; `hecke_beta_h_bar (k:B
       ring) M H l (y:((1->num)->B)#((1->num)->B)->bool)`;
       `curve_divisor_pullback (k:B
       ring,XB:(((1->num)->B)#((1->num)->B)->bool)ring,XT:(((1->num)->B)#((1->
       num)->B)->bool)ring) (laurent_const (k:B ring)) (hecke_beta_h_bar (k:B
       ring) M H l) d`]
   CURVE_DIVISOR_PUSHFORWARD_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
         `XB:(((1->num)->B)#((1->num)->B)->bool)ring` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `w:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC
          THEN
      MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_ORD THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

the_interface := mg_red_heckediv_saved_interface;;
type_invention_error := mg_red_heckediv_saved_tie;;
