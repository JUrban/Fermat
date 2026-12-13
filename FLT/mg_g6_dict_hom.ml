(* ========================================================================= *)
(* The Kummer residue rho of torsion classes of J_1(M) at a prime q that     *)
(* divides M exactly once is a homomorphism.                                 *)
(*                                                                           *)
(* G6_RHO_HOM: if gr and gr' are Kummer residues of the classes y and y' at  *)
(* the level p^e, then gr gr' is a Kummer residue of y y' (by G6D_RHO_MUL    *)
(* alone), and the inverse of gr in the Igusa                                *)
(* field is a Kummer residue of the inverse of y: the inverse of gr in       *)
(* kf((t)) is one (G6D_RHO_INV), and the two inverses agree because gr is a  *)
(* nonzero element of the Igusa field (G6_RHO_WELL,                          *)
(* X1_FUNCTION_FIELD_C_INV).                                                 *)
(*                                                                           *)
(* The second clause rests on G6_KR of FLT/mg_g6_kr.ml and G6_IG of          *)
(* FLT/mg_g6_gauss_ig.ml through G6_RHO_WELL.                                *)
(* ========================================================================= *)

let mg_g6_dict_hom_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_well.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_dict_mul.ml";;
type_invention_error := mg_g6_dict_hom_saved_tie;;

let mg_g6_dict_hom_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let G6_RHO_HOM = prove
 (`!(k:B ring) (h:real->B) M q v m (c:C ring) hq em (kf:D ring) (pr:C->D)
    p e y y' gr gr'.
     g6_setting (k,h) (M,q) (v,m) (c,hq) em (kf,pr) /\
     prime p /\ ~(p = q) /\
     g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y gr /\
     g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e) y' gr'
     ==> g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e)
           (group_mul (jone k h M) y y')
           (ring_mul (x1_function_field_c kf M) gr gr') /\
         g6_rho (k,h) (M,q) (c,hq) em (kf,pr) (p EXP e)
           (group_inv (jone k h M) y)
           (ring_inv (x1_function_field_c kf M) gr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC G6D_RHO_MUL THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `c:C ring`; `hq:g6d_qp->C`; `em:B->C`; `kf:D ring`; `pr:C->D`;
    `p:num`; `e:num`; `y:(g6d_lb->bool)frag->bool`;
    `gr:((1->num)->D)#((1->num)->D)->bool`;
    `gr:((1->num)->D)#((1->num)->D)->bool`] G6_RHO_WELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (kf:D ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [g6_setting]) THEN
    REWRITE_TAC[valuation_residue_map] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:D ring`; `M:num`; `gr:((1->num)->D)#((1->num)->D)->bool`]
   X1_FUNCTION_FIELD_C_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC G6D_RHO_INV THEN
  MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN ASM_REWRITE_TAC[]);;

the_interface := mg_g6_dict_hom_saved_interface;;
type_invention_error := mg_g6_dict_hom_saved_tie;;
