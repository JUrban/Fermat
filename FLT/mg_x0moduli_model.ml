(* ========================================================================= *)
(* THE FUNCTION FIELD OF X_0(M) INSIDE AN ALGEBRAICALLY CLOSED FIELD THAT IS *)
(* ALGEBRAIC OVER k(t): THE MODEL.                                           *)
(*                                                                           *)
(* For an algebraically closed field k and M not 0 in k there are an         *)
(* algebraically closed field l over k, an element t of l transcendental     *)
(* over k with l algebraic over k(t) (the setting of the reduction theorem   *)
(* of FLT/ecofjplacered.ml), a homomorphism ps over k of the function        *)
(* field of X_0(M) into l with ps j = t, and a cyclic subgroup C of size M   *)
(* of the curve ec_ofj l t of invariant t such that ps (j(q^d)) is the       *)
(* invariant of the quotient of that curve by the subgroup of size d of C,   *)
(* for every d dividing M:                                                   *)
(*  - X0_FUNCTION_FIELD_TORSION_MODEL_GEN: inside every algebraically        *)
(*    closed field over the field of Laurent series over k, with ps the      *)
(*    given embedding;                                                       *)
(*  - X0_FUNCTION_FIELD_TORSION_MODEL: with l of the type of an algebraic    *)
(*    closure of the field of Laurent series.                                *)
(*                                                                           *)
(* The proofs: FLT/mg_x0moduli_tate.ml gives l, t, C (the multiples of       *)
(* the image of the point of order M of the Tate curve with toric            *)
(* multiples) and for a subgroup H of size d of C a subgroup H' of the Tate  *)
(* curve with the same invariant of the quotient; that invariant is j(q^d)   *)
(* by MODULAR_VELU_JINV_TATELAURENT of FLT/mg_tatequot.ml. M = 1 does        *)
(* not need it (X0_FUNCTION_FIELD_TORSION_MODEL_ONE).                        *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface is restored at the end.                        *)
(* ========================================================================= *)

let mg_x0moduli_model_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tate_torsion.ml";;
needs "FLT/modcurve_tatej.ml";;
type_invention_error := false;;
needs "FLT/mg_tatevelu_sums.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatecoeffmap.ml";;
needs "FLT/mg_tatevelu_orbit.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_tate.ml";;
type_invention_error := false;;
needs "FLT/mg_tatequot.ml";;

let mg_x0moduli_model_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The model inside an algebraically closed field l0 over the field of       *)
(* Laurent series (by f): ps is f.                                           *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_TORSION_MODEL_GEN = prove
 (`!(k:A ring) (l0:B ring) f M.
     algebraically_closed_field k /\ algebraically_closed_field l0 /\
     field_extension (laurent_field k,l0) f /\
     ~(M = 0) /\ ~(ring_of_num k M = ring_0 k)
     ==> ?(l:B ring) h t ps C.
            algebraically_closed_field l /\ field_extension (k,l) h /\
            transcendental_over (k,l) h t /\
            algebraic_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
            ring_homomorphism (x0_function_field k M,l) ps /\
            (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
            ps (modular_jq k) = t /\
            C subgroup_of ec_group (ec_ofj l t) /\
            cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) C) /\
            C HAS_SIZE M /\
            (!d H. d divides M /\
                   H subgroup_of ec_group (ec_ofj l t) /\ H SUBSET C /\
                   H HAS_SIZE d /\
                   laurent_qexpand k d (modular_jq k) IN
                   ring_carrier (x0_function_field k M)
                   ==> ps (laurent_qexpand k d (modular_jq k)) =
                       ec_jinv (ec_velu (ec_ofj l t) H))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `M = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l0:B ring`; `f:(((1->num)->A)#((1->num)->A)->bool)->B`]
     X0_FUNCTION_FIELD_TORSION_MODEL_ONE) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`l:B ring`; `h:A->B`; `t:B`; `C:(B#B)option->bool`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `h:A->B`; `t:B`;
      `f:(((1->num)->A)#((1->num)->A)->bool)->B`;
      `C:(B#B)option->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= M` ASSUME_TAC THENL
   [UNDISCH_TAC `~(M = 1)` THEN UNDISCH_TAC `~(M = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l0:B ring) /\
    ring_homomorphism (laurent_field k,l0) f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `field_extension (laurent_field (k:A ring),l0:B ring) f` THEN
    REWRITE_TAC[field_extension; ring_monomorphism] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:B ring`; `f:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `M:num`] X0_FUNCTION_FIELD_TORSION_MODEL_CORE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`l:B ring`; `h:A->B`; `t:B`; `zt:A`; `P:(B#B)option`;
    `C:(B#B)option->bool`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `h:A->B`; `t:B`;
    `f:(((1->num)->A)#((1->num)->A)->bool)->B`; `C:(B#B)option->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `H:(B#B)option->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:num`; `H:(B#B)option->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H':(B#B)option->bool` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MODULAR_VELU_JINV_TATELAURENT THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `zt:A`; `P:(B#B)option`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The model with l of the type of an algebraic closure of the field of      *)
(* Laurent series over k.                                                    *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_TORSION_MODEL = prove
 (`!(k:A ring) M.
     algebraically_closed_field k /\ ~(M = 0) /\
     ~(ring_of_num k M = ring_0 k)
     ==> ?(l:((((1->num)->A)#((1->num)->A)->bool)#num) ring) h t ps C.
            algebraically_closed_field l /\ field_extension (k,l) h /\
            transcendental_over (k,l) h t /\
            algebraic_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
            ring_homomorphism (x0_function_field k M,l) ps /\
            (!c. c IN ring_carrier k ==> ps (laurent_const k c) = h c) /\
            ps (modular_jq k) = t /\
            C subgroup_of ec_group (ec_ofj l t) /\
            cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) C) /\
            C HAS_SIZE M /\
            (!d H. d divides M /\
                   H subgroup_of ec_group (ec_ofj l t) /\ H SUBSET C /\
                   H HAS_SIZE d /\
                   laurent_qexpand k d (modular_jq k) IN
                   ring_carrier (x0_function_field k M)
                   ==> ps (laurent_qexpand k d (modular_jq k)) =
                       ec_jinv (ec_velu (ec_ofj l t) H))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(MATCH_MP ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH
   (CONJUNCT1(MATCH_MP LAURENT_FIELD (ASSUME `field (k:A ring)`)))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  MATCH_MP_TAC(INST_TYPE
   [`:(((1->num)->A)#((1->num)->A)->bool)#num`,`:B`]
   X0_FUNCTION_FIELD_TORSION_MODEL_GEN) THEN
  ASM_MESON_TAC[]);;

the_interface := mg_x0moduli_model_saved_interface;;
type_invention_error := mg_x0moduli_model_saved_tie;;
