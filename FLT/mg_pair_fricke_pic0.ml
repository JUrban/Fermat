(* ========================================================================= *)
(* The Fricke automorphism of X_H(M) on the Jacobian: the involution and the *)
(* law for the Frobenius elements.                                           *)
(*                                                                           *)
(* An automorphism s of the function field of X_H(M) over k acts on the      *)
(* divisor classes by IMAGE (frag_extend (frag_of o IMAGE s)). These actions *)
(* compose as the automorphisms do (IMAGE_FRAG_EXTEND_IMAGE_COMPOSE), and on *)
(* a class of the Jacobian they depend on the values of s on the field only  *)
(* (XH_PIC0_IMAGE_EQ, XH_PIC0_IMAGE_ID): an identity between automorphisms   *)
(* of the field passes to the Jacobian.                                      *)
(*                                                                           *)
(* For an automorphism wf of the field that is an involution, the action on  *)
(* the Jacobian is an involution (FRICKE_PIC0_INVOLUTION). If wf satisfies   *)
(* the Galois law of the Fricke automorphism (FRICKE_AUT_XH of               *)
(* FLT/mg_pair_fricke_aut.ml: wf o sg = sg o <c> o wf for sg acting on       *)
(* the M-th roots of unity as z |-> z^c), then for a Frobenius element sg at *)
(* a prime l not dividing M the actions satisfy Wf o Sg = Sg o <l> o Wf      *)
(* (FRICKE_PIC0_FROBENIUS), since such an element raises the M-th roots of   *)
(* unity to the power l. An algebraically closed field that is algebraic     *)
(* over the rationals embeds into the complex numbers                        *)
(* (ALGEBRAIC_CLOSURE_RATIONAL_COMPLEX_EMBEDDING), so the Fricke             *)
(* automorphism exists with these two laws (FRICKE_AUT_XH_PIC0).             *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

let mg_pair_fricke_pic0_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pair_fricke_aut.ml";;
prioritize_int();; prioritize_num();; prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/complexconj.ml";;
prioritize_complex();; prioritize_int();; prioritize_real();;
type_invention_error := false;;
needs "FLT/valuationtr23.ml";;
type_invention_error := true;;

let mg_pair_fricke_pic0_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The actions of two maps on sets of divisors compose.                      *)
(* ------------------------------------------------------------------------- *)

let IMAGE_FRAG_EXTEND_IMAGE_COMPOSE = prove
 (`!(s:A->A) (t:A->A) (x:(A->bool)frag->bool).
     IMAGE (frag_extend (frag_of o IMAGE s))
           (IMAGE (frag_extend (frag_of o IMAGE t)) x) =
     IMAGE (frag_extend (frag_of o IMAGE (s o t))) x`,
  REWRITE_TAC[GSYM IMAGE_o; FRAG_EXTEND_IMAGE_COMPOSE]);;

(* ------------------------------------------------------------------------- *)
(* An algebraically closed field that is algebraic over the rationals embeds *)
(* into the complex numbers.                                                 *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_CLOSURE_RATIONAL_COMPLEX_EMBEDDING = prove
 (`!(k:B ring) (h:real->B).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h
     ==> ?iota. ring_monomorphism (k,complex_ring) iota`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP QBAR_SETTING_ALGEBRAIC_CLOSURE_RATIONAL) THEN
  REWRITE_TAC[QBAR_SETTING_ALGEBRAIC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP QBAR_COMPLEX_CONJUGATION) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->B` (X_CHOOSE_THEN `e:B->complex`
    (ASSUME_TAC o CONJUNCT1))) THEN
  EXISTS_TAC `e:B->complex` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Maps of the function field of X_H(M) acting on the Jacobian.              *)
(* ========================================================================= *)

let XH_PIC0_IMAGE_EQ = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool)
    (s:(((1->num)->B)#((1->num)->B)->bool)->C) t x.
     field k /\
     (!y. y IN ring_carrier
                (laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
          ==> s y = t y) /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> IMAGE (frag_extend (frag_of o IMAGE s)) x =
         IMAGE (frag_extend (frag_of o IMAGE t)) x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!y. y IN s ==> (f:A->B) y = gg y) ==> IMAGE f s = IMAGE gg s`) THEN
  X_GEN_TAC `e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag` THEN
  DISCH_TAC THEN MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `p:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(SET_RULE
   `(!y. y IN s ==> (f:A->B) y = gg y) ==> IMAGE f s = IMAGE gg s`) THEN
  X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                 `x:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`;
                 `e:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
                 `p:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    XH_PIC0_DIVISOR_PLACES) THEN
  ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]);;

let XH_PIC0_IMAGE_ID = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) s x.
     field k /\
     (!y. y IN ring_carrier
                (laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
          ==> s y = y) /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> IMAGE (frag_extend (frag_of o IMAGE s)) x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                 `s:(((1->num)->B)#((1->num)->B)->bool)->
                    (((1->num)->B)#((1->num)->B)->bool)`;
                 `I:(((1->num)->B)#((1->num)->B)->bool)->
                    (((1->num)->B)#((1->num)->B)->bool)`;
                 `x:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
    XH_PIC0_IMAGE_EQ) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF; IMAGE_I; ETA_AX] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; GSYM FRAG_EXPANSION] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* The Fricke automorphism on the Jacobian.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An involution of the field acts on the Jacobian as an involution.         *)
(* ------------------------------------------------------------------------- *)

let FRICKE_PIC0_INVOLUTION = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) wf x.
     field k /\
     (!y. y IN ring_carrier
                (laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
          ==> wf(wf y) = y) /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> IMAGE (frag_extend (frag_of o IMAGE wf))
          (IMAGE (frag_extend (frag_of o IMAGE wf)) x) = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IMAGE_FRAG_EXTEND_IMAGE_COMPOSE] THEN
  MATCH_MP_TAC XH_PIC0_IMAGE_ID THEN
  MAP_EVERY EXISTS_TAC [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`] THEN
  ASM_REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The law for a Frobenius element sg at a prime l that does not divide M,   *)
(* from the Galois law of the automorphism wf of the field: on the Jacobian  *)
(* Wf o Sg = Sg o <l> o Wf.                                                  *)
(* ------------------------------------------------------------------------- *)

let FRICKE_PIC0_FROBENIUS = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) wf l v m sg x.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     (!sg c x.
        (?s. s IN group_carrier
                   (galois_group
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) /\
             is_diamond_aut_h_bar k h M H c s) /\
        sg IN group_carrier(galois_group (rational_field,k) h) /\
        (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
             ==> sg z = ring_pow k z c) /\
        x IN ring_carrier
              (laurent_base_change (rational_field,k) h
                 (xh_function_field M H))
        ==> wf (laurent_coeffmap (k,k) sg x) =
            laurent_coeffmap (k,k) sg
             (diamond_aut_h_bar k h M H c (wf x))) /\
     prime l /\ ~(l divides M) /\
     valuation_lies_over k (v,m) l /\
     sg IN group_carrier(galois_group (rational_field,k) h) /\
     is_frobenius_at (rational_field,k) h (v,m) l sg /\
     x IN group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))
     ==> IMAGE (frag_extend (frag_of o IMAGE wf))
          (IMAGE (frag_extend
            (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x) =
         IMAGE (frag_extend
           (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
          (diamond_h_bar k h M H l
            (IMAGE (frag_extend (frag_of o IMAGE wf)) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[diamond_h_bar; IMAGE_FRAG_EXTEND_IMAGE_COMPOSE] THEN
  MATCH_MP_TAC XH_PIC0_IMAGE_EQ THEN
  MAP_EVERY EXISTS_TAC [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`] THEN
  ASM_REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EXISTS_IS_DIAMOND_AUT_H_BAR THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rational_field`; `k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
      `l:num`; `M:num`; `sg:B->B`; `z:B`]
     IS_FROBENIUS_AT_ROOT_OF_UNITY_NOT_DIVIDES) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke automorphism of the function field of X_H(M) over k with its   *)
(* slash property, and on the Jacobian its involution and its law for the    *)
(* Frobenius elements.                                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_pair_fricke_pic0_saved_interface;;
type_invention_error := mg_pair_fricke_pic0_saved_tie;;
