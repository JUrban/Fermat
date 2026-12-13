(* ========================================================================= *)
(* Good reduction of a function field at almost all valuations of an         *)
(* algebraically closed constant field: off a finite set of constants, a     *)
(* valuation of k has exactly one regular prolongation to l with x integral  *)
(* and transcendental residue, and it has full residue degree                *)
(* (REGULAR_PROLONGATION_ALGCLOSED_EXISTS_UNIQUE_OFF_FINITE).                *)
(* A regular prolongation whose residue field is not algebraic over an       *)
(* algebraically closed residue field kb of v gives a curve over kb          *)
(* (REGULAR_PROLONGATION_RESIDUE_CURVE_OVER).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "FLT/curveprolong.ml";;
needs "FLT/curvecurve.ml";;
needs "Algebra/nullstellensatz.ml";;

(* k algebraically closed, l finite over k(x) for some x transcendental over *)
(* k, and a regular prolongation (w,r) of v whose residue field kb =         *)
(* subfield_generated fb (IMAGE s v) is algebraically closed, with fb not    *)
(* algebraic over kb: then fb is a curve over kb, finitely generated over    *)
(* kb, and finite over kb(t) for some t transcendental over kb (t = r f for  *)
(* an f given by                                                             *)
(* REGULAR_PROLONGATIONS_EXISTS_FORALL_TRANSCENDENTAL_RESIDUE).              *)
let REGULAR_PROLONGATION_RESIDUE_CURVE_OVER = prove
 (`!(k:A ring) (l:B ring) h v (fb:C ring) s w r.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v))) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        algebraically_closed_field (subfield_generated fb (IMAGE s v)) /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I) /\
        ~algebraic_extension (subfield_generated fb (IMAGE s v),fb) I
        ==> curve_over (subfield_generated fb (IMAGE s v),fb) I /\
            finitely_generated_extension
             (subfield_generated fb (IMAGE s v),fb) I /\
            ?t. transcendental_over
                 (subfield_generated fb (IMAGE s v),fb) I t /\
                finite_extension
                 (subfield_generated fb (t INSERT IMAGE s v),fb) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                 `(\i:1. (fb:C ring))`; `(\i:1. (s:A->C))`;
                 `(\i:1. (w:B->bool))`; `(\i:1. (r:B->C))`; `{one}`; `x:B`]
    REGULAR_PROLONGATIONS_EXISTS_FORALL_TRANSCENDENTAL_RESIDUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2; IMP_CONJ] THEN
    MESON_TAC[];
    REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2]] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
    REGULAR_PROLONGATION_RESIDUE_DEGREE_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated fb (IMAGE (s:A->C) v),fb) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated fb
       ((r:B->C) f INSERT
        IMAGE I (ring_carrier(subfield_generated fb (IMAGE (s:A->C) v)))),
      fb) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I; SUBFIELD_GENERATED_INSERT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `(r:B->C) f` THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `(r:B->C) f` THEN ASM_SMT_TAC[transcendental_over];
    EXISTS_TAC `(r:B->C) f` THEN ASM_REWRITE_TAC[]]);;
