(* ========================================================================= *)
(* The modular unit on the two charts of X_0(N q).                           *)
(*                                                                           *)
(* In the setting of FLT/mg_x0model_explicit.ml (a prime q not dividing      *)
(* N, a valuation ring v over q, a prolongation tuple that is a model with   *)
(* its laws) let u be the modular unit Delta(z) / Delta(q z) with            *)
(* coefficients in k0 and u' = q^12 / u. This file proves what the degree    *)
(* laws on the new fibres need of them:                                      *)
(*  - u and u' lie in both charts; the Atkin-Lehner automorphism exchanges   *)
(*    them; the first residue of u is not zero and its second residue is     *)
(*    zero, and the other way round for u'; u u' is the constant q^12, an    *)
(*    element of v that is not a unit (X0NQ_MODULAR_UNIT_BASICS);            *)
(*  - u and u' have neither zero nor pole at a place of level N q where j    *)
(*    is regular, in particular at the places whose first reduction is       *)
(*    affine (X0NQ_MODULAR_UNIT_ORD_OVER_AFFINE);                            *)
(*  - the compensations: for every function f other than zero some           *)
(*    f^n u^j with n positive is a unit of the second chart, and some        *)
(*    f^n u'^j is a unit of the first chart                                  *)
(*    (X0NQ_MODULAR_UNIT_COMPENSATION).                                      *)
(*                                                                           *)
(* How the proofs go. The second chart of a prolongation tuple is the first  *)
(* chart carried over by the Atkin-Lehner automorphism                       *)
(* (X0NQ_TUPLE_SND_ATKIN_LEHNER), and that automorphism maps u to q^12 / u   *)
(* (X0NQ_MODULAR_UNIT_ATKIN_LEHNER, from the statement over the rationals).  *)
(* The theorem on the first integers puts u into the first chart with        *)
(* residue not zero, so u is a unit there and u' lies in it with residue     *)
(* zero, q being zero in the residue field; the automorphism then gives the  *)
(* second chart. The compensation for the second chart is the theorem on     *)
(* powers; the one for the first chart is that theorem applied to the        *)
(* inverse image of f under the automorphism.                                *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_unit_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_fullchartlaws.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesord.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickefullqexp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0gen.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_constredgauss.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frickejline.ml";;
type_invention_error := false;;
needs "FLT/atkinlehnerunitseries.ml";;
type_invention_error := false;;
needs "FLT/mg_modular_unit_residue.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_frame.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;

let mg_x0model_unit_saved_interface = !the_interface;;
prioritize_num();;

(* Typed variables for the instantiations below: functions of level N q.     *)
let x7c_vu = mk_var("u",x7b_sb_ty) and x7c_vu' = mk_var("u'",x7b_sb_ty);;
let x7c_vf = mk_var("f",x7b_sb_ty) and x7c_vg = mk_var("g",x7b_sb_ty);;

(* A theorem with its outer variables kept, the last one (the last two)      *)
(* replaced by the given terms.                                              *)
let x7c_spec_last tm th =
  let vs,_ = strip_forall(concl th) in
  SPEC tm (SPECL (butlast vs) th);;

let x7c_spec_last2 tm1 tm2 th =
  let vs,_ = strip_forall(concl th) in
  SPECL [tm1; tm2] (SPECL (butlast(butlast vs)) th);;

(* Use an implication whose antecedent holds by the assumptions.             *)
let x7c_use th (ttac:thm_tactic) =
  MP_TAC th THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN ttac;;

(* The setting as assumptions: its clauses (those on Ws left out), the       *)
(* setting itself, v as a valuation ring and a subring, the embedding of the *)
(* rationals as a monomorphism and a homomorphism, q not zero.               *)
let x7c_setting_tac : thm_tactic = fun th ->
  let ths = CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
  let vs = CONJUNCT1(REWRITE_RULE[valuation_lies_over] (el 5 ths)) in
  let fe = CONJUNCT1(REWRITE_RULE[algebraic_extension] (el 2 ths)) in
  let mono = MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM fe in
  MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) ((0--19) @ (22--25))) THEN
  ASSUME_TAC th THEN ASSUME_TAC vs THEN
  ASSUME_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[valuation_subring] vs))) THEN
  ASSUME_TAC mono THEN
  ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ring_monomorphism] mono)) THEN
  ASSUME_TAC(MATCH_MP PRIME_IMP_NZ (el 3 ths));;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A valuation ring v of a field k0 of characteristic zero that lies over a  *)
(* prime q: a positive power of q is a nonzero element of v that is not a    *)
(* unit of v.                                                                *)
(* ------------------------------------------------------------------------- *)

let VALUATION_LIES_OVER_POW_NONUNIT = prove
 (`!(k0:B ring) (hq:real->B) v m q n.
        field k0 /\ ring_monomorphism(rational_field,k0) hq /\
        valuation_lies_over k0 (v,m) q /\ ~(q = 0) /\ ~(n = 0)
        ==> hq(&q pow n) IN v /\ ~(hq(&q pow n) = ring_0 k0) /\
            ~(ring_inv k0 (hq(&q pow n)) IN v)`,
  let ipow = prove
   (`!(r:B ring) s j a n.
        ring_ideal (subring_generated r s) j /\ a IN j /\ ~(n = 0)
        ==> ring_pow r a n IN j`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[NOT_SUC; ring_pow] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated (r:B ring) s`; `j:B->bool`; `a:B`;
                   `ring_pow (r:B ring) a n`] IN_RING_IDEAL_RMUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    ASM_SMT_TAC[ring_ideal; SUBSET]) in
  let qpow = prove
   (`!(k0:B ring) v m q n.
        valuation_lies_over k0 (v,m) q /\ ~(n = 0) /\
        ~(ring_pow k0 (ring_of_num k0 q) n = ring_0 k0)
        ==> ring_pow k0 (ring_of_num k0 q) n IN v /\
            ~(ring_inv k0 (ring_pow k0 (ring_of_num k0 q) n) IN v)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      let c = CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th) in
      ASSUME_TAC(el 0 c) THEN ASSUME_TAC(el 1 c)) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_UNIT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "DJ")) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
    SUBGOAL_THEN `(m:B->bool) SUBSET v` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_ideal]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `c = ring_pow (k0:B ring) (ring_of_num k0 q) n` THEN
    SUBGOAL_THEN `(c:B) IN m` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN MATCH_MP_TAC ipow THEN
      EXISTS_TAC `v:B->bool` THEN
      ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_TAC THEN REMOVE_THEN "DJ" MP_TAC THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `c:B`) THEN
    ASM_REWRITE_TAC[ring_unit; CONJUNCT2 SUBRING_GENERATED] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    EXISTS_TAC `ring_inv (k0:B ring) c` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "c" THEN SIMP_TAC[RING_POW; RING_OF_NUM]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `~((hq:real->B)(&q pow n) = ring_0 k0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`;
                   `&q pow n`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[IN_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_CLOSED] THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(hq:real->B)(&q pow n) = ring_pow k0 (ring_of_num k0 q) n`
  SUBST_ALL_TAC THENL
   [FIRST_ASSUM(fun hom ->
      MP_TAC(SPEC `q:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM hom)) THEN
      MP_TAC(SPECL [`ring_of_num rational_field q`; `n:num`]
        (MATCH_MP RING_HOMOMORPHISM_POW hom))) THEN
    REWRITE_TAC[RING_OF_NUM; RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD;
                RATIONAL_CLOSED] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC qpow THEN
  EXISTS_TAC `m:B->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two regular prolongations with the same ring have the same kernel.        *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SAME_KERNEL = prove
 (`!k l (h:A->B) v (fb:C ring) s r (fb':D ring) s' r' w.
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        regular_prolongation (k,l) h v (fb',s') (w,r')
        ==> !x. x IN w ==> (r x = ring_0 fb <=> r' x = ring_0 fb')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o el 4 o CONJUNCTS) (MP_TAC o el 4 o CONJUNCTS)) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The field of level n over k0 inside the Laurent field: zero, one, the     *)
(* product and the inverse are those of the Laurent field.                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_FIELD_OPS = prove
 (`!(k0:B ring) (hq:real->B) n.
        field k0
        ==> ring_0(modular_function_field_bar k0 hq n) =
            ring_0(laurent_field k0) /\
            ring_1(modular_function_field_bar k0 hq n) =
            ring_1(laurent_field k0) /\
            ring_mul(modular_function_field_bar k0 hq n) =
            ring_mul(laurent_field k0) /\
            (!x. x IN ring_carrier(modular_function_field_bar k0 hq n)
                 ==> ring_inv(modular_function_field_bar k0 hq n) x =
                     ring_inv(laurent_field k0) x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[modular_function_field_bar; laurent_base_change;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[RING_INV_SUBFIELD_GENERATED_FIELD]
   `!(l:C ring) s z.
        field l /\ z IN ring_carrier(subfield_generated l s)
        ==> ring_inv (subfield_generated l s) z = ring_inv l z`) THEN
  ASM_SIMP_TAC[LAURENT_FIELD]);;

(* ========================================================================= *)
(* THE ATKIN-LEHNER AUTOMORPHISM AND THE SECOND CHART.                       *)
(* ========================================================================= *)

(* The second chart of a prolongation tuple is the first chart carried over  *)
(* by the Atkin-Lehner automorphism: a function x of level N q lies in w2    *)
(* iff its image lies in w1, and then the second residue of x is the first   *)
(* residue of the image.                                                     *)
let X0NQ_TUPLE_SND_ATKIN_LEHNER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 x.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        x IN ring_carrier(modular_function_field_bar k0 hq (N * q))
        ==> atkin_lehner_bar k0 hq N q x IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            (x IN w2 <=> atkin_lehner_bar k0 hq N q x IN w1) /\
            (x IN w2 ==> r2 x = r1(atkin_lehner_bar k0 hq N q x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`laurent_const (k0:B ring)`; `atkin_lehner_bar (k0:B ring) hq N q`;
    `k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    x7b_vx] GALOIS_GROUP_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    MP_TAC(SPEC x7b_vx (el 9 ths)) THEN
    MP_TAC(SPEC x7b_vx (el 8 ths)) THEN
    MP_TAC(SPEC (mk_comb(`atkin_lehner_bar (k0:B ring) hq N q`,x7b_vx))
                (el 7 ths))) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* The Atkin-Lehner automorphism of level N q as a map of the field: the     *)
(* field is a field, the map is a ring homomorphism of it into itself and    *)
(* injective, it fixes the constants, and on every function x of the field   *)
(* it has an inverse image, commutes with the inverse and is zero only at    *)
(* zero.                                                                     *)
let X0NQ_ATKIN_LEHNER_BAR_RING = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq
        ==> field(modular_function_field_bar k0 hq (N * q)) /\
            ring_homomorphism
             (modular_function_field_bar k0 hq (N * q),
              modular_function_field_bar k0 hq (N * q))
             (atkin_lehner_bar k0 hq N q) /\
            ring_monomorphism
             (modular_function_field_bar k0 hq (N * q),
              modular_function_field_bar k0 hq (N * q))
             (atkin_lehner_bar k0 hq N q) /\
            (!c. c IN ring_carrier k0
                 ==> atkin_lehner_bar k0 hq N q (laurent_const k0 c) =
                     laurent_const k0 c) /\
            (!x. x IN ring_carrier(modular_function_field_bar k0 hq (N * q))
                 ==> atkin_lehner_bar k0 hq N q x IN
                     ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
                     inverse (atkin_lehner_bar k0 hq N q) x IN
                     ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
                     atkin_lehner_bar k0 hq N q
                      (inverse (atkin_lehner_bar k0 hq N q) x) = x /\
                     atkin_lehner_bar k0 hq N q
                      (ring_inv (modular_function_field_bar k0 hq (N * q))
                                x) =
                     ring_inv (modular_function_field_bar k0 hq (N * q))
                      (atkin_lehner_bar k0 hq N q x) /\
                     (atkin_lehner_bar k0 hq N q x =
                      ring_0(modular_function_field_bar k0 hq (N * q)) <=>
                      x = ring_0(modular_function_field_bar k0 hq (N * q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_INVERSE) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC x7b_vx THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_const (k0:B ring)`; `atkin_lehner_bar (k0:B ring) hq N q`;
      `k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      x7b_vx] GALOIS_GROUP_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`laurent_const (k0:B ring)`;
      `inverse (atkin_lehner_bar (k0:B ring) hq N q)`;
      `k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      x7b_vx] GALOIS_GROUP_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES th]);
    MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `atkin_lehner_bar (k0:B ring) hq N q`] FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `atkin_lehner_bar (k0:B ring) hq N q`; x7b_vx]
     RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE MODULAR UNIT AT LEVEL N q.                                            *)
(* ========================================================================= *)

(* The modular unit Delta(z) / Delta(q z) lies in the full field of level    *)
(* N q over the rationals, and its image under the coefficient map in the    *)
(* field of level N q over k0.                                               *)
let X0NQ_MODULAR_UNIT_IN_LEVEL = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(q = 0)
        ==> modular_unit_series q IN
            ring_carrier(x0_function_field_full rational_field (N * q)) /\
            laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
            IN ring_carrier(modular_function_field_bar k0 hq (N * q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `q:num`; `N * q`]
      X0_FUNCTION_FIELD_FULL_MONO) THEN
    ANTS_TAC THENL [MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL];
    DISCH_TAC THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD;
                 MODULAR_UNIT_SERIES_IN_CARRIER] THEN
    REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* The Atkin-Lehner automorphism maps the modular unit u to q^12 / u: over   *)
(* the rationals this is ATKIN_LEHNER_INVOLUTION_FULL_MODULAR_UNIT_SERIES    *)
(* (an Atkin-Lehner automorphism exists for q prime not dividing N), and the *)
(* automorphism over k0 extends the one over the rationals.                  *)
let X0NQ_MODULAR_UNIT_ATKIN_LEHNER = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        prime q /\ ~(q divides N)
        ==> atkin_lehner_bar k0 hq N q
             (laurent_coeffmap (rational_field,k0) hq
                (modular_unit_series q)) =
            ring_mul (modular_function_field_bar k0 hq (N * q))
             (laurent_const k0 (hq(&q pow 12)))
             (ring_inv (modular_function_field_bar k0 hq (N * q))
               (laurent_coeffmap (rational_field,k0) hq
                  (modular_unit_series q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_MODULAR_UNIT_IN_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_GALOIS) THEN
  ASM_REWRITE_TAC[is_base_change_aut_of] THEN
  DISCH_THEN(MP_TAC o SPEC `modular_unit_series q` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    ATKIN_LEHNER_INVOLUTION_FULL_MODULAR_UNIT_SERIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_FIELD_OPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field(laurent_field rational_field) /\
    modular_unit_series q IN ring_carrier(laurent_field rational_field) /\
    &q pow 12 IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD;
                 MODULAR_UNIT_SERIES_IN_CARRIER; IN_RATIONAL_FIELD;
                 RATIONAL_CLOSED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field rational_field`; `laurent_field (k0:B ring)`;
    `laurent_coeffmap (rational_field,k0) (hq:real->B)`]
   RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`laurent_const rational_field (&q pow 12)`;
    `ring_inv (laurent_field rational_field) (modular_unit_series q)`]) THEN
  ASM_SIMP_TAC[LAURENT_CONST; FIELD_RATIONAL_FIELD; RING_INV] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_RATIONAL_FIELD] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field rational_field`; `laurent_field (k0:B ring)`;
    `laurent_coeffmap (rational_field,k0) (hq:real->B)`]
   FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE MODULAR UNIT AND ITS PARTNER IN THE TWO CHARTS.                       *)
(* ========================================================================= *)

(* In the setting the residue map iota o r_i of each chart has the kernel of *)
(* r_i.                                                                      *)
let X0NQ_FULL_CHARTS_IOTA_KERNEL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws
        ==> (!x. x IN w1
                 ==> ((iota o r1) x = ring_0(x0_function_field k N) <=>
                      r1 x = ring_0(x0_function_field_full kr N))) /\
            (!x. x IN w2
                 ==> ((iota o r2) x = ring_0(x0_function_field k N) <=>
                      r2 x = ring_0(x0_function_field_full kr N)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let rp = CONJUNCTS(MATCH_MP X0NQ_FULL_CHARTS_REGPRO th) in
    let ths =
      CONJUNCTS(GEN_REWRITE_RULE I [x0nq_full_charts_setting] th) in
    let tu = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] (el 16 ths)) in
    CONJ_TAC THENL
     [MATCH_ACCEPT_TAC(MATCH_MP REGULAR_PROLONGATION_SAME_KERNEL
        (CONJ (el 0 rp) (el 4 tu)));
      MATCH_ACCEPT_TAC(MATCH_MP REGULAR_PROLONGATION_SAME_KERNEL
        (CONJ (el 1 rp) (el 5 tu)))]));;

(* THE MODULAR UNIT u (the series Delta(z) / Delta(q z) with coefficients in *)
(* k0) AND ITS PARTNER u' = q^12 / u IN THE SETTING. Both lie in both        *)
(* charts; the Atkin-Lehner automorphism exchanges them; the first residue   *)
(* of u is not zero (the theorem on the first integers) and its second       *)
(* residue is zero; for u' it is the other way round, with second residue    *)
(* the first residue of u; the product u u' is the constant q^12, which lies *)
(* in v and is not a unit of v.                                              *)
let X0NQ_MODULAR_UNIT_BASICS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws u u'.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        u' = ring_mul (modular_function_field_bar k0 hq (N * q))
              (laurent_const k0 (hq(&q pow 12)))
              (ring_inv (modular_function_field_bar k0 hq (N * q)) u)
        ==> u IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(u = ring_0(modular_function_field_bar k0 hq (N * q))) /\
            u' IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            atkin_lehner_bar k0 hq N q u = u' /\
            atkin_lehner_bar k0 hq N q u' = u /\
            u IN w1 /\ ~(r1 u = ring_0(x0_function_field_full kr N)) /\
            u IN w2 /\ r2 u = ring_0(x0_function_field_full kr N) /\
            u' IN w1 /\ r1 u' = ring_0(x0_function_field_full kr N) /\
            u' IN w2 /\ r2 u' = r1 u /\
            hq(&q pow 12) IN v /\ ~(hq(&q pow 12) = ring_0 k0) /\
            ~(ring_inv k0 (hq(&q pow 12)) IN v) /\
            hq(&q pow 12) IN ring_carrier k0 /\
            laurent_const k0 (hq(&q pow 12)) IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(laurent_const k0 (hq(&q pow 12)) =
              ring_0(modular_function_field_bar k0 hq (N * q))) /\
            field(modular_function_field_bar k0 hq (N * q)) /\
            ring_mul (modular_function_field_bar k0 hq (N * q)) u u' =
            laurent_const k0 (hq(&q pow 12))`,
  let finv1 = prove
   (`!(l:C ring) a x.
        field l /\ a IN ring_carrier l /\ x IN ring_carrier l /\
        ~(a = ring_0 l) /\ ~(x = ring_0 l)
        ==> ring_mul l a (ring_inv l (ring_mul l a (ring_inv l x))) = x`,
    FIELD_TAC)
  and finv2 = prove
   (`!(l:C ring) a x.
        field l /\ a IN ring_carrier l /\ x IN ring_carrier l /\
        ~(a = ring_0 l) /\ ~(x = ring_0 l)
        ==> ring_mul l x (ring_mul l a (ring_inv l x)) = a`,
    FIELD_TAC) in
  let lv = `modular_function_field_bar (k0:B ring) hq (N * q)` in
  let hc = `laurent_const (k0:B ring) c`
  and iu = `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q)) u`
  and u_in_l =
   `u IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 x7c_setting_tac
    (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (LABEL_TAC "DU" o SYM))) THEN
  ABBREV_TAC `c = (hq:real->B)(&q pow 12)` THEN
  x7c_use (ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `m:B->bool`;
                   `q:num`; `12`] VALUATION_LIES_OVER_POW_NONUNIT)
    MP_TAC THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  x7c_use (ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_MODULAR_UNIT_IN_LEVEL) MP_TAC THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  x7c_use (ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_RING)
   (fun th -> let ths = CONJUNCTS th in
      ASSUME_TAC(el 0 ths) THEN LABEL_TAC "AH" (el 1 ths) THEN
      LABEL_TAC "AC" (el 3 ths) THEN LABEL_TAC "AX" (el 4 ths)) THEN
  x7c_use (ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION)
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM th)) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "RP1" (el 4 ths)) THEN
  x7c_use (ISPECL [`kr:C ring`; `N:num`] X0_FULL_SUBFIELD)
    (ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "RP1" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING rp) in
    LABEL_TAC "W1L" (REWRITE_RULE[SUBSET] (el 2 ths)) THEN
    LABEL_TAC "R1C" (el 5 ths) THEN LABEL_TAC "R1M" (el 11 ths)) THEN
  x7c_use (x7c_spec_last x7c_vu X0F_MODULAR_UNIT_FST_INTEGER)
   (fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
              ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  USE_THEN "RP1" (fun rp ->
    x7c_use (ISPECL (x7_regpro_args rp @ [x7c_vu]) CHART_FIBRE_REGPRO_UNIT)
     (fun th -> let ths = CONJUNCTS th in
        ASSUME_TAC(el 1 ths) THEN ASSUME_TAC(el 2 ths))) THEN
  USE_THEN "RP1" (fun rp ->
    x7c_use (ISPECL (x7_regpro_args rp) CHART_FIBRE_REGPRO_CONST)
     (fun th -> MP_TAC(CONJ (SPEC `c:B` (CONJUNCT1 th))
                            (SPEC `c:B` (CONJUNCT2 th))))) THEN
  ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_const (k0:B ring) c IN
    ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
    ~(laurent_const k0 c =
      ring_0(modular_function_field_bar k0 hq (N * q)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "W1L" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; `c:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "R1C" (MP_TAC o SPEC iu) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REMOVE_THEN "R1M" (MP_TAC o SPECL [hc; iu]) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN STRIP_TAC THEN
  x7c_use (ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_MODULAR_UNIT_ATKIN_LEHNER) MP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  x7c_use (x7c_spec_last x7c_vu X0NQ_TUPLE_SND_ATKIN_LEHNER) MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `atkin_lehner_bar (k0:B ring) hq N q u' = u` ASSUME_TAC THENL
   [USE_THEN "DU" (SUBST1_TAC o SYM) THEN
    USE_THEN "AH" (fun hom ->
      MP_TAC(SPECL [hc; iu] (MATCH_MP RING_HOMOMORPHISM_MUL hom))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV] THEN NO_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "AC" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "AX" (fun th ->
      SUBST1_TAC(el 3 (CONJUNCTS(MP (SPEC x7c_vu th) (ASSUME u_in_l))))) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "DU" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC finv1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  x7c_use (x7c_spec_last x7c_vu' X0NQ_TUPLE_SND_ATKIN_LEHNER) MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "DU" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC finv2 THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* NO ZERO OR POLE WHERE j IS REGULAR.                                       *)
(* ========================================================================= *)

(* At a place of level N q where j is regular the modular unit has order 0   *)
(* (ORD_COEFF_EMB_MODULAR_UNIT_SERIES_EQ_0_OF_NOT_IS_CUSP at the level N q   *)
(* and the unit of q).                                                       *)
let X0NQ_MODULAR_UNIT_ORD_REGULAR_J = prove
 (`!(k0:B ring) (hq:real->B) N q W u.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
        ~(q = 0) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        modular_jbar k0 hq IN W /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
        ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W u = &0`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  MATCH_MP_TAC ORD_COEFF_EMB_MODULAR_UNIT_SERIES_EQ_0_OF_NOT_IS_CUSP THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_MODULAR_UNIT_IN_LEVEL) THEN
  ASM_SIMP_TAC[]);;

(* In the setting, at a place W of level N q whose first reduction holds j   *)
(* (so at every place over an affine place of the residue curve): j is       *)
(* regular at W, and the modular unit u and its partner u' = q^12 / u have   *)
(* order 0 at W.                                                             *)
let X0NQ_MODULAR_UNIT_ORD_OVER_AFFINE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws u u' W.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        u' = ring_mul (modular_function_field_bar k0 hq (N * q))
              (laurent_const k0 (hq(&q pow 12)))
              (ring_inv (modular_function_field_bar k0 hq (N * q)) u) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        modular_jq k IN place_spec_reduce_fst k0 hq N q sp W
        ==> curve_ord (modular_function_field_bar k0 hq (N * q)) W u = &0 /\
            curve_ord (modular_function_field_bar k0 hq (N * q)) W u' = &0`,
  let lv = `modular_function_field_bar (k0:B ring) hq (N * q)` in
  let hc = `laurent_const (k0:B ring) (hq(&q pow 12))`
  and iu = `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q)) u` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SET")
   (CONJUNCTS_THEN2 (LABEL_TAC "EU")
     (CONJUNCTS_THEN2 (LABEL_TAC "EV") STRIP_ASSUME_TAC))) THEN
  USE_THEN "SET" (fun s -> USE_THEN "EU" (fun eu -> USE_THEN "EV" (fun ev ->
    STRIP_ASSUME_TAC(MATCH_MP X0NQ_MODULAR_UNIT_BASICS
      (CONJ s (CONJ eu ev)))))) THEN
  REMOVE_THEN "SET" x7c_setting_tac THEN
  REMOVE_THEN "EU" (ASSUME_TAC o SYM) THEN
  REMOVE_THEN "EV" (LABEL_TAC "DU" o SYM) THEN
  x7c_use (ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) ASSUME_TAC THEN
  SUBGOAL_THEN `modular_jbar (k0:B ring) hq IN W` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_W]
      X0NQ_FULL_CHARTS_RESTRICT_PLACES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `m:B->bool`; `red:B->A`; x7b_vsp; x7b_vsppic;
      `{x | x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
            hecke_alpha_bar k0 N q x IN W}`]
     X0NQ_PLACE_SPEC_J_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM place_spec_reduce_fst] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; hecke_alpha_bar] THEN SIMP_TAC[];
    ALL_TAC] THEN
  x7c_use (ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; x7b_W;
                   x7c_vu] X0NQ_MODULAR_UNIT_ORD_REGULAR_J) ASSUME_TAC THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "DU" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; x7b_W; hc; iu]
    CURVE_ORD_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN NO_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; x7b_W;
                 `(hq:real->B)(&q pow 12)`] CURVE_ORD_CONST) THEN
  MP_TAC(ISPECL [`k0:B ring`; lv; `laurent_const (k0:B ring)`; x7b_W;
                 x7c_vu] CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* THE COMPENSATIONS BY POWERS OF THE UNIT AND OF ITS PARTNER.               *)
(* ========================================================================= *)

(* In the setting, for every function f of level N q other than zero: some   *)
(* f^n u^j with n positive lies in the second chart with residue not zero    *)
(* (the theorem on powers, u having second residue zero), and some f^n u'^j  *)
(* lies in the first chart with residue not zero (the same theorem for the   *)
(* inverse image g of f under the Atkin-Lehner automorphism: that            *)
(* automorphism maps g^n u^j to f^n u'^j and the second chart to the         *)
(* first).                                                                   *)
let X0NQ_MODULAR_UNIT_COMPENSATION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool))
    (kr:C ring) (res:B->C) redbar iota w1 r1 w2 r2 Ws u u'.
        x0nq_full_charts_setting k k0 hq N q v m red sp sppic kr res
          redbar iota w1 r1 w2 r2 Ws /\
        u = laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) /\
        u' = ring_mul (modular_function_field_bar k0 hq (N * q))
              (laurent_const k0 (hq(&q pow 12)))
              (ring_inv (modular_function_field_bar k0 hq (N * q)) u)
        ==> (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
                 ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
                 ==> ?n j.
                      ~(n = 0) /\
                      ring_mul (modular_function_field_bar k0 hq (N * q))
                       (ring_pow (modular_function_field_bar k0 hq (N * q))
                                 f n)
                       (group_zpow
                         (unit_group(modular_function_field_bar k0 hq (N * q)))
                         u j) IN w2 /\
                      ~((iota o r2)
                         (ring_mul (modular_function_field_bar k0 hq (N * q))
                          (ring_pow (modular_function_field_bar k0 hq (N * q))
                                    f n)
                          (group_zpow
                            (unit_group
                              (modular_function_field_bar k0 hq (N * q)))
                            u j)) =
                        ring_0(x0_function_field k N))) /\
            (!f. f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
                 ~(f = ring_0(modular_function_field_bar k0 hq (N * q)))
                 ==> ?n j.
                      ~(n = 0) /\
                      ring_mul (modular_function_field_bar k0 hq (N * q))
                       (ring_pow (modular_function_field_bar k0 hq (N * q))
                                 f n)
                       (group_zpow
                         (unit_group(modular_function_field_bar k0 hq (N * q)))
                         u' j) IN w1 /\
                      ~((iota o r1)
                         (ring_mul (modular_function_field_bar k0 hq (N * q))
                          (ring_pow (modular_function_field_bar k0 hq (N * q))
                                    f n)
                          (group_zpow
                            (unit_group
                              (modular_function_field_bar k0 hq (N * q)))
                            u' j)) =
                        ring_0(x0_function_field k N)))`,
  let lv = `modular_function_field_bar (k0:B ring) hq (N * q)`
  and al = `atkin_lehner_bar (k0:B ring) hq N q` in
  let f_in_l =
   `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  and g_in_l =
   `g IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  and gn = `ring_pow (modular_function_field_bar (k0:B ring) hq (N * q)) g n`
  and zu =
   `group_zpow (unit_group (modular_function_field_bar (k0:B ring) hq (N * q)))
               u j`
  and x_in_w2 = mk_icomb(mk_icomb(`(IN):Z->(Z->bool)->bool`,x7b_vx),
     `w2:(((1->num)->B)#((1->num)->B)->bool)->bool`) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP X0NQ_MODULAR_UNIT_BASICS th) THEN MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun s ->
      let kk = MATCH_MP X0NQ_FULL_CHARTS_IOTA_KERNEL s in
      LABEL_TAC "K1" (CONJUNCT1 kk) THEN LABEL_TAC "K2" (CONJUNCT2 kk) THEN
      x7c_setting_tac s)
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (LABEL_TAC "DU" o SYM))) THEN
  x7c_use (ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_RING)
   (fun th -> let ths = CONJUNCTS th in
      LABEL_TAC "AH" (el 1 ths) THEN ASSUME_TAC(el 2 ths) THEN
      LABEL_TAC "AX" (el 4 ths)) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "W2L" (REWRITE_RULE[SUBSET]
      (el 2 (CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING (el 5 ths)))))) THEN
  CONJ_TAC THEN X_GEN_TAC x7c_vf THEN STRIP_TAC THENL
   [x7c_use (x7c_spec_last2 x7c_vu x7c_vf
      X0NQ_POWER_TIMES_UNIT_POWER_SND_INTEGER) MP_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:int` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "K2" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "AX" (fun th ->
    let ths = CONJUNCTS(MP (SPEC x7c_vf th) (ASSUME f_in_l)) in
    ASSUME_TAC(el 1 ths) THEN LABEL_TAC "GF" (el 2 ths)) THEN
  ABBREV_TAC `g = inverse (atkin_lehner_bar (k0:B ring) hq N q) f` THEN
  SUBGOAL_THEN
   `~(g = ring_0(modular_function_field_bar (k0:B ring) hq (N * q)))`
  ASSUME_TAC THENL
   [USE_THEN "AX" (fun th ->
      MP_TAC(el 4 (CONJUNCTS(MP (SPEC x7c_vg th) (ASSUME g_in_l))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  x7c_use (x7c_spec_last2 x7c_vu x7c_vg
    X0NQ_POWER_TIMES_UNIT_POWER_SND_INTEGER) MP_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:int` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
         (ring_pow (modular_function_field_bar k0 hq (N * q)) g n)
         (group_zpow (unit_group (modular_function_field_bar k0 hq (N * q)))
                     u j)` THEN
  SUBGOAL_THEN
   `x IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  ASSUME_TAC THENL
   [USE_THEN "W2L" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  x7c_use (x7c_spec_last x7b_vx X0NQ_TUPLE_SND_ATKIN_LEHNER)
   (fun th -> let ths = CONJUNCTS th in
      ASSUME_TAC(EQ_MP (el 1 ths) (ASSUME x_in_w2)) THEN
      ASSUME_TAC(SYM(MP (el 2 ths) (ASSUME x_in_w2)))) THEN
  SUBGOAL_THEN
   `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
     (ring_pow (modular_function_field_bar k0 hq (N * q)) f n)
     (group_zpow (unit_group (modular_function_field_bar k0 hq (N * q)))
                 u' j) =
    atkin_lehner_bar k0 hq N q x`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "x" THEN
    USE_THEN "AH" (fun hom ->
      MP_TAC(SPECL [gn; zu] (MATCH_MP RING_HOMOMORPHISM_MUL hom))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW; UNIT_GROUP_ZPOW_IN_CARRIER] THEN NO_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "AH" (fun hom ->
      MP_TAC(SPECL [x7c_vg; `n:num`]
        (MATCH_MP RING_HOMOMORPHISM_POW hom))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [lv; lv; al; x7c_vu; `j:int`] FIELD_EXTENSION_ZPOW) THEN
    ASM_REWRITE_TAC[field_extension] THEN DISCH_THEN SUBST1_TAC THEN
    REFL_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "K1" (fun th -> ASM_SIMP_TAC[th]));;


type_invention_error := mg_x0model_unit_saved_tie;;
the_interface := mg_x0model_unit_saved_interface;;
