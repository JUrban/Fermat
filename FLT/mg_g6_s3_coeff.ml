(* ========================================================================= *)
(* General lemmas for the passage between the residue fields of a base at q: *)
(* the subfields of q^r elements of a field kf, and the residue map of the   *)
(* Gauss ring of a subfield of k((t)) taken into kf1((t)) and into kf2((t))  *)
(* for a subfield kf1 of kf2.                                                *)
(*                                                                           *)
(* G6S3_VALUATION_NONUNITS_POW_2: the square of a nonunit of a subring v of  *)
(* a field is a nonunit of v.                                                *)
(* G6S3_FINITE_SUBFIELD_HOM, G6S3_FINITE_SUBFIELD_MONO: the subfield of q^r  *)
(* elements lies in kf, and in the subfield of q^s elements when r divides   *)
(* s (as ring homomorphisms by the identity).                                *)
(* G6S3_GAUSS_RESIDUE_COEFFMAP_FIELD, G6S3_GAUSS_RING_RESIDUE_COEFFMAP_FIELD *)
(* : for a residue map pr of (k,w) into kf1 and into kf2, kf1 inside kf2,    *)
(* the residue of an element of the Gauss ring in kf2((t)) is the image of   *)
(* its residue in kf1((t)) under the coefficient map of the inclusion        *)
(* (LAURENT_GAUSS_RESIDUE_COEFFMAP of FLT/mg_g6_gauss_bc.ml at the           *)
(* identity of k).                                                           *)
(* G6S3_GAUSS_RESIDUE_INVERSE_COEFFMAP: an inverse of the residue in         *)
(* kf1((t)) goes to an inverse of the residue in kf2((t)).                   *)
(* G6S3_X1_FIELD_BAR_SUBSET_LAURENT, G6S3_X1_FIELD_C_IN_LAURENT: the         *)
(* function fields of X_1(M) lie in the Laurent fields.                      *)
(* G6S3_COEFFMAP_X1_POW_2: the coefficient map of an inclusion of fields     *)
(* and the squares in the fields of the q-expansions for Gamma_1(M).         *)
(* G6S3_PLACE_CONGRUENCE_SQUARE: a congruence modulo a square at the places  *)
(* of a function field.                                                      *)
(* ========================================================================= *)

let mg_g6_s3_coeff_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_bc.ml";;

let mg_g6_s3_coeff_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The nonunits of a subring of a field.                                     *)
(* ------------------------------------------------------------------------- *)

let G6S3_VALUATION_NONUNITS_POW_2 = prove
 (`!(f:A ring) v x.
        field f /\ v subring_of f /\ x IN valuation_nonunits f v
        ==> ring_pow f x 2 IN valuation_nonunits f v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_POW] THEN
  ASM_CASES_TAC `x:A = ring_0 f` THENL
   [ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISJ2_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_pow f (x:A) 2 IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv f (ring_pow f (x:A) 2) IN ring_carrier f`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow f (x:A) 2 = ring_0 f)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  UNDISCH_TAC `~(ring_inv f (x:A) IN v)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_inv f (x:A) = ring_mul f x (ring_inv f (ring_pow f x 2))`
  SUBST1_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[IN_SUBRING_MUL]] THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_MUL] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN ASM_SIMP_TAC[GSYM RING_POW_2] THEN
  MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The subfields with q^r elements of a field.                               *)
(* ------------------------------------------------------------------------- *)

let G6S3_FINITE_SUBFIELD_HOM = prove
 (`!(kf:C ring) q r. ring_homomorphism (finite_subfield kf q r,kf) I`,
  REWRITE_TAC[finite_subfield;
              REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION]);;

let G6S3_FINITE_SUBFIELD_MONO = prove
 (`!(kf:C ring) q r s.
        r divides s
        ==> ring_homomorphism
             (finite_subfield kf q r,finite_subfield kf q s) I`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides; finite_subfield] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; IMAGE_I;
              REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:C` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`t:num`,`t:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP] THEN ASM_SIMP_TAC[RING_POW_1];
    REWRITE_TAC[MULT_CLAUSES; EXP_ADD] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The residue of the Gauss ring into kf2((t)) is the residue into kf1((t))  *)
(* followed by the coefficient map of the inclusion of kf1 in kf2.           *)
(* ------------------------------------------------------------------------- *)

let G6S3_GAUSS_RESIDUE_COEFFMAP_FIELD = prove
 (`!(k:A ring) w (kf1:C ring) (kf2:C ring) (pr:A->C) z x y.
        valuation_subring k w /\
        valuation_residue_map (k,w) (kf1,pr) /\
        valuation_residue_map (k,w) (kf2,pr) /\
        ring_homomorphism (kf1,kf2) I /\
        z IN ring_carrier (laurent_field k) /\
        laurent_gauss_presentation (k,w) z (x,y)
        ==> laurent_gauss_residue (k,w) (kf2,pr) z =
            laurent_coeffmap (kf1,kf2) I
              (laurent_gauss_residue (k,w) (kf1,pr) z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `k:A ring`; `w:A->bool`; `I:A->A`;
    `kf1:C ring`; `pr:A->C`; `kf2:C ring`; `pr:A->C`; `I:C->C`;
    `z:((1->num)->A)#((1->num)->A)->bool`; `x:(1->num)->A`;
    `y:(1->num)->A`] LAURENT_GAUSS_RESIDUE_COEFFMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MONOMORPHISM_I; I_THM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[laurent_coeffmap; I_THM] THEN
  MATCH_MP_TAC LAURENT_OF_COEFF THEN ASM_REWRITE_TAC[]);;

let G6S3_GAUSS_RING_RESIDUE_COEFFMAP_FIELD = prove
 (`!(k:A ring) w (kf1:C ring) (kf2:C ring) (pr:A->C) fn z.
        valuation_subring k w /\
        valuation_residue_map (k,w) (kf1,pr) /\
        valuation_residue_map (k,w) (kf2,pr) /\
        ring_homomorphism (kf1,kf2) I /\
        ring_carrier fn SUBSET ring_carrier (laurent_field k) /\
        z IN laurent_gauss_ring (k,w) fn
        ==> laurent_gauss_residue (k,w) (kf2,pr) z =
            laurent_coeffmap (kf1,kf2) I
              (laurent_gauss_residue (k,w) (kf1,pr) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC G6S3_GAUSS_RESIDUE_COEFFMAP_FIELD THEN
  MAP_EVERY EXISTS_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

(* If the residue of g1 into kf1((t)) has the inverse g0, its residue into   *)
(* kf2((t)) has the inverse that is the image of g0.                         *)
let G6S3_GAUSS_RESIDUE_INVERSE_COEFFMAP = prove
 (`!(k:A ring) w (kf1:C ring) (kf2:C ring) (pr:A->C) fn g1 g0.
        valuation_subring k w /\
        valuation_residue_map (k,w) (kf1,pr) /\
        valuation_residue_map (k,w) (kf2,pr) /\
        ring_homomorphism (kf1,kf2) I /\
        ring_carrier fn SUBSET ring_carrier (laurent_field k) /\
        g1 IN laurent_gauss_ring (k,w) fn /\
        g0 IN ring_carrier (laurent_field kf1) /\
        ring_mul (laurent_field kf1)
          (laurent_gauss_residue (k,w) (kf1,pr) g1) g0 =
        ring_1 (laurent_field kf1)
        ==> ring_mul (laurent_field kf2)
              (laurent_gauss_residue (k,w) (kf2,pr) g1)
              (laurent_coeffmap (kf1,kf2) I g0) =
            ring_1 (laurent_field kf2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (kf1:C ring) /\ field (kf2:C ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_residue_map]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_gauss_residue (k:A ring,w) (kf1:C ring,pr) g1 IN
    ring_carrier (laurent_field kf1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `g1 IN laurent_gauss_ring (k:A ring,w) fn` THEN
    REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf1:C ring`; `kf2:C ring`; `pr:A->C`;
    `fn:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `g1:((1->num)->A)#((1->num)->A)->bool`]
   G6S3_GAUSS_RING_RESIDUE_COEFFMAP_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`kf1:C ring`; `kf2:C ring`; `I:C->C`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(fun th -> MP_TAC(ISPECL
   [`laurent_gauss_residue (k:A ring,w) (kf1:C ring,pr) g1`;
    `g0:((1->num)->C)#((1->num)->C)->bool`]
   (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1));;

(* ------------------------------------------------------------------------- *)
(* The function fields of X_1(M) lie in the Laurent fields.                  *)
(* ------------------------------------------------------------------------- *)

let G6S3_X1_FIELD_BAR_SUBSET_LAURENT = prove
 (`!(k:A ring) (h:real->A) M.
        ring_carrier (x1_function_field_bar k h M) SUBSET
        ring_carrier (laurent_field k)`,
  REWRITE_TAC[x1_function_field_bar; laurent_base_change;
              RING_CARRIER_SUBFIELD_GENERATED_SUBSET]);;

let G6S3_X1_FIELD_C_IN_LAURENT = prove
 (`!(kf:C ring) M z.
        z IN ring_carrier (x1_function_field_c kf M)
        ==> z IN ring_carrier (laurent_field kf)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient map of an inclusion of fields and the squares in the      *)
(* fields of the q-expansions for Gamma_1(M).                                *)
(* ------------------------------------------------------------------------- *)

let G6S3_COEFFMAP_X1_POW_2 = prove
 (`!(kf1:C ring) (kf2:C ring) M u.
        field kf1 /\ field kf2 /\ ring_homomorphism (kf1,kf2) I /\
        u IN ring_carrier (x1_function_field_c kf1 M) /\
        laurent_coeffmap (kf1,kf2) I u IN
        ring_carrier (x1_function_field_c kf2 M)
        ==> ring_pow (x1_function_field_c kf2 M)
              (laurent_coeffmap (kf1,kf2) I u) 2 =
            laurent_coeffmap (kf1,kf2) I
              (ring_pow (x1_function_field_c kf1 M) u 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:((1->num)->C)#((1->num)->C)->bool) IN
    ring_carrier (laurent_field kf1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC G6S3_X1_FIELD_C_IN_LAURENT THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW_2] THEN
  REWRITE_TAC[x1_function_field_c; QEXP_FUNCTION_FIELD_C;
              SUBFIELD_GENERATED] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`kf1:C ring`; `kf2:C ring`; `I:C->C`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A congruence modulo dd at the places where dd is a nonunit is one modulo  *)
(* the square of u at the places where u is a nonunit, when dd is that       *)
(* square.                                                                   *)
(* ------------------------------------------------------------------------- *)

let G6S3_PLACE_CONGRUENCE_SQUARE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) g0 u dd.
        (!w. curve_place (k,l) h w /\ dd IN valuation_nonunits l w
             ==> ring_div l (ring_sub l g0 (ring_1 l)) dd IN w) /\
        ring_pow l u 2 = dd
        ==> !w. curve_place (k,l) h w /\ u IN valuation_nonunits l w
                ==> ring_div l (ring_sub l g0 (ring_1 l)) (ring_pow l u 2) IN
                    w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC G6S3_VALUATION_NONUNITS_POW_2 THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `curve_place (k:A ring,l:B ring) h w` THEN
  SIMP_TAC[curve_place; valuation_subring]);;

the_interface := mg_g6_s3_coeff_saved_interface;;
type_invention_error := mg_g6_s3_coeff_saved_tie;;
