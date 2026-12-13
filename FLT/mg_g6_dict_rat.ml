(* ========================================================================= *)
(* Divisors of the function field of X_1(M) under algebraic extensions of    *)
(* the field of constants, and the descent of principal divisors (RAT).      *)
(*                                                                           *)
(* For fields k, k' of characteristic 0 with k' algebraic over k through f,  *)
(* l and l' the function fields of X_1(M) over k and k' and j the            *)
(* coefficient map of f (G6D_X1_ALGEBRAIC_EXTENSION):                        *)
(*                                                                           *)
(* G6D_X1_LIFT: every place w of l' restricts to a place of l, with the      *)
(* same orders of the elements of l (CURVE_CONSTANT_EXTENSION_ORD); the      *)
(* pullback of a divisor d of l is its lift (the divisor of l' with the      *)
(* value of d at the restriction of each place:                              *)
(* CURVE_CONSTANT_EXTENSION_PULLBACK_AT) and has the degree of d             *)
(* (CURVE_CONSTANT_EXTENSION_DEGREE_FORMULA).                                *)
(*                                                                           *)
(* G6D_X1_RAT: a divisor of l whose lift is principal is principal           *)
(* (CURVE_CONSTANT_EXTENSION_PRINCIPAL_DESCENT). G6_RAT is the case of the   *)
(* unramified extension K_r of Q_q inside an algebraically closed algebraic  *)
(* extension c of Q_q (c is algebraic over K_r).                             *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

(* The files that this file needs, in the order of a fresh load.             *)
let mg_g6_dict_rat_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_dict_ext.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveconstgenus.ml";;
type_invention_error := mg_g6_dict_rat_saved_tie;;

let mg_g6_dict_rat_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

new_type_abbrev("g6d_qp",`:(num->int->bool)#(num->int->bool)->bool`);;

(* ========================================================================= *)
(* Section 1. The unramified subfields of c.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An algebraic extension c of Q_q is algebraic over each K_r.               *)
(* ------------------------------------------------------------------------- *)

let G6D_UNRAMIFIED_ALGEBRAIC = prove
 (`!(c:C ring) hq q r.
        field c /\ algebraic_extension (padic_number_field q,c) hq
        ==> algebraic_extension (padic_unramified_subfield q c hq r,c) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  REWRITE_TAC[padic_unramified_subfield] THEN
  ABBREV_TAC
   `s = IMAGE (hq:g6d_qp->C) (ring_carrier(padic_number_field q)) UNION
        {z | z IN ring_carrier c /\
             ring_pow c z (q EXP r - 1) = ring_1 c}` THEN
  SUBGOAL_THEN `field_extension (subfield_generated (c:C ring) s,c) I`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FIELD_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_IMP_NONTRIVIAL_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[algebraic_extension] THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`hq:g6d_qp->C`; `I:C->C`; `padic_number_field q`;
    `subfield_generated (c:C ring) s`; `c:C ring`]
   ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
  ASM_SIMP_TAC[I_O_ID] THEN
  MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET_UNION]);;

(* ========================================================================= *)
(* Section 2. Places and divisors under an algebraic extension of the        *)
(* constants.                                                                *)
(* ========================================================================= *)

(* The theorems on constant field extensions of curves at the four fields    *)
(* k, l, k', l' with the maps of the constants, f and j (the names that the  *)
(* proofs below give them).                                                  *)
let g6d_ext_spec =
  ISPECL [`k:A ring`; `l:g6d_la ring`; `k':B ring`; `l':g6d_lb ring`;
          `laurent_const (k:A ring)`; `laurent_const (k':B ring)`;
          `f:A->B`; `j:g6d_la->g6d_lb`];;

let G6D_X1_LIFT = prove
 (`!(k:A ring) (k':B ring) (gq:real->A) (f:A->B) M.
        field k /\ field k' /\ ring_homomorphism (rational_field,k) gq /\
        ring_homomorphism (k,k') f /\ algebraic_extension (k,k') f /\
        ~(M = 0)
        ==> (!w. curve_place (k',x1_function_field_bar k' (f o gq) M)
                             (laurent_const k') w
                 ==> curve_place (k,x1_function_field_bar k gq M)
                       (laurent_const k)
                       {y | y IN ring_carrier (x1_function_field_bar k gq M) /\
                            laurent_coeffmap (k,k') f y IN w} /\
                     (!x. x IN ring_carrier (x1_function_field_bar k gq M)
                          ==> curve_ord (x1_function_field_bar k' (f o gq) M) w
                                (laurent_coeffmap (k,k') f x) =
                              curve_ord (x1_function_field_bar k gq M)
                                {y | y IN ring_carrier
                                           (x1_function_field_bar k gq M) /\
                                     laurent_coeffmap (k,k') f y IN w} x)) /\
            (!d. d IN group_carrier
                       (free_abelian_group
                         {v | curve_place (k,x1_function_field_bar k gq M)
                                          (laurent_const k) v})
                 ==> curve_divisor_lifts
                       (k',x1_function_field_bar k' (f o gq) M)
                       (laurent_const k')
                       (x1_function_field_bar k gq M,laurent_coeffmap (k,k') f)
                       d
                       (curve_divisor_pullback
                         (k,x1_function_field_bar k gq M,
                          x1_function_field_bar k' (f o gq) M)
                         (laurent_const k) (laurent_coeffmap (k,k') f) d) /\
                     curve_divisor_degree
                       (k',x1_function_field_bar k' (f o gq) M)
                       (laurent_const k')
                       (curve_divisor_pullback
                         (k,x1_function_field_bar k gq M,
                          x1_function_field_bar k' (f o gq) M)
                         (laurent_const k) (laurent_coeffmap (k,k') f) d) =
                     curve_divisor_degree (k,x1_function_field_bar k gq M)
                       (laurent_const k) d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `gq:real->A`; `f:A->B`; `M:num`]
    G6D_X1_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = x1_function_field_bar (k:A ring) gq M` THEN
  ABBREV_TAC
   `l' = x1_function_field_bar (k':B ring) ((f:A->B) o (gq:real->A)) M` THEN
  ABBREV_TAC `j = laurent_coeffmap (k:A ring,k':B ring) f` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l') ((j:g6d_la->g6d_lb) o laurent_const (k:A ring))
                    w <=>
        curve_place (k':B ring,l') (laurent_const k') w`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(g6d_ext_spec CURVE_CONSTANT_EXTENSION_PLACE_IFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:g6d_lb->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (k,l) (laurent_const (k:A ring))
        {y | y IN ring_carrier l /\ (j:g6d_la->g6d_lb) y IN w}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':g6d_lb ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`{y | y IN ring_carrier l /\ (j:g6d_la->g6d_lb) y IN w}`;
      `w:g6d_lb->bool`] (g6d_ext_spec CURVE_CONSTANT_EXTENSION_ORD)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `d:(g6d_la->bool)frag` THEN DISCH_TAC THEN
    MP_TAC(SPEC `d:(g6d_la->bool)frag`
     (g6d_ext_spec CURVE_CONSTANT_EXTENSION_PULLBACK)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[curve_divisor_lifts] THEN
      X_GEN_TAC `w:g6d_lb->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC(g6d_ext_spec CURVE_CONSTANT_EXTENSION_PULLBACK_AT) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(g6d_ext_spec CURVE_CONSTANT_EXTENSION_DEGREE_FORMULA) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* Section 3. Principal divisors descend.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A divisor d of the field over k whose lift dc to the field over k' is the *)
(* divisor of a function u is the divisor of a function of the field over    *)
(* k.                                                                        *)
(* ------------------------------------------------------------------------- *)

let G6D_X1_RAT = prove
 (`!(k:A ring) (k':B ring) (gq:real->A) (f:A->B) M d dc u.
        field k /\ field k' /\ ring_homomorphism (rational_field,k) gq /\
        ring_homomorphism (k,k') f /\ algebraic_extension (k,k') f /\
        ~(M = 0) /\
        d IN group_carrier
              (free_abelian_group
                {v | curve_place (k,x1_function_field_bar k gq M)
                                 (laurent_const k) v}) /\
        curve_divisor_lifts (k',x1_function_field_bar k' (f o gq) M)
          (laurent_const k')
          (x1_function_field_bar k gq M,laurent_coeffmap (k,k') f) d dc /\
        u IN ring_carrier (x1_function_field_bar k' (f o gq) M) /\
        ~(u = ring_0 (x1_function_field_bar k' (f o gq) M)) /\
        (!w. curve_place (k',x1_function_field_bar k' (f o gq) M)
                         (laurent_const k') w
             ==> dest_frag dc w =
                 curve_ord (x1_function_field_bar k' (f o gq) M) w u)
        ==> ?t. t IN ring_carrier (x1_function_field_bar k gq M) /\
                ~(t = ring_0 (x1_function_field_bar k gq M)) /\
                !v. curve_place (k,x1_function_field_bar k gq M)
                                (laurent_const k) v
                    ==> dest_frag d v =
                        curve_ord (x1_function_field_bar k gq M) v t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [curve_divisor_lifts]) THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `gq:real->A`; `f:A->B`; `M:num`]
    G6D_X1_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `gq:real->A`; `f:A->B`; `M:num`]
    G6D_X1_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l = x1_function_field_bar (k:A ring) gq M` THEN
  ABBREV_TAC
   `l' = x1_function_field_bar (k':B ring) ((f:A->B) o (gq:real->A)) M` THEN
  ABBREV_TAC `j = laurent_coeffmap (k:A ring,k':B ring) f` THEN
  DISCH_THEN(MP_TAC o SPEC `d:(g6d_la->bool)frag` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[curve_divisor_lifts] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:(g6d_la->bool)frag`
   (g6d_ext_spec CURVE_CONSTANT_EXTENSION_PRINCIPAL_DESCENT)) THEN
  ASM_REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  EXISTS_TAC `u:g6d_lb` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:g6d_lb->bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:g6d_lb->bool`)) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* (RAT): a divisor of the function field of X_1(M) over K_r whose lift to   *)
(* the function field over c is principal is principal.                      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_dict_rat_saved_interface;;
type_invention_error := mg_g6_dict_rat_saved_tie;;
