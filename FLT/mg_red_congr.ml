(* ========================================================================= *)
(* The congruence relation after reduction: T_l reduces to the pushforward   *)
(* along Frobenius after the diamond operator at l, plus the pullback.       *)
(*                                                                           *)
(* k is an algebraically closed field, algebraic over the rationals, (v,m)   *)
(* a valuation ring of k over a prime l not dividing M, kb its residue       *)
(* field, V the endomorphism f(q) -> f(q^l) of the field of X_H(M) over kb.  *)
(* For a function y of the field of X_H(M) over k such that y and its image  *)
(* u under the diamond automorphism at l have coefficients in v and nonzero  *)
(* reductions, the norm N of beta y along alpha has coefficients in v and    *)
(* its reduction is Fr(red u) * V(red y), Fr the Frobenius of kb on the      *)
(* coefficients (the norm identity of QEXPAND_NORM_HECKE_BETA_H_BAR at a     *)
(* primitive l-th root of unity, which reduces to 1). As V(Fr(red u)) is     *)
(* the l-th power of red u, the divisor of Fr(red u) is the pushforward      *)
(* along V of the divisor of red u, and the divisor of V(red y) is the       *)
(* pullback of the divisor of red y. So the reduction of T_l (div y) is      *)
(* V_* (red (<l> div y)) + V^* (red (div y))                                 *)
(* (HECKE_DIV_H_BAR_REDUCTION_GENERATOR). These divisors generate the        *)
(* principal divisors and Pic0 is divisible, so the identity holds for all   *)
(* divisors of degree 0 (HECKE_DIV_H_BAR_REDUCTION_DEGREE_0), hence for the  *)
(* classes (REDUCTION_QEXP_MOD_L_GAMMAH_HECKE_OPERATOR_H_ALONG), and at the  *)
(* trivial subgroup H for the Jacobian of X_1(M)                             *)
(* (REDUCTION_QEXP_MOD_L_GAMMA1_HECKE_OPERATOR_ONE_BAR).                     *)
(* ========================================================================= *)

let mg_red_congr_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_heckediv.ml";;
type_invention_error := true;;

let mg_red_congr_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Two elements of a free abelian group on s with the same coefficients on   *)
(* s are equal.                                                              *)
(* ------------------------------------------------------------------------- *)

let FRAG_EQ_OF_AGREE_ON_CARRIER = prove
 (`!(s:A->bool) d1 d2.
        d1 IN group_carrier(free_abelian_group s) /\
        d2 IN group_carrier(free_abelian_group s) /\
        (!x. x IN s ==> dest_frag d1 x = dest_frag d2 x)
        ==> d1 = d2`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support;
              FRAG_EQ; FUN_EQ_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm takes its values in the base ring.                               *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_NORM_IN_BASE_RING = prove
 (`!(k:A ring) (l:B ring) h x. algebra_norm (k,l) h x IN ring_carrier k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[algebra_norm] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_1] THEN
  SELECT_ELIM_TAC THEN ASM_SMT_TAC[RING_DET]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius-type endomorphism fq of a curve over an algebraically closed  *)
(* field (fq fixes the constants, its image is the set of q-th powers). If   *)
(* fq y = x^q, the pushforward along fq of the divisor of x is the divisor   *)
(* of y: at the restriction of a place w along fq the order of y is the      *)
(* order of x at w (the ramification index is q).                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_DIVISOR_ORD = prove
 (`!k' l' (h':C->D) fq q d x y.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
            curve_over (k',l') h' /\ ring_homomorphism (l',l') fq /\ (!c. c IN
            ring_carrier k' ==> fq (h' c) = h' c) /\
        algebraic_extension (l',l') fq /\ ~(q = 0) /\ ring_homomorphism (l',l')
            (\x. ring_pow l' x q) /\ IMAGE fq (ring_carrier l') = IMAGE (\x.
            ring_pow l' x q) (ring_carrier l') /\
        d IN group_carrier (free_abelian_group {w | curve_place (k',l')
            (h':C->D) w}) /\
        x IN ring_carrier l' /\ y IN ring_carrier l' /\
        fq y = ring_pow l' x q /\
        (!w. curve_place (k',l') h' w ==> dest_frag d w = curve_ord l' w x)
        ==> !v. curve_place (k',l') h' v
                ==> dest_frag (curve_divisor_pushforward (l',l') fq d) v =
                    curve_ord l' v y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l',l') (fq:D->D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fq:D->D`; `q:num`]
      CURVE_FROBENIUS_TYPE_ENDO_BIJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[BIJ; INJ; SURJ; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "pl") (K ALL_TAC))
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "srj"))) THEN
  SUBGOAL_THEN
   `curve_place (k',l') ((fq:D->D) o (h':C->D)) = curve_place (k',l') h'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fq:D->D) o (h':C->D)`;
                   `h':C->D`] CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fq:D->D`; `q:num`;
      `d:(D->bool)frag`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pd")) THEN
  X_GEN_TAC `v:D->bool` THEN DISCH_TAC THEN
  USE_THEN "srj" (MP_TAC o SPEC `v:D->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:D->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  USE_THEN "pd" (MP_TAC o SPEC `u:D->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fq:D->D`; `q:num`;
                 `u:D->bool`] CURVE_FROBENIUS_TYPE_ENDO_RAMIFICATION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `u:D->bool`;
                 `x:D`; `q:num`] CURVE_ORD_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                 `fq:D->D`; `{z | z IN ring_carrier l' /\ (fq:D->D) z IN u}`;
                 `u:D->bool`; `y:D`] CURVE_ORD_RESTRICT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* With fq as above and finite, if fq gx = x^q then the divisor of gx *      *)
(* fq y is the pushforward of the divisor of x plus the pullback of the      *)
(* divisor of y.                                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_TYPE_ENDO_DIVISOR_OF_PRODUCT = prove
 (`!k' l' (h':C->D) fq q da db dc gx x y.
        field_extension (k',l') h' /\ algebraically_closed_field k' /\
            curve_over (k',l') h' /\ ring_homomorphism (l',l') fq /\ (!c. c IN
            ring_carrier k' ==> fq (h' c) = h' c) /\
        finite_extension (l',l') fq /\ ~(q = 0) /\ ring_homomorphism (l',l')
            (\x. ring_pow l' x q) /\ IMAGE fq (ring_carrier l') = IMAGE (\x.
            ring_pow l' x q) (ring_carrier l') /\
        da IN group_carrier (free_abelian_group {w | curve_place (k',l')
            (h':C->D) w}) /\
        db IN group_carrier (free_abelian_group {w | curve_place (k',l')
            (h':C->D) w}) /\
        dc IN group_carrier (free_abelian_group {w | curve_place (k',l')
            (h':C->D) w}) /\
        gx IN ring_carrier l' /\ x IN ring_carrier l' /\
        y IN ring_carrier l' /\
        ~(gx = ring_0 l') /\ ~(y = ring_0 l') /\
        fq gx = ring_pow l' x q /\
        (!w. curve_place (k',l') h' w
             ==> dest_frag da w = curve_ord l' w (ring_mul l' gx (fq y))) /\
        (!w. curve_place (k',l') h' w ==> dest_frag db w = curve_ord l' w x) /\
        (!w. curve_place (k',l') h' w ==> dest_frag dc w = curve_ord l' w y)
        ==> da = frag_add (curve_divisor_pushforward (l',l') fq db)
                          (curve_divisor_pullback (k',l',l') h' fq dc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraic_extension (l',l') (fq:D->D) /\ field_extension (l',l') fq`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k',l') ((fq:D->D) o (h':C->D)) = curve_place (k',l') h'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(fq:D->D) o (h':C->D)`;
                   `h':C->D`] CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fq:D->D`; `q:num`;
      `db:(D->bool)frag`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fq:D->D`; `q:num`;
      `dc:(D->bool)frag`]
    CURVE_FROBENIUS_TYPE_ENDO_PULLBACK_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MATCH_MP_TAC FRAG_EQ_OF_AGREE_ON_CARRIER THEN
  EXISTS_TAC `{w | curve_place (k',l') (h':C->D) w}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k',l') (h':C->D) w}`;
      `curve_divisor_pushforward (l',l') (fq:D->D) db`;
      `curve_divisor_pullback (k',l',l') (h':C->D) (fq:D->D) dc`]
     GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 FREE_ABELIAN_GROUP];
    ALL_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[DEST_FRAG_ADD] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fq:D->D`; `q:num`;
      `db:(D->bool)frag`; `x:D`; `gx:D`]
    CURVE_FROBENIUS_TYPE_ENDO_PUSHFORWARD_DIVISOR_ORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `w:D->bool`)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`; `fq:D->D`;
                 `dc:(D->bool)frag`; `y:D`; `w:D->bool`]
    CURVE_DIVISOR_PULLBACK_ORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l':D ring` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `fq:D->D`; `y:D`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence on divisors of X_H(M) is a homomorphism.         *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_H_BAR_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
        hecke_inputs_h_along k h M H l
        ==> group_homomorphism
             (free_abelian_group {w | curve_place (k,laurent_base_change
                 (rational_field,k) (h:real->B) (xh_function_field M H))
                 (laurent_const (k:B ring)) w},
              free_abelian_group {w | curve_place (k,laurent_base_change
                  (rational_field,k) (h:real->B) (xh_function_field M H))
                  (laurent_const (k:B ring)) w})
             (hecke_div_h_bar k h M H l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_inputs_h_along] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k:B ring,laurent_base_change (rational_field,k) (h:real->B)
       (xh_top_function_field_c rational_field M H (M * l))) (hecke_alpha_h_bar
       (k:B ring) M H l o laurent_const (k:B ring)) =
    curve_place (k:B ring,laurent_base_change (rational_field,k) (h:real->B)
        (xh_top_function_field_c rational_field M H (M * l))) (hecke_beta_h_bar
        (k:B ring) M H l o laurent_const (k:B ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `laurent_base_change (rational_field,k)
       (h:real->B) (xh_top_function_field_c rational_field M H (M * l))`;
       `hecke_alpha_h_bar (k:B ring) M H l o laurent_const (k:B ring)`;
       `hecke_beta_h_bar (k:B ring) M H l o laurent_const (k:B ring)`]
      CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[o_THM] THEN
      ASM_REWRITE_TAC[hecke_alpha_h_bar; hecke_beta_h_bar;
                      hecke_beta_h_bar_of; hecke_beta_h_bar_ring_hom_of] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_div_h_bar (k:B ring) h M H l =
    curve_divisor_pushforward (laurent_base_change (rational_field,k)
        (h:real->B) (xh_function_field M H),laurent_base_change
        (rational_field,k) (h:real->B) (xh_top_function_field_c rational_field
        M H (M * l))) (hecke_alpha_h_bar (k:B ring) M H l) o
    curve_divisor_pullback (k:B ring,laurent_base_change (rational_field,k)
        (h:real->B) (xh_function_field M H),laurent_base_change
        (rational_field,k) (h:real->B) (xh_top_function_field_c rational_field
        M H (M * l))) (laurent_const (k:B ring)) (hecke_beta_h_bar (k:B ring) M
        H l)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_div_h_bar]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `free_abelian_group {w | curve_place (k:B ring,laurent_base_change
       (rational_field,k) (h:real->B) (xh_top_function_field_c rational_field M
       H (M * l))) (hecke_beta_h_bar (k:B ring) M H l o laurent_const (k:B
       ring)) w}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_PULLBACK_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:B ring`; `laurent_base_change (rational_field,k)
        (h:real->B) (xh_function_field M H)`; `laurent_base_change
        (rational_field,k) (h:real->B) (xh_top_function_field_c rational_field
        M H (M * l))`; `laurent_const (k:B ring)`; `hecke_alpha_h_bar (k:B
        ring) M H l`]
      CURVE_DIVISOR_PUSHFORWARD_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The residue field kb of a valuation ring of k over l is algebraically     *)
(* closed of characteristic l, and the q-expansion field of G over kb has a  *)
(* transcendental element over which it is finite.                           *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_RESIDUE_FIELD_SETTING = prove
 (`!(k:B ring) v m l G.
        algebraically_closed_field k /\ prime l /\
        valuation_lies_over k (v,m) l /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G
        ==> valuation_subring k v /\
            maximal_ideal (subring_generated k v) m /\
            algebraically_closed_field (quotient_ring (subring_generated (k:B
                ring) v) m) /\
            ring_char (quotient_ring (subring_generated (k:B ring) v) m) = l /\
            (?x. transcendental_over (quotient_ring (subring_generated (k:B
                ring) v) m,qexp_function_field_c (quotient_ring
                (subring_generated (k:B ring) v) m) G)
                   (laurent_const (quotient_ring (subring_generated (k:B ring)
                       v) m)) x /\
                 finite_extension
                  (subfield_generated (qexp_function_field_c (quotient_ring
                      (subring_generated (k:B ring) v) m) G)
                    (x INSERT IMAGE (laurent_const (quotient_ring
                        (subring_generated (k:B ring) v) m)) (ring_carrier
                        (quotient_ring (subring_generated (k:B ring) v) m))),
                   qexp_function_field_c (quotient_ring (subring_generated (k:B
                       ring) v) m) G) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `algebraically_closed_field (quotient_ring (subring_generated
      (k:B ring) v) m)` ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_QUOTIENT_ALGCLOSED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC VALUATION_LIES_OVER_RESIDUE_CHAR THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `modular_jq (quotient_ring (subring_generated (k:B ring) v) m)`
        THEN
    MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
        `G:mat2->bool`]
      EXISTS_TRANSCENDENTAL_FINITE_QEXP_FIELD_OF_ALGCLOSED) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Its degree, and the value of the Hecke map of classes on the class of a   *)
(* divisor of degree 0.                                                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_H_BAR_DEGREE = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l d.
        hecke_inputs_h_along k h M H l /\
        d IN group_carrier (free_abelian_group {w | curve_place (k:B
            ring,laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) (laurent_const (k:B ring)) w})
        ==> curve_divisor_degree (k,laurent_base_change (rational_field,k)
            (h:real->B) (xh_function_field M H)) (laurent_const (k:B ring))
              (hecke_div_h_bar k h M H l d) =
            &(extension_degree (laurent_base_change (rational_field,k)
                (h:real->B) (xh_function_field M H),laurent_base_change
                (rational_field,k) (h:real->B) (xh_top_function_field_c
                rational_field M H (M * l))) (hecke_beta_h_bar (k:B ring) M H
                l)) *
            curve_divisor_degree (k,laurent_base_change (rational_field,k)
                (h:real->B) (xh_function_field M H)) (laurent_const (k:B ring))
                d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_inputs_h_along] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `laurent_base_change (rational_field,k)
      (h:real->B) (xh_top_function_field_c rational_field M H (M * l))`;
      `hecke_alpha_h_bar (k:B ring) M H l o laurent_const (k:B ring)`;
      `hecke_beta_h_bar (k:B ring) M H l o laurent_const (k:B ring)`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[hecke_alpha_h_bar;
       hecke_beta_h_bar; hecke_beta_h_bar_of; hecke_beta_h_bar_ring_hom_of]
       THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))] THEN
  REWRITE_TAC[hecke_div_h_bar] THEN
  MP_TAC(ISPECL [`k:B ring`; `laurent_base_change (rational_field,k)
      (h:real->B) (xh_function_field M H)`; `laurent_base_change
      (rational_field,k) (h:real->B) (xh_top_function_field_c rational_field M
      H (M * l))`; `laurent_const (k:B ring)`; `hecke_beta_h_bar (k:B ring) M H
      l`; `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
    CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `laurent_base_change (rational_field,k) (h:real->B)
       (xh_function_field M H)`; `laurent_base_change (rational_field,k)
       (h:real->B) (xh_top_function_field_c rational_field M H (M * l))`;
       `laurent_const (k:B ring)`; `hecke_alpha_h_bar (k:B ring) M H l`;
    `curve_divisor_pullback (k:B ring,laurent_base_change (rational_field,k)
        (h:real->B) (xh_function_field M H),laurent_base_change
        (rational_field,k) (h:real->B) (xh_top_function_field_c rational_field
        M H (M * l))) (laurent_const (k:B ring)) (hecke_beta_h_bar (k:B ring) M
        H l) (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`]
   CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CURVE_DIVISOR_DEGREE_PULLBACK THEN ASM_REWRITE_TAC[]);;

let HECKE_PIC0_H_BAR_COSET = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l d.
        hecke_inputs_h_along k h M H l /\
        d IN group_carrier (free_abelian_group {w | curve_place (k:B
            ring,laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) (laurent_const (k:B ring)) w}) /\
        curve_divisor_degree (k,laurent_base_change (rational_field,k)
            (h:real->B) (xh_function_field M H)) (laurent_const (k:B ring)) d =
            &0
        ==> hecke_pic0_h_bar k h M H l (right_coset (free_abelian_group {w |
            curve_place (k:B ring,laurent_base_change (rational_field,k)
            (h:real->B) (xh_function_field M H)) (laurent_const (k:B ring)) w})
            (curve_principal_divisors (k:B ring,laurent_base_change
            (rational_field,k) (h:real->B) (xh_function_field M H))
            (laurent_const (k:B ring)) INTER {e | curve_divisor_degree (k:B
            ring,laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) (laurent_const (k:B ring)) e = &0}) d) =
            right_coset (free_abelian_group {w | curve_place (k:B
                ring,laurent_base_change (rational_field,k) (h:real->B)
                (xh_function_field M H)) (laurent_const (k:B ring)) w})
                (curve_principal_divisors (k:B ring,laurent_base_change
                (rational_field,k) (h:real->B) (xh_function_field M H))
                (laurent_const (k:B ring)) INTER {e | curve_divisor_degree (k:B
                ring,laurent_base_change (rational_field,k) (h:real->B)
                (xh_function_field M H)) (laurent_const (k:B ring)) e = &0})
                (hecke_div_h_bar k h M H l d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_inputs_h_along] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  MP_TAC(ISPECL [`k:B ring`; `laurent_base_change (rational_field,k)
      (h:real->B) (xh_function_field M H)`; `laurent_base_change
      (rational_field,k) (h:real->B) (xh_top_function_field_c rational_field M
      H (M * l))`; `laurent_const (k:B ring)`; `hecke_beta_h_bar (k:B ring) M H
      l`; `hecke_alpha_h_bar (k:B ring) M H l`]
    CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[hecke_alpha_h_bar; hecke_beta_h_bar; hecke_beta_h_bar_of;
                hecke_beta_h_bar_ring_hom_of] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(MP_TAC o SPEC
        `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[hecke_pic0_h_bar; hecke_div_h_bar]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of the norm of beta y. For y in the field of X_H(M) over k  *)
(* such that y and its image under the diamond automorphism at l have        *)
(* coefficients in v, the norm along alpha of beta y has coefficients in v,  *)
(* and its reduction is the coefficientwise l-th power of the reduction of   *)
(* the diamond image times the reduction of y at q^l: the norm identity at   *)
(* a primitive l-th root of unity of k.                                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_NORM_REDUCTION_QEXP_MOD_L = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l v m
     (y:((1->num)->B)#((1->num)->B)->bool).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l /\
        hecke_diamond_inputs_h_all k h M H /\
        y IN ring_carrier (laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) /\
        (!i. laurent_coeff k i y IN v) /\
        (!i. laurent_coeff k i (diamond_aut_h_bar (k:B ring) (h:real->B) M
            (H:int->bool) l y) IN v)
        ==> algebra_norm (laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H),laurent_base_change (rational_field,k)
            (h:real->B) (xh_top_function_field_c rational_field M H (M * l)))
            (hecke_alpha_h_bar (k:B ring) M H l) (hecke_beta_h_bar (k:B ring) M
            H l (y:((1->num)->B)#((1->num)->B)->bool)) IN ring_carrier
            (laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) /\
            (!i. laurent_coeff k i (algebra_norm (laurent_base_change
                (rational_field,k) (h:real->B) (xh_function_field M
                H),laurent_base_change (rational_field,k) (h:real->B)
                (xh_top_function_field_c rational_field M H (M * l)))
                (hecke_alpha_h_bar (k:B ring) M H l) (hecke_beta_h_bar (k:B
                ring) M H l (y:((1->num)->B)#((1->num)->B)->bool))) IN v) /\
            laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B
                ring) v) m) (ring_coset (subring_generated (k:B ring) v) m)
                (algebra_norm (laurent_base_change (rational_field,k)
                (h:real->B) (xh_function_field M H),laurent_base_change
                (rational_field,k) (h:real->B) (xh_top_function_field_c
                rational_field M H (M * l))) (hecke_alpha_h_bar (k:B ring) M H
                l) (hecke_beta_h_bar (k:B ring) M H l
                (y:((1->num)->B)#((1->num)->B)->bool))) =
            ring_mul (laurent_field (quotient_ring (subring_generated (k:B
                ring) v) m))
             (laurent_coeffmap (quotient_ring (subring_generated (k:B ring) v)
                 m,quotient_ring (subring_generated (k:B ring) v) m) (\c.
                 ring_pow (quotient_ring (subring_generated (k:B ring) v) m) c
                 l) (laurent_coeffmap (k:B ring,quotient_ring
                 (subring_generated (k:B ring) v) m) (ring_coset
                 (subring_generated (k:B ring) v) m) (diamond_aut_h_bar (k:B
                 ring) (h:real->B) M (H:int->bool) l y)))
             (laurent_qexpand (quotient_ring (subring_generated (k:B ring) v)
                 m) l (laurent_coeffmap (k:B ring,quotient_ring
                 (subring_generated (k:B ring) v) m) (ring_coset
                 (subring_generated (k:B ring) v) m) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ALGEBRA_NORM_IN_BASE_RING] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_FUNCTION_FIELD_BAR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (map (fun i -> el i (CONJUNCTS th)) [0;1;2])) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l:num`]
    VALUATION_LIES_OVER_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `l:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zeta:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:B ring`; `zeta:B`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?l1. SUC l1 = l` (X_CHOOSE_TAC `l1:num`) THENL
   [MP_TAC(SPEC `l:num` num_CASES) THEN
    MP_TAC(SPEC `l:num` PRIME_IMP_NZ) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
                 `zeta:B`; `y:((1->num)->B)#((1->num)->B)->bool`]
                     QEXPAND_NORM_HECKE_BETA_H_BAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `l - 1 = l1` SUBST1_TAC THENL
   [EXPAND_TAC "l" THEN REWRITE_TAC[SUC_SUB1]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l
      (y:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier
      (laurent_base_change (rational_field,k) (h:real->B) (xh_function_field M
      H))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
      DIAMOND_AUT_H_BAR_IN_GALOIS_GROUP) THEN
    DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:((1->num)->B)#((1->num)->B)->bool) IN laurent_integral_coeffs (k:B ring)
       v /\
    diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l
        (y:((1->num)->B)#((1->num)->B)->bool) IN laurent_integral_coeffs (k:B
        ring) v`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC(ISPECL [`rational_field`; `k:B ring`;
        `h:real->B`; `xh_function_field M H`]
        LAURENT_BASE_CHANGE_SUBSET_LAURENT) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebra_norm (laurent_base_change (rational_field,k)
      (h:real->B) (xh_function_field M H),laurent_base_change
      (rational_field,k) (h:real->B) (xh_top_function_field_c rational_field M
      H (M * l))) (hecke_alpha_h_bar (k:B ring) M H l) (hecke_beta_h_bar (k:B
      ring) M H l (y:((1->num)->B)#((1->num)->B)->bool)) IN
      ring_carrier(laurent_field (k:B ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`;
       `xh_function_field M H`] LAURENT_BASE_CHANGE_SUBSET_LAURENT) THEN
       REWRITE_TAC[ALGEBRA_NORM_IN_BASE_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l1:num`; `zeta:B`;
                 `y:((1->num)->B)#((1->num)->B)->bool`; `diamond_aut_h_bar (k:B
                     ring) (h:real->B) M (H:int->bool) l
                     (y:((1->num)->B)#((1->num)->B)->bool)`; `algebra_norm
                     (laurent_base_change (rational_field,k) (h:real->B)
                     (xh_function_field M H),laurent_base_change
                     (rational_field,k) (h:real->B) (xh_top_function_field_c
                     rational_field M H (M * l))) (hecke_alpha_h_bar (k:B ring)
                     M H l) (hecke_beta_h_bar (k:B ring) M H l
                     (y:((1->num)->B)#((1->num)->B)->bool))`]
    HECKE_NORM_IDENTITY_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The setting of the proofs below (variables k h M H l v m): the field of   *)
(* X_H(M) over k is the q-expansion field of Gamma_H(M) over k, a curve      *)
(* with divisible Pic0; the residue field kb, the endomorphism V of the      *)
(* field over kb with its properties; the place reduction with its two       *)
(* laws and its value on classes; the diamond automorphism at l.             *)
(* ------------------------------------------------------------------------- *)

let mg_red_congr_setting_tac =
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`]
    GAMMAH_FINITE_INDEX_T) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `gammaH M {n | &n IN (H:int->bool)}`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    RULE_ASSUM_TAC(REWRITE_RULE[xh_function_field; xh_function_field_c; el 3
        cj]) THEN
    REWRITE_TAC[xh_function_field; xh_function_field_c; el 3 cj] THEN
    MAP_EVERY ASSUME_TAC cj) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l:num`; `gammaH M {n |
      &n IN (H:int->bool)}`]
    QEXP_FIELD_RESIDUE_FIELD_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`; `gammaH M
      {n | &n IN (H:int->bool)}`; `l:num`]
    QEXP_FUNCTION_FIELD_C_QEXPAND_FROBENIUS_TYPE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i cj)) [0;1;2;3;4;6;7;8;9]) THEN
  SUBGOAL_THEN `field (quotient_ring (subring_generated (k:B ring) v) m) /\
      perfect_field (quotient_ring (subring_generated (k:B ring) v) m)`
      STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (qexp_function_field_c (k:B ring) (gammaH M {n | &n IN
      (H:int->bool)})) /\ field (qexp_function_field_c (quotient_ring
      (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)}))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `gammaH M
      {n | &n IN (H:int->bool)}`]
    REDUCTION_QEXP_MOD_L) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT2(CONJUNCT2 th)) THEN MP_TAC(CONJUNCT1 th)) THEN
  REWRITE_TAC[is_laurent_place_reduction] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl1") (LABEL_TAC "pl2")) THEN
  DISCH_THEN(LABEL_TAC "red") THEN
  SUBGOAL_THEN
   `!e:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag). e IN group_carrier
       (free_abelian_group {w | curve_place (k:B ring,qexp_function_field_c
       (k:B ring) (gammaH M {n | &n IN (H:int->bool)})) (laurent_const (k:B
       ring)) w})
             ==> frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
                 (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)})) e IN
                 group_carrier (free_abelian_group {w | curve_place
                 (quotient_ring (subring_generated (k:B ring) v)
                 m,qexp_function_field_c (quotient_ring (subring_generated (k:B
                 ring) v) m) (gammaH M {n | &n IN (H:int->bool)}))
                 (laurent_const (quotient_ring (subring_generated (k:B ring) v)
                 m)) w})`
  (LABEL_TAC "car") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH
        M {n | &n IN (H:int->bool)})`; `laurent_const (k:B ring)`]
      CURVE_PLACE_MAP_DIVISOR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
      DIAMOND_AUT_H_BAR_IN_GALOIS_GROUP) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN ASM_REWRITE_TAC[]
      THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The agreement on a generator: for y as above with divisor d, the          *)
(* reduction of T_l d is the pushforward along V of the reduction of the     *)
(* diamond image of d plus the pullback along V of the reduction of d.       *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_H_BAR_REDUCTION_GENERATOR = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l v m
     (y:((1->num)->B)#((1->num)->B)->bool)
     (u:((1->num)->B)#((1->num)->B)->bool)
     (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l /\
        hecke_diamond_inputs_h_all k h M H /\
        reduction_inputs_qexp_mod_l k h (v,m) (gammaH M {n | &n IN
            (H:int->bool)}) /\
        y IN ring_carrier (laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) /\
        (!i. laurent_coeff k i y IN v) /\
        (!i. laurent_coeff k i u IN v) /\
        u = diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l y /\
        laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B ring)
            v) m) (ring_coset (subring_generated (k:B ring) v) m) y IN
            ring_carrier (xh_function_field_c (quotient_ring (subring_generated
            (k:B ring) v) m) M H) /\
        ~(laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B
            ring) v) m) (ring_coset (subring_generated (k:B ring) v) m) y =
            ring_0 (laurent_field (quotient_ring (subring_generated (k:B ring)
            v) m))) /\
        laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B ring)
            v) m) (ring_coset (subring_generated (k:B ring) v) m) u IN
            ring_carrier (xh_function_field_c (quotient_ring (subring_generated
            (k:B ring) v) m) M H) /\
        ~(laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B
            ring) v) m) (ring_coset (subring_generated (k:B ring) v) m) u =
            ring_0 (laurent_field (quotient_ring (subring_generated (k:B ring)
            v) m))) /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,laurent_base_change
                  (rational_field,k) (h:real->B) (xh_function_field M H))
                  (laurent_const (k:B ring)) w}) /\
        (!w. curve_place (k,laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) (laurent_const (k:B ring)) w
             ==> dest_frag d w = curve_ord (laurent_base_change
                 (rational_field,k) (h:real->B) (xh_function_field M H)) w y)
        ==> frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
            (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
            (hecke_div_h_bar k h M H l d) =
            frag_add
             (curve_divisor_pushforward (xh_function_field_c (quotient_ring
                 (subring_generated (k:B ring) v) m) M H,xh_function_field_c
                 (quotient_ring (subring_generated (k:B ring) v) m) M H)
                 (laurent_qexpand (quotient_ring (subring_generated (k:B ring)
                 v) m) l)
               (frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
                   (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
                 (frag_extend (frag_of o IMAGE (diamond_aut_h_bar (k:B ring)
                     (h:real->B) M (H:int->bool) l)) d)))
             (curve_divisor_pullback (quotient_ring (subring_generated (k:B
                 ring) v) m,xh_function_field_c (quotient_ring
                 (subring_generated (k:B ring) v) m) M H,xh_function_field_c
                 (quotient_ring (subring_generated (k:B ring) v) m) M H)
                 (laurent_const (quotient_ring (subring_generated (k:B ring) v)
                 m)) (laurent_qexpand (quotient_ring (subring_generated (k:B
                 ring) v) m) l)
               (frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
                   (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
                   d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
  mg_red_congr_setting_tac THEN
  SUBGOAL_THEN `diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l
      (y:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier
      (qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)}))`
      ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
      (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n |
      &n IN (H:int->bool)})`; `laurent_const (k:B ring)`; `diamond_aut_h_bar
      (k:B ring) (h:real->B) M (H:int->bool) l`; `I:B->B`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
    CURVE_DIVISOR_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n |
      &n IN (H:int->bool)})`; `laurent_const (k:B ring)`; `diamond_aut_h_bar
      (k:B ring) (h:real->B) M (H:int->bool) l`; `I:B->B`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`;
                 `y:((1->num)->B)#((1->num)->B)->bool`]
                     CURVE_DIVISOR_IMAGE_PRINCIPAL_ORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM]; DISCH_TAC] THEN
  USE_THEN "pl2" (MP_TAC o SPECL [`y:((1->num)->B)#((1->num)->B)->bool`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "pl2" (MP_TAC o SPECL [`diamond_aut_h_bar (k:B ring) (h:real->B) M
      (H:int->bool) l (y:((1->num)->B)#((1->num)->B)->bool)`; `frag_extend
      (frag_of o IMAGE (diamond_aut_h_bar (k:B ring) (h:real->B) M
      (H:int->bool) l))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
      `v:B->bool`; `m:B->bool`; `y:((1->num)->B)#((1->num)->B)->bool`]
    HECKE_NORM_REDUCTION_QEXP_MOD_L) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN ASM_REWRITE_TAC[]
      THEN
  ABBREV_TAC `nn:((1->num)->B)#((1->num)->B)->bool = algebra_norm
      (qexp_function_field_c (k:B ring) (gammaH M {n | &n IN
      (H:int->bool)}),laurent_base_change (rational_field,k) (h:real->B)
      (xh_top_function_field_c rational_field M H (M * l))) (hecke_alpha_h_bar
      (k:B ring) M H l) (hecke_beta_h_bar (k:B ring) M H l
      (y:((1->num)->B)#((1->num)->B)->bool))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    HECKE_DIAMOND_INPUTS_H_ALL_HECKE_INPUTS_H_ALONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
      HECKE_DIV_H_BAR_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[xh_function_field; xh_function_field_c]
      THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
      `y:((1->num)->B)#((1->num)->B)->bool`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
    HECKE_DIV_H_BAR_PRINCIPAL_NORM) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN ASM_REWRITE_TAC[]
      THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_0 (qexp_function_field_c (quotient_ring (subring_generated (k:B ring)
       v) m) (gammaH M {n | &n IN (H:int->bool)})) = ring_0 (laurent_field
       (quotient_ring (subring_generated (k:B ring) v) m)) /\
    ring_mul (qexp_function_field_c (quotient_ring (subring_generated (k:B
        ring) v) m) (gammaH M {n | &n IN (H:int->bool)})) = ring_mul
        (laurent_field (quotient_ring (subring_generated (k:B ring) v) m))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC `yb:((1->num)->(B->bool))#((1->num)->(B->bool))->bool =
      laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B ring) v)
      m) (ring_coset (subring_generated (k:B ring) v) m)
      (y:((1->num)->B)#((1->num)->B)->bool)` THEN
  ABBREV_TAC `ub:((1->num)->(B->bool))#((1->num)->(B->bool))->bool =
      laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B ring) v)
      m) (ring_coset (subring_generated (k:B ring) v) m) (diamond_aut_h_bar
      (k:B ring) (h:real->B) M (H:int->bool) l
      (y:((1->num)->B)#((1->num)->B)->bool))` THEN
  ABBREV_TAC `gg:((1->num)->(B->bool))#((1->num)->(B->bool))->bool =
      laurent_coeffmap (quotient_ring (subring_generated (k:B ring) v)
      m,quotient_ring (subring_generated (k:B ring) v) m) (\c. ring_pow
      (quotient_ring (subring_generated (k:B ring) v) m) c l)
      (ub:((1->num)->(B->bool))#((1->num)->(B->bool))->bool)` THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`; `gammaH M
      {n | &n IN (H:int->bool)}`]
    RING_AUTOMORPHISM_QEXP_FUNCTION_FIELD_C_COEFFMAP_FROBENIUS) THEN
  ASM_REWRITE_TAC[ring_automorphism] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `(gg:((1->num)->(B->bool))#((1->num)->(B->bool))->bool) IN ring_carrier
       (qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
       m) (gammaH M {n | &n IN (H:int->bool)})) /\ ~(gg = ring_0 (laurent_field
       (quotient_ring (subring_generated (k:B ring) v) m)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "gg" THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `qexp_function_field_c (quotient_ring (subring_generated (k:B
          ring) v) m) (gammaH M {n | &n IN (H:int->bool)})` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MP_TAC(ISPECL [`qexp_function_field_c (quotient_ring (subring_generated
          (k:B ring) v) m) (gammaH M {n | &n IN (H:int->bool)})`;
          `qexp_function_field_c (quotient_ring (subring_generated (k:B ring)
          v) m) (gammaH M {n | &n IN (H:int->bool)})`; `laurent_coeffmap
          (quotient_ring (subring_generated (k:B ring) v) m,quotient_ring
          (subring_generated (k:B ring) v) m) (\c. ring_pow (quotient_ring
          (subring_generated (k:B ring) v) m) c l)`;
                     `ub:((1->num)->(B->bool))#((1->num)->(B->bool))-> bool`]
                         RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (qexp_function_field_c (quotient_ring
      (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)}),qexp_function_field_c (quotient_ring (subring_generated
      (k:B ring) v) m) (gammaH M {n | &n IN (H:int->bool)})) (laurent_qexpand
      (quotient_ring (subring_generated (k:B ring) v) m) l)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_MONOMORPHISM THEN
    MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand (quotient_ring (subring_generated (k:B ring) v) m) l
       (yb:((1->num)->(B->bool))#((1->num)->(B->bool))->bool) IN ring_carrier
       (qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
       m) (gammaH M {n | &n IN (H:int->bool)})) /\
    ~(laurent_qexpand (quotient_ring (subring_generated (k:B ring) v) m) l
        (yb:((1->num)->(B->bool))#((1->num)->(B->bool))->bool) = ring_0
        (laurent_field (quotient_ring (subring_generated (k:B ring) v) m)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `qexp_function_field_c (quotient_ring (subring_generated (k:B
          ring) v) m) (gammaH M {n | &n IN (H:int->bool)})` THEN
          ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`qexp_function_field_c (quotient_ring (subring_generated
          (k:B ring) v) m) (gammaH M {n | &n IN (H:int->bool)})`;
          `qexp_function_field_c (quotient_ring (subring_generated (k:B ring)
          v) m) (gammaH M {n | &n IN (H:int->bool)})`; `laurent_qexpand
          (quotient_ring (subring_generated (k:B ring) v) m) l`;
          `yb:((1->num)->(B->bool))#((1->num)->(B->bool))->bool`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_qexpand (quotient_ring (subring_generated (k:B ring) v)
      m) l (gg:((1->num)->(B->bool))#((1->num)->(B->bool))->bool) = ring_pow
      (qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)}))
      (ub:((1->num)->(B->bool))#((1->num)->(B->bool))->bool) l`
  ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_POW_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC LAURENT_QEXPAND_COEFFMAP_FROBENIUS THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_SUBSET_LAURENT THEN
    EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B ring) v)
       m) (ring_coset (subring_generated (k:B ring) v) m)
       (nn:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier
       (qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
       m) (gammaH M {n | &n IN (H:int->bool)})) /\
    ~(laurent_coeffmap (k:B ring,quotient_ring (subring_generated (k:B ring) v)
        m) (ring_coset (subring_generated (k:B ring) v) m)
        (nn:((1->num)->B)#((1->num)->B)->bool) = ring_0 (laurent_field
        (quotient_ring (subring_generated (k:B ring) v) m)))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`qexp_function_field_c (quotient_ring (subring_generated
         (k:B ring) v) m) (gammaH M {n | &n IN (H:int->bool)})`;
         `gg:((1->num)->(B->bool))#((1->num)->(B->bool))->bool`;
         `laurent_qexpand (quotient_ring (subring_generated (k:B ring) v) m) l
         (yb:((1->num)->(B->bool))#((1->num)->(B->bool))->bool)`] RING_MUL)
         THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`qexp_function_field_c (quotient_ring (subring_generated
          (k:B ring) v) m) (gammaH M {n | &n IN (H:int->bool)})`;
          `gg:((1->num)->(B->bool))#((1->num)->(B->bool))->bool`;
          `laurent_qexpand (quotient_ring (subring_generated (k:B ring) v) m) l
          (yb:((1->num)->(B->bool))#((1->num)->(B->bool))->bool)`]
        FIELD_MUL_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "pl2" (MP_TAC o SPECL [`nn:((1->num)->B)#((1->num)->B)->bool`;
      `hecke_div_h_bar (k:B ring) h M H l
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  USE_THEN "car" (MP_TAC o SPEC
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "car" (MP_TAC o SPEC `frag_extend (frag_of o IMAGE
      (diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "car" (MP_TAC o SPEC `hecke_div_h_bar (k:B ring) h M H l
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (subring_generated (k:B ring) v) m`; `qexp_function_field_c
       (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
       (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
       ring) v) m)`; `laurent_qexpand (quotient_ring (subring_generated (k:B
       ring) v) m) l`; `l:num`;
    `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring) (h:real->B)
        (v,m) (gammaH M {n | &n IN (H:int->bool)})) (hecke_div_h_bar (k:B ring)
        h M H l (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)))`;
    `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring) (h:real->B)
        (v,m) (gammaH M {n | &n IN (H:int->bool)})) (frag_extend (frag_of o
        IMAGE (diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l))
        (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)))`;
    `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring) (h:real->B)
        (v,m) (gammaH M {n | &n IN (H:int->bool)}))
        (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`;
    `gg:((1->num)->(B->bool))#((1->num)->(B->bool))->bool`;
        `ub:((1->num)->(B->bool))#((1->num)->(B->bool))->bool`;
        `yb:((1->num)->(B->bool))#((1->num)->(B->bool))->bool`]
   CURVE_FROBENIUS_TYPE_ENDO_DIVISOR_OF_PRODUCT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same for every divisor of degree 0: both sides are homomorphisms of   *)
(* divisors, the divisors of the functions y above generate the principal    *)
(* divisors, and Pic0 is divisible.                                          *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_H_BAR_REDUCTION_DEGREE_0 = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l v m
     (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l /\
        hecke_diamond_inputs_h_all k h M H /\
        reduction_inputs_qexp_mod_l k h (v,m) (gammaH M {n | &n IN
            (H:int->bool)}) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k:B
            ring,laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H)) (laurent_const (k:B ring)) w}) /\
        curve_divisor_degree (k,laurent_base_change (rational_field,k)
            (h:real->B) (xh_function_field M H)) (laurent_const (k:B ring)) d =
            &0
        ==> frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
            (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
            (hecke_div_h_bar k h M H l d) =
            frag_add
             (curve_divisor_pushforward (xh_function_field_c (quotient_ring
                 (subring_generated (k:B ring) v) m) M H,xh_function_field_c
                 (quotient_ring (subring_generated (k:B ring) v) m) M H)
                 (laurent_qexpand (quotient_ring (subring_generated (k:B ring)
                 v) m) l)
               (frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
                   (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
                 (frag_extend (frag_of o IMAGE (diamond_aut_h_bar (k:B ring)
                     (h:real->B) M (H:int->bool) l)) d)))
             (curve_divisor_pullback (quotient_ring (subring_generated (k:B
                 ring) v) m,xh_function_field_c (quotient_ring
                 (subring_generated (k:B ring) v) m) M H,xh_function_field_c
                 (quotient_ring (subring_generated (k:B ring) v) m) M H)
                 (laurent_const (quotient_ring (subring_generated (k:B ring) v)
                 m)) (laurent_qexpand (quotient_ring (subring_generated (k:B
                 ring) v) m) l)
               (frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
                   (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
                   d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  mg_red_congr_setting_tac THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    HECKE_DIAMOND_INPUTS_H_ALL_HECKE_INPUTS_H_ALONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
      HECKE_DIV_H_BAR_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[xh_function_field; xh_function_field_c]
      THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n |
      &n IN (H:int->bool)})`; `laurent_const (k:B ring)`; `quotient_ring
      (subring_generated (k:B ring) v) m`; `qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)`; `place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
      (gammaH M {n | &n IN (H:int->bool)})`]
    CURVE_PLACE_MAP_DIVISOR_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n |
      &n IN (H:int->bool)})`; `laurent_const (k:B ring)`; `k:B ring`;
      `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)})`;
      `laurent_const (k:B ring)`;
                 `IMAGE (diamond_aut_h_bar (k:B ring) (h:real->B) M
                     (H:int->bool) l)`] CURVE_PLACE_MAP_DIVISOR_HOMOMORPHISM)
                     THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `curve_place (quotient_ring (subring_generated (k:B ring) v)
       m,qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
       m) (gammaH M {n | &n IN (H:int->bool)})) (laurent_qexpand (quotient_ring
       (subring_generated (k:B ring) v) m) l o laurent_const (quotient_ring
       (subring_generated (k:B ring) v) m)) = curve_place (quotient_ring
       (subring_generated (k:B ring) v) m,qexp_function_field_c (quotient_ring
       (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
       (H:int->bool)})) (laurent_const (quotient_ring (subring_generated (k:B
       ring) v) m))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
       `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
       m) (gammaH M {n | &n IN (H:int->bool)})`; `laurent_qexpand
       (quotient_ring (subring_generated (k:B ring) v) m) l o laurent_const
       (quotient_ring (subring_generated (k:B ring) v) m)`; `laurent_const
       (quotient_ring (subring_generated (k:B ring) v) m)`]
      CURVE_PLACE_CONG) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)})`; `qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)`; `laurent_qexpand (quotient_ring (subring_generated (k:B
      ring) v) m) l`]
    CURVE_DIVISOR_PUSHFORWARD_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)})`; `qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)`; `laurent_qexpand (quotient_ring (subring_generated (k:B
      ring) v) m) l`]
    CURVE_DIVISOR_PULLBACK_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_homomorphism (free_abelian_group {w | curve_place (k:B
      ring,qexp_function_field_c (k:B ring) (gammaH M {n | &n IN
      (H:int->bool)})) (laurent_const (k:B ring)) w},free_abelian_group {w |
      curve_place (quotient_ring (subring_generated (k:B ring) v)
      m,qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
      m) (gammaH M {n | &n IN (H:int->bool)})) (laurent_const (quotient_ring
      (subring_generated (k:B ring) v) m)) w})
      (\e:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag). frag_extend
      (frag_of o place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
      (gammaH M {n | &n IN (H:int->bool)})) (hecke_div_h_bar (k:B ring) h M H l
      e))` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\e:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag). frag_extend
         (frag_of o place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
         (gammaH M {n | &n IN (H:int->bool)})) (hecke_div_h_bar (k:B ring) h M
         H l e)) = frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
         (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)})) o
         hecke_div_h_bar (k:B ring) h M H l`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `free_abelian_group
        {w | curve_place (k:B ring,qexp_function_field_c (k:B ring) (gammaH M
        {n | &n IN (H:int->bool)})) (laurent_const (k:B ring)) w}` THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (free_abelian_group {w | curve_place (k:B
      ring,qexp_function_field_c (k:B ring) (gammaH M {n | &n IN
      (H:int->bool)})) (laurent_const (k:B ring)) w},free_abelian_group {w |
      curve_place (quotient_ring (subring_generated (k:B ring) v)
      m,qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
      m) (gammaH M {n | &n IN (H:int->bool)})) (laurent_const (quotient_ring
      (subring_generated (k:B ring) v) m)) w})
      (\e:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag). frag_add
      (curve_divisor_pushforward (qexp_function_field_c (quotient_ring
      (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)}),qexp_function_field_c (quotient_ring (subring_generated
      (k:B ring) v) m) (gammaH M {n | &n IN (H:int->bool)})) (laurent_qexpand
      (quotient_ring (subring_generated (k:B ring) v) m) l) (frag_extend
      (frag_of o place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
      (gammaH M {n | &n IN (H:int->bool)})) (frag_extend (frag_of o IMAGE
      (diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l)) e)))
      (curve_divisor_pullback (quotient_ring (subring_generated (k:B ring) v)
      m,qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
      m) (gammaH M {n | &n IN (H:int->bool)}),qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})) (laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)) (laurent_qexpand (quotient_ring (subring_generated (k:B
      ring) v) m) l) (frag_extend (frag_of o place_reduction_qexp_mod_l (k:B
      ring) (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)})) e)))`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`curve_divisor_pushforward (qexp_function_field_c
       (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
       (H:int->bool)}),qexp_function_field_c (quotient_ring (subring_generated
       (k:B ring) v) m) (gammaH M {n | &n IN (H:int->bool)})) (laurent_qexpand
       (quotient_ring (subring_generated (k:B ring) v) m) l) o frag_extend
       (frag_of o place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
       (gammaH M {n | &n IN (H:int->bool)})) o frag_extend (frag_of o IMAGE
       (diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l))`;
       `curve_divisor_pullback (quotient_ring (subring_generated (k:B ring) v)
       m,qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
       m) (gammaH M {n | &n IN (H:int->bool)}),qexp_function_field_c
       (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
       (H:int->bool)})) (laurent_const (quotient_ring (subring_generated (k:B
       ring) v) m)) (laurent_qexpand (quotient_ring (subring_generated (k:B
       ring) v) m) l) o frag_extend (frag_of o place_reduction_qexp_mod_l (k:B
       ring) (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))`;
       `free_abelian_group {w | curve_place (k:B ring,qexp_function_field_c
       (k:B ring) (gammaH M {n | &n IN (H:int->bool)})) (laurent_const (k:B
       ring)) w}`; `free_abelian_group {w | curve_place (quotient_ring
       (subring_generated (k:B ring) v) m,qexp_function_field_c (quotient_ring
       (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
       (H:int->bool)})) (laurent_const (quotient_ring (subring_generated (k:B
       ring) v) m)) w}`]
      ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL) THEN
    REWRITE_TAC[ABELIAN_FREE_ABELIAN_GROUP; CONJUNCT2 FREE_ABELIAN_GROUP;
                o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
         `free_abelian_group {w | curve_place (quotient_ring (subring_generated
         (k:B ring) v) m,qexp_function_field_c (quotient_ring
         (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
         (H:int->bool)})) (laurent_const (quotient_ring (subring_generated (k:B
         ring) v) m)) w}` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
          `free_abelian_group {w | curve_place (k:B ring,qexp_function_field_c
          (k:B ring) (gammaH M {n | &n IN (H:int->bool)})) (laurent_const (k:B
          ring)) w}` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
          `free_abelian_group {w | curve_place (quotient_ring
          (subring_generated (k:B ring) v) m,qexp_function_field_c
          (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n
          IN (H:int->bool)})) (laurent_const (quotient_ring (subring_generated
          (k:B ring) v) m)) w}` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
      `v:B->bool`; `m:B->bool`; `l:num`]
    PRINCIPAL_LE_CLOSURE_DIVISOR_LAURENT_INTEGRAL_DIAMOND_AUT_H_BAR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN ASM_REWRITE_TAC[]
      THEN
  DISCH_THEN(LABEL_TAC "gen") THEN
  USE_THEN "gen" (fun th ->
    MP_TAC(ISPECL
     [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN
         (H:int->bool)})`; `laurent_const (k:B ring)`;
      `{w | curve_place (quotient_ring (subring_generated (k:B ring) v)
          m,qexp_function_field_c (quotient_ring (subring_generated (k:B ring)
          v) m) (gammaH M {n | &n IN (H:int->bool)})) (laurent_const
          (quotient_ring (subring_generated (k:B ring) v) m)) w}`;
      `\e:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag). frag_extend
          (frag_of o place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
          (gammaH M {n | &n IN (H:int->bool)})) (hecke_div_h_bar (k:B ring) h M
          H l e)`; `\e:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag).
          frag_add (curve_divisor_pushforward (qexp_function_field_c
          (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n
          IN (H:int->bool)}),qexp_function_field_c (quotient_ring
          (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
          (H:int->bool)})) (laurent_qexpand (quotient_ring (subring_generated
          (k:B ring) v) m) l) (frag_extend (frag_of o
          place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m) (gammaH M {n
          | &n IN (H:int->bool)})) (frag_extend (frag_of o IMAGE
          (diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l)) e)))
          (curve_divisor_pullback (quotient_ring (subring_generated (k:B ring)
          v) m,qexp_function_field_c (quotient_ring (subring_generated (k:B
          ring) v) m) (gammaH M {n | &n IN
          (H:int->bool)}),qexp_function_field_c (quotient_ring
          (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
          (H:int->bool)})) (laurent_const (quotient_ring (subring_generated
          (k:B ring) v) m)) (laurent_qexpand (quotient_ring (subring_generated
          (k:B ring) v) m) l) (frag_extend (frag_of o
          place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m) (gammaH M {n
          | &n IN (H:int->bool)})) e))`; rand(rand(rand(concl th)))]
     CURVE_DIVISOR_HOMS_EQ_OF_AGREE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool` (X_CHOOSE_THEN
         `u:((1->num)->B)#((1->num)->B)->bool` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl)) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
        `v:B->bool`; `m:B->bool`; `y:((1->num)->B)#((1->num)->B)->bool`;
                   `diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l
                       (y:((1->num)->B)#((1->num)->B)->bool)`;
                       `e:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
      HECKE_DIV_H_BAR_REDUCTION_GENERATOR) THEN
    REWRITE_TAC[xh_function_field; xh_function_field_c] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC
        `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`) THEN
        ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The congruence relation on the classes of X_H(M).                         *)
(* ------------------------------------------------------------------------- *)

let REDUCTION_QEXP_MOD_L_GAMMAH_HECKE_OPERATOR_H_ALONG = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l v m z.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l /\
        hecke_diamond_inputs_h_all k h M H /\
        reduction_inputs_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H}) /\
        z IN group_carrier (curve_pic0 (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k))
        ==> reduction_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H})
              (hecke_operator_h_along k h M H l z) =
            group_mul (curve_pic0 (quotient_ring (subring_generated (k:B ring)
                v) m,xh_function_field_c (quotient_ring (subring_generated (k:B
                ring) v) m) M H) (laurent_const (quotient_ring
                (subring_generated (k:B ring) v) m)))
             (qexp_frobenius_pushforward_mod_l (quotient_ring
                 (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN H}) l
               (reduction_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H})
                 (diamond_h_bar k h M H l z)))
             (qexp_frobenius_pullback_mod_l (quotient_ring (subring_generated
                 (k:B ring) v) m) (gammaH M {n | &n IN H}) l
               (reduction_qexp_mod_l k h (v,m) (gammaH M {n | &n IN H}) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  mg_red_congr_setting_tac THEN
  SUBGOAL_THEN
   `?d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag). d IN group_carrier
       (free_abelian_group {w | curve_place (k:B ring,qexp_function_field_c
       (k:B ring) (gammaH M {n | &n IN (H:int->bool)})) (laurent_const (k:B
       ring)) w}) /\
             curve_divisor_degree (k:B ring,qexp_function_field_c (k:B ring)
                 (gammaH M {n | &n IN (H:int->bool)})) (laurent_const (k:B
                 ring)) d = &0 /\
             z = right_coset (free_abelian_group {w | curve_place (k:B
                 ring,qexp_function_field_c (k:B ring) (gammaH M {n | &n IN
                 (H:int->bool)})) (laurent_const (k:B ring)) w})
                 (curve_principal_divisors (k:B ring,qexp_function_field_c (k:B
                 ring) (gammaH M {n | &n IN (H:int->bool)})) (laurent_const
                 (k:B ring)) INTER {e | curve_divisor_degree (k:B
                 ring,qexp_function_field_c (k:B ring) (gammaH M {n | &n IN
                 (H:int->bool)})) (laurent_const (k:B ring)) e = &0}) d`
  (X_CHOOSE_THEN `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`
      (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
   [UNDISCH_TAC
     `z IN group_carrier (curve_pic0 (k:B ring,qexp_function_field_c (k:B ring)
         (gammaH M {n | &n IN (H:int->bool)})) (laurent_const (k:B ring)))`
         THEN
    ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    HECKE_DIAMOND_INPUTS_H_ALL_HECKE_INPUTS_H_ALONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
      HECKE_DIV_H_BAR_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[xh_function_field; xh_function_field_c]
      THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
      HECKE_DIV_H_BAR_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[xh_function_field; xh_function_field_c]
      THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n |
      &n IN (H:int->bool)})`; `laurent_const (k:B ring)`; `diamond_aut_h_bar
      (k:B ring) (h:real->B) M (H:int->bool) l`; `I:B->B`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
    CURVE_DIVISOR_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n |
      &n IN (H:int->bool)})`; `laurent_const (k:B ring)`; `diamond_aut_h_bar
      (k:B ring) (h:real->B) M (H:int->bool) l`; `I:B->B`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
    CURVE_DIVISOR_DEGREE_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  USE_THEN "car" (MP_TAC o SPEC
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "car" (MP_TAC o SPEC `frag_extend (frag_of o IMAGE
      (diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n |
      &n IN (H:int->bool)})`; `laurent_const (k:B ring)`; `quotient_ring
      (subring_generated (k:B ring) v) m`; `qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)`; `place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
      (gammaH M {n | &n IN (H:int->bool)})`;
                 `frag_extend (frag_of o IMAGE (diamond_aut_h_bar (k:B ring)
                     (h:real->B) M (H:int->bool) l))
                     (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`]
                     CURVE_PLACE_MAP_DIVISOR_DEGREE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n |
      &n IN (H:int->bool)})`; `laurent_const (k:B ring)`; `quotient_ring
      (subring_generated (k:B ring) v) m`; `qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)`; `place_reduction_qexp_mod_l (k:B ring) (h:real->B) (v,m)
      (gammaH M {n | &n IN (H:int->bool)})`;
                 `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
                     CURVE_PLACE_MAP_DIVISOR_DEGREE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)})`; `laurent_qexpand (quotient_ring
      (subring_generated (k:B ring) v) m) l o laurent_const (quotient_ring
      (subring_generated (k:B ring) v) m)`; `laurent_const (quotient_ring
      (subring_generated (k:B ring) v) m)`]
    CURVE_PLACE_CONG) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
  SUBGOAL_THEN `algebraic_extension (qexp_function_field_c (quotient_ring
      (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)}),qexp_function_field_c (quotient_ring (subring_generated
      (k:B ring) v) m) (gammaH M {n | &n IN (H:int->bool)})) (laurent_qexpand
      (quotient_ring (subring_generated (k:B ring) v) m) l)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)})`; `qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)`; `laurent_qexpand (quotient_ring (subring_generated (k:B
      ring) v) m) l`; `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B
      ring) (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
      (frag_extend (frag_of o IMAGE (diamond_aut_h_bar (k:B ring) (h:real->B) M
      (H:int->bool) l))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)))`]
      CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)})`; `qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)`; `laurent_qexpand (quotient_ring (subring_generated (k:B
      ring) v) m) l`; `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B
      ring) (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
      (frag_extend (frag_of o IMAGE (diamond_aut_h_bar (k:B ring) (h:real->B) M
      (H:int->bool) l))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)))`]
      CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)})`; `qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)`; `laurent_qexpand (quotient_ring (subring_generated (k:B
      ring) v) m) l`; `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B
      ring) (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`]
      CURVE_DIVISOR_PULLBACK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)})`; `qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})`; `laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)`; `laurent_qexpand (quotient_ring (subring_generated (k:B
      ring) v) m) l`; `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B
      ring) (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`]
      CURVE_DIVISOR_DEGREE_PULLBACK) THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
      HECKE_OPERATOR_H_ALONG_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
      HECKE_PIC0_H_BAR_COSET) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[xh_function_field; xh_function_field_c]
      THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "red" (MP_TAC o SPEC `hecke_div_h_bar (k:B ring) h M H l
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
      `v:B->bool`; `m:B->bool`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
    HECKE_DIV_H_BAR_REDUCTION_DEGREE_0) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN ASM_REWRITE_TAC[]
      THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[diamond_h_bar] THEN
  MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH M {n |
      &n IN (H:int->bool)})`; `laurent_const (k:B ring)`; `diamond_aut_h_bar
      (k:B ring) (h:real->B) M (H:int->bool) l`; `I:B->B`;
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`]
    CURVE_PIC0_IMAGE_COSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "red" (MP_TAC o SPEC `frag_extend (frag_of o IMAGE
      (diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "red" (MP_TAC o SPEC
      `d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`; `gammaH M
      {n | &n IN (H:int->bool)}`; `l:num`]
    QEXP_FROBENIUS_INPUTS_MOD_L_AND_FINRANK_ALONG_OF_TRANSCENDENTAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[qexp_frobenius_pushforward_mod_l;
                qexp_frobenius_pullback_mod_l; CONJUNCT1 th]) THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)})`; `laurent_const (quotient_ring
      (subring_generated (k:B ring) v) m)`; `laurent_qexpand (quotient_ring
      (subring_generated (k:B ring) v) m) l`; `l:num`]
    CURVE_FROBENIUS_TYPE_ENDO_PIC0_MAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
        (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
        (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))`
        (CONJUNCT2(CONJUNCT2 th))) THEN
    MP_TAC(SPEC `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring)
        (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)})) (frag_extend
        (frag_of o IMAGE (diamond_aut_h_bar (k:B ring) (h:real->B) M
        (H:int->bool) l))
        (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)))`
        (CONJUNCT2(CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`quotient_ring (subring_generated (k:B ring) v) m`;
      `qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)})`; `laurent_const (quotient_ring
      (subring_generated (k:B ring) v) m)`; `curve_divisor_pushforward
      (qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v) m)
      (gammaH M {n | &n IN (H:int->bool)}),qexp_function_field_c (quotient_ring
      (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN (H:int->bool)}))
      (laurent_qexpand (quotient_ring (subring_generated (k:B ring) v) m) l)
      (frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring) (h:real->B)
      (v,m) (gammaH M {n | &n IN (H:int->bool)})) (frag_extend (frag_of o IMAGE
      (diamond_aut_h_bar (k:B ring) (h:real->B) M (H:int->bool) l))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag))))`;
      `curve_divisor_pullback (quotient_ring (subring_generated (k:B ring) v)
      m,qexp_function_field_c (quotient_ring (subring_generated (k:B ring) v)
      m) (gammaH M {n | &n IN (H:int->bool)}),qexp_function_field_c
      (quotient_ring (subring_generated (k:B ring) v) m) (gammaH M {n | &n IN
      (H:int->bool)})) (laurent_const (quotient_ring (subring_generated (k:B
      ring) v) m)) (laurent_qexpand (quotient_ring (subring_generated (k:B
      ring) v) m) l) (frag_extend (frag_of o place_reduction_qexp_mod_l (k:B
      ring) (h:real->B) (v,m) (gammaH M {n | &n IN (H:int->bool)}))
      (d:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)))`]
    CURVE_PIC0_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The trivial subgroup H: the field of X_H(M) is the field of X_1(M), and   *)
(* the Hecke and diamond operators of the two Jacobians are the same maps.   *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_H_ALONG_TRIVIAL_EQ_ONE_BAR = prove
 (`!(k:B ring) (h:real->B) M l.
        hecke_operator_h_along k h M {&1} l = hecke_operator_one_bar k h M l`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{n | &n IN {(&1):int}} = {1}` ASSUME_TAC THENL
      [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ]; ALL_TAC]
      THEN
  SUBGOAL_THEN
   `hecke_alpha_h_bar (k:B ring) M {&1} l = hecke_alpha_one_bar k M l`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; hecke_alpha_h_bar; hecke_alpha_one_bar];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_beta_h_bar (k:B ring) M {&1} l = hecke_beta_one_bar k M l`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; hecke_beta_h_bar; hecke_beta_one_bar;
                hecke_beta_h_bar_of; hecke_beta_one_bar_of;
                hecke_beta_h_bar_ring_hom_of; hecke_beta_one_bar_ring_hom_of;
                hecke_alpha_h_bar; hecke_alpha_one_bar;
                hecke_beta_h_defined; hecke_beta_one_defined;
                    xh_function_field; xh_function_field_c;
                    xh_top_function_field_c; x1_function_field;
                    x1_function_field_c; x1x0_function_field_c] THEN
    ASM_REWRITE_TAC[GAMMAH_TRIVIAL];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_operator_one_bar; hecke_operator_h_along;
              hecke_operator_one_along; COND_RATOR;
              hecke_inputs_h_along; hecke_inputs_one_along;
              hecke_pic0_h_bar; hecke_pic0_one_bar;
              hecke_div_h_bar; hecke_div_one_bar;
              hecke_beta_h_defined; hecke_beta_one_defined; xh_function_field;
                  xh_function_field_c; xh_top_function_field_c;
                  x1_function_field; x1_function_field_c;
                  x1x0_function_field_c;
              x1_function_field_bar; jone] THEN
  ASM_REWRITE_TAC[GAMMAH_TRIVIAL]);;

let DIAMOND_H_BAR_TRIVIAL_EQ_ONE_BAR = prove
 (`!(k:B ring) (h:real->B) M d.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        coprime(d,M) /\ hecke_diamond_inputs_all k h M
        ==> diamond_h_bar k h M {&1} d = diamond_one_bar k h M d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond_h_bar; diamond_one_bar] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_H_BAR_TRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num` o CONJUNCT2 o
      GEN_REWRITE_RULE I [hecke_diamond_inputs_all]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The congruence relation on the Jacobian of X_1(M).                        *)
(* ------------------------------------------------------------------------- *)

let REDUCTION_QEXP_MOD_L_GAMMA1_HECKE_OPERATOR_ONE_BAR = prove
 (`!(k:B ring) (h:real->B) M l v m z.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ prime l /\ ~(l divides M) /\
        valuation_lies_over k (v,m) l /\
        hecke_diamond_inputs_all k h M /\
        reduction_inputs_qexp_mod_l k h (v,m) (congruence_subgroup_1 M) /\
        z IN group_carrier (jone k h M)
        ==> reduction_qexp_mod_l k h (v,m) (congruence_subgroup_1 M)
              (hecke_operator_one_bar k h M l z) =
            group_mul (curve_pic0 (quotient_ring (subring_generated (k:B ring)
                v) m,x1_function_field_c (quotient_ring (subring_generated (k:B
                ring) v) m) M) (laurent_const (quotient_ring (subring_generated
                (k:B ring) v) m)))
             (qexp_frobenius_pushforward_mod_l (quotient_ring
                 (subring_generated (k:B ring) v) m) (congruence_subgroup_1 M)
                     l
               (reduction_qexp_mod_l k h (v,m) (congruence_subgroup_1 M)
                 (diamond_one_bar k h M l z)))
             (qexp_frobenius_pullback_mod_l (quotient_ring (subring_generated
                 (k:B ring) v) m) (congruence_subgroup_1 M) l
               (reduction_qexp_mod_l k h (v,m) (congruence_subgroup_1 M) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k:B ring) (h:real->B)`
    THEN SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `{n | &n IN {(&1):int}} = {1}` ASSUME_TAC THENL
      [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ]; ALL_TAC]
      THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `{(&1):int}`; `l:num`;
                 `v:B->bool`; `m:B->bool`;
                     `z:((((((1->num)->B)#((1->num)->B)->bool)->bool)frag))->
                     bool`]
    REDUCTION_QEXP_MOD_L_GAMMAH_HECKE_OPERATOR_H_ALONG) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    HECKE_OPERATOR_H_ALONG_TRIVIAL_EQ_ONE_BAR) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    DIAMOND_H_BAR_TRIVIAL_EQ_ONE_BAR) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c;
              x1_function_field_c] THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_DIAMOND_INPUTS_H_ALL THEN
    ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL];
    UNDISCH_TAC `z IN group_carrier (jone (k:B ring) h M)` THEN
    REWRITE_TAC[jone; x1_function_field_bar; x1_function_field;
                x1_function_field_c]]);;

the_interface := mg_red_congr_saved_interface;;
type_invention_error := mg_red_congr_saved_tie;;
