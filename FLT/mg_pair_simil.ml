(* ========================================================================= *)
(* The similitude pairing on the rational Tate module of the Jacobian of     *)
(* X_H(M).                                                                   *)
(*                                                                           *)
(* Let k be an algebraically closed field, algebraic over the rationals, p a *)
(* prime, X the Jacobian of X_H(M) over k, T and V its Tate module and its   *)
(* rational Tate module at p. The Weil pairing e on T (FLT/                  *)
(* curvetatepair.ml; CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS_CURVE at the *)
(* curve of XH_FUNCTION_FIELD_BAR_CURVE) has a form ef on V, linear over the *)
(* p-adic numbers (FLT/mg_pair_tate_form.ml). The automorphisms of the       *)
(* function field over k leave e invariant, a Frobenius element at a prime   *)
(* l other than p multiplies it by l, and the two correspondences of the     *)
(* Hecke operator at l are adjoint (XH_TATE_PAIRING_AUT_INVARIANT,           *)
(* XH_TATE_PAIRING_FROBENIUS, XH_TATE_PAIRING_HECKE). With the action Wf of  *)
(* the Fricke automorphism on X (FLT/mg_pair_fricke_card.ml) the form        *)
(*                                                                           *)
(*     bf x y = ef x (Wf y)                                                  *)
(*                                                                           *)
(* is alternating with trivial left kernel, the Hecke operators at all       *)
(* primes and the diamond operators are self-adjoint for it, and             *)
(* bf (<l> (sg x)) (sg y) = l * bf x y for a Frobenius element sg at a prime *)
(* l that does not divide M p                                                *)
(* (EXISTS_DIAMOND_FROBENIUS_SIMILITUDE_PAIRING_RATIONAL_TATE_MODULE_JH).    *)
(* ========================================================================= *)

let mg_pair_simil_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pair_fricke_card.ml";;
type_invention_error := false;;
needs "FLT/mg_pair_tate_form.ml";;
prioritize_int();; prioritize_complex();; prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_pair_det_jh.ml";;
prioritize_complex();; prioritize_int();; prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/primroottower.ml";;
type_invention_error := true;;

let mg_pair_simil_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Weil pairing on the Tate module of a curve over an algebraically      *)
(* closed field of characteristic 0 (the divisibility of the Jacobian is a   *)
(* theorem there).                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS_CURVE = prove
 (`!k l (h:A->B) p zeta.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        curve_over (k,l) h /\
        prime p /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!n. ring_pow k (zeta (SUC n)) p = zeta n)
        ==> ?e.
          (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e x y IN ring_carrier(padic_integer_ring p)) /\
          (!x x' y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            x' IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e (group_mul (tate_module (curve_pic0 (k,l) h) p) x x') y =
                ring_add (padic_integer_ring p) (e x y) (e x' y)) /\
          (!x y y'. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y' IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e x (group_mul (tate_module (curve_pic0 (k,l) h) p) y y') =
                ring_add (padic_integer_ring p) (e x y) (e x y')) /\
          (!a x y. a IN ring_carrier(padic_integer_ring p) /\
            x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e (tate_module_smul (curve_pic0 (k,l) h) p a x) y =
                ring_mul (padic_integer_ring p) a (e x y)) /\
          (!a x y. a IN ring_carrier(padic_integer_ring p) /\
            x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e x (tate_module_smul (curve_pic0 (k,l) h) p a y) =
                ring_mul (padic_integer_ring p) a (e x y)) /\
          (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
            x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> w (x n) (y n) =
                ring_pow k (zeta n) (padic_appr p n (e x y))) /\
          (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
            ==> e y x = ring_neg (padic_integer_ring p) (e x y)) /\
          (!x. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
            (!y. y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                 ==> e x y = ring_0 (padic_integer_ring p))
            ==> x = group_id(tate_module (curve_pic0 (k,l) h) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l2:B ring`; `h2:A->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY X_GEN_TAC [`m:int`; `y:(B->bool)frag->bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_PIC0_ZDIVISIBLE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL THEN EXISTS_TAC `w:B` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
               RING_CHAR_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC RING_CHAR_EQ_0_FIELD_HOMOMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h2:A->B`] THEN
  ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                FIELD_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* The two correspondences of a pair of finite maps j1, j2 of a curve in     *)
(* characteristic 0 are adjoint for the Weil pairing on the Tate module (the *)
(* fundamental identities and the norm formulas hold there).                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_CORRESPONDENCE_CHAR0 = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) p zeta e a b.
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?z. z IN ring_carrier l /\ transcendental_over (k,l) h z /\
             finite_extension
              (subfield_generated l (z INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        finite_extension (l,l') j1 /\ finite_extension (l,l') j2 /\
        (!c. c IN ring_carrier k ==> j2(h c) = j1(h c)) /\
        curve_has_principal_divisors (k,l') (j1 o h) /\
        prime p /\
        (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
        (!x y. x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
               y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
               ==> e x y IN ring_carrier(padic_integer_ring p)) /\
        (!n w x y. curve_divisorial_weil_pairing (k,l) h (p EXP n) w /\
                   x IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
                   y IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
                   ==> w (x n) (y n) =
                       ring_pow k (zeta n) (padic_appr p n (e x y))) /\
        a IN group_carrier(tate_module (curve_pic0 (k,l) h) p) /\
        b IN group_carrier(tate_module (curve_pic0 (k,l) h) p)
        ==> e (\n. right_coset
                    (free_abelian_group {v | curve_place (k,l) h v})
                    (curve_principal_divisors (k,l) h INTER
                     {z | curve_divisor_degree (k,l) h z = &0})
                    (curve_divisor_pushforward (l,l') j2
                      (curve_divisor_pullback (k,l,l') h j1
                        (@d. d IN a n))))
              b =
            e a
              (\n. right_coset
                    (free_abelian_group {v | curve_place (k,l) h v})
                    (curve_principal_divisors (k,l) h INTER
                     {z | curve_divisor_degree (k,l) h z = &0})
                    (curve_divisor_pushforward (l,l') j1
                      (curve_divisor_pullback (k,l,l') h j2
                        (@d. d IN b n))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`;
                 `j2:B->C`] CURVE_CORRESPONDENCE_INPUTS_CHAR0) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j2:B->C`;
                 `j1:B->C`] CURVE_CORRESPONDENCE_INPUTS_CHAR0) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`; `j2:B->C`;
    `p:num`; `zeta:num->A`;
    `e:(num->(B->bool)frag->bool)->(num->(B->bool)frag->bool)->
       num->int->bool`;
    `\(a:num->(B->bool)frag->bool) (n:num).
        right_coset
         (free_abelian_group {v | curve_place (k:A ring,l:B ring) h v})
         (curve_principal_divisors (k,l) (h:A->B) INTER
          {z | curve_divisor_degree (k,l) h z = &0})
         (curve_divisor_pushforward (l,l':C ring) (j2:B->C)
           (curve_divisor_pullback (k,l,l') h (j1:B->C) (@d. d IN a n)))`;
    `\(b:num->(B->bool)frag->bool) (n:num).
        right_coset
         (free_abelian_group {v | curve_place (k:A ring,l:B ring) h v})
         (curve_principal_divisors (k,l) (h:A->B) INTER
          {z | curve_divisor_degree (k,l) h z = &0})
         (curve_divisor_pushforward (l,l':C ring) (j1:B->C)
           (curve_divisor_pullback (k,l,l') h (j2:B->C) (@d. d IN b n)))`;
    `a:num->(B->bool)frag->bool`; `b:num->(B->bool)frag->bool`]
   CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN
  TRY(EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ASM_SMT_TAC[finite_extension]);;

(* ------------------------------------------------------------------------- *)
(* Powers of a root of unity of order p^n with the approximations of a       *)
(* natural number as exponents.                                              *)
(* ------------------------------------------------------------------------- *)

let RING_POW_PADIC_APPR_RING_OF_NUM = prove
 (`!(k:A ring) p z n m.
     prime p /\ z IN ring_carrier k /\ ring_order k z = p EXP n
     ==> ring_pow k z
          (padic_appr p n (ring_of_num (padic_integer_ring p) m)) =
         ring_pow k z m`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PADIC_APPR_RING_OF_NUM] THEN
  MATCH_MP_TAC RING_POW_MOD_ORDER_EQ THEN ASM_REWRITE_TAC[EXP_EQ_0] THEN
  ASM_MESON_TAC[PRIME_IMP_NZ]);;

(* ========================================================================= *)
(* The curve X_H(M) over k and the two maps of the Hecke correspondence.     *)
(* ========================================================================= *)

let XH_FUNCTION_FIELD_BAR_CURVE = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool).
     algebraically_closed_field k /\
     ring_homomorphism(rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H}
     ==> field_extension
          (k,laurent_base_change (rational_field,k) h
              (xh_function_field M H))
          (laurent_const k) /\
         curve_over
          (k,laurent_base_change (rational_field,k) h
              (xh_function_field M H))
          (laurent_const k) /\
         (?z. z IN ring_carrier
                    (laurent_base_change (rational_field,k) h
                      (xh_function_field M H)) /\
              transcendental_over
               (k,laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
               (laurent_const k) z /\
              finite_extension
               (subfield_generated
                 (laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
                 (z INSERT IMAGE (laurent_const k) (ring_carrier k)),
                laurent_base_change (rational_field,k) h
                 (xh_function_field M H)) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`]
    GAMMAH_CONGRUENCE_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`;
                 `gammaH M {n | &n IN (H:int->bool)}`; `M:num`]
    QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
               QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_ALGCLOSED_TRANSCENDENTAL THEN
    EXISTS_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION];
    EXISTS_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[transcendental_over]]);;

let XH_HECKE_MAPS_FINITE = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l.
     field k /\ ring_homomorphism(rational_field,k) h /\
     ring_char k = 0 /\ ~(M = 0) /\
     zmod_unit_subgroup M {n | &n IN H} /\ ~(l = 0)
     ==> finite_extension
          (laurent_base_change (rational_field,k) h
            (xh_function_field M H),
           laurent_base_change (rational_field,k) h
            (xh_top_function_field_c rational_field M H (M * l)))
          (hecke_alpha_h_bar k M H l) /\
         finite_extension
          (laurent_base_change (rational_field,k) h
            (xh_function_field M H),
           laurent_base_change (rational_field,k) h
            (xh_top_function_field_c rational_field M H (M * l)))
          (hecke_beta_h_bar k M H l) /\
         (!c. c IN ring_carrier k
              ==> hecke_beta_h_bar k M H l (laurent_const k c) =
                  hecke_alpha_h_bar k M H l (laurent_const k c)) /\
         curve_has_principal_divisors
          (k,laurent_base_change (rational_field,k) h
              (xh_top_function_field_c rational_field M H (M * l)))
          (hecke_alpha_h_bar k M H l o laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `hecke_beta_h_defined M H l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_BETA_H_DEFINED_OF_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_alpha_h_bar (k:B ring) M H l = I /\
    hecke_beta_h_bar (k:B ring) M H l = laurent_qexpand k l`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_alpha_h_bar; hecke_beta_h_bar;
                    hecke_beta_h_bar_of; hecke_beta_h_bar_ring_hom_of;
                    I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `{n | &n IN (H:int->bool)}`]
    GAMMAH_CONGRUENCE_TYPE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c;
              xh_top_function_field_c] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C; I_THM; I_O_ID;
               LAURENT_QEXPAND_CONST] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_INCLUSION THEN
    MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`; `M * l:num`] THEN
    ASM_REWRITE_TAC[MULT_EQ_0; INTER_SUBSET];
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_FINITE_QEXPAND THEN
    MAP_EVERY EXISTS_TAC [`h:real->B`; `M:num`; `M * l:num`] THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC GAMMAH_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`;
      `gammaH M {n | &n IN (H:int->bool)} INTER congruence_subgroup_0 (M * l)`;
      `M * l:num`] QEXP_FUNCTION_FIELD_C_TRANSCENDENTAL_FINITE) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:((1->num)->B)#((1->num)->B)->bool`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CURVE_HAS_PRINCIPAL_DIVISORS_TRANSCENDENTAL THEN
    EXISTS_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]]);;

(* ========================================================================= *)
(* The Weil pairing on the Tate module of the Jacobian of X_H(M): the laws   *)
(* for automorphisms, Frobenius elements and the Hecke correspondences.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An automorphism of the function field over k leaves the pairing           *)
(* invariant.                                                                *)
(* ------------------------------------------------------------------------- *)

let XH_TATE_PAIRING_AUT_INVARIANT = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p zeta e s a b.
     algebraically_closed_field k /\
     ring_homomorphism(rational_field,k) h /\ ring_char k = 0 /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ prime p /\
     (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
     (!x y. x IN group_carrier
                 (tate_module
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) p) /\
            y IN group_carrier
                 (tate_module
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) p)
            ==> e x y IN ring_carrier(padic_integer_ring p)) /\
     (!n w x y.
        curve_divisorial_weil_pairing
         (k,laurent_base_change (rational_field,k) h
              (xh_function_field M H))
         (laurent_const k) (p EXP n) w /\
        x IN group_carrier
              (tate_module
                (curve_pic0
                  (k,laurent_base_change (rational_field,k) h
                       (xh_function_field M H))
                  (laurent_const k)) p) /\
        y IN group_carrier
              (tate_module
                (curve_pic0
                  (k,laurent_base_change (rational_field,k) h
                       (xh_function_field M H))
                  (laurent_const k)) p)
        ==> w (x n) (y n) =
            ring_pow k (zeta n) (padic_appr p n (e x y))) /\
     s IN group_carrier
           (galois_group
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) /\
     a IN group_carrier
           (tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p) /\
     b IN group_carrier
           (tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p)
     ==> e (\n. IMAGE (frag_extend (frag_of o IMAGE s)) (a n))
           (\n. IMAGE (frag_extend (frag_of o IMAGE s)) (b n)) =
         e a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_FUNCTION_FIELD_BAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_const (k:B ring)`;
    `s:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_function_field M (H:int->bool))`]
   IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_function_field M (H:int->bool))`;
    `laurent_const (k:B ring)`; `p:num`; `zeta:num->B`;
    `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       num->int->bool`;
    `s:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `I:B->B`; `ring_of_num (padic_integer_ring p) 1`;
    `\(x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
      (n:num).
        IMAGE (frag_extend (frag_of o
                IMAGE (s:(((1->num)->B)#((1->num)->B)->bool)->
                         (((1->num)->B)#((1->num)->B)->bool))))
              (x n)`;
    `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
    `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_SEMILINEAR) THEN
  ASM_SIMP_TAC[RING_AUTOMORPHISM_I; I_THM; RING_OF_NUM;
               RING_POW_PADIC_APPR_RING_OF_NUM; RING_POW_1; RING_OF_NUM_1;
               RING_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius element at a prime l other than p multiplies the pairing by   *)
(* l.                                                                        *)
(* ------------------------------------------------------------------------- *)

let XH_TATE_PAIRING_FROBENIUS = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p zeta e l v m sg a b.
     algebraically_closed_field k /\
     ring_homomorphism(rational_field,k) h /\ ring_char k = 0 /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ prime p /\
     (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
     (!x y. x IN group_carrier
                 (tate_module
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) p) /\
            y IN group_carrier
                 (tate_module
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) p)
            ==> e x y IN ring_carrier(padic_integer_ring p)) /\
     (!n w x y.
        curve_divisorial_weil_pairing
         (k,laurent_base_change (rational_field,k) h
              (xh_function_field M H))
         (laurent_const k) (p EXP n) w /\
        x IN group_carrier
              (tate_module
                (curve_pic0
                  (k,laurent_base_change (rational_field,k) h
                       (xh_function_field M H))
                  (laurent_const k)) p) /\
        y IN group_carrier
              (tate_module
                (curve_pic0
                  (k,laurent_base_change (rational_field,k) h
                       (xh_function_field M H))
                  (laurent_const k)) p)
        ==> w (x n) (y n) =
            ring_pow k (zeta n) (padic_appr p n (e x y))) /\
     prime l /\ ~(l = p) /\ valuation_lies_over k (v,m) l /\
     sg IN group_carrier (galois_group (rational_field,k) h) /\
     is_frobenius_at (rational_field,k) h (v,m) l sg /\
     a IN group_carrier
           (tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p) /\
     b IN group_carrier
           (tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p)
     ==> e (\n. IMAGE (frag_extend (frag_of o
                        IMAGE (laurent_coeffmap (k,k) sg))) (a n))
           (\n. IMAGE (frag_extend (frag_of o
                        IMAGE (laurent_coeffmap (k,k) sg))) (b n)) =
         ring_mul (padic_integer_ring p)
          (ring_of_num (padic_integer_ring p) l) (e a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_FUNCTION_FIELD_BAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`h:real->B`; `sg:B->B`; `rational_field`; `k:B ring`]
    IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism
     (laurent_base_change (rational_field,k:B ring) (h:real->B)
       (xh_function_field M (H:int->bool)))
     (laurent_coeffmap (k,k) sg)`
  ASSUME_TAC THENL
   [REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_BAR_COEFFMAP_AUTOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (sg:B->B) ((zeta:num->B) n) = ring_pow k (zeta n) l`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`rational_field`; `k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
      `p:num`; `l:num`; `n:num`; `sg:B->B`; `(zeta:num->B) n`]
     IS_FROBENIUS_AT_ROOT_OF_UNITY_PRIME_POWER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_POW_EQ_1; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_function_field M (H:int->bool))`;
    `laurent_const (k:B ring)`; `p:num`; `zeta:num->B`;
    `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       num->int->bool`;
    `laurent_coeffmap (k:B ring,k) sg`;
    `sg:B->B`; `ring_of_num (padic_integer_ring p) l`;
    `\(x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
      (n:num).
        IMAGE (frag_extend (frag_of o
                IMAGE (laurent_coeffmap (k:B ring,k) sg)))
              (x n)`;
    `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
    `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_SEMILINEAR) THEN
  ASM_SIMP_TAC[RING_OF_NUM; RING_POW_PADIC_APPR_RING_OF_NUM;
               LAURENT_COEFFMAP_CONST] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at l and its transpose are adjoint.              *)
(* ------------------------------------------------------------------------- *)

let XH_TATE_PAIRING_HECKE = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p zeta e l a b.
     algebraically_closed_field k /\
     ring_homomorphism(rational_field,k) h /\ ring_char k = 0 /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\ prime p /\
     (!n. zeta n IN ring_carrier k /\ ring_order k (zeta n) = p EXP n) /\
     (!x y. x IN group_carrier
                 (tate_module
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) p) /\
            y IN group_carrier
                 (tate_module
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) p)
            ==> e x y IN ring_carrier(padic_integer_ring p)) /\
     (!n w x y.
        curve_divisorial_weil_pairing
         (k,laurent_base_change (rational_field,k) h
              (xh_function_field M H))
         (laurent_const k) (p EXP n) w /\
        x IN group_carrier
              (tate_module
                (curve_pic0
                  (k,laurent_base_change (rational_field,k) h
                       (xh_function_field M H))
                  (laurent_const k)) p) /\
        y IN group_carrier
              (tate_module
                (curve_pic0
                  (k,laurent_base_change (rational_field,k) h
                       (xh_function_field M H))
                  (laurent_const k)) p)
        ==> w (x n) (y n) =
            ring_pow k (zeta n) (padic_appr p n (e x y))) /\
     ~(l = 0) /\
     a IN group_carrier
           (tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p) /\
     b IN group_carrier
           (tate_module
             (curve_pic0
               (k,laurent_base_change (rational_field,k) h
                    (xh_function_field M H))
               (laurent_const k)) p)
     ==> e (\n. hecke_pic0_h_bar_transpose k h M H l (a n)) b =
         e a (\n. hecke_pic0_h_bar k h M H l (b n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_FUNCTION_FIELD_BAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
    XH_HECKE_MAPS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[hecke_pic0_h_bar_transpose; hecke_pic0_h_bar;
              hecke_div_h_bar_transpose; hecke_div_h_bar] THEN
  MATCH_MP_TAC CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_CORRESPONDENCE_CHAR0 THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `zeta:num->B`] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Endomorphisms on the Tate module, and the two forms of the transfer       *)
(* from a pairing on the Tate module to its form on the rational Tate        *)
(* module (adjoint maps, similitudes).                                       *)
(* ========================================================================= *)

let TATE_MODULE_MAP_IN = prove
 (`!(gr:A group) p (f:A->A) a.
     abelian_group gr /\ group_homomorphism (gr,gr) f /\
     a IN group_carrier(tate_module gr p)
     ==> (\n. f (a n)) IN group_carrier(tate_module gr p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gr:A group`; `gr:A group`; `p:num`; `f:A->A`]
    TATE_MODULE_MAP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(num->A)->(num->A)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(\n. (f:A->A) ((a:num->A) n)) = t a` SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  UNDISCH_TAC
   `group_homomorphism (tate_module (gr:A group) p,tate_module gr p)
                       (t:(num->A)->(num->A))` THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

let TATE_MODULE_FORM_IN_CARRIER = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool) ef.
     abelian_group gr /\
     (!x y i j.
        x IN group_carrier(FST(rational_tate_module gr p)) /\
        y IN group_carrier(FST(rational_tate_module gr p)) /\
        group_pow gr (x 0) (p EXP i) = group_id gr /\
        group_pow gr (y 0) (p EXP j) = group_id gr
        ==> ef x y IN ring_carrier(padic_number_field p) /\
            ring_mul (padic_number_field p) (ef x y)
             (ring_of_num (padic_number_field p) (p EXP (i + j))) =
            padic_integer_inclusion p
             (e (\n. group_pow gr (x n) (p EXP i))
                (\n. group_pow gr (y n) (p EXP j))))
     ==> !x y. x IN group_carrier(FST(rational_tate_module gr p)) /\
               y IN group_carrier(FST(rational_tate_module gr p))
               ==> ef x y IN ring_carrier(padic_number_field p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pres")) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`; `x:num->A`]
    RATIONAL_TATE_MODULE_KILL_COMMON) THEN
  MP_TAC(ISPECL [`gr:A group`; `p:num`; `y:num->A`]
    RATIONAL_TATE_MODULE_KILL_COMMON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ky:num`
   (ASSUME_TAC o REWRITE_RULE[LE_REFL] o SPEC `ky:num`) o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `kx:num`
   (ASSUME_TAC o REWRITE_RULE[LE_REFL] o SPEC `kx:num`) o CONJUNCT2) THEN
  USE_THEN "pres" (MP_TAC o SPECL
   [`x:num->A`; `y:num->A`; `kx:num`; `ky:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

let TATE_MODULE_FORM_SIMILITUDE = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool) ef
    (f:A->A) (f':A->A) c.
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!x y i j.
        x IN group_carrier(FST(rational_tate_module gr p)) /\
        y IN group_carrier(FST(rational_tate_module gr p)) /\
        group_pow gr (x 0) (p EXP i) = group_id gr /\
        group_pow gr (y 0) (p EXP j) = group_id gr
        ==> ef x y IN ring_carrier(padic_number_field p) /\
            ring_mul (padic_number_field p) (ef x y)
             (ring_of_num (padic_number_field p) (p EXP (i + j))) =
            padic_integer_inclusion p
             (e (\n. group_pow gr (x n) (p EXP i))
                (\n. group_pow gr (y n) (p EXP j)))) /\
     group_homomorphism (gr,gr) f /\ group_homomorphism (gr,gr) f' /\
     c IN ring_carrier(padic_integer_ring p) /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e (\n. f (a n)) (\n. f' (b n)) =
                ring_mul (padic_integer_ring p) c (e a b))
     ==> !x y. x IN group_carrier(FST(rational_tate_module gr p)) /\
               y IN group_carrier(FST(rational_tate_module gr p))
               ==> ef (\n. f (x n)) (\n. f' (y n)) =
                   ring_mul (padic_number_field p)
                    (padic_integer_inclusion p c) (ef x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `e:(num->A)->(num->A)->num->int->bool`;
    `ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool`;
    `f:A->A`; `f':A->A`; `\z:A. z`; `\z:A. z`; `c:num->int->bool`]
   TATE_MODULE_FORM_TRANSFER) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; ETA_AX]);;

let TATE_MODULE_FORM_ADJOINT = prove
 (`!(gr:A group) p (e:(num->A)->(num->A)->num->int->bool) ef
    (f:A->A) (f':A->A).
     prime p /\ abelian_group gr /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e a b IN ring_carrier(padic_integer_ring p)) /\
     (!x y i j.
        x IN group_carrier(FST(rational_tate_module gr p)) /\
        y IN group_carrier(FST(rational_tate_module gr p)) /\
        group_pow gr (x 0) (p EXP i) = group_id gr /\
        group_pow gr (y 0) (p EXP j) = group_id gr
        ==> ef x y IN ring_carrier(padic_number_field p) /\
            ring_mul (padic_number_field p) (ef x y)
             (ring_of_num (padic_number_field p) (p EXP (i + j))) =
            padic_integer_inclusion p
             (e (\n. group_pow gr (x n) (p EXP i))
                (\n. group_pow gr (y n) (p EXP j)))) /\
     group_homomorphism (gr,gr) f /\ group_homomorphism (gr,gr) f' /\
     (!a b. a IN group_carrier(tate_module gr p) /\
            b IN group_carrier(tate_module gr p)
            ==> e (\n. f (a n)) b = e a (\n. f' (b n)))
     ==> !x y. x IN group_carrier(FST(rational_tate_module gr p)) /\
               y IN group_carrier(FST(rational_tate_module gr p))
               ==> ef (\n. f (x n)) y = ef x (\n. f' (y n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "pres")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rel"))))))) THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_INCLUSION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `e:(num->A)->(num->A)->num->int->bool`;
    `ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool`;
    `f:A->A`; `\z:A. z`; `\z:A. z`; `f':A->A`;
    `ring_1 (padic_integer_ring p)`]
   TATE_MODULE_FORM_TRANSFER) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; ETA_AX; RING_1] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(e:(num->A)->(num->A)->num->int->bool) a (\n. (f':A->A) (b n)) IN
      ring_carrier(padic_integer_ring p)`
     (fun th -> SIMP_TAC[th; RING_MUL_LID])
    THENL
     [USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC TATE_MODULE_MAP_IN THEN ASM_REWRITE_TAC[];
      USE_THEN "rel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "tr")] THEN
  REPEAT STRIP_TAC THEN
  USE_THEN "tr" (MP_TAC o SPECL [`x:num->A`; `y:num->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  MATCH_MP_TAC RING_MUL_LID THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `e:(num->A)->(num->A)->num->int->bool`;
    `ef:(num->A)->(num->A)->(num->int->bool)#(num->int->bool)->bool`]
   TATE_MODULE_FORM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RATIONAL_TATE_MODULE_MAP THEN EXISTS_TAC `gr:A group` THEN
  ASM_REWRITE_TAC[]);;

let TATE_MODULE_MAP_MUL_SMUL = prove
 (`!(gr:A group) p (f:A->A).
     abelian_group gr /\ group_homomorphism (gr,gr) f
     ==> (!b b'. b IN group_carrier(tate_module gr p) /\
                 b' IN group_carrier(tate_module gr p)
                 ==> (\n. f (group_mul (tate_module gr p) b b' n)) =
                     group_mul (tate_module gr p)
                      (\n. f (b n)) (\n. f (b' n))) /\
         (!c b. b IN group_carrier(tate_module gr p)
                ==> (\n. f (tate_module_smul gr p c b n)) =
                    tate_module_smul gr p c (\n. f (b n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TATE_MODULE_MUL_ID; tate_module_smul] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN ABS_TAC THENL
   [FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th));
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th))] THEN
  ASM_SMT_TAC[IN_TATE_MODULE]);;

(* ========================================================================= *)
(* The similitude pairing.                                                   *)
(* ========================================================================= *)

let EXISTS_DIAMOND_FROBENIUS_SIMILITUDE_PAIRING_RATIONAL_TATE_MODULE_JH = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) p.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     prime p /\ hecke_diamond_inputs_h_all k h M H
     ==> ?bf.
          (!y. y IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p))
               ==> module_homomorphism (padic_number_field p)
                    (rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p,
                     ring_module(padic_number_field p))
                    (\x. bf x y)) /\
          (!x. x IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p))
               ==> module_homomorphism (padic_number_field p)
                    (rational_tate_module
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k)) p,
                     ring_module(padic_number_field p))
                    (bf x)) /\
          (!q x y.
             prime q /\
             x IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p)) /\
             y IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p))
             ==> bf (\n. hecke_operator_h_along k h M H q (x n)) y =
                 bf x (\n. hecke_operator_h_along k h M H q (y n))) /\
          (!e x y.
             coprime(e,M) /\
             x IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p)) /\
             y IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p))
             ==> bf (\n. diamond_h_bar k h M H e (x n)) y =
                 bf x (\n. diamond_h_bar k h M H e (y n))) /\
          (!x. x IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p))
               ==> bf x x = ring_0(padic_number_field p)) /\
          (!x. x IN group_carrier
                     (FST(rational_tate_module
                           (curve_pic0
                             (k,laurent_base_change (rational_field,k) h
                                  (xh_function_field M H))
                             (laurent_const k)) p)) /\
               (!y. y IN group_carrier
                          (FST(rational_tate_module
                                (curve_pic0
                                  (k,laurent_base_change (rational_field,k) h
                                       (xh_function_field M H))
                                  (laurent_const k)) p))
                    ==> bf x y = ring_0(padic_number_field p))
               ==> x = group_id
                        (FST(rational_tate_module
                              (curve_pic0
                                (k,laurent_base_change (rational_field,k) h
                                     (xh_function_field M H))
                                (laurent_const k)) p))) /\
          (!l v m sg x y.
             prime l /\ ~(l divides M) /\ ~(l = p) /\
             valuation_lies_over k (v,m) l /\
             sg IN group_carrier(galois_group (rational_field,k) h) /\
             is_frobenius_at (rational_field,k) h (v,m) l sg /\
             x IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p)) /\
             y IN group_carrier
                   (FST(rational_tate_module
                         (curve_pic0
                           (k,laurent_base_change (rational_field,k) h
                                (xh_function_field M H))
                           (laurent_const k)) p))
             ==> bf (\n. diamond_h_bar k h M H l
                         (rational_galois_rep
                           (\s. IMAGE (frag_extend (frag_of o
                                         IMAGE (laurent_coeffmap (k,k) s)))) sg
                           x n))
                    (rational_galois_rep
                      (\s. IMAGE (frag_extend (frag_of o
                                    IMAGE (laurent_coeffmap (k,k) s)))) sg
                      y) =
                 ring_mul (padic_number_field p)
                   (ring_of_num (padic_number_field p) l) (bf x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k) (h:real->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
      QBAR_SETTING_ALGEBRAIC_CLOSURE_RATIONAL) THEN
    ASM_REWRITE_TAC[QBAR_SETTING_ALGEBRAIC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_FUNCTION_FIELD_BAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    XH_PIC0_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "Hin") (LABEL_TAC "Din") o
    GEN_REWRITE_RULE I [hecke_diamond_inputs_h_all]) THEN
  MP_TAC(ISPECL [`k:B ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_CHAR_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zeta:num->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "zeta") ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_function_field M (H:int->bool))`;
    `laurent_const (k:B ring)`; `p:num`; `zeta:num->B`]
   CURVE_PIC0_WEIL_PAIRING_TATE_MODULE_EXISTS_CURVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
      num->int->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "al")
   (CONJUNCTS_THEN2 (LABEL_TAC "ar") (CONJUNCTS_THEN2 (LABEL_TAC "sl")
   (CONJUNCTS_THEN2 (LABEL_TAC "sr") (CONJUNCTS_THEN2 (LABEL_TAC "lev")
   (CONJUNCTS_THEN2 (LABEL_TAC "anti") (LABEL_TAC "nd"))))))))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`]
    EXISTS_FRICKE_ALGEQUIV_XH_FUNCTION_FIELD_BAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `wf:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "L1")
   (CONJUNCTS_THEN2 (LABEL_TAC "L2") (CONJUNCTS_THEN2 (LABEL_TAC "L3")
     (LABEL_TAC "L4")))))) THEN
  MP_TAC(ISPECL
   [`laurent_const (k:B ring)`;
    `wf:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `k:B ring`;
    `laurent_base_change (rational_field,k:B ring) (h:real->B)
      (xh_function_field M (H:int->bool))`]
   IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (curve_pic0
       (k:B ring,
        laurent_base_change (rational_field,k) (h:real->B)
          (xh_function_field M H))
       (laurent_const k),
      curve_pic0
       (k,laurent_base_change (rational_field,k) h
            (xh_function_field M H))
       (laurent_const k))
     (IMAGE (frag_extend (frag_of o
        IMAGE (wf:(((1->num)->B)#((1->num)->B)->bool)->
                  (((1->num)->B)#((1->num)->B)->bool)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `wj = IMAGE (frag_extend (frag_of o
           IMAGE (wf:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->B)#((1->num)->B)->bool))))` THEN
  SUBGOAL_THEN
   `!a n. a IN group_carrier
                (tate_module
                  (curve_pic0
                    (k:B ring,
                     laurent_base_change (rational_field,k) (h:real->B)
                       (xh_function_field M H))
                    (laurent_const k)) p)
          ==> a n IN group_carrier
                      (curve_pic0
                        (k,laurent_base_change (rational_field,k) h
                             (xh_function_field M H))
                        (laurent_const k))`
  (LABEL_TAC "comp") THENL
   [ASM_SIMP_TAC[IN_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)) a.
        group_homomorphism
         (curve_pic0
           (k:B ring,
            laurent_base_change (rational_field,k) (h:real->B)
              (xh_function_field M H))
           (laurent_const k),
          curve_pic0
           (k,laurent_base_change (rational_field,k) h
                (xh_function_field M H))
           (laurent_const k)) f /\
        a IN group_carrier
              (tate_module
                (curve_pic0
                  (k,laurent_base_change (rational_field,k) h
                       (xh_function_field M H))
                  (laurent_const k)) p)
        ==> (\n. f (a n)) IN
            group_carrier
             (tate_module
               (curve_pic0
                 (k,laurent_base_change (rational_field,k) h
                      (xh_function_field M H))
                 (laurent_const k)) p)`
  (LABEL_TAC "tin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TATE_MODULE_MAP_IN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`curve_pic0
      (k:B ring,
       laurent_base_change (rational_field,k) (h:real->B)
         (xh_function_field M H))
      (laurent_const k)`;
    `p:num`;
    `wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
        (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)`]
   TATE_MODULE_MAP_MUL_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "Wmul") (LABEL_TAC "Wsmul")) THEN
  MP_TAC(ISPECL
   [`curve_pic0
      (k:B ring,
       laurent_base_change (rational_field,k) (h:real->B)
         (xh_function_field M H))
      (laurent_const k)`;
    `p:num`;
    `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
      (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
        (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool)
        a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                   (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
               (b n))`]
   TATE_MODULE_PAIRING_RATIONAL_FORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
    STRIP_TAC THENL
     [USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "al" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "Wmul" (MP_TAC o SPECL
       [`b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `b':num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "sl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "Wsmul" (MP_TAC o SPECL
       [`a:num->int->bool`;
        `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "sr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->int->bool)#(num->int->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "bl") (CONJUNCTS_THEN2 (LABEL_TAC "br")
     (LABEL_TAC "pres")))) THEN
  EXISTS_TAC
   `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
       (num->int->bool)#(num->int->bool)->bool` THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier
                (tate_module
                  (curve_pic0
                    (k:B ring,
                     laurent_base_change (rational_field,k) (h:real->B)
                       (xh_function_field M H))
                    (laurent_const k)) p) /\
          b IN group_carrier
                (tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p)
          ==> (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 num->int->bool)
               a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool)->
                          (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                            bool)) (b n)) IN
              ring_carrier(padic_integer_ring p)`
  (LABEL_TAC "bval") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "val" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "tin" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier
              (tate_module
                (curve_pic0
                  (k:B ring,
                   laurent_base_change (rational_field,k) (h:real->B)
                     (xh_function_field M H))
                  (laurent_const k)) p)
        ==> (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                       bool)) (wj (a n))) = a`
  (LABEL_TAC "Winv") THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN BETA_TAC THEN USE_THEN "L3" MATCH_MP_TAC THEN
    USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier
                (tate_module
                  (curve_pic0
                    (k:B ring,
                     laurent_base_change (rational_field,k) (h:real->B)
                       (xh_function_field M H))
                    (laurent_const k)) p) /\
          b IN group_carrier
                (tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p)
          ==> (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 num->int->bool)
               (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool)->
                        (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                          bool)) (a n)) (\n. wj (b n)) =
              e a b`
  (LABEL_TAC "Wpair") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
      `zeta:num->B`;
      `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
         num->int->bool`;
      `wf:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)`;
      `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
     XH_TATE_PAIRING_AUT_INVARIANT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier
                (tate_module
                  (curve_pic0
                    (k:B ring,
                     laurent_base_change (rational_field,k) (h:real->B)
                       (xh_function_field M H))
                    (laurent_const k)) p) /\
          b IN group_carrier
                (tate_module
                  (curve_pic0
                    (k,laurent_base_change (rational_field,k) h
                         (xh_function_field M H))
                    (laurent_const k)) p)
          ==> (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 num->int->bool)
               b (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool)->
                          (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                            bool)) (a n)) =
              ring_neg (padic_integer_ring p) (e a (\n. wj (b n)))`
  (LABEL_TAC "banti") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "Wpair" (MP_TAC o SPECL
     [`b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
           ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
             bool) n)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "tin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    USE_THEN "Winv" (MP_TAC o SPEC
     `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "anti" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier
              (tate_module
                (curve_pic0
                  (k:B ring,
                   laurent_base_change (rational_field,k) (h:real->B)
                     (xh_function_field M H))
                  (laurent_const k)) p) /\
        (!b. b IN group_carrier
                   (tate_module
                     (curve_pic0
                       (k,laurent_base_change (rational_field,k) h
                            (xh_function_field M H))
                       (laurent_const k)) p)
             ==> (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool)->
                    (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                      bool)->
                    num->int->bool)
                  a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                    bool)->
                             (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                               bool)) (b n)) =
                 ring_0 (padic_integer_ring p))
        ==> a = group_id
                 (tate_module
                   (curve_pic0
                     (k,laurent_base_change (rational_field,k) h
                          (xh_function_field M H))
                     (laurent_const k)) p)`
  (LABEL_TAC "bnd") THENL
   [X_GEN_TAC `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
     bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "z")) THEN
    USE_THEN "nd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
      bool` THEN DISCH_TAC THEN
    USE_THEN "Winv" (MP_TAC o SPEC
     `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th])] THEN
    USE_THEN "z" (MP_TAC o SPEC
     `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
              (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
          ((y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
            bool) n)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "bl" ACCEPT_TAC;
    USE_THEN "br" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
     [`q:num`; `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "Hin" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HECKE_OPERATOR_H_ALONG_EQ) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP HECKE_PIC0_H_BAR_HOMOMORPHISM) THEN
    ASSUME_TAC(MATCH_MP PRIME_IMP_NZ (ASSUME `prime q`)) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `q:num`]
      XH_HECKE_MAPS_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`;
      `hecke_pic0_h_bar (k:B ring) h M H q`;
      `hecke_pic0_h_bar (k:B ring) h M H q`]
     TATE_MODULE_FORM_ADJOINT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC
       [`a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(\n. hecke_pic0_h_bar (k:B ring) h M H q
              ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p) /\
        (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p) /\
        (\n. hecke_pic0_h_bar (k:B ring) h M H q
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN USE_THEN "tin" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             (hecke_pic0_h_bar (k:B ring) h M H q
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      ASSUME_TAC THENL
       [USE_THEN "tin" (MP_TAC o SPECL
         [`(wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
          `\n. hecke_pic0_h_bar (k:B ring) h M H q
                ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                  bool) n)`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
        ALL_TAC] THEN
      USE_THEN "anti" (MP_TAC o SPECL
       [`\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)`;
        `\n. hecke_pic0_h_bar (k:B ring) h M H q
              ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
        `zeta:num->B`;
        `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool`;
        `q:num`;
        `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)`;
        `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
       XH_TATE_PAIRING_HECKE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `(\n. hecke_pic0_h_bar_transpose (k:B ring) h M H q
              ((wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                   (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))) =
        (\n. wj (hecke_pic0_h_bar k h M H q (b n)))`
      SUBST1_TAC THENL
       [ABS_TAC THEN USE_THEN "L1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "anti" (MP_TAC o SPECL
       [`a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             (hecke_pic0_h_bar (k:B ring) h M H q
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_NEG_NEG THEN USE_THEN "val" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL
       [`x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`d:num`; `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "Din" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `d:num`]
      DIAMOND_H_BAR_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`;
      `diamond_h_bar (k:B ring) h M H d`;
      `diamond_h_bar (k:B ring) h M H d`]
     TATE_MODULE_FORM_ADJOINT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC
       [`a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(\n. diamond_h_bar (k:B ring) h M H d
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      ASSUME_TAC THENL
       [USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             (diamond_h_bar (k:B ring) h M H d
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      ASSUME_TAC THENL
       [USE_THEN "tin" (MP_TAC o SPECL
         [`(wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
          `\n. diamond_h_bar (k:B ring) h M H d
                ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                  bool) n)`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)) =
        (\n. diamond_h_bar (k:B ring) h M H d
              (wj (diamond_h_bar k h M H d (b n))))`
      SUBST1_TAC THENL
       [ABS_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "L2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "comp" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
        `zeta:num->B`;
        `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool`;
        `diamond_aut_h_bar (k:B ring) h M H d`;
        `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             (diamond_h_bar (k:B ring) h M H d
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n))`]
       XH_TATE_PAIRING_AUT_INVARIANT) THEN
      ASM_REWRITE_TAC[GSYM diamond_h_bar];
      DISCH_THEN(MP_TAC o SPECL
       [`x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`]
     TATE_MODULE_FORM_ANTISYM) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "Banti")] THEN
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`]
     TATE_MODULE_FORM_IN_CARRIER) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "Bcar")] THEN
    X_GEN_TAC `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
      bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC FIELD_ADD_SELF_EQ_0 THEN
    MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool)
      x x IN ring_carrier(padic_number_field p)`
    ASSUME_TAC THENL
     [USE_THEN "Bcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "Banti" (MP_TAC o SPECL
     [`x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MATCH_MP_TAC RING_ADD_RNEG THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`]
     TATE_MODULE_FORM_NONDEGENERATE) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC
     [`l:num`; `v:B->bool`; `m:B->bool`; `sg:B->B`;
      `x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
      `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
    STRIP_TAC THEN REWRITE_TAC[rational_galois_rep] THEN
    SUBGOAL_THEN `coprime(l:num,M)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real->B`; `sg:B->B`; `rational_field`; `k:B ring`]
      IN_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "Din" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`]
      DIAMOND_H_BAR_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`;
                   `sg:B->B`] XH_PIC0_GALOIS_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC
     `sj = IMAGE (frag_extend (frag_of o
             IMAGE (laurent_coeffmap (k:B ring,k) sg)))` THEN
    SUBGOAL_THEN
     `group_homomorphism
       (curve_pic0
         (k:B ring,
          laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H))
         (laurent_const k),
        curve_pic0
         (k,laurent_base_change (rational_field,k) h
              (xh_function_field M H))
         (laurent_const k))
       (diamond_h_bar k h M H l o
        (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
            (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `curve_pic0
         (k:B ring,
          laurent_base_change (rational_field,k) (h:real->B)
            (xh_function_field M H))
         (laurent_const k)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_INCLUSION_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`curve_pic0
        (k:B ring,
         laurent_base_change (rational_field,k) (h:real->B)
           (xh_function_field M H))
        (laurent_const k)`;
      `p:num`;
      `\(a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)
        (b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool).
          (e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
             num->int->bool)
          a (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                     (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                 (b n))`;
      `bf:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
          (num->int->bool)#(num->int->bool)->bool`;
      `diamond_h_bar (k:B ring) h M H l o
       (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
      `(sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
      `ring_of_num (padic_integer_ring p) l`]
     TATE_MODULE_FORM_SIMILITUDE) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM] THEN
      MAP_EVERY X_GEN_TAC
       [`a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(\n. (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p) /\
        (\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                  (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n))) IN
        group_carrier
         (tate_module
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) p)`
      ASSUME_TAC THENL
       [USE_THEN "tin" (MP_TAC o SPECL
         [`(sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))`;
          `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                   (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
               ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                 bool) n)`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                  (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n))) =
        (\n. diamond_h_bar (k:B ring) h M H l (sj (wj (b n))))`
      SUBST1_TAC THENL
       [ABS_TAC THEN
        SUBGOAL_THEN
         `(b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) n IN
          group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) /\
          (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
              (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)) (b n) IN
          group_carrier
           (curve_pic0
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k))`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [USE_THEN "comp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            USE_THEN "comp" (MP_TAC o SPECL
             [`\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool)->
                       (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
                   ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                     bool) n)`;
              `n:num`]) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]];
          ALL_TAC] THEN
        USE_THEN "L4" (MP_TAC o SPECL
         [`l:num`; `v:B->bool`; `m:B->bool`; `sg:B->B`;
          `(b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
            bool) n`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`;
          `sg:B->B`;
          `(wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
               (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
           ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) n)`]
         DIAMOND_H_BAR_COEFFMAP_COMM) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
        `zeta:num->B`;
        `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool`;
        `diamond_aut_h_bar (k:B ring) h M H l`;
        `\n. (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)`;
        `\n. (sj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                  (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
              ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
                bool) n))`]
       XH_TATE_PAIRING_AUT_INVARIANT) THEN
      ASM_REWRITE_TAC[GSYM diamond_h_bar] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `p:num`;
        `zeta:num->B`;
        `e:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           (num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
           num->int->bool`;
        `l:num`; `v:B->bool`; `m:B->bool`; `sg:B->B`;
        `a:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `\n. (wj:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
                 (((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))
             ((b:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->
               bool) n)`]
       XH_TATE_PAIRING_FROBENIUS) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL
       [`x:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`;
        `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]) THEN
      ASM_REWRITE_TAC[]]]);;

the_interface := mg_pair_simil_saved_interface;;
type_invention_error := mg_pair_simil_saved_tie;;
