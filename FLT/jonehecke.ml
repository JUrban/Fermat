(* ========================================================================= *)
(* The Jacobian J1 of X_1(M), its Hecke operators and the diamond operators  *)
(*                                                                           *)
(* The definitions reuse is_integral_qexp, int_series_c, int_form_ratios_c   *)
(* and qexp_function_field_c of FLT/modcurve_x1.ml. As for jzero in          *)
(* FLT/jzerohecke.ml, the field of J1 is a field k with a ring homomorphism  *)
(* h from rational_field. The Hecke definitions are as in                    *)
(* FLT/modcurve_heckebar.ml, FLT/modcurve_heckediv.ml and                    *)
(* FLT/jzerohecke.ml.                                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 9 theorems of this file are kept.    *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_x1.ml";;
needs "FLT/modcurve_heckediv.ml";;

(* ------------------------------------------------------------------------- *)
(* INT_FORM_RATIOS_C_MONO: the integral form ratios grow when the group      *)
(* shrinks.                                                                  *)
(* ------------------------------------------------------------------------- *)

let INT_FORM_RATIOS_C_MONO = prove
 (`!(k:A ring) G G'. G' SUBSET G
            ==> int_form_ratios_c k G SUBSET int_form_ratios_c k G'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  REWRITE_TAC[MODULAR_FORM_ALT; modular_form_mult] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* QEXP_FUNCTION_FIELD_C_MONO: so does the field of q-expansions             *)
(* qexp_function_field_c k G.                                                *)
(* ------------------------------------------------------------------------- *)

let QEXP_FUNCTION_FIELD_C_MONO = prove
 (`!(k:A ring) G G'. G' SUBSET G
            ==> ring_carrier(qexp_function_field_c k G) SUBSET
                ring_carrier(qexp_function_field_c k G')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`; `G':mat2->bool`]
         INT_FORM_RATIOS_C_MONO) THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* x1_function_field_c: the function field of X_1(M) over k: the field of    *)
(* q-expansions for Gamma_1(M).                                              *)
(* ------------------------------------------------------------------------- *)

let x1_function_field_c = new_definition
 `x1_function_field_c (k:A ring) (M:num) =
     qexp_function_field_c k (congruence_subgroup_1 M)`;;

(* ------------------------------------------------------------------------- *)
(* x1_function_field: the same over the rationals.                           *)
(* ------------------------------------------------------------------------- *)

let x1_function_field = new_definition
 `x1_function_field (M:num) = x1_function_field_c rational_field M`;;

(* ------------------------------------------------------------------------- *)
(* x1x0_function_field_c: the field of q-expansions for Gamma_1(M) INTER     *)
(* Gamma_0(t).                                                               *)
(* ------------------------------------------------------------------------- *)

let x1x0_function_field_c = new_definition
 `x1x0_function_field_c (k:A ring) (M:num) (t:num) =
        qexp_function_field_c k
            (congruence_subgroup_1 M INTER congruence_subgroup_0 t)`;;

(* ------------------------------------------------------------------------- *)
(* GAMMA1_LE_OF_DVD: Gamma_1 is antitone along divisibility of the level.    *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_LE_OF_DVD = prove
 (`!M M':num. M divides M'
  ==> congruence_subgroup_1 M' SUBSET congruence_subgroup_1 M`,
  REWRITE_TAC[num_divides; SUBSET; CONGRUENCE_SUBGROUP_1_ALT;
              CONGRUENCE_SUBGROUP_0_ALT; IN_ELIM_THM] THEN
  MESON_TAC[INT_DIVIDES_TRANS;
            INTEGER_RULE `!a b m n:int. (a == b) (mod m) /\ n divides m
                                      ==> (a == b) (mod n)`]);;

(* ------------------------------------------------------------------------- *)
(* x1_function_field_bar: the base change of x1_function_field M to a field  *)
(* k along h.                                                                *)
(* ------------------------------------------------------------------------- *)

let x1_function_field_bar = new_definition
 `x1_function_field_bar (k:B ring) (h:real->B) (M:num) =
        laurent_base_change (rational_field,k) h (x1_function_field M)`;;

(* ------------------------------------------------------------------------- *)
(* jone: the Jacobian J_1(M): the degree-zero Picard group of                *)
(* x1_function_field_bar k h M over k (places over k via laurent_const k).   *)
(* ------------------------------------------------------------------------- *)

let jone = new_definition
 `jone (k:B ring) (h:real->B) (M:num) =
        curve_pic0 (k,x1_function_field_bar k h M) (laurent_const k)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_alpha_one_bar: the degeneracy map from the base change of           *)
(* x1_function_field M to that of x1x0_function_field_c rational_field M (M  *)
(* * m): the inclusion.                                                      *)
(* ------------------------------------------------------------------------- *)

let hecke_alpha_one_bar = new_definition
 `hecke_alpha_one_bar (l:B ring) (M:num) (m:num)
    (x:((1->num)->B)#((1->num)->B)->bool) = x`;;

(* ------------------------------------------------------------------------- *)
(* hecke_beta_one_defined: q-expansion along m carries x1_function_field M   *)
(* into x1x0_function_field_c rational_field M (M * m).                      *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_one_defined = new_definition
 `hecke_beta_one_defined (M:num) (m:num) <=>
        !y. y IN ring_carrier(x1_function_field M)
            ==> laurent_qexpand rational_field m y IN
                ring_carrier(x1x0_function_field_c rational_field M (M * m))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_beta_one_bar_ring_hom_of: the q-expansion map along m.              *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_one_bar_ring_hom_of = new_definition
 `hecke_beta_one_bar_ring_hom_of (l:B ring) (M:num) (m:num)
    (x:((1->num)->B)#((1->num)->B)->bool) = laurent_qexpand l m x`;;

(* ------------------------------------------------------------------------- *)
(* hecke_beta_one_bar_of: the same map as an algebra map.                    *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_one_bar_of = new_definition
 `hecke_beta_one_bar_of (l:B ring) (M:num) (m:num) =
        hecke_beta_one_bar_ring_hom_of l M m`;;

(* ------------------------------------------------------------------------- *)
(* hecke_beta_one_bar: the second degeneracy map: q-expansion along m when   *)
(* hecke_beta_one_defined M m holds, else the inclusion.                     *)
(* ------------------------------------------------------------------------- *)

let hecke_beta_one_bar = new_definition
 `hecke_beta_one_bar (l:B ring) (M:num) (m:num)
    (x:((1->num)->B)#((1->num)->B)->bool) =
        if hecke_beta_one_defined M m then hecke_beta_one_bar_of l M m x
        else hecke_alpha_one_bar l M m x`;;

(* ------------------------------------------------------------------------- *)
(* hecke_div_one_bar: the Hecke correspondence on divisors: the pushforward  *)
(* along hecke_alpha_one_bar of the pullback along hecke_beta_one_bar (as    *)
(* hecke_div_bar).                                                           *)
(* ------------------------------------------------------------------------- *)

let hecke_div_one_bar = new_definition
  `hecke_div_one_bar (l:B ring) (h:real->B) (M:num) (m:num)
    (d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) =
  curve_divisor_pushforward
   (laurent_base_change (rational_field,l) h
     (x1_function_field M),
    laurent_base_change (rational_field,l) h
     (x1x0_function_field_c rational_field M (M * m)))
   (hecke_alpha_one_bar l M m)
   (curve_divisor_pullback
     (l,laurent_base_change (rational_field,l) h
          (x1_function_field M),
      laurent_base_change (rational_field,l) h
       (x1x0_function_field_c rational_field M (M * m)))
     (laurent_const l) (hecke_beta_one_bar l M m) d)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_pic0_one_bar: the induced map on degree-zero divisor classes (as    *)
(* hecke_pic0_bar).                                                          *)
(* ------------------------------------------------------------------------- *)

let hecke_pic0_one_bar = new_definition
  `hecke_pic0_one_bar (l:B ring) (h:real->B) (M:num) (m:num)
    (c:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool) =
  right_coset
   (free_abelian_group
     {v | curve_place
           (l,laurent_base_change (rational_field,l) h
                (x1_function_field M))
           (laurent_const l) v})
   (curve_principal_divisors
     (l,laurent_base_change (rational_field,l) h
          (x1_function_field M))
     (laurent_const l) INTER
    {e | curve_divisor_degree
          (l,laurent_base_change (rational_field,l) h
               (x1_function_field M))
          (laurent_const l) e = &0})
   (hecke_div_one_bar l h M m (@d. d IN c))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_inputs_one_along: the inputs of the Hecke correspondence at level M *)
(* along l: hecke_beta_one_defined M l and the inputs of hecke_inputs_along  *)
(* (FLT/jzerohecke.ml) for the two fields of level M.                        *)
(* ------------------------------------------------------------------------- *)

let hecke_inputs_one_along = new_definition
  `hecke_inputs_one_along (k:B ring) (h:real->B) (M:num) (l:num) <=>
        hecke_beta_one_defined M l /\
        field_extension (k,x1_function_field_bar k h M)
                        (laurent_const k) /\
        finite_extension
         (x1_function_field_bar k h M,
          laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l)))
         (hecke_beta_one_bar k M l) /\
        algebraic_extension
         (x1_function_field_bar k h M,
          laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l)))
         (hecke_alpha_one_bar k M l) /\
        ring_homomorphism(rational_field,k) h /\ ~(l = 0) /\
        (!v. curve_place (k,x1_function_field_bar k h M)
                         (laurent_const k) v
             ==> nsum
                  {w | curve_place (k,laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l)))
                        (hecke_beta_one_bar k M l o laurent_const k) w /\
                       !x. x IN ring_carrier(x1_function_field_bar k h M)
                           ==> (hecke_beta_one_bar k M l x IN w <=> x IN v)}
                  (\w. ramification_index
                        (subring_generated
                          (x1_function_field_bar k h M) v,
                         subring_generated
                          (laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l))) w)
                        (hecke_beta_one_bar k M l)
                        {y | y IN w /\
                             (y = ring_0
                                   (laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l))) \/
                              ~(ring_inv
                                 (laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l))) y IN
                                w))} *
                       curve_place_degree
                        (k,laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l)))
                        (hecke_beta_one_bar k M l o laurent_const k) w) =
                 extension_degree
                  (x1_function_field_bar k h M,
                   laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l)))
                  (hecke_beta_one_bar k M l) *
                 curve_place_degree (k,x1_function_field_bar k h M)
                  (laurent_const k) v) /\
        (!d. d IN curve_principal_divisors
                   (k,laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l)))
                   (hecke_alpha_one_bar k M l o laurent_const k)
             ==> curve_divisor_pushforward
                  (x1_function_field_bar k h M,
                   laurent_base_change (rational_field,k) h
                (x1x0_function_field_c rational_field M (M * l)))
                  (hecke_alpha_one_bar k M l) d IN
                 curve_principal_divisors (k,x1_function_field_bar k h M)
                  (laurent_const k))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_operator_one_along: hecke_pic0_one_bar k h M l when the inputs      *)
(* hold, else the zero map of jone k h M.                                    *)
(* ------------------------------------------------------------------------- *)

let hecke_operator_one_along = new_definition
  `hecke_operator_one_along (k:B ring) (h:real->B) (M:num) (l:num) =
        if hecke_inputs_one_along k h M l then hecke_pic0_one_bar k h M l
        else (\c. group_id(jone k h M))`;;

(* ------------------------------------------------------------------------- *)
(* HECKE_OPERATOR_ONE_ALONG_EQ: the operator is the correspondence when the  *)
(* inputs hold.                                                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_ONE_ALONG_EQ = prove
 (`!(k:B ring) (h:real->B) M l.
        hecke_inputs_one_along k h M l
        ==> hecke_operator_one_along k h M l = hecke_pic0_one_bar k h M l`,
  SIMP_TAC[hecke_operator_one_along]);;

(* ------------------------------------------------------------------------- *)
(* HECKE_OPERATOR_ONE_ALONG_OF_NOT: and the zero map otherwise.              *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_ONE_ALONG_OF_NOT = prove
 (`!(k:B ring) (h:real->B) M l.
        ~hecke_inputs_one_along k h M l
        ==> hecke_operator_one_along k h M l = (\c. group_id(jone k h M))`,
  SIMP_TAC[hecke_operator_one_along]);;

(* ------------------------------------------------------------------------- *)
(* is_base_change_aut_of: s extends the automorphism s0 of f0 along the      *)
(* coefficient map of h.                                                     *)
(* ------------------------------------------------------------------------- *)

let is_base_change_aut_of = new_definition
 `is_base_change_aut_of (l:B ring) (h:real->B)
    (f0:(((1->num)->real)#((1->num)->real)->bool)ring) s0
    (s:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)) <=>
        !y. y IN ring_carrier f0
            ==> s(laurent_coeffmap (rational_field,l) h y) =
                laurent_coeffmap (rational_field,l) h (s0 y)`;;

(* ------------------------------------------------------------------------- *)
(* base_change_aut: a choice of an automorphism of the base change of f0     *)
(* over k that extends s0 when one exists, else the identity.                *)
(* ------------------------------------------------------------------------- *)

let base_change_aut = new_definition
 `base_change_aut (l:B ring) (h:real->B)
    (f0:(((1->num)->real)#((1->num)->real)->bool)ring) s0 =
        if ?s. s IN group_carrier
                     (galois_group
                       (l,laurent_base_change (rational_field,l) h f0)
                       (laurent_const l)) /\
               is_base_change_aut_of l h f0 s0 s
        then @s. s IN group_carrier
                       (galois_group
                         (l,laurent_base_change (rational_field,l) h f0)
                         (laurent_const l)) /\
                 is_base_change_aut_of l h f0 s0 s
        else I`;;

(* ------------------------------------------------------------------------- *)
(* slash_qexp_c: the width-1 q-expansion in complex Laurent series of the    *)
(* slash of f of weight k by the matrix g.                                   *)
(* ------------------------------------------------------------------------- *)

let slash_qexp_c = new_definition
 `slash_qexp_c (k:num) (f:complex->complex) (g:mat2) =
        laurent_embed complex_ring
         (\m:1->num. qcoefficient (&1) (modular_slash (&k) g f) (m one))`;;

(* ------------------------------------------------------------------------- *)
(* is_diamond_aut: s acts as the diamond operator <d> on x1_function_field   *)
(* M: d is coprime to M, and for every ratio of two forms for Gamma_1(M)     *)
(* with integral q-expansions and every g in Gamma_0(M) with upper-left      *)
(* entry d mod M, the image of s(ratio) times the slashed q-expansion of the *)
(* denominator is that of the numerator.                                     *)
(* ------------------------------------------------------------------------- *)

let is_diamond_aut = new_definition
 `is_diamond_aut (M:num) (d:num)
    (s:(((1->num)->real)#((1->num)->real)->bool)->
       ((1->num)->real)#((1->num)->real)->bool) <=>
        coprime(d,M) /\
        !k f g (pf:(1->num)->int) (pg:(1->num)->int) gm.
          modular_form k (congruence_subgroup_1 M) f /\
              modular_form k (congruence_subgroup_1 M) g /\
          is_integral_qexp f pf /\ is_integral_qexp g pg /\
          ~(int_series_c rational_field pg =
            ring_0 (laurent_field rational_field)) /\
          gm IN congruence_subgroup_0 M /\ (gm$1$1 == &d) (mod &M)
          ==> ring_mul (laurent_field complex_ring)
               (laurent_coeffmap (rational_field,complex_ring) Cx
                 (s (ring_div (laurent_field rational_field)
                     (int_series_c rational_field pf)
                     (int_series_c rational_field pg))))
               (slash_qexp_c k g gm) =
              slash_qexp_c k f gm`;;

(* ------------------------------------------------------------------------- *)
(* diamond_aut: a choice of such an automorphism when one exists, else the   *)
(* identity.                                                                 *)
(* ------------------------------------------------------------------------- *)

let diamond_aut = new_definition
 `diamond_aut (M:num) (d:num) =
        if ?s. s IN group_carrier
                     (galois_group (rational_field,x1_function_field M)
                       (laurent_const rational_field)) /\
               is_diamond_aut M d s
        then @s. s IN group_carrier
                       (galois_group (rational_field,x1_function_field M)
                         (laurent_const rational_field)) /\
                 is_diamond_aut M d s
        else I`;;

(* ------------------------------------------------------------------------- *)
(* DIAMOND_AUT_OF_NOT_COPRIME: it is the identity when d is not coprime to   *)
(* M.                                                                        *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_OF_NOT_COPRIME = prove
 (`!M d. ~coprime(d,M) ==> diamond_aut M d = I`,
  SIMP_TAC[diamond_aut; is_diamond_aut]);;

(* ------------------------------------------------------------------------- *)
(* diamond_aut_bar: its base change along h.                                 *)
(* ------------------------------------------------------------------------- *)

let diamond_aut_bar = new_definition
 `diamond_aut_bar (k:B ring) (h:real->B) (M:num) (d:num) =
        base_change_aut k h (x1_function_field M) (diamond_aut M d)`;;

(* ------------------------------------------------------------------------- *)
(* diamond_one_bar: the diamond operator on jone k h M: the action of        *)
(* diamond_aut_bar k h M d on divisor classes through places.                *)
(* ------------------------------------------------------------------------- *)

let diamond_one_bar = new_definition
 `diamond_one_bar (k:B ring) (h:real->B) (M:num) (d:num) =
        IMAGE (frag_extend (frag_of o IMAGE (diamond_aut_bar k h M d)))`;;
