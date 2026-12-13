(* ========================================================================= *)
(* Mazur's step three from a bound on quotients: the steps.                  *)
(*                                                                           *)
(* The rational classes of J_0(p) (the classes fixed by the automorphisms of *)
(* k), the class of a divisor, and the endomorphisms of J_0(p) given by the  *)
(* elements of hecke_alg outside the Eisenstein prime over q; and the facts  *)
(* on them from which step three is assembled:                               *)
(*                                                                           *)
(*   ST3_FROB     a Frobenius element lies in the Galois group and acts on   *)
(*                J_0(p) by a homomorphism                                   *)
(*   ST3_GROUPS   J_0(p) is abelian, the rational classes are a subgroup,    *)
(*                the cuspidal class is rational and its order divides p - 1 *)
(*   ST3_CLASSES  for a rational place x of degree 1 the class of x - (0) is *)
(*                rational, and the class of x - (inf) is its sum with the   *)
(*                cuspidal class                                             *)
(*   ST3_MULT     an endomorphism t outside the Eisenstein prime over q is a *)
(*                homomorphism, commutes with the automorphisms of k and     *)
(*                multiplies the cuspidal class by a number prime to q       *)
(*   ST3_SPLIT    from a bound on the quotients of the rational classes by   *)
(*                their q^m-th multiples: every rational class is, after     *)
(*                such an endomorphism, a class of q-power order plus a      *)
(*                q^a-th multiple                                            *)
(*   ST3_STEP_JV  the j-invariant of the quotient curve lies in k            *)
(*   ST3_STEP_UNIT, ST3_STEP_ARITH   a unit quotient in a valuation ring;    *)
(*                the arithmetic that separates q from l                     *)
(*                                                                           *)
(* None of these needs the Hecke operators to commute (the automorphisms of  *)
(* k act by maps of modules over hecke_alg in either case); the first five   *)
(* are stated again at the end as ST3_STEP_FROB, .., ST3_STEP_SPLIT with     *)
(* that hypothesis.                                                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 31 theorems of this file are kept.  *)

let mg_step_three_steps_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_bounded_quotients.ml";;
type_invention_error := false;;
needs "FLT/mg_rb_jzero.ml";;
type_invention_error := false;;
needs "FLT/cuspidaldivisor.ml";;
type_invention_error := false;;
needs "FLT/mazurdoor.ml";;
type_invention_error := false;;
needs "FLT/tatecuspvelu.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvebcliesover.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_placespecdef.ml";;
type_invention_error := false;;
needs "FLT/modcurve_placespecsurj.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_kummer_hecke.ml";;

let mg_step_three_steps_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The inverse of a quotient in a field; a difference of two generators in   *)
(* a free abelian group; the fixed points of a family of endomorphisms       *)
(* form a subgroup; an integer power of an element of finite order as a      *)
(* power with a natural exponent, prime to q if the integer is.              *)
(* ------------------------------------------------------------------------- *)

let FIELD_INV_OF_DIV = prove
 (`!(k:A ring) a b.
        field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ~(b = ring_0 k)
        ==> ring_inv k (ring_div k a b) = ring_div k b a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN `ring_inv k (ring_inv k (b:A)) = b` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_INV] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_INV]);;

let FRAG_SUB_OF_IN_FREE_ABELIAN_GROUP = prove
 (`!(s:B->bool) x y.
        x IN s /\ y IN s
        ==> frag_sub (frag_of x) (frag_of y) IN
            group_carrier (free_abelian_group s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `frag_support(frag_of (x:B)) UNION frag_support(frag_of y)` THEN
  REWRITE_TAC[FRAG_SUPPORT_SUB; FRAG_SUPPORT_OF] THEN ASM SET_TAC[]);;

let GROUP_ACTION_FIXED_SUBGROUP = prove
 (`!(G:A group) (act:B->A->A) (gs:B->bool).
        (!g. g IN gs ==> group_homomorphism (G,G) (act g))
        ==> {x | x IN group_carrier G /\ !g. g IN gs ==> act g x = x}
            subgroup_of G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_homomorphism] THEN DISCH_TAC THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL]);;

let GROUP_ZPOW_PRIME_TO_ORDER = prove
 (`!(G:A group) x q (a:int).
        x IN group_carrier G /\ ~(group_element_order G x = 0) /\
        q divides group_element_order G x /\ ~(&q divides a)
        ==> ?n. ~(q divides n) /\ group_zpow G x a = group_pow G x n`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = group_element_order G (x:A)` THEN
  EXISTS_TAC `num_of_int (a rem &d)` THEN
  SUBGOAL_THEN `&(num_of_int (a rem &d)):int = a rem &d` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[num_divides] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(&q divides (a:int))` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    UNDISCH_TAC `(q:num) divides d` THEN REWRITE_TAC[num_divides] THEN
    MP_TAC(SPECL [`a:int`; `&d:int`] INT_DIVISION_SIMP) THEN
    MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
     [`a div &d`,`c:int`; `a rem &d`,`e:int`; `&d:int`,`m:int`;
      `&q:int`,`r:int`] THEN
    CONV_TAC INTEGER_RULE;
    ASM_REWRITE_TAC[GSYM GROUP_NPOW] THEN EXPAND_TAC "d" THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ZPOW_REM_ELEMENT_ORDER THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Curves: the image of the class of a difference of two places of the same  *)
(* degree under a pair of automorphisms of the function field and of the     *)
(* constants is the class of the difference of the images.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_IMAGE_PLACE_DIFF = prove
 (`!k l (h:A->B) s t x y.
        field_extension (k,l) h /\
        ring_automorphism l s /\ ring_automorphism k t /\
        (!c. c IN ring_carrier k ==> s(h c) = h(t c)) /\
        curve_place (k,l) h x /\ curve_place (k,l) h y /\
        curve_place_degree (k,l) h x = curve_place_degree (k,l) h y
        ==> IMAGE (frag_extend (frag_of o IMAGE s))
             (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {e | curve_divisor_degree (k,l) h e = &0})
                (frag_sub (frag_of x) (frag_of y))) =
            right_coset (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {e | curve_divisor_degree (k,l) h e = &0})
               (frag_sub (frag_of (IMAGE s x)) (frag_of (IMAGE s y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                 `frag_sub (frag_of (x:B->bool)) (frag_of y)`]
    CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                  INT_SUB_REFL] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FRAG_SUB_OF_IN_FREE_ABELIAN_GROUP THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FRAG_EXTEND_SUB; FRAG_EXTEND_OF; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The rational classes of J_0(p), the class of a divisor, and the           *)
(* endomorphisms that act on J_0(p) as elements of hecke_alg outside the     *)
(* Eisenstein prime over q.                                                  *)
(* ------------------------------------------------------------------------- *)

let jzero_rational = new_definition
 `jzero_rational (k:A ring) (h:real->A) p =
    {x | x IN group_carrier (jzero k h p) /\
         !g. g IN group_carrier (galois_group(subfield_generated k {},k) I)
             ==> mg_jzero_act k g x = x}`;;

let jzero_class = new_definition
 `jzero_class (k:A ring) (h:real->A) p d =
    right_coset
     (free_abelian_group
       {w | curve_place (k,modular_function_field_bar k h p)
                        (laurent_const k) w})
     (curve_principal_divisors (k,modular_function_field_bar k h p)
                               (laurent_const k) INTER
      {e | curve_divisor_degree (k,modular_function_field_bar k h p)
                                (laurent_const k) e = &0})
     d`;;

let eisenstein_multipliers = new_definition
 `eisenstein_multipliers (k:A ring) (h:real->A) p q =
    {f | ?t. t IN ring_carrier hecke_alg /\
             ~(t IN eisenstein_maximal_ideal p q) /\
             !x. x IN group_carrier (jzero k h p)
                 ==> f x = hecke_module_bar k h p t x}`;;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein character of hecke_alg (the evaluation at the Eisenstein   *)
(* system): a ring homomorphism to the integers, the identity on the         *)
(* constants; its kernel is the Eisenstein ideal, and the Eisenstein prime   *)
(* over q is the set of the elements whose value q divides.                  *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_CHARACTER = prove
 (`!N. ring_homomorphism (hecke_alg,integer_ring)
        (poly_extend (integer_ring,integer_ring) (ring_of_int integer_ring)
                     (eisenstein_system N)) /\
       (!n. poly_extend (integer_ring,integer_ring)
             (ring_of_int integer_ring) (eisenstein_system N)
             (ring_of_int hecke_alg n) = n) /\
       (!s. poly_extend (integer_ring,integer_ring)
             (ring_of_int integer_ring) (eisenstein_system N)
             (hecke_gen s) = eisenstein_system N s)`,
  GEN_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [REWRITE_TAC[hecke_alg] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; IN_UNIV];
    DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
      REWRITE_TAC[INTEGER_RING_OF_INT; I_THM];
      GEN_TAC THEN REWRITE_TAC[hecke_gen] THEN
      MATCH_MP_TAC POLY_EXTEND_VAR THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                  IN_UNIV]]]);;

let HECKE_GEN_IN_CARRIER = prove
 (`!s. prime s ==> hecke_gen s IN ring_carrier hecke_alg`,
  SIMP_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM]);;

let IN_EISENSTEIN_IDEAL = prove
 (`!N t. t IN eisenstein_ideal N <=>
         t IN ring_carrier hecke_alg /\
         poly_extend (integer_ring,integer_ring) (ring_of_int integer_ring)
                     (eisenstein_system N) t = &0`,
  REWRITE_TAC[eisenstein_ideal; eigen_ideal; ring_kernel; IN_ELIM_THM;
              INTEGER_RING]);;

let IN_EISENSTEIN_MAXIMAL_IDEAL = prove
 (`!N q t. t IN eisenstein_maximal_ideal N q <=>
           t IN ring_carrier hecke_alg /\
           &q divides
           poly_extend (integer_ring,integer_ring) (ring_of_int integer_ring)
                       (eisenstein_system N) t`,
  REWRITE_TAC[eisenstein_maximal_ideal; IN_ELIM_THM]);;

let RING_IDEAL_EISENSTEIN_IDEAL = prove
 (`!N. ring_ideal hecke_alg (eisenstein_ideal N)`,
  GEN_TAC THEN REWRITE_TAC[eisenstein_ideal; eigen_ideal] THEN
  MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
  REWRITE_TAC[EISENSTEIN_CHARACTER]);;

(* ------------------------------------------------------------------------- *)
(* The setting: k algebraically closed of characteristic 0, Galois over its  *)
(* prime field, with a homomorphism h of the rational field into k.          *)
(* ------------------------------------------------------------------------- *)

let ST3_JZERO_SETTING = prove
 (`!(k:A ring) (h:real->A) p.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h
    ==> field k /\
        algebraic_extension (rational_field,k) h /\
        galois_group (rational_field,k) h =
        galois_group (subfield_generated k {},k) I /\
        field_extension (k,modular_function_field_bar k h p)
                        (laurent_const k) /\
        field (modular_function_field_bar k h p) /\
        abelian_group (jzero k h p) /\
        module hecke_alg (jzero k h p,hecke_module_bar k h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (modular_function_field_bar (k:A ring) h p)`
  ASSUME_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HECKE_MODULE_BAR THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two cusps are places of degree 1.                                     *)
(* ------------------------------------------------------------------------- *)

let ST3_CUSPS = prove
 (`!(k:A ring) (h:real->A) p.
    algebraically_closed_field k /\
    ring_homomorphism (rational_field,k) h /\ ~(p = 0)
    ==> curve_place (k,modular_function_field_bar k h p) (laurent_const k)
                    (cusp_zero_bar k h p) /\
        curve_place (k,modular_function_field_bar k h p) (laurent_const k)
                    (cusp_infty_bar k h p) /\
        curve_place_degree (k,modular_function_field_bar k h p)
                           (laurent_const k) (cusp_zero_bar k h p) = 1 /\
        curve_place_degree (k,modular_function_field_bar k h p)
                           (laurent_const k) (cusp_infty_bar k h p) = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    CUSP_INFTY_BAR_CURVE_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    CUSP_ZERO_BAR_CURVE_PLACE) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    CUSPIDAL_DIVISOR_DEGREE_ZERO) THEN
  ASM_REWRITE_TAC[CUSPIDAL_DIVISOR; CURVE_DIVISOR_DEGREE_SUB;
                  CURVE_DIVISOR_DEGREE_OF] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[INT_SUB_0; INT_OF_NUM_EQ] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The class of a difference of two places of the same degree lies in        *)
(* J_0(p), and an automorphism of k carries it to the class of the           *)
(* difference of the images.                                                 *)
(* ------------------------------------------------------------------------- *)

let ST3_PLACE_DIFF_CLASS = prove
 (`!(k:A ring) (h:real->A) p x y.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    curve_place (k,modular_function_field_bar k h p) (laurent_const k) x /\
    curve_place (k,modular_function_field_bar k h p) (laurent_const k) y /\
    curve_place_degree (k,modular_function_field_bar k h p)
                       (laurent_const k) x =
    curve_place_degree (k,modular_function_field_bar k h p)
                       (laurent_const k) y
    ==> jzero_class k h p (place_diff x y) IN group_carrier (jzero k h p) /\
        !g. g IN group_carrier (galois_group(subfield_generated k {},k) I)
            ==> mg_jzero_act k g (jzero_class k h p (place_diff x y)) =
                jzero_class k h p
                 (place_diff (IMAGE (laurent_coeffmap (k,k) g) x)
                             (IMAGE (laurent_coeffmap (k,k) g) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[jzero; jzero_class; place_diff; mg_jzero_act] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PIC0_PLACE_DIFF_CLASS THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                    INT_SUB_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:A ring) g` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:A->A) IN
      group_carrier (galois_group(subfield_generated (k:A ring) {},k) I)` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,k) g` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC CURVE_PIC0_IMAGE_PLACE_DIFF THEN EXISTS_TAC `g:A->A` THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST] THEN
  REWRITE_TAC[modular_function_field_bar] THEN
  MATCH_MP_TAC LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism of k acts on J_0(p) by a homomorphism that commutes with  *)
(* the action of hecke_alg; and it fixes the two cusps.                      *)
(* ------------------------------------------------------------------------- *)

let ST3_JZERO_GALOIS = prove
 (`!(k:A ring) (h:real->A) p g.
    field k /\ ring_homomorphism (rational_field,k) h /\
    g IN group_carrier (galois_group(subfield_generated k {},k) I)
    ==> group_homomorphism (jzero k h p,jzero k h p) (mg_jzero_act k g) /\
        (!x. x IN group_carrier (jzero k h p)
             ==> mg_jzero_act k g x IN group_carrier (jzero k h p)) /\
        (!t x. t IN ring_carrier hecke_alg /\
               x IN group_carrier (jzero k h p)
               ==> mg_jzero_act k g (hecke_module_bar k h p t x) =
                   hecke_module_bar k h p t (mg_jzero_act k g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_GROUP_MODULE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_module] THEN
  DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[module_homomorphism] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[GROUP_HOMOMORPHISM_SELF_IN]);;

let ST3_CUSPS_FIXED = prove
 (`!(k:A ring) (h:real->A) p g.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    g IN group_carrier (galois_group(subfield_generated k {},k) I)
    ==> IMAGE (laurent_coeffmap (k,k) g) (cusp_zero_bar k h p) =
        cusp_zero_bar k h p /\
        IMAGE (laurent_coeffmap (k,k) g) (cusp_infty_bar k h p) =
        cusp_infty_bar k h p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ARITHMETIC_GALOIS_SMUL_CUSP_ZERO_BAR THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ARITHMETIC_GALOIS_SMUL_CUSP_INFTY_BAR THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(g:A->A) IN
      group_carrier (galois_group(subfield_generated (k:A ring) {},k) I)` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius element is in the Galois group and acts by a homomorphism.    *)
(* ------------------------------------------------------------------------- *)

let ST3_FROB = prove
 (`!(k:A ring) (h:real->A) p r v m sg.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p /\
    prime r /\ valuation_lies_over k (v,m) r /\
    is_frobenius_at (subfield_generated k {},k) I (v,m) r sg
    ==> sg IN group_carrier (galois_group(subfield_generated k {},k) I) /\
        group_homomorphism (jzero k h p,jzero k h p) (mg_jzero_act k sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I (v,m) r sg` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `sg:A->A`]
    ST3_JZERO_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* J_0(p) is abelian, the rational classes form a subgroup, the cuspidal     *)
(* class is rational and its order divides p - 1.                            *)
(* ------------------------------------------------------------------------- *)

let ST3_GROUPS = prove
 (`!(k:A ring) (h:real->A) p.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p
    ==> abelian_group (jzero k h p) /\
        jzero_rational k h p subgroup_of jzero k h p /\
        cuspidal_class k h p IN jzero_rational k h p /\
        group_element_order (jzero k h p) (cuspidal_class k h p) divides
        p - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_CUSPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[jzero_rational] THEN
    MATCH_MP_TAC GROUP_ACTION_FIXED_SUBGROUP THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[ST3_JZERO_GALOIS];
    SUBGOAL_THEN
     `cuspidal_class (k:A ring) h p =
      jzero_class k h p
       (place_diff (cusp_zero_bar k h p) (cusp_infty_bar k h p))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CUSPIDAL_CLASS; CUSPIDAL_DIVISOR; jzero_class;
                  place_diff] THEN
      REFL_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `cusp_zero_bar (k:A ring) h p`;
      `cusp_infty_bar (k:A ring) h p`] ST3_PLACE_DIFF_CLASS) THEN
    ASM_REWRITE_TAC[jzero_rational; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `g:A->A`]
      ST3_CUSPS_FIXED) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC ADD_ORDER_OF_CUSPIDAL_CLASS_DVD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For a rational place x of degree 1: the class of x - (0) is rational, and *)
(* the class of x - (inf) is its sum with the cuspidal class.                *)
(* ------------------------------------------------------------------------- *)

let ST3_CLASSES = prove
 (`!(k:A ring) (h:real->A) p x.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p /\
    curve_place (k,modular_function_field_bar k h p) (laurent_const k) x /\
    curve_place_degree (k,modular_function_field_bar k h p)
                       (laurent_const k) x = 1 /\
    (!g. g IN group_carrier (galois_group(subfield_generated k {},k) I)
         ==> IMAGE (laurent_coeffmap (k,k) g) x = x)
    ==> jzero_class k h p (place_diff x (cusp_zero_bar k h p)) IN
        jzero_rational k h p /\
        jzero_class k h p (place_diff x (cusp_infty_bar k h p)) =
        group_mul (jzero k h p)
          (jzero_class k h p (place_diff x (cusp_zero_bar k h p)))
          (cuspidal_class k h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_CUSPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`;
      `x:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `cusp_zero_bar (k:A ring) h p`] ST3_PLACE_DIFF_CLASS) THEN
    ASM_REWRITE_TAC[jzero_rational; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `g:A->A`]
      ST3_CUSPS_FIXED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[jzero; jzero_class; place_diff; CUSPIDAL_CLASS;
              CUSPIDAL_DIVISOR] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CURVE_PIC0_MUL o rand o snd) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_OF;
                  INT_SUB_REFL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FRAG_SUB_OF_IN_FREE_ABELIAN_GROUP THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FRAG_MODULE
   `frag_add (frag_sub (a:C frag) b) (frag_sub b c) = frag_sub a c`] THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism f given by an element t of hecke_alg outside the          *)
(* Eisenstein prime over q is a homomorphism of J_0(p), commutes with the    *)
(* automorphisms of k and so carries rational classes to rational classes.   *)
(* ------------------------------------------------------------------------- *)

let ST3_MULTIPLIER_FACTS = prove
 (`!(k:A ring) (h:real->A) p q f.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    f IN eisenstein_multipliers k h p q
    ==> group_homomorphism (jzero k h p,jzero k h p) f /\
        (!g z. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I) /\
               z IN group_carrier (jzero k h p)
               ==> f (mg_jzero_act k g z) = mg_jzero_act k g (f z)) /\
        (!x. x IN jzero_rational k h p ==> f x IN jzero_rational k h p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac c0 gal hh fin" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "fin" MP_TAC THEN
  REWRITE_TAC[eisenstein_multipliers; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(num->num)->int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism (jzero (k:A ring) h p,jzero k h p)
                       (hecke_module_bar k h p t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MODULE_SMUL THEN
    EXISTS_TAC `hecke_alg` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `hecke_module_bar (k:A ring) h p t` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:A->A`; `z:mg_jzero_class`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `g:A->A`]
      ST3_JZERO_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN REWRITE_TAC[jzero_rational; IN_ELIM_THM] THEN
    X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
      X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`g:A->A`; `x:mg_jzero_class`]) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Such an endomorphism multiplies the cuspidal class c by a number prime to *)
(* q: t minus its Eisenstein value lies in the Eisenstein ideal, which kills *)
(* c, so t c is that value times c (the exponent is then reduced modulo the  *)
(* order of c).                                                              *)
(* ------------------------------------------------------------------------- *)

let ST3_MULT = prove
 (`!(k:A ring) (h:real->A) p q f.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p /\
    prime q /\
    q divides group_element_order (jzero k h p) (cuspidal_class k h p) /\
    ~(group_element_order (jzero k h p) (cuspidal_class k h p) = 0) /\
    (!t. t IN eisenstein_ideal p
         ==> hecke_module_bar k h p t (cuspidal_class k h p) =
             group_id (jzero k h p)) /\
    f IN eisenstein_multipliers k h p q
    ==> group_homomorphism (jzero k h p,jzero k h p) f /\
        (!g z. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I) /\
               z IN group_carrier (jzero k h p)
               ==> f (mg_jzero_act k g z) = mg_jzero_act k g (f z)) /\
        ?n. ~(q divides n) /\
            f (cuspidal_class k h p) =
            group_pow (jzero k h p) (cuspidal_class k h p) n`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac c0 gal hh pp pq qdiv ord0 eis fin" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ r ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `q:num`;
      `f:mg_jzero_class->mg_jzero_class`] ST3_MULTIPLIER_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cuspidal_class (k:A ring) h p IN group_carrier (jzero k h p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_GROUPS) THEN
    ASM_REWRITE_TAC[jzero_rational; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "fin" MP_TAC THEN
  REWRITE_TAC[eisenstein_multipliers; IN_ELIM_THM;
              IN_EISENSTEIN_MAXIMAL_IDEAL;
              TAUT `a /\ ~(a /\ b) /\ c <=> a /\ ~b /\ c`] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(num->num)->int` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPEC `p:num` EISENSTEIN_CHARACTER) THEN
  ABBREV_TAC
   `eps = poly_extend (integer_ring,integer_ring)
            (ring_of_int integer_ring) (eisenstein_system p)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `hecke_module_bar (k:A ring) h p t (cuspidal_class k h p) =
    group_zpow (jzero k h p) (cuspidal_class k h p)
               ((eps:((num->num)->int)->int) t)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC GROUP_ZPOW_PRIME_TO_ORDER THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "eis" (MP_TAC o SPEC
   `ring_sub hecke_alg t
      (ring_of_int hecke_alg ((eps:((num->num)->int)->int) t))`) THEN
  ASM_SIMP_TAC[IN_EISENSTEIN_IDEAL; RING_SUB; RING_OF_INT] THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th; RING_OF_INT]) THEN
    REWRITE_TAC[ring_sub; INTEGER_RING] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [MATCH_MP MODULE_SUB_SMUL th; MATCH_MP MODULE_OF_INT_SMUL th;
    MATCH_MP MODULE_SMUL th; RING_OF_INT; GROUP_ZPOW; GROUP_DIV_EQ_ID]));;

(* ------------------------------------------------------------------------- *)
(* These endomorphisms on the group of the rational classes: homomorphisms,  *)
(* closed under composition (q is prime), and commuting.                     *)
(* ------------------------------------------------------------------------- *)

let ST3_MULTIPLIER_GROUP = prove
 (`!(k:A ring) (h:real->A) p q.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime q
    ==> (!f. f IN eisenstein_multipliers k h p q
             ==> group_homomorphism
                  (subgroup_generated (jzero k h p) (jzero_rational k h p),
                   subgroup_generated (jzero k h p) (jzero_rational k h p))
                  f) /\
        (!f g. f IN eisenstein_multipliers k h p q /\
               g IN eisenstein_multipliers k h p q
               ==> (f o g) IN eisenstein_multipliers k h p q) /\
        (!f g x. f IN eisenstein_multipliers k h p q /\
                 g IN eisenstein_multipliers k h p q /\
                 x IN jzero_rational k h p
                 ==> f (g x) = g (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:mg_jzero_class->mg_jzero_class` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `q:num`;
      `f:mg_jzero_class->mg_jzero_class`] ST3_MULTIPLIER_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    MAP_EVERY X_GEN_TAC
     [`f:mg_jzero_class->mg_jzero_class`;
      `g:mg_jzero_class->mg_jzero_class`] THEN
    REWRITE_TAC[eisenstein_multipliers; IN_ELIM_THM;
                IN_EISENSTEIN_MAXIMAL_IDEAL; o_THM;
                TAUT `a /\ ~(a /\ b) /\ c <=> a /\ ~b /\ c`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:(num->num)->int` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `u:(num->num)->int` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul hecke_alg t u` THEN
    MP_TAC(SPEC `p:num` EISENSTEIN_CHARACTER) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) THEN
    ASM_SIMP_TAC[INTEGER_RING; PRIME_INT_DIVPROD_EQ] THEN
    X_GEN_TAC `x:mg_jzero_class` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_MUL_SMUL th]);
    MAP_EVERY X_GEN_TAC
     [`f:mg_jzero_class->mg_jzero_class`;
      `g:mg_jzero_class->mg_jzero_class`; `x:mg_jzero_class`] THEN
    REWRITE_TAC[eisenstein_multipliers; jzero_rational; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t:(num->num)->int` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `u:(num->num)->int` STRIP_ASSUME_TAC)
       (ASSUME_TAC o CONJUNCT1))) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP MODULE_SMUL th; GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The split: if for every m at most B rational classes represent the        *)
(* rational classes up to these endomorphisms and q^m-th multiples, then     *)
(* every rational class is carried by such an endomorphism to a class of     *)
(* q-power order plus a q^a-th multiple (BOUNDED_QUOTIENT_COVER_SPLIT for    *)
(* the group of rational classes, N = q^a and m = a (B + 1)).                *)
(* ------------------------------------------------------------------------- *)

let ST3_SPLIT = prove
 (`!(k:A ring) (h:real->A) p q B.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p /\
    prime q /\
    (!m. ?R. FINITE R /\ CARD R <= B /\
            (!r. r IN R
                 ==> r IN group_carrier (jzero k h p) /\
                     !g. g IN group_carrier
                           (galois_group(subfield_generated k {},k) I)
                         ==> mg_jzero_act k g r = r) /\
            !x. x IN group_carrier (jzero k h p) /\
                (!g. g IN group_carrier
                       (galois_group(subfield_generated k {},k) I)
                     ==> mg_jzero_act k g x = x)
                ==> ?r t w.
                      r IN R /\
                      t IN ring_carrier hecke_alg /\
                      ~(t IN eisenstein_maximal_ideal p q) /\
                      w IN group_carrier (jzero k h p) /\
                      (!g. g IN group_carrier
                            (galois_group
                              (subfield_generated k {},k) I)
                           ==> mg_jzero_act k g w = w) /\
                      hecke_module_bar k h p t
                        (group_div (jzero k h p) x r) =
                      group_pow (jzero k h p) w (q EXP m))
    ==> !y a. y IN jzero_rational k h p
              ==> ?f n t w.
                    f IN eisenstein_multipliers k h p q /\
                    t IN jzero_rational k h p /\
                    w IN jzero_rational k h p /\
                    group_pow (jzero k h p) t (q EXP n) =
                    group_id (jzero k h p) /\
                    f y = group_mul (jzero k h p) t
                            (group_pow (jzero k h p) w (q EXP a))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac c0 gal hh pp pq cover" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_JZERO_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] ST3_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`]
    ST3_MULTIPLIER_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`y:mg_jzero_class`; `a:num`] THEN DISCH_TAC THEN
  REMOVE_THEN "cover" (MP_TAC o SPEC `a * (B + 1)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `R:mg_jzero_class->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rat") (LABEL_TAC "cov"))))) THEN
  MP_TAC(ISPECL
   [`subgroup_generated (jzero (k:A ring) h p) (jzero_rational k h p)`;
    `eisenstein_multipliers (k:A ring) h p q`; `q EXP a`; `B:num`;
    `R:mg_jzero_class->bool`] BOUNDED_QUOTIENT_COVER_SPLIT) THEN
  ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_DIV_SUBGROUP_GENERATED; GROUP_POW_SUBGROUP_GENERATED;
               CONJUNCT2 SUBGROUP_GENERATED; EXP_EXP] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:mg_jzero_class` THEN
    REWRITE_TAC[jzero_rational; IN_ELIM_THM] THEN STRIP_TAC THEN
    REMOVE_THEN "cov" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:mg_jzero_class`
     (X_CHOOSE_THEN `t:(num->num)->int`
       (X_CHOOSE_THEN `w:mg_jzero_class` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`r:mg_jzero_class`; `hecke_module_bar (k:A ring) h p t`;
      `w:mg_jzero_class`] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[eisenstein_multipliers; IN_ELIM_THM] THEN
    EXISTS_TAC `t:(num->num)->int` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `y:mg_jzero_class`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:mg_jzero_class->mg_jzero_class`
     (X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `t:mg_jzero_class`
       (X_CHOOSE_THEN `w:mg_jzero_class` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`f:mg_jzero_class->mg_jzero_class`; `a * i`; `t:mg_jzero_class`;
      `w:mg_jzero_class`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The invariants c4 and the discriminant of a quotient curve by a set of    *)
(* points lie in the field, and so does the quotient of the cube of c4 by    *)
(* the discriminant.                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_VELU_QUOTIENT_C4_DISC_IN_CARRIER = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 s.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f
        ==> ec_c4(ec_velu_quotient(f,a1,a2,a3,a4,a6) s) IN ring_carrier f /\
            ec_disc(ec_velu_quotient(f,a1,a2,a3,a4,a6) s) IN
            ring_carrier f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_velu_quotient] THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A#A->bool`;
                 `ec_velu_tq(f:A ring,a1,a2,a3,a4,a6)`] RING_SUM) THEN
  MP_TAC(ISPECL [`f:A ring`; `s:A#A->bool`;
                 `ec_velu_wq(f:A ring,a1,a2,a3,a4,a6)`] RING_SUM) THEN
  SPEC_TAC(`ring_sum f s (ec_velu_wq(f:A ring,a1,a2,a3,a4,a6))`,`sw:A`) THEN
  SPEC_TAC(`ring_sum f s (ec_velu_tq(f:A ring,a1,a2,a3,a4,a6))`,`st:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  CONJ_TAC THEN RING_CARRIER_TAC);;

let ST3_STEP_JV = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p Q.
    algebraically_closed_field k /\ ring_char k = 0 /\
    ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
    prime p /\ ~(p = 2) /\
    Q IN group_carrier
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)) /\
    group_element_order
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)) Q = p
    ==> ring_div k
     (ring_pow k
       (ec_c4(ec_velu_quotient
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         (ec_summing_set
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
           Q ((p - 1) DIV 2)))) 3)
     (ec_disc(ec_velu_quotient
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         (ec_summing_set
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
           Q ((p - 1) DIV 2)))) IN ring_carrier k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_DIV THEN
  SIMP_TAC[RING_POW; EC_VELU_QUOTIENT_C4_DISC_IN_CARRIER; RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* A unit quotient in a valuation ring, and the arithmetic that separates q  *)
(* from l.                                                                   *)
(* ------------------------------------------------------------------------- *)

let ST3_STEP_UNIT = prove
 (`!(k:A ring) v m r a b.
    field k /\ valuation_lies_over k (v,m) r /\
    a IN ring_carrier k /\ b IN ring_carrier k /\
    ring_div k a b IN v /\ ~(ring_div k a b IN m)
    ==> ~(a = ring_0 k) /\ ring_div k b a IN v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `ring_div k (a:A) b`]
    ZCC_VAL_UNIT) THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] FIELD_INV_OF_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[]);;

let ST3_STEP_ARITH = prove
 (`!p q l. prime p /\ ~(p = 2) /\ ~(p = 3) /\ prime q /\ q divides p - 1 /\
           prime l /\ (p divides l - 1 \/ p divides l + 1)
           ==> ~(q = l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPEC `p:num` PRIME_GE_2) THEN MP_TAC(SPEC `l:num` PRIME_GE_2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `l <= p - 1` ASSUME_TAC THENL
   [MP_TAC(SPECL [`l:num`; `p - 1`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `p divides l - 1 \/ p divides l + 1` THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`p:num`; `l - 1`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`l <= p - 1`; `2 <= l`; `2 <= p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p = l + 1` SUBST_ALL_TAC THENL
   [MP_TAC(SPECL [`p:num`; `l + 1`] DIVIDES_LE) THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`l <= p - 1`; `2 <= l`; `2 <= p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `l + 1` PRIME_ODD) THEN MP_TAC(SPEC `l:num` PRIME_ODD) THEN
  ASM_REWRITE_TAC[ODD_ADD; ARITH] THEN
  MAP_EVERY UNDISCH_TAC [`~(l + 1 = 3)`; `~(l + 1 = 2)`] THEN
  ASM_CASES_TAC `l = 2` THEN ASM_REWRITE_TAC[ARITH] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_step_three_steps_saved_interface;;
type_invention_error := mg_step_three_steps_saved_tie;;
