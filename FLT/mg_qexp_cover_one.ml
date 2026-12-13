(* ========================================================================= *)
(* The q-expansion field of a group G of finite index at a prime of good     *)
(* reduction: the ring of the quotients of integral series is a covering     *)
(* with one component, and the reduction of q-expansions is injective on     *)
(* the torsion of prime order other than the residue characteristic.         *)
(*                                                                           *)
(* k an algebraic closure of the rationals, v a valuation ring of k with     *)
(* maximal ideal m and residue field kb = v / m, G a subgroup of SL2(Z) of   *)
(* finite index that contains T. The ring w of the quotients x / y of        *)
(* series over v with y of nonzero reduction, with the reduction r of the    *)
(* coefficients, is a regular prolongation of v to the q-expansion field of  *)
(* G over k, its residue field is the q-expansion field of G over kb, and    *)
(* the place map of the reduction, place_reduction_qexp_mod_l, carries the   *)
(* divisor of a function of w to the divisor of its residue                  *)
(* (EXISTS_CONSTANT_REDUCTION_PIC0_MAP_EQ_REDUCTION_QEXP_MOD_L of            *)
(* FLT/mg_red_const.ml). If the two fields have the same genus and some      *)
(* integral series has a transcendental reduction with equal degrees on      *)
(* both sides, then every place of the residue curve has a coordinate in w   *)
(* (GOOD_REDUCTION_PLACE_MAP_LAWS of FLT/curvegoodplace.ml; the classes of   *)
(* degree 0 over k are divisible), and (w,r) with that place map on all      *)
(* places is a covering with one component (QEXP_FIELD_GAUSS_COVERING_ONE,   *)
(* by GOOD_REDUCTION_COVERING_ONE of FLT/mg_cover_one_good.ml).              *)
(*                                                                           *)
(* Hence the injectivity on prime torsion (QEXP_FIELD_GAUSS_COVERING_        *)
(* TORSION_INJECTIVE): a class z of degree 0 with q z = 0, q a prime other   *)
(* than the residue characteristic l, whose reduction is 0, is 0. For z is   *)
(* the class of a divisor d with q d principal whose reduction is            *)
(* principal, and on a covering with one component such a divisor is         *)
(* principal (CURVE_CHART_TORSION_PRINCIPAL of FLT/mg_cover_one.ml).         *)
(*                                                                           *)
(* General lemmas: CURVE_CONSTANT_FIELD_RANGE_DIVISORS (a function field     *)
(* over the image of its field of constants has the places, the principal    *)
(* divisors and the genus that it has over the field of constants). The      *)
(* covering files are read first: a file under them binds a variable that    *)
(* is a constant of a file under FLT/mg_red_const.ml.                        *)
(* ========================================================================= *)

let mg_qexp_cover_one_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_one_good.ml";;
type_invention_error := false;;
needs "FLT/curveprolonggenus1.ml";;
type_invention_error := false;;
needs "FLT/mg_red_const.ml";;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
needs "Library/fieldtheory_lemmas.ml";;
type_invention_error := true;;

let mg_qexp_cover_one_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A function field l over the image of its field of constants: the          *)
(* places, the principal divisors and the genus are those of l over k.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_CONSTANT_FIELD_RANGE_DIVISORS = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        field_extension (k,l) h
        ==> (!w. curve_place
                  (subfield_generated l (IMAGE h (ring_carrier k)),l) I w <=>
                 curve_place (k,l) h w) /\
            curve_principal_divisors
             (subfield_generated l (IMAGE h (ring_carrier k)),l) I =
            curve_principal_divisors (k,l) h /\
            curve_genus
             (subfield_generated l (IMAGE h (ring_carrier k)),l) I =
            curve_genus (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  ABBREV_TAC
   `ks = subfield_generated l (IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN `field_extension (ks:B ring,l) I` ASSUME_TAC THENL
   [EXPAND_TAC "ks" THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ks:B ring`; `l:B ring`; `l:B ring`; `h:A->B`; `I:B->B`;
    `h:A->B`; `I:B->B`] CURVE_PLACE_TRANSPORT) THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM_I; IMAGE_I; I_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. curve_place (ks:B ring,l) I w <=> curve_place (k,l) (h:A->B) w`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[curve_principal_divisors] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ks:B ring`; `l:B ring`; `h:A->B`; `I:B->B`; `h:A->B`]
   CURVE_GENUS_PIC0_CONSTANT_FIELD_TRANSPORT) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The covering with one component. Hypotheses: the reduction inputs (a      *)
(* place map that carries the divisors of the integral series to those of    *)
(* their reductions exists), an absolute value abv with unit ball v, equal   *)
(* genera, and an integral series y with transcendental reduction and equal  *)
(* degrees over k(y) and over kb(reduction of y). The place map is the one   *)
(* of the reduction of classes.                                              *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_GAUSS_COVERING_ONE = prove
 (`!(k:B ring) (h:real->B) v m G abv.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G /\
        reduction_inputs_qexp_mod_l k h (v,m) G /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        curve_genus (quotient_ring (subring_generated k v)
            m,qexp_function_field_c (quotient_ring (subring_generated k v) m)
            G) (laurent_const (quotient_ring (subring_generated k v) m)) =
            curve_genus (k,qexp_function_field_c k G) (laurent_const k) /\
        (?y. y IN ring_carrier (qexp_function_field_c k G) /\
             (!i. laurent_coeff k i y IN v) /\
             transcendental_over (quotient_ring (subring_generated k v)
                 m,qexp_function_field_c (quotient_ring (subring_generated k v)
                 m) G) (laurent_const (quotient_ring (subring_generated k v)
                 m)) (laurent_coeffmap (k,quotient_ring (subring_generated k v)
                 m) (ring_coset (subring_generated k v) m) y) /\
             0 < extension_degree (subfield_generated (qexp_function_field_c
                 (quotient_ring (subring_generated k v) m) G) (laurent_coeffmap
                 (k,quotient_ring (subring_generated k v) m) (ring_coset
                 (subring_generated k v) m) y INSERT IMAGE (laurent_const
                 (quotient_ring (subring_generated k v) m)) (ring_carrier
                 (quotient_ring (subring_generated k v)
                 m))),qexp_function_field_c (quotient_ring (subring_generated k
                 v) m) G) I /\
             extension_degree (subfield_generated (qexp_function_field_c k G)
                 (y INSERT IMAGE (laurent_const k) (ring_carrier
                 k)),qexp_function_field_c k G) I =
             extension_degree (subfield_generated (qexp_function_field_c
                 (quotient_ring (subring_generated k v) m) G) (laurent_coeffmap
                 (k,quotient_ring (subring_generated k v) m) (ring_coset
                 (subring_generated k v) m) y INSERT IMAGE (laurent_const
                 (quotient_ring (subring_generated k v) m)) (ring_carrier
                 (quotient_ring (subring_generated k v)
                 m))),qexp_function_field_c (quotient_ring (subring_generated k
                 v) m) G) I)
        ==> ?w r.
              regular_prolongation
               (k,qexp_function_field_c k G) (laurent_const k) v
               (qexp_function_field_c
                  (quotient_ring (subring_generated k v) m) G,
                laurent_const (quotient_ring (subring_generated k v) m) o
                ring_coset (subring_generated k v) m)
               (w,r) /\
              (!y. y IN ring_carrier (qexp_function_field_c k G) /\
                   (!i. laurent_coeff k i y IN v)
                   ==> y IN w /\
                       r y = laurent_coeffmap
                              (k,quotient_ring (subring_generated k v) m)
                              (ring_coset (subring_generated k v) m) y) /\
              curve_one_component_covering
               (k,qexp_function_field_c k G) (laurent_const k) (v,abv)
               (qexp_function_field_c
                  (quotient_ring (subring_generated k v) m) G,
                laurent_const (quotient_ring (subring_generated k v) m) o
                ring_coset (subring_generated k v) m)
               (w,r)
               ({P | curve_place (k,qexp_function_field_c k G)
                                 (laurent_const k) P},
                place_reduction_qexp_mod_l k h (v,m) G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:B ring) v) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:B ring) v) m`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (quotient_ring (subring_generated (k:B ring) v) m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (k:B ring) v`; `m:B->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset (subring_generated (k:B ring) v) m) v =
    ring_carrier (quotient_ring (subring_generated (k:B ring) v) m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING] THEN SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated (k:B ring) v) m` THEN
  ABBREV_TAC `pr = ring_coset (subring_generated (k:B ring) v) m` THEN
  SUBGOAL_THEN
   `field_extension (kb,qexp_function_field_c (kb:(B->bool)ring) G)
      (laurent_const (kb:(B->bool)ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field (qexp_function_field_c (kb:(B->bool)ring) G) /\
    field (qexp_function_field_c (k:B ring) G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `G:mat2->bool`]
    EXISTS_CONSTANT_REDUCTION_PIC0_MAP_EQ_REDUCTION_QEXP_MOD_L) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
   (X_CHOOSE_THEN
       `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)`
     (CONJUNCTS_THEN2 (LABEL_TAC "rp") (CONJUNCTS_THEN2 (LABEL_TAC "pl")
       (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 (K ALL_TAC)
         (LABEL_TAC "int"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)`] THEN
  CONJ_TAC THENL [USE_THEN "rp" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "int" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated (k:B ring) v,
      qexp_function_field_c (kb:(B->bool)ring) G)
     (laurent_const kb o (pr:B->B->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `kb:(B->bool)ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`; `v:B->bool`;
    `qexp_function_field_c (kb:(B->bool)ring) G`;
    `laurent_const (kb:(B->bool)ring) o (pr:B->B->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)`]
   REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const (kb:(B->bool)ring) o (pr:B->B->bool)) v =
    IMAGE (laurent_const kb) (ring_carrier kb)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IMAGE_o]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:(B->bool)ring`; `qexp_function_field_c (kb:(B->bool)ring) G`;
    `laurent_const (kb:(B->bool)ring)`]
   CURVE_CONSTANT_FIELD_RANGE_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `v:B->bool`; `qexp_function_field_c (kb:(B->bool)ring) G`;
    `laurent_const (kb:(B->bool)ring) o (pr:B->B->bool)`]
   VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  USE_THEN "int" (MP_TAC o SPEC `y:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k:B ring,kb:(B->bool)ring) pr
      (y:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier (qexp_function_field_c kb G)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_const (kb:(B->bool)ring)`; `kb:(B->bool)ring`;
      `qexp_function_field_c (kb:(B->bool)ring) G`;
      `laurent_coeffmap (k:B ring,kb:(B->bool)ring) pr
         (y:((1->num)->B)#((1->num)->B)->bool)`]
     TRANSCENDENTAL_OVER_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over
     (subfield_generated (qexp_function_field_c (kb:(B->bool)ring) G)
        (IMAGE (laurent_const kb) (ring_carrier kb)),
      qexp_function_field_c kb G) I
     (laurent_coeffmap (k:B ring,kb) pr
        (y:((1->num)->B)#((1->num)->B)->bool))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_const (kb:(B->bool)ring)`; `kb:(B->bool)ring`;
      `qexp_function_field_c (kb:(B->bool)ring) G`;
      `laurent_coeffmap (k:B ring,kb:(B->bool)ring) pr
         (y:((1->num)->B)#((1->num)->B)->bool)`]
     TRANSCENDENTAL_OVER_RANGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated (qexp_function_field_c (kb:(B->bool)ring) G)
        (laurent_coeffmap (k:B ring,kb) pr
           (y:((1->num)->B)#((1->num)->B)->bool) INSERT
         IMAGE (laurent_const kb) (ring_carrier kb)),
      qexp_function_field_c kb G) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:(((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->
         (((1->num)->(B->bool))#((1->num)->(B->bool))->bool)`;
      `subfield_generated (qexp_function_field_c (kb:(B->bool)ring) G)
        (laurent_coeffmap (k:B ring,kb) pr
           (y:((1->num)->B)#((1->num)->B)->bool) INSERT
         IMAGE (laurent_const kb) (ring_carrier kb))`;
      `qexp_function_field_c (kb:(B->bool)ring) G`]
     EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC(TAUT `~p ==> (p <=> ~q) ==> q`) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_binop `(<):num->num->bool` (concl th))) THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`; `v:B->bool`;
    `qexp_function_field_c (kb:(B->bool)ring) G`;
    `laurent_const (kb:(B->bool)ring) o (pr:B->B->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)`;
    `y:((1->num)->B)#((1->num)->B)->bool`]
   REGULAR_PROLONGATION_FULL_DEGREE_CURVE_OVER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finitely_generated_extension
     (k:B ring,qexp_function_field_c k G) (laurent_const k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `modular_jq (k:B ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_extension
     (subfield_generated (qexp_function_field_c (kb:(B->bool)ring) G)
        (IMAGE (laurent_const kb) (ring_carrier kb)),
      qexp_function_field_c kb G) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC
     `laurent_coeffmap (k:B ring,kb:(B->bool)ring) pr
        (y:((1->num)->B)#((1->num)->B)->bool)` THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k:B ring,qexp_function_field_c k G) (laurent_const k) P
        ==> curve_place (kb,qexp_function_field_c (kb:(B->bool)ring) G)
              (laurent_const kb)
              (place_reduction_qexp_mod_l k h (v,m) G P)`
  ASSUME_TAC THENL
   [USE_THEN "pl" MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f d q.
        f IN w /\
        ~((r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
            num)->(B->bool))->bool)) f =
          ring_0 (qexp_function_field_c (kb:(B->bool)ring) G)) /\
        d IN group_carrier
              (free_abelian_group
                {P | curve_place (k:B ring,qexp_function_field_c k G)
                                 (laurent_const k) P}) /\
        (!P. curve_place (k,qexp_function_field_c k G) (laurent_const k) P
             ==> dest_frag d P =
                 curve_ord (qexp_function_field_c k G) P f) /\
        curve_place (kb,qexp_function_field_c kb G) (laurent_const kb) q
        ==> dest_frag
             (frag_extend
               (frag_of o place_reduction_qexp_mod_l k h (v,m) G) d) q =
            curve_ord (qexp_function_field_c kb G) q (r f)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "law" (MP_TAC o SPECL
     [`f:((1->num)->B)#((1->num)->B)->bool`;
      `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`; `v:B->bool`;
    `qexp_function_field_c (kb:(B->bool)ring) G`;
    `laurent_const (kb:(B->bool)ring) o (pr:B->B->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)`;
    `y:((1->num)->B)#((1->num)->B)->bool`;
    `place_reduction_qexp_mod_l (k:B ring) h (v,m) G`]
   GOOD_REDUCTION_PLACE_MAP_LAWS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`; `v:B->bool`; `abv:B->real`;
    `qexp_function_field_c (kb:(B->bool)ring) G`;
    `laurent_const (kb:(B->bool)ring) o (pr:B->B->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)`;
    `place_reduction_qexp_mod_l (k:B ring) h (v,m) G`]
   GOOD_REDUCTION_COVERING_ONE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The reduction of classes is injective on the elements of prime order q,   *)
(* q other than the residue characteristic l: such a class is the class of   *)
(* a divisor d with q d principal, its reduction is the class of the push    *)
(* forward of d by the place map, and on a covering with one component a     *)
(* divisor with these two properties is principal.                           *)
(* ------------------------------------------------------------------------- *)

let QEXP_FIELD_GAUSS_COVERING_TORSION_INJECTIVE = prove
 (`!(k:B ring) (h:real->B) v m G l q z.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        prime l /\ valuation_lies_over k (v,m) l /\
        G subgroup_of modular_group /\ FINITE(group_cosets modular_group G) /\
            sl2_t IN G /\
        reduction_inputs_qexp_mod_l k h (v,m) G /\
        curve_genus (quotient_ring (subring_generated k v)
            m,qexp_function_field_c (quotient_ring (subring_generated k v) m)
            G) (laurent_const (quotient_ring (subring_generated k v) m)) =
            curve_genus (k,qexp_function_field_c k G) (laurent_const k) /\
        (?y. y IN ring_carrier (qexp_function_field_c k G) /\
             (!i. laurent_coeff k i y IN v) /\
             transcendental_over (quotient_ring (subring_generated k v)
                 m,qexp_function_field_c (quotient_ring (subring_generated k v)
                 m) G) (laurent_const (quotient_ring (subring_generated k v)
                 m)) (laurent_coeffmap (k,quotient_ring (subring_generated k v)
                 m) (ring_coset (subring_generated k v) m) y) /\
             0 < extension_degree (subfield_generated (qexp_function_field_c
                 (quotient_ring (subring_generated k v) m) G) (laurent_coeffmap
                 (k,quotient_ring (subring_generated k v) m) (ring_coset
                 (subring_generated k v) m) y INSERT IMAGE (laurent_const
                 (quotient_ring (subring_generated k v) m)) (ring_carrier
                 (quotient_ring (subring_generated k v)
                 m))),qexp_function_field_c (quotient_ring (subring_generated k
                 v) m) G) I /\
             extension_degree (subfield_generated (qexp_function_field_c k G)
                 (y INSERT IMAGE (laurent_const k) (ring_carrier
                 k)),qexp_function_field_c k G) I =
             extension_degree (subfield_generated (qexp_function_field_c
                 (quotient_ring (subring_generated k v) m) G) (laurent_coeffmap
                 (k,quotient_ring (subring_generated k v) m) (ring_coset
                 (subring_generated k v) m) y INSERT IMAGE (laurent_const
                 (quotient_ring (subring_generated k v) m)) (ring_carrier
                 (quotient_ring (subring_generated k v)
                 m))),qexp_function_field_c (quotient_ring (subring_generated k
                 v) m) G) I) /\
        prime q /\ ~(q = l) /\
        z IN group_carrier (curve_pic0 (k,qexp_function_field_c k G)
            (laurent_const k)) /\
        group_pow (curve_pic0 (k,qexp_function_field_c k G) (laurent_const k))
            z q =
        group_id (curve_pic0 (k,qexp_function_field_c k G) (laurent_const k))
            /\
        reduction_qexp_mod_l k h (v,m) G z =
        group_id (curve_pic0 (quotient_ring (subring_generated k v)
            m,qexp_function_field_c (quotient_ring (subring_generated k v) m)
            G) (laurent_const (quotient_ring (subring_generated k v) m)))
        ==> z = group_id (curve_pic0 (k,qexp_function_field_c k G)
            (laurent_const k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `l:num`; `v:B->bool`; `m:B->bool`]
    QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `abv:B->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `G:mat2->bool`; `abv:B->real`]
    QEXP_FIELD_GAUSS_COVERING_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(((1->num)->B)#((1->num)->B)->bool)->bool`
   (X_CHOOSE_THEN
       `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)`
     (LABEL_TAC "cov" o CONJUNCT2 o CONJUNCT2))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `G:mat2->bool`]
    EXISTS_CONSTANT_REDUCTION_PIC0_MAP_EQ_REDUCTION_QEXP_MOD_L) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`
   (X_CHOOSE_THEN
       `r1:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)`
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "pl")
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cls")
         (K ALL_TAC))))))) THEN
  USE_THEN "cov" (fun th ->
    let fs = CONJUNCTS(MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 1 fs; el 6 fs]) THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k` ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:B ring) v` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:B ring) v) = v`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (subring_generated (k:B ring) v) m`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_RESIDUE_ALGEBRAICALLY_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset (subring_generated (k:B ring) v) m) v =
    ring_carrier (quotient_ring (subring_generated (k:B ring) v) m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (quotient_ring (subring_generated (k:B ring) v) m) q =
      ring_0 (quotient_ring (subring_generated k v) m))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:B ring) v`;
      `quotient_ring (subring_generated (k:B ring) v) m`;
      `ring_coset (subring_generated (k:B ring) v) m`]
     RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
                 CARRIER_SUBRING_GENERATED_SUBRING; IN_SUBRING_NUM] THEN
    ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM num_divides] THEN
    MP_TAC(SPECL [`l:num`; `q:num`] DIVIDES_PRIME_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `~(q:num = l)` THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `kb = quotient_ring (subring_generated (k:B ring) v) m` THEN
  ABBREV_TAC `pr = ring_coset (subring_generated (k:B ring) v) m` THEN
  SUBGOAL_THEN
   `field_extension (kb,qexp_function_field_c (kb:(B->bool)ring) G)
      (laurent_const (kb:(B->bool)ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const (kb:(B->bool)ring) o (pr:B->B->bool)) v =
    IMAGE (laurent_const kb) (ring_carrier kb)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IMAGE_o]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kb:(B->bool)ring`; `qexp_function_field_c (kb:(B->bool)ring) G`;
    `laurent_const (kb:(B->bool)ring)`]
   CURVE_CONSTANT_FIELD_RANGE_DIVISORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `~(ring_of_num (qexp_function_field_c (kb:(B->bool)ring) G) q =
      ring_0 (qexp_function_field_c kb G))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kb:(B->bool)ring`; `qexp_function_field_c (kb:(B->bool)ring) G`;
      `laurent_const (kb:(B->bool)ring)`; `ring_of_num (kb:(B->bool)ring) q`]
     FIELD_EXTENSION_IMAGE_NONZERO) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(ISPECL
     [`kb:(B->bool)ring`; `qexp_function_field_c (kb:(B->bool)ring) G`;
      `laurent_const (kb:(B->bool)ring)`] RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `z IN group_carrier (curve_pic0 (k,qexp_function_field_c (k:B
      ring) G) (laurent_const k))` THEN
  ASM_SIMP_TAC[CURVE_PIC0; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "group_pow")) (concl th))) THEN
  ASM_SIMP_TAC[CURVE_PIC0_POW_COSET] THEN
  SUBGOAL_THEN
   `frag_cmul (&q) d IN group_carrier (free_abelian_group {p | curve_place (k:B
       ring,qexp_function_field_c (k:B ring) G) (laurent_const k) p}) /\
    curve_divisor_degree (k,qexp_function_field_c (k:B ring) G) (laurent_const
        k) (frag_cmul (&q) d) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`free_abelian_group {p | curve_place (k:B
         ring,qexp_function_field_c (k:B ring) G) (laurent_const k) p}`;
         `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`; `q:num`]
        GROUP_POW) THEN
      ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_POW];
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RZERO]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_PIC0_EQ_ID] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "reduction_qexp_mod_l"))
        (concl th))) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o place_reduction_qexp_mod_l (k:B ring) h (v,m) G) d
       IN group_carrier (free_abelian_group {p | curve_place
       (kb,qexp_function_field_c (kb:(B->bool)ring) G) (laurent_const
       (kb:(B->bool)ring)) p}) /\
    curve_divisor_degree (kb,qexp_function_field_c (kb:(B->bool)ring) G)
        (laurent_const (kb:(B->bool)ring)) (frag_extend (frag_of o
        place_reduction_qexp_mod_l (k:B ring) h (v,m) G) d) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
         `laurent_const (k:B ring)`]
        CURVE_PLACE_MAP_DIVISOR) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `laurent_const (k:B
           ring)`; `kb:(B->bool)ring`;
        `qexp_function_field_c (kb:(B->bool)ring) G`; `laurent_const
            (kb:(B->bool)ring)`; `place_reduction_qexp_mod_l (k:B ring) h (v,m)
            G`; `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
       CURVE_PLACE_MAP_DIVISOR_DEGREE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_PIC0_EQ_ID] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `frag_support (d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag) SUBSET
    {P | curve_place (k:B ring,qexp_function_field_c k G) (laurent_const k) P}`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `d IN group_carrier
            (free_abelian_group
              {w | curve_place (k:B ring,qexp_function_field_c k G)
                               (laurent_const k) w})` THEN
    SIMP_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`;
    `laurent_const (k:B ring)`; `v:B->bool`; `abv:B->real`;
    `qexp_function_field_c (kb:(B->bool)ring) G`;
    `laurent_const (kb:(B->bool)ring) o (pr:B->B->bool)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->(B->bool))#((1->
       num)->(B->bool))->bool)`;
    `{P | curve_place (k:B ring,qexp_function_field_c k G)
                      (laurent_const k) P}`;
    `place_reduction_qexp_mod_l (k:B ring) h (v,m) G`;
    `d:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`; `q:num`]
   CURVE_CHART_TORSION_PRINCIPAL) THEN
  ASM_SIMP_TAC[CURVE_CHART_REDUCTION_ON_DOM]);;

the_interface := mg_qexp_cover_one_saved_interface;;
type_invention_error := mg_qexp_cover_one_saved_tie;;
