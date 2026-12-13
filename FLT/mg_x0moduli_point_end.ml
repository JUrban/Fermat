(* ========================================================================= *)
(* THE MODULI POINT OF A CURVE WITH A RATIONAL POINT OF ODD PRIME ORDER.     *)
(*                                                                           *)
(* For a Weierstrass curve W with coefficients in the integers and           *)
(* discriminant not 0, an algebraically closed field k of characteristic 0   *)
(* and a point Q of W over k of odd prime order p that is fixed by the       *)
(* automorphisms of k over its prime field, the function field of X_0(p)     *)
(* over k has a place of degree 1, mapped onto itself by these               *)
(* automorphisms, at which j has the value j(W) and j(q^p) the value of the  *)
(* invariant of Velu's quotient of W by the multiples of Q                   *)
(* (X0_MODULI_POINT_OF_RATIONAL_PRIME_ORDER_POINT; in a given model of the   *)
(* function field: X0_MODULI_POINT_IN_MODEL).                                *)
(*                                                                           *)
(* The proof. X0_FUNCTION_FIELD_TORSION_MODEL of                             *)
(* FLT/mg_x0moduli_model.ml gives a model of the function field: an          *)
(* embedding into an algebraically closed field l algebraic over k(t), with  *)
(* j going to t, and a cyclic subgroup D of order p of the curve of          *)
(* invariant t whose quotient has the image of j(q^p) as invariant. In       *)
(* characteristic 0 the function field has the degree dedekind_psi p over    *)
(* the field of level 1 (X0_FUNCTION_FIELD_DEGREE_PSI_CHAR_0), so the        *)
(* theorems of FLT/mg_x0moduli_point_aut.ml apply: the pair of W and         *)
(* the multiples of Q has a place, and that place is mapped onto itself by   *)
(* every automorphism of k that fixes the pair                               *)
(* (X0_MODEL_PLACE_OF_FIXED_PAIR). An automorphism of k over the prime field *)
(* fixes the coefficients of W, fixes Q by assumption, and acts on the       *)
(* function field through the coefficients of the Laurent series             *)
(* (LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM). The value of j(q^p) at    *)
(* the place is the invariant of Velu's quotient by the multiples of Q, and  *)
(* for a point of odd order that quotient is Velu's curve of the summing set *)
(* (EC_VELU_QUOTIENT_SUMMING_SET of Elliptic/veluq.ml). Every place has      *)
(* degree 1 since k is algebraically closed.                                 *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface is restored at the end.                        *)
(* ========================================================================= *)

let mg_x0moduli_point_end_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_point_aut.ml";;
type_invention_error := false;;
needs "FLT/mg_x0moduli_model.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqncharzero.ml";;
type_invention_error := false;;
needs "FLT/modcurve_coeffaut.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tatealgindep.ml";;
type_invention_error := false;;
needs "Elliptic/veluq.ml";;

let mg_x0moduli_point_end_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* CHARACTERISTIC 0.                                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Over a field k that receives the rationals the function field of X_0(M)   *)
(* has the degree dedekind_psi M over the function field of level 1 (the     *)
(* antecedent of the theorems on models; from                                *)
(* X0_FUNCTION_FIELD_FULL_DEGREE_OVER_JQ_GEN).                               *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_DEGREE_PSI_CHAR_0 = prove
 (`!(k:A ring) (h:real->A) M.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0)
        ==> extension_degree (x0_function_field k 1,x0_function_field k M) I =
            dedekind_psi M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`]
    X0_FUNCTION_FIELD_FULL_DEGREE_OVER_JQ_GEN) THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_ONE] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`]
    X0_FUNCTION_FIELD_EQ_FULL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The moduli point in a model: let k be algebraically closed of             *)
(* characteristic 0, h a homomorphism of the rational field into k, W a      *)
(* Weierstrass curve with coefficients in the integers and discriminant not  *)
(* 0, and Q a point of W over k of odd prime order p that is fixed by the    *)
(* automorphisms of k over its prime field. If the function field of X_0(p)  *)
(* over k has a model (an embedding ps into an algebraically closed field l  *)
(* algebraic over k(t), ps j = t, and a cyclic subgroup D of order p of      *)
(* ec_ofj l t with ps (j(q^d)) the invariant of the quotient by the          *)
(* subgroup of order d of D), then there is a place of degree 1 of the       *)
(* function field, mapped onto itself by the automorphisms of k over the     *)
(* prime field, at which j has the value j(W) and j(q^p) the value of the    *)
(* invariant of Velu's quotient of W by the multiples of Q. (The place of    *)
(* the pair (W,<Q>): X0_MODEL_PLACE_OF_FIXED_PAIR.)                          *)
(* ------------------------------------------------------------------------- *)

let X0_MODULI_POINT_IN_MODEL = prove
 (`!(k:A ring) (h:real->A) A1 A2 A3 A4 A6 p Q.
    algebraically_closed_field k /\ ring_char k = 0 /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ ~(p = 2) /\
    ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
    Q IN group_carrier
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)) /\
    (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
          ==> ec_map sg Q = Q) /\
    group_element_order
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)) Q = p /\
    (?(l:B ring) hl t ps D.
        algebraically_closed_field l /\ field_extension (k,l) hl /\
        transcendental_over (k,l) hl t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE hl (ring_carrier k)),l) I /\
        ring_homomorphism (x0_function_field k p,l) ps /\
        (!c. c IN ring_carrier k ==> ps (laurent_const k c) = hl c) /\
        ps (modular_jq k) = t /\
        D subgroup_of ec_group (ec_ofj l t) /\
        cyclic_group (subgroup_generated (ec_group (ec_ofj l t)) D) /\
        D HAS_SIZE p /\
        (!d H. d divides p /\
               H subgroup_of ec_group (ec_ofj l t) /\ H SUBSET D /\
               H HAS_SIZE d /\
               laurent_qexpand k d (modular_jq k) IN
               ring_carrier (x0_function_field k p)
               ==> ps (laurent_qexpand k d (modular_jq k)) =
                   ec_jinv (ec_velu (ec_ofj l t) H)))
    ==> ?x. curve_place (k,modular_function_field_bar k h p)
                        (laurent_const k) x /\
            curve_place_degree (k,modular_function_field_bar k h p)
                               (laurent_const k) x = 1 /\
            (!g. g IN group_carrier
                       (galois_group(subfield_generated k {},k) I)
                 ==> IMAGE (laurent_coeffmap (k,k) g) x = x) /\
            &0 < curve_ord (modular_function_field_bar k h p) x
                  (ring_sub (modular_function_field_bar k h p)
                    (modular_jq k)
                    (laurent_const k
                      (ring_div k
                        (ring_pow k
                          (ring_of_int k
                            (ec_c4(integer_ring,A1,A2,A3,A4,A6))) 3)
                        (ring_of_int k
                          (ec_disc(integer_ring,A1,A2,A3,A4,A6)))))) /\
            &0 < curve_ord (modular_function_field_bar k h p) x
                  (ring_sub (modular_function_field_bar k h p)
                    (laurent_qexpand k p (modular_jq k))
                    (laurent_const k
                      (ring_div k
                        (ring_pow k
                          (ec_c4(ec_velu_quotient
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                            (ec_summing_set
                              (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                              Q ((p - 1) DIV 2)))) 3)
                        (ec_disc(ec_velu_quotient
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                          (ec_summing_set
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                            Q ((p - 1) DIV 2)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `modular_function_field_bar (k:A ring) h p = x0_function_field k p`
   (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                 X0_FUNCTION_FIELD_FULL_EQ_PRIME];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`a1 = ring_of_int (k:A ring) A1`; `a2 = ring_of_int (k:A ring) A2`;
    `a3 = ring_of_int (k:A ring) A3`; `a4 = ring_of_int (k:A ring) A4`;
    `a6 = ring_of_int (k:A ring) A6`] THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ a2 IN ring_carrier k /\
    a3 IN ring_carrier k /\ a4 IN ring_carrier k /\ a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a1"; "a2"; "a3"; "a4"; "a6"] THEN
    REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc (k:A ring,a1,a2,a3,a4,a6) =
    ring_of_int k (ec_disc (integer_ring,A1,A2,A3,A4,A6)) /\
    ec_c4 (k:A ring,a1,a2,a3,a4,a6) =
    ring_of_int k (ec_c4 (integer_ring,A1,A2,A3,A4,A6))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a1"; "a2"; "a3"; "a4"; "a6"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC EC_DISC_MAP; MATCH_MP_TAC EC_C4_MAP] THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc (k:A ring,a1,a2,a3,a4,a6) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INT_DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k
     (ring_pow k
       (ring_of_int k (ec_c4 (integer_ring,A1,A2,A3,A4,A6))) 3)
     (ring_of_int k (ec_disc (integer_ring,A1,A2,A3,A4,A6))) =
    ec_jinv (k:A ring,a1,a2,a3,a4,a6)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[ec_jinv]; ALL_TAC] THEN
  SUBGOAL_THEN `p MOD 2 = 1` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_MOD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p - 1) DIV 2 = p DIV 2` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN
    MP_TAC(SPECL [`p:num`; `2`] DIVISION) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `H = group_carrier
         (subgroup_generated (ec_group (k:A ring,a1,a2,a3,a4,a6))
                             {Q:(A#A)option})` THEN
  SUBGOAL_THEN
   `(H:(A#A)option->bool) subgroup_of ec_group (k:A ring,a1,a2,a3,a4,a6) /\
    cyclic_group (subgroup_generated (ec_group (k,a1,a2,a3,a4,a6)) H) /\
    H HAS_SIZE p`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED;
                SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED;
                CYCLIC_GROUP_GENERATED; HAS_SIZE] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_CYCLIC_SUBGROUP_ORDER];
      DISCH_TAC THEN ASM_SIMP_TAC[CARD_CYCLIC_SUBGROUP_ORDER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k
     (ring_pow k
       (ec_c4 (ec_velu_quotient (k:A ring,a1,a2,a3,a4,a6)
                (ec_summing_set (k,a1,a2,a3,a4,a6) Q (p DIV 2)))) 3)
     (ec_disc (ec_velu_quotient (k,a1,a2,a3,a4,a6)
                (ec_summing_set (k,a1,a2,a3,a4,a6) Q (p DIV 2)))) =
    ec_jinv (ec_velu (k,a1,a2,a3,a4,a6) H)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `Q:(A#A)option`;
      `p DIV 2`] EC_VELU_QUOTIENT_SUMMING_SET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `p MOD 2 = 1` THEN
      MP_TAC(SPECL [`p:num`; `2`] DIVISION) THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[ec_velu; ec_jinv];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ps:(((1->num)->A)#((1->num)->A)->bool)->B)
     (laurent_qexpand k p (modular_jq k)) =
    ec_jinv (ec_velu (ec_ofj l t) D)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[DIVIDES_REFL; SUBSET_REFL;
                 MODULAR_JQN_IN_X0_FUNCTION_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    X0_FUNCTION_FIELD_DEGREE_PSI_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (galois_group (subfield_generated (k:A ring) {},k) I)
         ==> ring_automorphism k sg /\
             ring_automorphism (x0_function_field k p)
                               (laurent_coeffmap (k,k) sg) /\
             sg a1 = a1 /\ sg a2 = a2 /\ sg a3 = a3 /\ sg a4 = a4 /\
             sg a6 = a6 /\
             IMAGE (ec_map sg) (H:(A#A)option->bool) = H`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP GALOIS_GROUP_ELEMENT_PROPERTIES) THEN
    SUBGOAL_THEN
     `(sg:A->A) a1 = a1 /\ sg a2 = a2 /\ sg a3 = a3 /\ sg a4 = a4 /\
      sg a6 = a6`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a1"; "a2"; "a3"; "a4"; "a6"] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism (k:A ring,k) (sg:A->A)`)];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `sg:A->A`]
        LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM) THEN
      ASM_REWRITE_TAC[GSYM modular_function_field_bar];
      MP_TAC(ISPECL
       [`k:A ring`; `k:A ring`; `sg:A->A`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
        `a6:A`] EC_MAP_GROUP_HOMOMORPHISM_ALL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXPAND_TAC "H" THEN
      MP_TAC(ISPECL
       [`ec_group (k:A ring,a1,a2,a3,a4,a6)`;
        `ec_group (k:A ring,a1,a2,a3,a4,a6)`; `ec_map (sg:A->A)`;
        `Q:(A#A)option`] CYCLIC_SUBGROUP_HOMOMORPHIC_IMAGE_GENERATED) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `hl:A->B`; `t:B`; `p:num`;
    `ps:(((1->num)->A)#((1->num)->A)->bool)->B`; `D:(B#B)option->bool`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `H:(A#A)option->bool`;
    `group_carrier (galois_group (subfield_generated (k:A ring) {},k) I)`]
   X0_MODEL_PLACE_OF_FIXED_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(((1->num)->A)#((1->num)->A)->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED]);;

(* ------------------------------------------------------------------------- *)
(* THE MODULI POINT: for a Weierstrass curve W over the integers with        *)
(* discriminant not 0 and a point Q of W of odd prime order p over an        *)
(* algebraically closed field k of characteristic 0, fixed by the            *)
(* automorphisms of k over its prime field, there is a place of degree 1 of  *)
(* the function field of X_0(p) over k, mapped onto itself by these          *)
(* automorphisms, at which j has the value j(W) and j(q^p) the value of the  *)
(* invariant of Velu's quotient of W by the multiples of Q. (The statement   *)
(* carries two more antecedents, that k is Galois over its prime field and   *)
(* that W is multiplicative at 2: the proof does not use them.)              *)
(* ------------------------------------------------------------------------- *)

let X0_MODULI_POINT_OF_RATIONAL_PRIME_ORDER_POINT = prove
 (`!(k:A ring) (h:real->A) A1 A2 A3 A4 A6 p Q.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ ~(p = 2) /\
    ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
    (&2:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
    ~((&2:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
    Q IN group_carrier
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)) /\
    (!g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
         ==> ec_map g Q = Q) /\
    group_element_order
     (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)) Q = p
    ==> ?x. curve_place (k,modular_function_field_bar k h p)
                        (laurent_const k) x /\
            curve_place_degree (k,modular_function_field_bar k h p)
                               (laurent_const k) x = 1 /\
            (!g. g IN group_carrier
                       (galois_group(subfield_generated k {},k) I)
                 ==> IMAGE (laurent_coeffmap (k,k) g) x = x) /\
            &0 < curve_ord (modular_function_field_bar k h p) x
                  (ring_sub (modular_function_field_bar k h p)
                    (modular_jq k)
                    (laurent_const k
                      (ring_div k
                        (ring_pow k
                          (ring_of_int k
                            (ec_c4(integer_ring,A1,A2,A3,A4,A6))) 3)
                        (ring_of_int k
                          (ec_disc(integer_ring,A1,A2,A3,A4,A6)))))) /\
            &0 < curve_ord (modular_function_field_bar k h p) x
                  (ring_sub (modular_function_field_bar k h p)
                    (laurent_qexpand k p (modular_jq k))
                    (laurent_const k
                      (ring_div k
                        (ring_pow k
                          (ec_c4(ec_velu_quotient
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                            (ec_summing_set
                              (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                              Q ((p - 1) DIV 2)))) 3)
                        (ec_disc(ec_velu_quotient
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6)
                          (ec_summing_set
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                            Q ((p - 1) DIV 2)))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MATCH_MP_TAC(INST_TYPE
   [`:(((1->num)->A)#((1->num)->A)->bool)#num`,`:B`]
   X0_MODULI_POINT_IN_MODEL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_TORSION_MODEL THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]);;

the_interface := mg_x0moduli_point_end_saved_interface;;
type_invention_error := mg_x0moduli_point_end_saved_tie;;
