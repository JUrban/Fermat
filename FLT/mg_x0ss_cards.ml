(* ========================================================================= *)
(* THE SUPERSINGULAR PLACES OF X_0(N) IN CHARACTERISTIC q: TWO STATEMENTS OF *)
(* THE MODEL OF X_0(N q), from the degree dedekind_psi N of the function     *)
(* field of level N over k(j) in characteristic q (the theorem               *)
(* RELFINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELDC_EQ_DEDEKIND_PSI of       *)
(* FLT/modcurve_relfinrankpsi.ml).                                           *)
(*                                                                           *)
(*  - X0_SS_PLACES_FROB_SQ_FIXED: for k algebraically closed of              *)
(*    characteristic q, q prime to N, the arithmetic Frobenius applied twice *)
(*    maps every supersingular place onto itself. It is                      *)
(*    X0_SS_PLACES_FROB_SQ_FIXED_OF_DEGREE of FLT/mg_x0ss_frobsq.ml          *)
(*    with the degree from that theorem.                                     *)
(*  - X0NQ_SS_VALUE_INTEGRALITY_LAW: for a prolongation tuple with the order *)
(*    law at the places fixed by Frobenius twice, the values of the node     *)
(*    integers at a supersingular place w, at the places of the field of     *)
(*    level N q with first reduction w, lie in the valuation ring. It is     *)
(*    X0NQ_NODE_INTEGER_VALUE_INTEGRAL of                                    *)
(*    FLT/mg_x0model_noderesidues.ml at the evaluation (the places of        *)
(*    the field of level N q have degree 1), its antecedent "Frobenius twice *)
(*    fixes w" by the first statement.                                       *)
(*                                                                           *)
(* Numeral priorities: int, real, num from the bottom, pinned after the      *)
(* needs lines; the interface is restored at the end.                        *)
(* ========================================================================= *)

let mg_x0ss_cards_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0ss_frobsq.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_noderesidues.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
type_invention_error := false;;
(* The last two needs lines: the first of them and the priorities in front   *)
(* of each make the files that the second reads be read under orders of      *)
(* the numeral priorities under which they have been read before.            *)
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_relfinrankpsi.ml";;
type_invention_error := false;;

let mg_x0ss_cards_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Frobenius twice fixes the supersingular places.                           *)
(* ------------------------------------------------------------------------- *)

let X0_SS_PLACES_FROB_SQ_FIXED = prove
 (`!(k:A ring) q N w.
   field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\ ~(q divides N) /\
   algebraically_closed_field k /\ w IN ss_places q N k
   ==> IMAGE (FST(arith_frob_c k q N)) (IMAGE (FST(arith_frob_c k q N)) w)
       = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC X0_SS_PLACES_FROB_SQ_FIXED_OF_DEGREE THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[X0_FUNCTION_FIELD_ONE] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier k) UNION {modular_jq (k:A ring)} =
    modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `N:num`; `q:num`]
    RELFINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELDC_EQ_DEDEKIND_PSI) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The values of the node integers at a supersingular place are integral.    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_VALUE_INTEGRALITY_LAW = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 w.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\ field kr
       /\ ring_homomorphism(subring_generated k0 v,kr) res /\ IMAGE res v =
       ring_carrier kr /\ (!a. a IN v ==> (res a = ring_0 kr <=> a = ring_0
       k0 \/ ~(ring_inv k0 a IN v))) /\ prolongation_tuple k k0 hq q N v
       red (kr,res) (redbar,iota,(w1,r1),(w2,r2)) /\
       algebraically_closed_field k /\ ~(q divides N) /\
       prolong_tuple_order_law_fixed k k0 hq q N sp kr
       (redbar,iota,(w1,r1),(w2,r2)) /\ w IN ss_places q N k
   ==> prolong_tuple_value_integrality_law k0 hq q N v sp w1 w2 w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_VALUE_INTEGRALITY_LAW] THEN
  MAP_EVERY X_GEN_TAC
   [`f:((1->num)->B)#((1->num)->B)->bool`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,(k0:B ring)) (hq:real->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension(rational_field,(k0:B ring))
                  (hq:real->B)` THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `q:num`; `N:num`;
    `w:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   X0_SS_PLACES_FROB_SQ_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `(w:(((1->num)->A)#((1->num)->A)->bool)->bool) IN ss_places q N k` THEN
  REWRITE_TAC[SS_PLACES; IS_SUPERSINGULAR_PLACE; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN W`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:((1->num)->B)#((1->num)->B)->bool) IN
      prolong_tuple_node_integers k0 hq q N
       (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
           ((((1->num)->A)#((1->num)->A)->bool)->bool)) w1 w2 w` THEN
    REWRITE_TAC[PROLONG_TUPLE_NODE_INTEGERS; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o
      SPEC `W:(((1->num)->B)#((1->num)->B)->bool)->bool` o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier (modular_function_field_bar k0 hq (N * q))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W` THEN
    DISCH_THEN(MP_TAC o el 3 o CONJUNCTS o MATCH_MP CURVE_PLACE_IMP) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `f:((1->num)->B)#((1->num)->B)->bool`] CURVE_HAS_VALUE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC
   `curve_eval (k0:B ring,modular_function_field_bar k0 hq (N * q))
               (laurent_const k0) W f`
   (GEN `b:B` (SPEC_ALL X0NQ_NODE_INTEGER_VALUE_INTEGRAL))) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

the_interface := mg_x0ss_cards_saved_interface;;
type_invention_error := mg_x0ss_cards_saved_tie;;
