(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: two lemmas for the     *)
(* count of the infinity side over a cusp.                                   *)
(*                                                                           *)
(*  - ISUM_DISJOINT_PARTS_EQ_1: two disjoint parts a, z of an index set s    *)
(*    whose terms are at least 1; if the sum over s is 1 + n, the sum over z *)
(*    is at least n and a is not empty, then the sum over a is 1;            *)
(*  - X0NQ_INFTY_SIDE_T_ZERO_VALUE: at a place of the infinity side the      *)
(*    function t' = j / j(q^q)^q has a value in the maximal ideal of v.      *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_cusplaw3_lib_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_sides.ml";;
type_invention_error := true;;

let mg_x0model_cusplaw3_lib_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Two disjoint parts a, z of an index set s whose terms are at least 1: if  *)
(* the sum over s is 1 + n, the sum over z is at least n and a is not empty, *)
(* then the sum over a is 1. (The index set is finite: a sum that is not     *)
(* zero has finite support, and no term is 0.)                               *)
let ISUM_DISJOINT_PARTS_EQ_1 = prove
 (`!(s:K->bool) a z f n.
        a SUBSET s /\ z SUBSET s /\ DISJOINT a z /\
        (!x. x IN s ==> &1 <= f x) /\ ~(a = {}) /\ &0 <= n /\
        isum s f = &1 + n /\ n <= isum z f
        ==> isum a f = &1`,
  let fin = prove
   (`!(f:K->int) s.
        ~(isum s f = &0) ==> FINITE {x | x IN s /\ ~(f x = &0)}`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[isum; iterate; support; NEUTRAL_INT_ADD] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(s:K->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:K->int`; `s:K->bool`] fin) THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:K` THEN
    ASM_CASES_TAC `(x:K) IN s` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(a:K->bool) /\ FINITE(z:K->bool)` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:K->int`; `a:K->bool`; `z:K->bool`] ISUM_UNION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a UNION z:K->bool`; `s:K->bool`; `f:K->int`]
    ISUM_SUBSET_SIMPLE) THEN
  ASM_REWRITE_TAC[UNION_SUBSET; IN_DIFF] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:K` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:K` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `x0:K` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPECL [`f:K->int`; `a:K->bool`; `x0:K`] ISUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= isum (a DELETE (x0:K)) f /\ &1 <= f x0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_DELETE] THEN
      X_GEN_TAC `x:K` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&1 <= (f:K->int) x` MP_TAC THENL
       [ASM_MESON_TAC[SUBSET]; INT_ARITH_TAC];
      ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The value of t' on the infinity side.                                     *)
(* ------------------------------------------------------------------------- *)

(* At a place of the infinity side t' = j / j(q^q)^q is regular, its value   *)
(* lies in v and its reduction is 0: j has no value in v there, t has a      *)
(* value that reduces to 1, t j^q = j(q^q) and t' j(q^q)^q = j               *)
(* (CURVE_PLACE_SMALL_VALUE).                                                *)
let X0NQ_INFTY_SIDE_T_ZERO_VALUE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) W.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        prolong_tuple_is_infty_side k k0 hq N q v red W
        ==> prolong_tuple_t_zero k0 hq N q IN W /\
            curve_eval (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) W (prolong_tuple_t_zero k0 hq N q) IN v /\
            red(curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                  (laurent_const k0) W (prolong_tuple_t_zero k0 hq N q)) =
            ring_0 k`,
  let has s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s))
        (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension(rational_field,k0) (hq:real->B)` THEN
    REWRITE_TAC[algebraic_extension; field_extension; ring_monomorphism] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_RED_ZERO_IFF_NONUNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SIDE_FUNCTIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place_degree (k0:B ring,modular_function_field_bar k0 hq (N * q))
      (laurent_const k0) W = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      CURVE_OVER_MODULAR_FUNCTION_FIELD_BAR) THEN
    ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CURVE_OVER_IMP) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?mm. q * q = SUC mm /\ ~(mm = 0)`
  (X_CHOOSE_THEN `mm:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `q * q - 1` THEN
    MP_TAC(SPECL [`2`; `q:num`; `2`; `q:num`] LE_MULT2) THEN
    ASM_SIMP_TAC[PRIME_GE_2] THEN
    SPEC_TAC(`q * q`,`n:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC o
    REWRITE_RULE[PROLONG_TUPLE_IS_INFTY_SIDE; PROLONG_TUPLE_IS_CUSPIDAL] o
    check (has "prolong_tuple_is_infty_side")) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `v:B->bool`; `k:A ring`; `red:B->A`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq q`;
    `prolong_tuple_t_zero (k0:B ring) hq N q`;
    `prolong_tuple_t_infty (k0:B ring) hq N q`; `q:num`; `mm:num`]
   CURVE_PLACE_SMALL_VALUE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

the_interface := mg_x0model_cusplaw3_lib_saved_interface;;
type_invention_error := mg_x0model_cusplaw3_lib_saved_tie;;
