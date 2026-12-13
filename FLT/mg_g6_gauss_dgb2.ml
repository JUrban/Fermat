(* ========================================================================= *)
(* The diamond automorphisms of the field of gamma1 M over a field k:        *)
(* multiplicativity, the fields of lower level, and the order at a prime q   *)
(* that divides M exactly once.                                              *)
(*                                                                           *)
(* The diamond automorphisms multiply (DIAMOND_AUT_BAR_MUL: the statement    *)
(* for the groups gammaH at the trivial subgroup, which is the group         *)
(* gamma1 M). The diamond of a d that is 1 modulo a divisor N of M fixes     *)
(* the field of gamma1 N over k (DIAMOND_AUT_BAR_FIXES_LEVEL: that field     *)
(* lies in the field of gamma1 N INTER gamma0 M); at N = M the diamond is    *)
(* the identity on its field. For a prime q that divides M exactly once and  *)
(* a c prime to M that is 1 modulo M DIV q, the power c^(q-1) is 1 modulo M  *)
(* (NORM_FREE_REPS_POW_CONG), so the (q-1)-th iterate of the diamond of c    *)
(* is the identity on the field (DIAMOND_AUT_BAR_ITER_PRIME).                *)
(*                                                                           *)
(* The file needs FLT/mg_ig_fd_diam.ml, FLT/mg_ops_diamond.ml and            *)
(* FLT/mg_ops_exchange.ml. The texts are read under prioritize_num           *)
(* with type_invention_error on; the interface is restored at the end.       *)
(* ========================================================================= *)

let mg_g6_gauss_dgb2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_fd_diam.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_ops_diamond.ml";;
type_invention_error := false;;
needs "FLT/mg_ops_exchange.ml";;
type_invention_error := mg_g6_gauss_dgb2_saved_tie;;

let mg_g6_gauss_dgb2_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* The diamond automorphisms multiply.                                       *)
let DIAMOND_AUT_BAR_MUL = prove
 (`!(k:B ring) (h:real->B) M d d'.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        coprime(d,M) /\ coprime(d',M)
        ==> diamond_aut_bar k h M (d * d') =
            diamond_aut_bar k h M d o diamond_aut_bar k h M d'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{n | &n IN {&1:int}} = {1}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. coprime(c,M)
        ==> diamond_aut_h_bar (k:B ring) h M {&1} c =
            diamond_aut_bar k h M c`
  (LABEL_TAC "tr") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_AUT_H_BAR_TRIVIAL THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `diamond_aut_bar (k:B ring) h M c` THEN
    REWRITE_TAC[DIAMOND_AUT_BAR_IN_GALOIS_GROUP; is_base_change_aut_of] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `c:num`]
      DIAMOND_AUT_BAR_QEXP_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[x1_function_field; x1_function_field_c] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `{&1:int}`; `d:num`; `d':num`]
   DIAMOND_AUT_H_BAR_MUL) THEN
  ASM_SIMP_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; COPRIME_LMUL]);;

(* The diamond of a d that is 1 modulo a divisor N of M fixes the field of   *)
(* gamma1 N.                                                                 *)
let DIAMOND_AUT_BAR_FIXES_LEVEL = prove
 (`!(k:B ring) (h:real->B) M N d y.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        N divides M /\ coprime(d,M) /\ (d == 1) (mod N) /\
        y IN ring_carrier (x1_function_field_bar k h N)
        ==> diamond_aut_bar k h M d y = y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_AUT_BAR_FIXES_X1X0_FIELD THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(y:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier (x1_function_field_bar k h N)` THEN
  SPEC_TAC(`y:((1->num)->B)#((1->num)->B)->bool`,
           `y:((1->num)->B)#((1->num)->B)->bool`) THEN
  REWRITE_TAC[GSYM SUBSET] THEN
  REWRITE_TAC[x1_function_field_bar; laurent_base_change; x1_function_field;
              x1_function_field_c; x1x0_function_field_c] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN
  MATCH_MP_TAC(SET_RULE
   `(t:A->bool) SUBSET t' ==> (s UNION t) SUBSET (s UNION t')`) THEN
  MATCH_MP_TAC IMAGE_SUBSET THEN
  MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET]);;

(* For a prime q that divides M exactly once: a c prime to M that is 1       *)
(* modulo M DIV q has c^(q-1) = 1 modulo M.                                  *)
let NORM_FREE_REPS_POW_CONG = prove
 (`!M q c. prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
           coprime(c,M) /\ (c == 1) (mod (M DIV q))
           ==> (c EXP (q - 1) == 1) (mod M)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `N = M DIV q` THEN
  SUBGOAL_THEN `N * q = (M:num)` (SUBST_ALL_TAC o SYM) THENL
   [EXPAND_TAC "N" THEN ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
  MATCH_MP_TAC CONG_CHINESE THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(q EXP 2 divides N * q)` THEN
    REWRITE_TAC[EXP_2] THEN UNDISCH_TAC `(q:num) divides N` THEN
    CONV_TAC NUMBER_RULE;
    MATCH_MP_TAC CONG_EXP_1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FERMAT_LITTLE_PRIME THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `coprime(c:num,N * q)` THEN CONV_TAC NUMBER_RULE]);;

(* The (q-1)-th iterate of such a diamond is the identity on the field.      *)
let DIAMOND_AUT_BAR_ITER_PRIME = prove
 (`!(k:B ring) (h:real->B) M q c y.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
        coprime(c,M) /\ (c == 1) (mod (M DIV q)) /\
        y IN ring_carrier (x1_function_field_bar k h M)
        ==> ITER (q - 1) (diamond_aut_bar k h M c) y = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n x. ITER (SUC n) (diamond_aut_bar (k:B ring) h M c) x =
          diamond_aut_bar k h M (c EXP (SUC n)) x`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ITER; EXP; MULT_CLAUSES]; ALL_TAC] THEN
    GEN_TAC THEN ONCE_REWRITE_TAC[ITER] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `c EXP (SUC (SUC n)) = c * c EXP (SUC n)` SUBST1_TAC THENL
     [REWRITE_TAC[EXP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `M:num`; `c:num`; `c EXP (SUC n)`]
     DIAMOND_AUT_BAR_MUL) THEN
    ASM_REWRITE_TAC[COPRIME_LEXP] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `q - 1 = SUC (q - 2)` ASSUME_TAC THENL
   [MP_TAC(SPEC `q:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DIAMOND_AUT_BAR_FIXES_LEVEL THEN EXISTS_TAC `M:num` THEN
  ASM_REWRITE_TAC[DIVIDES_REFL; COPRIME_LEXP] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    concl th = `q - 1 = SUC (q - 2)`)) THEN
  MATCH_MP_TAC NORM_FREE_REPS_POW_CONG THEN ASM_REWRITE_TAC[]);;

the_interface := mg_g6_gauss_dgb2_saved_interface;;
type_invention_error := mg_g6_gauss_dgb2_saved_tie;;
