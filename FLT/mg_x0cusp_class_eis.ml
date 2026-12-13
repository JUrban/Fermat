(* ========================================================================= *)
(* THE EISENSTEIN IDEAL KILLS THE CUSPIDAL CLASS OF X_0(p).                  *)
(*                                                                           *)
(* For a prime p and an algebraic closure k of the rationals, if the Hecke   *)
(* operators of J_0(p) commute, every element of the Eisenstein ideal of     *)
(* level p (the kernel of the evaluation of the Hecke algebra at the         *)
(* Eisenstein eigenvalues 1 + l for l other than p, and 1 for p) sends the   *)
(* class of (0) - (infinity) to zero                                         *)
(* (EISENSTEIN_IDEAL_SMUL_CUSPIDAL_CLASS_HECKE_MODULE_BAR).                  *)
(*                                                                           *)
(* How it goes. On the cuspidal divisor the correspondence at l is           *)
(* multiplication by 1 + l, and the one at p is the identity                 *)
(* (HECKE_DIV_BAR_CUSPIDAL_DIVISOR_PRIME, from the images of the two cusps   *)
(* in FLT/mg_x0cusp_class_fibre.ml); so the operator at every prime          *)
(* multiplies the class by its Eisenstein eigenvalue                         *)
(* (HECKE_OPERATOR_ALONG_CUSPIDAL_CLASS). In a module over the Hecke         *)
(* algebra an element that every generator multiplies by an integer is       *)
(* multiplied by the value of each element of the algebra at these integers  *)
(* (HECKE_ALG_EIGEN_SMUL), and the generators act as the operators           *)
(* (HECKE_MODULE_BAR_GEN).                                                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0cusp_class_eis_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0cusp_class_fibre.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/jzerocusp.ml";;

let mg_x0cusp_class_eis_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* In a module over the Hecke algebra, an element that each generator        *)
(* multiplies by an integer a q is multiplied by t evaluated at a, for       *)
(* every t.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALG_EIGEN_SMUL = prove
 (`!G (e:((num->num)->int)->B->B) (a:num->int) x t.
    module hecke_alg (G,e) /\ x IN group_carrier G /\
    (!q. prime q ==> e (hecke_gen q) x = group_zpow G x (a q)) /\
    t IN ring_carrier hecke_alg
    ==> e t x =
        group_zpow G x
         (poly_extend (integer_ring,integer_ring)
            (ring_of_int integer_ring) a t)`,
  let pc = REWRITE_RULE[INTEGER_RING_OF_INT; I_THM; GSYM hecke_alg]
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `{l:num | prime l}`]
             RING_HOMOMORPHISM_POLY_CONST))
  and m1 = ASSUME `module hecke_alg (G:B group,e:((num->num)->int)->B->B)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `ev = poly_extend (integer_ring,integer_ring)
           (ring_of_int integer_ring) (a:num->int)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (hecke_alg,integer_ring)
      (ev:((num->num)->int)->int)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN REWRITE_TAC[hecke_alg] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; IN_ELIM_THM;
             INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  UNDISCH_TAC `t IN ring_carrier hecke_alg` THEN
  SPEC_TAC(`t:(num->num)->int`,`t:(num->num)->int`) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg
        ==> t IN ring_carrier hecke_alg /\
            (e:((num->num)->int)->B->B) t x = group_zpow G x (ev t)`
   (fun th -> MESON_TAC[th]) THEN
  REWRITE_TAC[hecke_alg] THEN MATCH_MP_TAC POLY_RING_INDUCT THEN
  REWRITE_TAC[GSYM hecke_alg; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[pc; RING_OF_INT; MATCH_MP MODULE_OF_INT_SMUL m1] THEN
    AP_TERM_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    REWRITE_TAC[INTEGER_RING_OF_INT; I_THM];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[hecke_alg; POLY_VAR; IN_ELIM_THM];
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[hecke_gen] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN EXPAND_TAC "ev" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC POLY_EXTEND_VAR THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
                  IN_UNIV]];
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[RING_ADD; MATCH_MP MODULE_ADD_SMUL m1;
                   MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
    ASM_SIMP_TAC[INTEGER_RING; GROUP_ZPOW_ADD];
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[RING_MUL; MATCH_MP MODULE_MUL_SMUL m1;
                   MATCH_MP MODULE_SMUL_ZPOW m1;
                   MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    ASM_SIMP_TAC[INTEGER_RING; GROUP_ZPOW_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The generator of the Hecke algebra at a prime q acts on J_0(n) as the     *)
(* Hecke operator along q, when the operators commute (a local lemma of      *)
(* FLT/jzerohecke.ml, stated here as a theorem with its proof).              *)
(* ------------------------------------------------------------------------- *)

let HECKE_MODULE_BAR_GEN = prove
 (`!(k:A ring) (h:real->A) n q x.
      field k /\ hecke_operators_commute_bar k h n /\ prime q /\
      x IN group_carrier(jzero k h n)
      ==> hecke_module_bar k h n (hecke_gen q) x =
          hecke_operator_along k h n q x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(modular_function_field_bar (k:A ring) (h:real->A) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jzero (k:A ring) (h:real->A) n,
      \a c. group_zpow (jzero k h n) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    ASM_SIMP_TAC[jzero; ABELIAN_CURVE_PIC0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. module_homomorphism integer_ring
         ((jzero (k:A ring) (h:real->A) n,
           \a c. group_zpow (jzero k h n) c a),
          (jzero k h n,\a c. group_zpow (jzero k h n) c a))
         (hecke_operator_along k h n l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[hecke_operator_along] THEN
    COND_CASES_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[hecke_inputs_along]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) (h:real->A) n`;
      `modular_function_field_bar (k:A ring) (h:real->A) (n * l)`;
      `laurent_const (k:A ring)`; `hecke_beta_bar (k:A ring) n l`;
      `hecke_alpha_bar (k:A ring) n l`] CURVE_PIC0_CORRESPONDENCE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[jzero] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; hecke_pic0_bar; hecke_div_bar;
                modular_function_field_bar];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `jzero (k:A ring) (h:real->A) n`;
    `\a c. group_zpow (jzero (k:A ring) (h:real->A) n) c a`;
    `{l:num | prime l}`; `hecke_operator_along (k:A ring) (h:real->A) n`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[hecke_operators_commute_bar]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[hecke_module_bar; hecke_gen; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence at a prime l on the cuspidal divisor of X_0(p):  *)
(* the Eisenstein eigenvalue (1 + l for l other than p, and 1 for l = p)     *)
(* times the divisor.                                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_DIV_BAR_CUSPIDAL_DIVISOR_PRIME = prove
 (`!(k:A ring) (h:real->A) p l.
     algebraically_closed_field k /\ ring_homomorphism(rational_field,k) h /\
     prime p /\ prime l
     ==> hecke_div_bar k h p l (cuspidal_divisor k h p) =
         frag_cmul (eisenstein_system p l) (cuspidal_divisor k h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `l:num`]
    HECKE_BAR_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:num = p` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      HECKE_DIV_BAR_SELF_CUSP_ZERO) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      HECKE_DIV_BAR_SELF_CUSP_INFTY) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CUSPIDAL_DIVISOR; hecke_div_bar;
                GSYM modular_function_field_bar] THEN
    ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK_LINEAR;
                 CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[eisenstein_system; DIVIDES_REFL] THEN
    CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l divides p) /\ ~(p:num = l)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `l:num`;
    `cusp_zero_bar (k:A ring) h p`] HECKE_DIV_BAR_CUSP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `l:num`;
    `cusp_infty_bar (k:A ring) h p`] HECKE_DIV_BAR_CUSP) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CUSPIDAL_DIVISOR; hecke_div_bar;
              GSYM modular_function_field_bar] THEN
  ASM_SIMP_TAC[CURVE_DIVISOR_PULLBACK_LINEAR;
               CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[eisenstein_system; GSYM INT_OF_NUM_ADD] THEN
  CONV_TAC FRAG_MODULE);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator along a prime q multiplies the cuspidal class of       *)
(* X_0(p) by the Eisenstein eigenvalue.                                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_ALONG_CUSPIDAL_CLASS = prove
 (`!(k:A ring) (h:real->A) p q.
     algebraically_closed_field k /\ ring_homomorphism(rational_field,k) h /\
     prime p /\ prime q
     ==> hecke_operator_along k h p q (cuspidal_class k h p) =
         group_zpow (jzero k h p) (cuspidal_class k h p)
                    (eisenstein_system p q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[hecke_operator_along; HECKE_INPUTS_ALONG_OF_PRIME] THEN
  REWRITE_TAC[CUSPIDAL_CLASS] THEN
  MATCH_MP_TAC HECKE_PIC0_BAR_EIGEN_CLASS THEN
  ASM_SIMP_TAC[HECKE_INPUTS_ALONG_OF_PRIME; CUSPIDAL_DIVISOR_DEGREE_ZERO;
               HECKE_DIV_BAR_CUSPIDAL_DIVISOR_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein ideal kills the cuspidal class.                            *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_IDEAL_SMUL_CUSPIDAL_CLASS_HECKE_MODULE_BAR = prove
 (`!(k:A ring) (h:real->A) p t.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p /\
    hecke_operators_commute_bar k h p /\
    t IN eisenstein_ideal p
    ==> hecke_module_bar k h p t (cuspidal_class k h p) =
        group_id (jzero k h p)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[eisenstein_ideal; eigen_ideal; ring_kernel; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cuspidal_class k h p IN group_carrier (jzero (k:A ring) h p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      CUSPIDAL_DIVISOR_DEGREE_ZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[field_extension]) THEN
    ASM_SIMP_TAC[CUSPIDAL_CLASS; jzero; CURVE_PIC0; IN_ELIM_THM] THEN
    EXISTS_TAC `cuspidal_divisor (k:A ring) h p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) h p`; `hecke_module_bar (k:A ring) h p`;
    `eisenstein_system p`; `cuspidal_class (k:A ring) h p`;
    `t:(num->num)->int`] HECKE_ALG_EIGEN_SMUL) THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_BAR; HECKE_MODULE_BAR_GEN;
               HECKE_OPERATOR_ALONG_CUSPIDAL_CLASS] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGER_RING; GROUP_ZPOW_0]);;

the_interface := mg_x0cusp_class_eis_saved_interface;;
type_invention_error := mg_x0cusp_class_eis_saved_tie;;
