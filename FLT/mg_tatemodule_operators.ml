(* ========================================================================= *)
(* The operators of a module structure on the rational Tate module.          *)
(*                                                                           *)
(* Let G be an abelian group with a module structure e of a ring r, and p a  *)
(* prime. The operators e t act on the rational Tate module of G             *)
(* componentwise, by endomorphisms over Q_p that commute with one another    *)
(* (RATIONAL_TATE_MODULE_OPERATORS). If the rational Tate module is finitely *)
(* generated over Q_p, the algebra that these operators generate on it is    *)
(* finite over Q_p (RATIONAL_TATE_MODULE_OPERATOR_ALGEBRA_FINITE, from       *)
(* QHL_OP_SUBALGEBRA_FINITE: the algebra embeds into a finite power of the   *)
(* module by its values on a finite spanning set). For r the integer         *)
(* polynomial ring on the generators of a Hecke algebra this is the rational *)
(* Hecke algebra of G.                                                       *)
(*                                                                           *)
(* No modular curve occurs. No new definitions. Numeral priority: num,       *)
(* pinned after the needs; the interface is restored at the end.             *)
(* ========================================================================= *)

let mg_tatemodule_operators_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/iharacorner.ml";;
type_invention_error := false;;
needs "FLT/heckedatamlprod.ml";;

let mg_tatemodule_operators_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The operators of a module structure e of a ring r on an abelian group G   *)
(* act on the rational Tate module of G componentwise, by commuting          *)
(* endomorphisms over Q_p.                                                   *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_OPERATORS = prove
 (`!(G:A group) p (r:X ring) (e:X->A->A).
        prime p /\ module r (G,e)
        ==> (!t. t IN ring_carrier r
                 ==> module_homomorphism (padic_number_field p)
                      (rational_tate_module G p,rational_tate_module G p)
                      (\y n. e t (y n))) /\
            (!t t' y. t IN ring_carrier r /\ t' IN ring_carrier r /\
                      y IN group_carrier(FST(rational_tate_module G p))
                      ==> (\n. e t (e t' (y n))) = (\n. e t' (e t (y n))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC RATIONAL_TATE_MODULE_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_MUL th]);
    MAP_EVERY X_GEN_TAC [`t:X`; `t':X`; `y:num->A`] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:num->A) n IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If the rational Tate module of G is finitely generated over Q_p, the      *)
(* algebra that the operators of r generate on it is finite over Q_p.        *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_OPERATOR_ALGEBRA_FINITE = prove
 (`!(G:A group) p (r:X ring) (e:X->A->A).
        prime p /\ module r (G,e) /\
        finitely_generated_module (padic_number_field p)
         (rational_tate_module G p)
        ==> finite_algebra
             (padic_number_field p,
              cohcarrier_heckedata_op_subalgebra (padic_number_field p)
               (rational_tate_module G p) (ring_carrier r)
               (\t y n. e t (y n)))
             (\c. RESTRICTION
                   (group_carrier(FST(rational_tate_module G p)))
                   (SND(rational_tate_module G p) c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `r:X ring`; `e:X->A->A`]
    RATIONAL_TATE_MODULE_OPERATORS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `FST(rational_tate_module (G:A group) p)`;
    `SND(rational_tate_module (G:A group) p)`; `ring_carrier(r:X ring)`;
    `\(t:X) (y:num->A) (n:num). (e:X->A->A) t (y n)`]
   QHL_OP_SUBALGEBRA_FINITE) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_IMP_NOETHERIAN_RING THEN
    MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_SIMP_TAC[field_of_fractions];
    MATCH_MP_TAC MODULE_RATIONAL_TATE_MODULE THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_tatemodule_operators_saved_interface;;
type_invention_error := mg_tatemodule_operators_saved_tie;;
