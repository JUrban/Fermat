(* ========================================================================= *)
(* The Jacobian J0 of the full modular curve and its Hecke module            *)
(*                                                                           *)
(* For a field k with a ring homomorphism h from the rationals, F n =        *)
(* modular_function_field_bar k h n is the base change of the full modular   *)
(* function field of level n, and jzero k h n is the degree-zero Picard      *)
(* group of F n over k. The Hecke operator along a prime l is the Hecke      *)
(* correspondence hecke_pic0_bar of modcurve_heckediv.ml when its inputs     *)
(* hold and the zero map otherwise; when these operators commute, hecke_alg  *)
(* acts on jzero k h n by evaluation at the operators in the bicommutant of  *)
(* the family (heckedata.ml), and the Galois action of a ring automorphism   *)
(* sg of k, the image under frag_extend (frag_of o IMAGE (laurent_coeffmap   *)
(* (k,k) sg)), commutes with the Hecke action.                               *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_heckediv.ml";;
needs "FLT/modcurve_coeffaut.ml";;
needs "FLT/curvegalois.ml";;
needs "FLT/modcurve_eigenideal.ml";;
needs "FLT/heckedata.ml";;


(* ------------------------------------------------------------------------- *)
(* modular_function_field_bar: the base change to k along h of the full      *)
(* modular function field of level n.                                        *)
(* ------------------------------------------------------------------------- *)

let modular_function_field_bar = new_definition
 `modular_function_field_bar (k:B ring) (h:real->B) (n:num) =
        laurent_base_change (rational_field,k) h
         (x0_function_field_full rational_field n)`;;

(* ------------------------------------------------------------------------- *)
(* jzero: the degree-zero Picard group of modular_function_field_bar k h n   *)
(* over k (places over k via laurent_const k).                               *)
(* ------------------------------------------------------------------------- *)

let jzero = new_definition
 `jzero (k:B ring) (h:real->B) (n:num) =
        curve_pic0 (k,modular_function_field_bar k h n) (laurent_const k)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_inputs_along: the inputs of the Hecke correspondence at level n     *)
(* along l, as in HECKE_PIC0_BAR_SMUL: F n is a field extension of k, the    *)
(* degeneracy maps hecke_beta_bar and hecke_alpha_bar from F n to F (n * l)  *)
(* are finite and algebraic, the fundamental identity along hecke_beta_bar   *)
(* and the pushforward of principal divisors along hecke_alpha_bar.          *)
(* ------------------------------------------------------------------------- *)

let hecke_inputs_along = new_definition
 `hecke_inputs_along (k:B ring) (h:real->B) (n:num) (l:num) <=>
        field_extension (k,modular_function_field_bar k h n)
                        (laurent_const k) /\
        finite_extension
         (modular_function_field_bar k h n,
          modular_function_field_bar k h (n * l))
         (hecke_beta_bar k n l) /\
        algebraic_extension
         (modular_function_field_bar k h n,
          modular_function_field_bar k h (n * l))
         (hecke_alpha_bar k n l) /\
        ring_homomorphism(rational_field,k) h /\ ~(l = 0) /\
        (!v. curve_place (k,modular_function_field_bar k h n)
                         (laurent_const k) v
             ==> nsum
                  {w | curve_place (k,modular_function_field_bar k h (n * l))
                        (hecke_beta_bar k n l o laurent_const k) w /\
                       !x. x IN ring_carrier(modular_function_field_bar k h n)
                           ==> (hecke_beta_bar k n l x IN w <=> x IN v)}
                  (\w. ramification_index
                        (subring_generated
                          (modular_function_field_bar k h n) v,
                         subring_generated
                          (modular_function_field_bar k h (n * l)) w)
                        (hecke_beta_bar k n l)
                        {y | y IN w /\
                             (y = ring_0
                                   (modular_function_field_bar k h (n * l)) \/
                              ~(ring_inv
                                 (modular_function_field_bar k h (n * l)) y IN
                                w))} *
                       curve_place_degree
                        (k,modular_function_field_bar k h (n * l))
                        (hecke_beta_bar k n l o laurent_const k) w) =
                 extension_degree
                  (modular_function_field_bar k h n,
                   modular_function_field_bar k h (n * l))
                  (hecke_beta_bar k n l) *
                 curve_place_degree (k,modular_function_field_bar k h n)
                  (laurent_const k) v) /\
        (!d. d IN curve_principal_divisors
                   (k,modular_function_field_bar k h (n * l))
                   (hecke_alpha_bar k n l o laurent_const k)
             ==> curve_divisor_pushforward
                  (modular_function_field_bar k h n,
                   modular_function_field_bar k h (n * l))
                  (hecke_alpha_bar k n l) d IN
                 curve_principal_divisors (k,modular_function_field_bar k h n)
                  (laurent_const k))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_operator_along: hecke_pic0_bar k h n l when the inputs hold, else   *)
(* the zero map of jzero k h n.                                              *)
(* ------------------------------------------------------------------------- *)

let hecke_operator_along = new_definition
 `hecke_operator_along (k:B ring) (h:real->B) (n:num) (l:num) =
        if hecke_inputs_along k h n l then hecke_pic0_bar k h n l
        else (\c. group_id(jzero k h n))`;;

(* ------------------------------------------------------------------------- *)
(* hecke_operators_commute_bar: the Hecke operators along primes commute on  *)
(* jzero k h n.                                                              *)
(* ------------------------------------------------------------------------- *)

let hecke_operators_commute_bar = new_definition
 `hecke_operators_commute_bar (k:B ring) (h:real->B) (n:num) <=>
        !l l' c. prime l /\ prime l' /\ c IN group_carrier(jzero k h n)
                 ==> hecke_operator_along k h n l
                      (hecke_operator_along k h n l' c) =
                     hecke_operator_along k h n l'
                      (hecke_operator_along k h n l c)`;;

(* ------------------------------------------------------------------------- *)
(* hecke_module_bar: if the operators commute, hecke_alg acts on jzero k h n *)
(* through cohcarrier_heckedata_op_alg_hom (evaluation at the operators in   *)
(* the bicommutant of the family, heckedata.ml); otherwise through the zero  *)
(* family (constants act as integer multiples, the generators as 0).         *)
(* ------------------------------------------------------------------------- *)

let hecke_module_bar = new_definition
 `hecke_module_bar (k:B ring) (h:real->B) (n:num) =
        if hecke_operators_commute_bar k h n
        then cohcarrier_heckedata_op_alg_hom integer_ring
              (jzero k h n,\a c. group_zpow (jzero k h n) c a) {l | prime l}
              (hecke_operator_along k h n)
        else cohcarrier_heckedata_op_alg_hom integer_ring
              (jzero k h n,\a c. group_zpow (jzero k h n) c a) {l | prime l}
              (\l c. group_id(jzero k h n))`;;

(* ------------------------------------------------------------------------- *)
(* MODULE_HECKE_MODULE_BAR: jzero k h n is a hecke_alg-module under          *)
(* hecke_module_bar for every field k, from                                  *)
(* MODULE_COHCARRIER_HECKEDATA_MODULE: the operators are group homomorphisms *)
(* by CURVE_PIC0_CORRESPONDENCE when their inputs hold.                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_HECKE_MODULE_BAR = prove
 (`!(k:B ring) (h:real->B) n.
        field k ==> module hecke_alg (jzero k h n,hecke_module_bar k h n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(modular_function_field_bar (k:B ring) (h:real->B) n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jzero (k:B ring) (h:real->B) n,
      \a c. group_zpow (jzero k h n) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    ASM_SIMP_TAC[jzero; ABELIAN_CURVE_PIC0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. hecke_inputs_along (k:B ring) (h:real->B) n l
        ==> group_homomorphism (jzero k h n,jzero k h n)
                               (hecke_pic0_bar k h n l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN REWRITE_TAC[hecke_inputs_along] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `modular_function_field_bar (k:B ring) (h:real->B) n`;
      `modular_function_field_bar (k:B ring) (h:real->B) (n * l)`;
      `laurent_const (k:B ring)`; `hecke_beta_bar (k:B ring) n l`;
      `hecke_alpha_bar (k:B ring) n l`] CURVE_PIC0_CORRESPONDENCE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
      ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[jzero] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; hecke_pic0_bar; hecke_div_bar;
                modular_function_field_bar];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. group_homomorphism (jzero (k:B ring) (h:real->B) n,jzero k h n) f
        ==> module_homomorphism integer_ring
             ((jzero k h n,\a c. group_zpow (jzero k h n) c a),
              (jzero k h n,\a c. group_zpow (jzero k h n) c a)) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_module_bar; hecke_alg] THEN COND_CASES_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[cohcarrier_heckedata_module]
   (ISPECL [`integer_ring`; `jzero (k:B ring) (h:real->B) n`;
            `\a c. group_zpow (jzero (k:B ring) (h:real->B) n) c a`;
            `{l:num | prime l}`] MODULE_COHCARRIER_HECKEDATA_MODULE)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_operators_commute_bar]) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[hecke_operator_along] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_HOMOMORPHISM_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR: if the Hecke        *)
(* operators commute, the action of every sg in galois_group                 *)
(* (rational_field,k) h on jzero k h n commutes with the Hecke action. Proof *)
(* by HECKE_ALG_SMUL_COMM_OF_FORALL_GEN: the action is a group homomorphism  *)
(* (CURVE_PIC0_IMAGE_HOMOMORPHISM) and commutes with each Hecke operator     *)
(* (HECKE_PIC0_BAR_SMUL, or the zero map). The two helpers are local lets:   *)
(* mfb_field (F n is a field extension of k) and hmb_gen (the generator      *)
(* hecke_gen q acts as the Hecke operator along q).                          *)
(* ------------------------------------------------------------------------- *)

let SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR =
  let mfb_field = prove
   (`!(k:B ring) (h:real->B) n.
        field k
        ==> field_extension (k,modular_function_field_bar k h n)
                            (laurent_const k)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_CONST) THEN
    REWRITE_TAC[field_extension; modular_function_field_bar;
                laurent_base_change] THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD] THEN
    REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism (k,laurent_field k) (laurent_const (k:B ring))` THEN
      REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `!c:B. c IN ring_carrier k
              ==> laurent_coeff k (&0:int) (laurent_const k c) = c`
       (fun th -> ASM_MESON_TAC[th]) THEN
      ASM_SIMP_TAC[]])
  and hmb_gen = prove
   (`!(k:B ring) (h:real->B) n q x.
        field k /\ hecke_operators_commute_bar k h n /\ prime q /\
        x IN group_carrier(jzero k h n)
        ==> hecke_module_bar k h n (hecke_gen q) x =
            hecke_operator_along k h n q x`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `field(modular_function_field_bar (k:B ring) (h:real->B) n)`
    ASSUME_TAC THENL
     [REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module integer_ring
       (jzero (k:B ring) (h:real->B) n,
        \a c. group_zpow (jzero k h n) c a)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
      ASM_SIMP_TAC[jzero; ABELIAN_CURVE_PIC0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!l. module_homomorphism integer_ring
           ((jzero (k:B ring) (h:real->B) n,
             \a c. group_zpow (jzero k h n) c a),
            (jzero k h n,\a c. group_zpow (jzero k h n) c a))
           (hecke_operator_along k h n l)`
    ASSUME_TAC THENL
     [X_GEN_TAC `l:num` THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
      ASM_REWRITE_TAC[hecke_operator_along] THEN
      COND_CASES_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[hecke_inputs_along]) THEN
      MP_TAC(ISPECL
       [`k:B ring`; `modular_function_field_bar (k:B ring) (h:real->B) n`;
        `modular_function_field_bar (k:B ring) (h:real->B) (n * l)`;
        `laurent_const (k:B ring)`; `hecke_beta_bar (k:B ring) n l`;
        `hecke_alpha_bar (k:B ring) n l`] CURVE_PIC0_CORRESPONDENCE) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
        ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
        DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
      REWRITE_TAC[jzero] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; hecke_pic0_bar; hecke_div_bar;
                  modular_function_field_bar];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`integer_ring`; `jzero (k:B ring) (h:real->B) n`;
      `\a c. group_zpow (jzero (k:B ring) (h:real->B) n) c a`;
      `{l:num | prime l}`; `hecke_operator_along (k:B ring) (h:real->B) n`]
     COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[hecke_operators_commute_bar]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[hecke_module_bar; hecke_gen; RESTRICTION]) in
  prove
  (`!(k:B ring) (h:real->B) n sg t c.
        field k /\ ring_homomorphism(rational_field,k) h /\
        hecke_operators_commute_bar k h n /\
        sg IN group_carrier(galois_group (rational_field,k) h) /\
        t IN ring_carrier hecke_alg /\ c IN group_carrier(jzero k h n)
        ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                  (hecke_module_bar k h n t c) =
            hecke_module_bar k h n t
             (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                    c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism (k:B ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `sg IN group_carrier(galois_group (rational_field,k) (h:real->B))` THEN
    SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k:B ring,k) sg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (jzero (k:B ring) (h:real->B) n,jzero k h n)
     (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
    EXISTS_TAC `sg:B->B` THEN ASM_SIMP_TAC[mfb_field] THEN CONJ_TAC THENL
     [REWRITE_TAC[modular_function_field_bar] THEN
      MATCH_MP_TAC LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`jzero (k:B ring) (h:real->B) n`;
    `hecke_module_bar (k:B ring) (h:real->B) n`;
    `jzero (k:B ring) (h:real->B) n`;
    `hecke_module_bar (k:B ring) (h:real->B) n`;
    `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))`;
    `t:(num->num)->int`;
    `c:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   HECKE_ALG_SMUL_COMM_OF_FORALL_GEN) THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_BAR] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`q:num`; `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[hmb_gen] THEN
  REWRITE_TAC[hecke_operator_along] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKE_PIC0_BAR_SMUL THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_inputs_along; jzero;
                              modular_function_field_bar]) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM]);;
