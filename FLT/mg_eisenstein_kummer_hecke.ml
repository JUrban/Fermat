(* ========================================================================= *)
(* J_0(N) AS A GALOIS MODULE OVER THE HECKE ALGEBRA, WITH NO ANTECEDENT ON   *)
(* THE HECKE OPERATORS.                                                      *)
(*                                                                           *)
(* Let k be a field with a homomorphism h of the rational field into it, and *)
(* jzero k h N the group of divisor classes of degree 0 of X_0(N) over k     *)
(* with the action hecke_module_bar k h N of hecke_alg. By its definition    *)
(* (FLT/jzerohecke.ml) that action is the evaluation at the Hecke            *)
(* operators when these commute with one another, and the evaluation at the  *)
(* family of zero maps otherwise. In both cases it commutes with the action  *)
(* of the automorphisms of k over the rational field:                        *)
(*  - HECKE_MODULE_BAR_GEN_OF_NOT_COMMUTE: when the operators do not         *)
(*    commute, every generator hecke_gen q, q prime, acts as the zero map;   *)
(*  - JZERO_HECKE_GALOIS_COMMUTE: the action of an automorphism commutes     *)
(*    with the action of every element of hecke_alg                          *)
(*    (SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR without its      *)
(*    antecedent on the operators: in the other case the automorphism is a   *)
(*    group homomorphism that commutes with the zero maps, and               *)
(*    HECKE_ALG_SMUL_COMM_OF_FORALL_GEN applies);                            *)
(*  - JZERO_GALOIS_GROUP_MODULE_GEN: J_0(N) is a module over hecke_alg on    *)
(*    which the automorphisms of k act by module homomorphisms               *)
(*    (JZERO_GALOIS_GROUP_MODULE of FLT/mg_rb_jzero.ml without its           *)
(*    antecedent on the operators);                                          *)
(*  - JZERO_GALOIS_HECKE_CLAUSES: the same, clause by clause.                *)
(* No new definitions. Numeral priority: num, pinned after the needs line;   *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_eisenstein_kummer_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_rb_jzero.ml";;

let mg_eisenstein_kummer_hecke_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* When the Hecke operators do not commute, the generators act as zero.      *)
(* ------------------------------------------------------------------------- *)

let HECKE_MODULE_BAR_GEN_OF_NOT_COMMUTE = prove
 (`!(k:A ring) (h:real->A) N q x.
        field k /\ ~hecke_operators_commute_bar k h N /\ prime q /\
        x IN group_carrier (jzero k h N)
        ==> hecke_module_bar k h N (hecke_gen q) x =
            group_id (jzero k h N)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module integer_ring
     (jzero (k:A ring) (h:real->A) N,
      \a c. group_zpow (jzero k h N) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    MP_TAC(ISPECL
     [`hecke_alg`; `jzero (k:A ring) (h:real->A) N`;
      `hecke_module_bar (k:A ring) (h:real->A) N`]
     MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_SIMP_TAC[MODULE_HECKE_MODULE_BAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `jzero (k:A ring) (h:real->A) N`;
    `\a c. group_zpow (jzero (k:A ring) (h:real->A) N) c a`;
    `{l:num | prime l}`;
    `\(l:num) (c:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool).
        group_id (jzero (k:A ring) (h:real->A) N)`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[FST; GROUP_HOMOMORPHISM_TRIVIAL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[hecke_module_bar; hecke_gen; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The action of an automorphism of k commutes with the Hecke action.        *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_GALOIS_COMMUTE = prove
 (`!(k:A ring) (h:real->A) N sg t c.
        field k /\ ring_homomorphism(rational_field,k) h /\
        sg IN group_carrier(galois_group (rational_field,k) h) /\
        t IN ring_carrier hecke_alg /\ c IN group_carrier(jzero k h N)
        ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                  (hecke_module_bar k h N t c) =
            hecke_module_bar k h N t
             (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                    c)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `hecke_operators_commute_bar (k:A ring) (h:real->A) N` THENL
   [MATCH_MP_TAC SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (jzero (k:A ring) (h:real->A) N,jzero k h N)
     (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`jzero (k:A ring) (h:real->A) N`;
    `hecke_module_bar (k:A ring) (h:real->A) N`;
    `jzero (k:A ring) (h:real->A) N`;
    `hecke_module_bar (k:A ring) (h:real->A) N`;
    `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:A ring,k) sg)))`;
    `t:(num->num)->int`;
    `c:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`]
   HECKE_ALG_SMUL_COMM_OF_FORALL_GEN) THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_BAR] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`q:num`; `x:((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[HECKE_MODULE_BAR_GEN_OF_NOT_COMMUTE]);;

(* ------------------------------------------------------------------------- *)
(* J_0(N) as a module over hecke_alg with the automorphisms of k acting by   *)
(* module homomorphisms.                                                     *)
(* ------------------------------------------------------------------------- *)

let JZERO_GALOIS_GROUP_MODULE_GEN = prove
 (`!(k:A ring) (h:real->A) N.
        field k /\ ring_homomorphism (rational_field,k) h
        ==> group_module hecke_alg
              (galois_group (subfield_generated k {},k) I)
              (jzero k h N,hecke_module_bar k h N) (mg_jzero_act k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_module; FST] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HECKE_MODULE_BAR THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`] JZERO_GALOIS_ACTION) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; mg_jzero_act];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    REWRITE_TAC[module_homomorphism; mg_jzero_act] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC JZERO_HECKE_GALOIS_COMMUTE THEN
      ASM_REWRITE_TAC[]]]);;

let JZERO_GALOIS_HECKE_CLAUSES = prove
 (`!(k:A ring) (h:real->A) N.
        field k /\ ring_homomorphism (rational_field,k) h
        ==> module hecke_alg (jzero k h N,hecke_module_bar k h N) /\
            (!g x. g IN group_carrier
                         (galois_group (subfield_generated k {},k) I) /\
                   x IN group_carrier (jzero k h N)
                   ==> mg_jzero_act k g x IN group_carrier (jzero k h N)) /\
            (!g x y. g IN group_carrier
                           (galois_group (subfield_generated k {},k) I) /\
                     x IN group_carrier (jzero k h N) /\
                     y IN group_carrier (jzero k h N)
                     ==> mg_jzero_act k g (group_mul (jzero k h N) x y) =
                         group_mul (jzero k h N)
                          (mg_jzero_act k g x) (mg_jzero_act k g y)) /\
            (!g x. g IN group_carrier
                         (galois_group (subfield_generated k {},k) I) /\
                   x IN group_carrier (jzero k h N)
                   ==> mg_jzero_act k g (group_inv (jzero k h N) x) =
                       group_inv (jzero k h N) (mg_jzero_act k g x)) /\
            (!g. g IN group_carrier
                       (galois_group (subfield_generated k {},k) I)
                 ==> mg_jzero_act k g (group_id (jzero k h N)) =
                     group_id (jzero k h N)) /\
            (!g. g IN group_carrier
                       (galois_group (subfield_generated k {},k) I)
                 ==> group_homomorphism (jzero k h N,jzero k h N)
                                        (mg_jzero_act k g)) /\
            (!g a x. g IN group_carrier
                           (galois_group (subfield_generated k {},k) I) /\
                     a IN ring_carrier hecke_alg /\
                     x IN group_carrier (jzero k h N)
                     ==> mg_jzero_act k g (hecke_module_bar k h N a x) =
                         hecke_module_bar k h N a (mg_jzero_act k g x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`]
    JZERO_GALOIS_GROUP_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

the_interface := mg_eisenstein_kummer_hecke_saved_interface;;
type_invention_error := mg_eisenstein_kummer_hecke_saved_tie;;
