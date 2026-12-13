(* ========================================================================= *)
(* THE EISENSTEIN PART OF J_0(p): THE RATIONAL CLASSES IN IT FORM A GROUP,   *)
(* AND AN ELEMENT OF THE HECKE ALGEBRA THAT PROJECTS THE TORSION ONTO IT.    *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, J = jzero k h p with the  *)
(* action hecke_module_bar k h p of hecke_alg and the action mg_jzero_act k  *)
(* of the automorphisms of k; for a prime s write t_s for the operator       *)
(* T_s - eisenstein_system p s; S0 is a set of primes and n a number         *)
(* (definitions: FLT/mg_eisenstein_part.ml). The file proves:                *)
(*  - JZERO_RATIONAL_CLASSES_SUBMODULE, JZERO_RATIONAL_POWERS_SUBMODULE: the *)
(*    rational classes, and the n-th powers of rational classes, are         *)
(*    submodules of J (the Hecke action commutes with the automorphisms);    *)
(*  - JZERO_EISENSTEIN_CLASSES_SUBMODULE, JZERO_EISENSTEIN_CLASSES_SUBGROUP: *)
(*    the rational classes that some number d of operators t_s, s outside    *)
(*    S0, always carry to an n-th power of a rational class form a           *)
(*    submodule, so a subgroup, of J (SUBMODULE_ITLIST_SMUL);                *)
(*  - JZERO_EISENSTEIN_PART_SUBMODULE, JZERO_EISENSTEIN_PART_GALOIS: the     *)
(*    Eisenstein part of J[n] is a submodule mapped to itself by the         *)
(*    automorphisms of k;                                                    *)
(*  - JZERO_EISENSTEIN_PROJECTOR: for n > 0 and every D there is an element  *)
(*    a of hecke_alg that maps J[n] into the Eisenstein part, is the         *)
(*    identity on the Eisenstein part, and with x / a x an n-th power of a   *)
(*    rational class for every class x that all products of D operators t_s  *)
(*    carry to such powers (MODULE_FINITE_SUBMODULE_FITTING_ITLIST on the    *)
(*    finite module J[n]);                                                   *)
(*  - a general lemma: SUBMODULE_GROUP_POW_EQ_ID (the elements of a module   *)
(*    killed by n form a submodule).                                         *)
(* No new definitions. Numeral priority: num, pinned after the needs lines;  *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_eisenstein_kummer_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_eisenstein_kummer_hecke.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_eisenstein_kummer_fitting.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_part.ml";;

let mg_eisenstein_kummer_base_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The elements killed by n.                                                 *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_GROUP_POW_EQ_ID = prove
 (`!r G (e:A->B->B) n.
        module r (G,e)
        ==> submodule r (G,e)
             {x | x IN group_carrier G /\ group_pow G x n = group_id G}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `ring_of_num r n:A`;
                 `{group_id G:B}`] SUBMODULE_SMUL_PREIMAGE) THEN
  ASM_SIMP_TAC[RING_OF_NUM; SUBMODULE_TRIVIAL; IN_SING] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL th]));;

(* ------------------------------------------------------------------------- *)
(* The setting, the operators t_s, and the general lemmas at J.              *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_SETTING = prove
 (`!(k:A ring) (h:real->A) p.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h
        ==> field k /\ algebraic_extension (rational_field,k) h /\
            module hecke_alg (jzero k h p,hecke_module_bar k h p) /\
            abelian_group (jzero k h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP));;

let JZERO_EISENSTEIN_OPERATOR = prove
 (`!p s. prime s
         ==> ring_sub hecke_alg (hecke_gen s)
               (ring_of_int hecke_alg (eisenstein_system p s)) IN
             ring_carrier hecke_alg`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB THEN
  REWRITE_TAC[RING_OF_INT] THEN
  ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM]);;

let mg_ekb_inst =
  let cs = `\s. ring_sub hecke_alg (hecke_gen s)
                  (ring_of_int hecke_alg (eisenstein_system p s))`
  and ps = `\s. prime s /\ ~(s IN (S0:num->bool))` in
  fun l th -> CONV_RULE(DEPTH_CONV BETA_CONV)
    (ISPECL ([`hecke_alg`; `jzero (k:A ring) (h:real->A) p`;
              `hecke_module_bar (k:A ring) (h:real->A) p`; cs; ps] @ l) th);;

(* ------------------------------------------------------------------------- *)
(* The rational classes and their n-th powers.                               *)
(* ------------------------------------------------------------------------- *)

let JZERO_RATIONAL_CLASSES_SUBMODULE = prove
 (`!(k:A ring) (h:real->A) p.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h
        ==> submodule hecke_alg (jzero k h p,hecke_module_bar k h p)
                      (jzero_rational_classes k h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_JZERO_RATIONAL_CLASSES;
              GROUP_ID] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    MAP_EVERY X_GEN_TAC [`x:mg_jzero_class`; `y:mg_jzero_class`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`b:(num->num)->int`; `x:mg_jzero_class`] THEN
    STRIP_TAC THEN MODULE_ASM_SIMP_TAC[]]);;

let JZERO_RATIONAL_POWERS_SUBMODULE = prove
 (`!(k:A ring) (h:real->A) p n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h
        ==> submodule hecke_alg (jzero k h p,hecke_module_bar k h p)
             {y | ?w. w IN jzero_rational_classes k h p /\
                      y = group_pow (jzero k h p) w n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_RATIONAL_CLASSES_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN jzero_rational_classes (k:A ring) h p
        ==> w IN group_carrier (jzero k h p)`
  ASSUME_TAC THENL [SIMP_TAC[IN_JZERO_RATIONAL_CLASSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | ?w. w IN jzero_rational_classes (k:A ring) h p /\
             y = group_pow (jzero k h p) w n} =
    IMAGE (hecke_module_bar k h p (ring_of_num hecke_alg n))
          (jzero_rational_classes k h p)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `y:mg_jzero_class` THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `w:mg_jzero_class` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:mg_jzero_class` THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC SYM_CONV; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_OF_NUM_SMUL th)) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`hecke_alg`;
      `(jzero (k:A ring) (h:real->A) p,hecke_module_bar k h p)`;
      `(jzero (k:A ring) (h:real->A) p,hecke_module_bar k h p)`;
      `hecke_module_bar (k:A ring) (h:real->A) p (ring_of_num hecke_alg n)`;
      `jzero_rational_classes (k:A ring) (h:real->A) p`]
     SUBMODULE_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The rational classes in the Eisenstein part modulo n-th powers.           *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_CLASSES_SUBMODULE = prove
 (`!(k:A ring) (h:real->A) p S0 n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h
        ==> submodule hecke_alg (jzero k h p,hecke_module_bar k h p)
                      (jzero_eisenstein_classes k h p S0 n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(mg_ekb_inst
   [`{y | ?w. w IN jzero_rational_classes (k:A ring) h p /\
            y = group_pow (jzero k h p) w n}`] SUBMODULE_ITLIST_SMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[JZERO_EISENSTEIN_OPERATOR] THEN
    MATCH_MP_TAC JZERO_RATIONAL_POWERS_SUBMODULE THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `jzero_eisenstein_classes (k:A ring) h p S0 n =
    jzero_rational_classes k h p INTER
    {x | x IN group_carrier (jzero k h p) /\
         ?d. !l. ALL (\s. prime s /\ ~(s IN S0)) l /\ LENGTH l = d
                 ==> ITLIST (\s y. hecke_module_bar k h p
                                    (ring_sub hecke_alg (hecke_gen s)
                                      (ring_of_int hecke_alg
                                        (eisenstein_system p s))) y) l x IN
                     {y | ?w. w IN jzero_rational_classes k h p /\
                              y = group_pow (jzero k h p) w n}}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_JZERO_EISENSTEIN_CLASSES] THEN
    GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> (p /\ r <=> p /\ q /\ r)`) THEN
    SIMP_TAC[IN_JZERO_RATIONAL_CLASSES];
    MATCH_MP_TAC SUBMODULE_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC JZERO_RATIONAL_CLASSES_SUBMODULE THEN ASM_REWRITE_TAC[]]);;

let JZERO_EISENSTEIN_CLASSES_SUBGROUP = prove
 (`!(k:A ring) (h:real->A) p S0 n.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\ prime p
    ==> jzero_eisenstein_classes k h p S0 n subgroup_of jzero k h p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `S0:num->bool`; `n:num`]
    JZERO_EISENSTEIN_CLASSES_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP));;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein part of J[n].                                              *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_PART_SUBMODULE = prove
 (`!(k:A ring) (h:real->A) p S0 n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h
        ==> submodule hecke_alg (jzero k h p,hecke_module_bar k h p)
                      (jzero_eisenstein_part k h p S0 n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(mg_ekb_inst [`{group_id (jzero (k:A ring) h p)}`]
    SUBMODULE_ITLIST_SMUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[JZERO_EISENSTEIN_OPERATOR; SUBMODULE_TRIVIAL]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `jzero_eisenstein_part (k:A ring) h p S0 n =
    {x | x IN group_carrier (jzero k h p) /\
         group_pow (jzero k h p) x n = group_id (jzero k h p)} INTER
    {x | x IN group_carrier (jzero k h p) /\
         ?d. !l. ALL (\s. prime s /\ ~(s IN S0)) l /\ LENGTH l = d
                 ==> ITLIST (\s y. hecke_module_bar k h p
                                    (ring_sub hecke_alg (hecke_gen s)
                                      (ring_of_int hecke_alg
                                        (eisenstein_system p s))) y) l x IN
                     {group_id (jzero k h p)}}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_SING; IN_JZERO_EISENSTEIN_PART] THEN
    GEN_TAC THEN CONV_TAC TAUT;
    MATCH_MP_TAC SUBMODULE_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBMODULE_GROUP_POW_EQ_ID THEN ASM_REWRITE_TAC[]]);;

let JZERO_EISENSTEIN_PART_GALOIS = prove
 (`!(k:A ring) (h:real->A) p S0 n g x.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        g IN group_carrier (galois_group (subfield_generated k {},k) I) /\
        x IN jzero_eisenstein_part k h p S0 n
        ==> mg_jzero_act k g x IN jzero_eisenstein_part k h p S0 n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_JZERO_EISENSTEIN_PART] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` (LABEL_TAC "dx") o
    check (is_exists o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `mg_jzero_act (k:A ring) g x IN group_carrier (jzero k h p) /\
    group_homomorphism (jzero k h p,jzero k h p) (mg_jzero_act k g)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]);
    ALL_TAC] THEN
  EXISTS_TAC `d:num` THEN X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  MP_TAC(mg_ekb_inst [] MODULE_ITLIST_SMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[JZERO_EISENSTEIN_OPERATOR]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `b = ITLIST (\s a. ring_mul hecke_alg
                       (ring_sub hecke_alg (hecke_gen s)
                         (ring_of_int hecke_alg (eisenstein_system p s))) a)
               l (ring_1 hecke_alg)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lb")) THEN
  USE_THEN "lb" (MP_TAC o SPEC `mg_jzero_act (k:A ring) g x`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `hecke_module_bar (k:A ring) h p b x = group_id (jzero k h p)`
  ASSUME_TAC THENL
   [REMOVE_THEN "lb" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "dx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `mg_jzero_act (k:A ring) g (hecke_module_bar k h p b x)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The projector onto the Eisenstein part of J[n].                           *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_PROJECTOR = prove
 (`!(k:A ring) (h:real->A) p S0 n D.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\ ~(p = 0) /\ ~(n = 0)
        ==> ?a. a IN ring_carrier hecke_alg /\
                (!x. x IN group_carrier (jzero k h p) /\
                     group_pow (jzero k h p) x n = group_id (jzero k h p)
                     ==> hecke_module_bar k h p a x IN
                         jzero_eisenstein_part k h p S0 n) /\
                (!x. x IN jzero_eisenstein_part k h p S0 n
                     ==> hecke_module_bar k h p a x = x) /\
                (!x. x IN group_carrier (jzero k h p) /\
                     (!l. ALL (\s. prime s /\ ~(s IN S0)) l /\ LENGTH l = D
                          ==> ?w. w IN jzero_rational_classes k h p /\
                                  ITLIST (\s y. hecke_module_bar k h p
                                           (ring_sub hecke_alg (hecke_gen s)
                                             (ring_of_int hecke_alg
                                               (eisenstein_system p s))) y)
                                         l x =
                                  group_pow (jzero k h p) w n)
                     ==> ?w. w IN jzero_rational_classes k h p /\
                             group_div (jzero k h p) x
                                       (hecke_module_bar k h p a x) =
                             group_pow (jzero k h p) w n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(mg_ekb_inst
   [`{x | x IN group_carrier (jzero (k:A ring) h p) /\
          group_pow (jzero k h p) x n = group_id (jzero k h p)}`;
    `{y | ?w. w IN jzero_rational_classes (k:A ring) h p /\
              y = group_pow (jzero k h p) w n}`;
    `D:num`] MODULE_FINITE_SUBMODULE_FITTING_ITLIST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[JZERO_EISENSTEIN_OPERATOR; SUBMODULE_GROUP_POW_EQ_ID;
                 JZERO_TORSION_FINITE] THEN
    MATCH_MP_TAC JZERO_RATIONAL_POWERS_SUBMODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_JZERO_EISENSTEIN_PART] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:(num->num)->int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "i")
   (CONJUNCTS_THEN2 (LABEL_TAC "ii") ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:mg_jzero_class` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MODULE_ASM_SIMP_TAC[];
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_SMUL_POW th)]) THEN
      MODULE_ASM_SIMP_TAC[];
      USE_THEN "i" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:mg_jzero_class` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_TAC `d:num`))) THEN
    USE_THEN "ii" MATCH_MP_TAC THEN EXISTS_TAC `d:num` THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_eisenstein_kummer_base_saved_interface;;
type_invention_error := mg_eisenstein_kummer_base_saved_tie;;
