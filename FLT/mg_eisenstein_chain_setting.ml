(* ========================================================================= *)
(* THE EISENSTEIN PART OF J_0(p)[n]: ITS FILTRATION BY THE NUMBER OF         *)
(* OPERATORS THAT KILL A CLASS, THE CYCLOTOMIC CHARACTER MODULO n AS A       *)
(* MULTIPLICATIVE MAP, AND THE FINITE LEVEL OF THE CLASSES KILLED BY n.      *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, J = jzero k h p with the  *)
(* action hecke_module_bar k h p of hecke_alg and the action mg_jzero_act k  *)
(* of the automorphisms of k. The file proves:                               *)
(*  - QBAR_CYCLOTOMIC_CHARACTER_MULTIPLICATIVE: cyclotomic_character k n is  *)
(*    1 modulo n at the identity and multiplicative modulo n on the          *)
(*    automorphisms of k (from the homomorphism into the units modulo n);    *)
(*  - CYCLOTOMIC_CHARACTER_EQ_OF_ROOT: two automorphisms that agree at an    *)
(*    element of order n have the same character modulo n;                   *)
(*  - GROUP_CONJUGATION_GROUP_POW: a conjugate of a power is the power of    *)
(*    the conjugate;                                                         *)
(*  - GROUP_MODULE_ITLIST_SMUL_FILTRATION: for a module M over r on which a  *)
(*    group G acts by module homomorphisms and a family c s (P s) of         *)
(*    elements of r, the sets fil d of the elements killed by n and by every *)
(*    product of d operators c s are subgroups mapped to themselves by G,    *)
(*    fil 0 = 1, fil d lies in fil (d + 1), every operator c s maps          *)
(*    fil (d + 1) into fil d, and their union is the set of the elements     *)
(*    killed by n and by all products of some number of operators;           *)
(*  - JZERO_EISENSTEIN_PART_FILTRATION: this for J, the operators T_s -      *)
(*    eisenstein_system p s, s a prime outside S0: the union is              *)
(*    jzero_eisenstein_part k h p S0 n;                                      *)
(*  - JZERO_TORSION_GALOIS_FINITE_LEVEL: a finite Galois subfield e of k     *)
(*    that holds a given finite set and such that two automorphisms of k     *)
(*    that agree on e act in the same way on the classes killed by n;        *)
(*  - GALOIS_GROUP_CONJUGATION_ROOT_OF_UNITY: a conjugate of an automorphism *)
(*    that raises the n-th roots of unity to the power r does so too;        *)
(*  - CYCLOTOMIC_CHARACTER_CONG_OF_ROOT_POW: an automorphism that raises an  *)
(*    element of order n to the power r has the character r modulo n;        *)
(*  - GROUP_MODULE_CONJUGATION_QUADRATIC: on a module with a group acting by *)
(*    module homomorphisms the relation f(f x) - t (f x) + n x = 0 passes    *)
(*    from f0 at c^-1 x to the conjugate c f0 c^-1 at x;                     *)
(*  - MODULE_QUADRATIC_SUB_SMUL: that relation says that f(f x) + n x -      *)
(*    (1 + n) (f x) is (t - (1 + n)) (f x).                                  *)
(* No new definitions. Numeral priority: num, then int, then real, pinned    *)
(* after the needs lines; the interface is restored at the end.              *)
(* ========================================================================= *)

let mg_eisenstein_chain_setting_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_eisenstein_kummer_base.ml";;
type_invention_error := false;;
needs "FLT/cyclochar.ml";;

let mg_eisenstein_chain_setting_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The character as a multiplicative map into the integers; equal            *)
(* characters from equal values at a primitive root; powers and              *)
(* conjugation.                                                              *)
(* ------------------------------------------------------------------------- *)

let QBAR_CYCLOTOMIC_CHARACTER_MULTIPLICATIVE = prove
 (`!(k:A ring) n.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\ ~(n = 0)
    ==> (cyclotomic_character k n
           (group_id (galois_group(subfield_generated k {},k) I)) == &1)
        (mod &n) /\
        (!a b. a IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               b IN group_carrier
                     (galois_group(subfield_generated k {},k) I)
               ==> (cyclotomic_character k n
                      (group_mul (galois_group(subfield_generated k {},k) I)
                                 a b) ==
                    cyclotomic_character k n a * cyclotomic_character k n b)
                   (mod &n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`] QBAR_CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_epimorphism; group_homomorphism] THEN
  REWRITE_TAC[UNIT_GROUP; INTEGER_MOD_RING] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[INT_CONG_LREM] THEN
  REPEAT STRIP_TAC THEN CONV_TAC INTEGER_RULE);;

let CYCLOTOMIC_CHARACTER_EQ_OF_ROOT = prove
 (`!(k:A ring) n z u w.
        integral_domain k /\ z IN ring_carrier k /\ ring_order k z = n /\
        ~(n = 0) /\ ring_automorphism k u /\ ring_automorphism k w /\
        u z = w z
        ==> cyclotomic_character k n u = cyclotomic_character k n w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:A`; `w:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `z:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:A`; `u:A->A`;
                 `cyclotomic_character (k:A ring) n w`]
    CYCLOTOMIC_CHARACTER_UNIQUE) THEN
  ASM_REWRITE_TAC[]);;

let GROUP_CONJUGATION_GROUP_POW = prove
 (`!G (a:A) x n.
        a IN group_carrier G /\ x IN group_carrier G
        ==> group_conjugation G a (group_pow G x n) =
            group_pow G (group_conjugation G a x) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`] GROUP_HOMOMORPHISM_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]));;

(* ------------------------------------------------------------------------- *)
(* The filtration of the elements killed by n and by all products of some    *)
(* number of operators c s, by that number.                                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_ITLIST_SMUL_FILTRATION = prove
 (`!r (G:K group) (M:B group) (e:A->B->B) (act:K->B->B) (c:C->A) P n.
        group_module r G (M,e) act /\ (!s. P s ==> c s IN ring_carrier r)
        ==> ?fil. fil 0 = {group_id M} /\
                  (!d. fil d subgroup_of M /\ fil d SUBSET fil (SUC d) /\
                       !a x. a IN group_carrier G /\ x IN fil d
                             ==> act a x IN fil d) /\
                  (!d x. x IN fil d
                         ==> x IN group_carrier M /\
                             group_pow M x n = group_id M) /\
                  (!d x s. x IN fil (SUC d) /\ P s ==> e (c s) x IN fil d) /\
                  (!x. x IN group_carrier M /\
                       group_pow M x n = group_id M /\
                       (?d. !l. ALL P l /\ LENGTH l = d
                                ==> ITLIST (\s y. e (c s) y) l x =
                                    group_id M) <=>
                       ?d. x IN fil d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP GROUP_MODULE_ACTION)
    (LABEL_TAC "cr")) THEN
  REWRITE_TAC[FST; SND] THEN INTRO_TAC "md a1 a2 a3 am ai aid ae" THEN
  ABBREV_TAC `op = \(s:C) (y:B). (e:A->B->B) (c s) y` THEN
  SUBGOAL_THEN `!(s:C) (y:B). op s y = (e:A->B->B) (c s) y` (LABEL_TAC "td")
  THENL [EXPAND_TAC "op" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(s:C) (x:B). P s /\ x IN group_carrier M ==> op s x IN group_carrier M`
   (LABEL_TAC "s1")
  THENL
   [REPEAT STRIP_TAC THEN USE_THEN "td" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s:C. P s ==> op s (group_id M:B) = group_id M`
   (LABEL_TAC "s2")
  THENL
   [REPEAT STRIP_TAC THEN USE_THEN "td" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(s:C) (x:B) y. P s /\ x IN group_carrier M /\ y IN group_carrier M
                    ==> op s (group_mul M x y) =
                        group_mul M (op s x) (op s y)`
   (LABEL_TAC "s3")
  THENL
   [REPEAT STRIP_TAC THEN USE_THEN "td" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_MUL th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(s:C) (x:B). P s /\ x IN group_carrier M
                  ==> op s (group_inv M x) = group_inv M (op s x)`
   (LABEL_TAC "s4")
  THENL
   [REPEAT STRIP_TAC THEN USE_THEN "td" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_INV th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(s:C) (x:B) m. P s /\ x IN group_carrier M
                    ==> group_pow M (op s x) m = op s (group_pow M x m)`
   (LABEL_TAC "s5")
  THENL
   [REPEAT STRIP_TAC THEN USE_THEN "td" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_POW th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:K) (s:C) (x:B).
        a IN group_carrier G /\ P s /\ x IN group_carrier M
        ==> op s (act a x) = act a (op s x)`
   (LABEL_TAC "s6")
  THENL
   [REPEAT STRIP_TAC THEN USE_THEN "td" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN USE_THEN "ae" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:K. a IN group_carrier G
          ==> group_homomorphism (M,M) ((act:K->B->B) a)`
   (LABEL_TAC "ah")
  THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (M:B group)` (LABEL_TAC "ab") THENL
   [USE_THEN "md" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
    ALL_TAC] THEN
  REMOVE_THEN "td" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!l (x:B). ALL (P:C->bool) l /\ x IN group_carrier M
              ==> ITLIST op l x IN group_carrier M`
   (LABEL_TAC "l1")
  THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ALL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ALL (P:C->bool) l ==> ITLIST op l (group_id M:B) = group_id M`
   (LABEL_TAC "l2")
  THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ALL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l (x:B) y. ALL (P:C->bool) l /\ x IN group_carrier M /\
                y IN group_carrier M
                ==> ITLIST op l (group_mul M x y) =
                    group_mul M (ITLIST op l x) (ITLIST op l y)`
   (LABEL_TAC "l3")
  THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ALL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l (x:B). ALL (P:C->bool) l /\ x IN group_carrier M
              ==> ITLIST op l (group_inv M x) = group_inv M (ITLIST op l x)`
   (LABEL_TAC "l4")
  THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ALL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l (a:K) (x:B). ALL (P:C->bool) l /\ a IN group_carrier G /\
                    x IN group_carrier M
                    ==> ITLIST op l (act a x) = act a (ITLIST op l x)`
   (LABEL_TAC "l6")
  THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; ALL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\d. {x:B | x IN group_carrier M /\ group_pow M x n = group_id M /\
               !l. ALL (P:C->bool) l /\ LENGTH l = d
                   ==> ITLIST op l x = group_id M}` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING; LENGTH_EQ_NIL] THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `[]:C list` o CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[ALL; ITLIST];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GROUP_ID; GROUP_POW_ID] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ITLIST]];
    X_GEN_TAC `d:num` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_POW_ID; GROUP_INV; GROUP_MUL;
                   ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID;
                   GSYM GROUP_INV_POW; GROUP_INV_ID];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; LENGTH_EQ_CONS] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `l:C list` THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `s:C`
       (X_CHOOSE_THEN `l':C list`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
      REWRITE_TAC[ALL; ITLIST] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:K`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `group_homomorphism (M,M) ((act:K->B->B) a)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]);
        X_GEN_TAC `l:C list` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]];
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `x:B`; `s:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))) ASSUME_TAC) THEN
    SUBGOAL_THEN `!(s:C) (y:B). (e:A->B->B) (c s) y = op s y`
     (fun th -> REWRITE_TAC[th])
    THENL [EXPAND_TAC "op" THEN REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `l:C list` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ITLIST op l ((op:C->B->B) s x) = ITLIST op (APPEND l [s]) x`
      SUBST1_TAC THENL
       [REWRITE_TAC[ITLIST_APPEND; ITLIST]; ALL_TAC] THEN
      USE_THEN "hx" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; LENGTH_APPEND; ALL; LENGTH] THEN
      ARITH_TAC];
    GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The filtration of the Eisenstein part of J[n] away from S0.               *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_PART_FILTRATION = prove
 (`!(k:A ring) (h:real->A) p S0 n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h
        ==> ?fil. fil 0 = {group_id (jzero k h p)} /\
                  (!d. fil d subgroup_of jzero k h p /\
                       fil d SUBSET fil (SUC d) /\
                       !a x. a IN group_carrier
                                   (galois_group(subfield_generated k {},k)
                                                I) /\
                             x IN fil d
                             ==> mg_jzero_act k a x IN fil d) /\
                  (!d x. x IN fil d
                         ==> x IN group_carrier (jzero k h p) /\
                             group_pow (jzero k h p) x n =
                             group_id (jzero k h p)) /\
                  (!d x s. x IN fil (SUC d) /\ prime s /\ ~(s IN S0)
                           ==> hecke_module_bar k h p
                                (ring_sub hecke_alg (hecke_gen s)
                                  (ring_of_int hecke_alg
                                    (eisenstein_system p s))) x IN fil d) /\
                  (!x. x IN jzero_eisenstein_part k h p S0 n <=>
                       ?d. x IN fil d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_GROUP_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`hecke_alg`; `galois_group(subfield_generated (k:A ring) {},k) I`;
    `jzero (k:A ring) (h:real->A) p`;
    `hecke_module_bar (k:A ring) (h:real->A) p`; `mg_jzero_act (k:A ring)`;
    `\s. ring_sub hecke_alg (hecke_gen s)
          (ring_of_int hecke_alg (eisenstein_system p s))`;
    `\s. prime s /\ ~(s IN (S0:num->bool))`; `n:num`]
    GROUP_MODULE_ITLIST_SMUL_FILTRATION)) THEN
  ASM_SIMP_TAC[JZERO_EISENSTEIN_OPERATOR] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_JZERO_EISENSTEIN_PART]);;

(* ------------------------------------------------------------------------- *)
(* The classes killed by n have a finite level: automorphisms of k that      *)
(* agree on a suitable finite Galois subfield (which can be taken to hold a  *)
(* given finite set) act on them in the same way.                            *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_GALOIS_FINITE_LEVEL = prove
 (`!(k:A ring) (h:real->A) p n s.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        ~(p = 0) /\ ~(n = 0) /\ FINITE s /\ s SUBSET ring_carrier k
        ==> ?e. e IN finite_galois_subfields(subfield_generated k {},k) I /\
                s SUBSET e /\
                !u w. u IN group_carrier
                            (galois_group(subfield_generated k {},k) I) /\
                      w IN group_carrier
                            (galois_group(subfield_generated k {},k) I) /\
                      (!x. x IN e ==> u x = w x)
                      ==> !y. y IN group_carrier (jzero k h p) /\
                              group_pow (jzero k h p) y n =
                              group_id (jzero k h p)
                              ==> mg_jzero_act k u y = mg_jzero_act k w y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `n:num`;
                 `{ring_of_num hecke_alg n}`]
    JZERO_HECKE_TORSION_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[qbar_setting; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lv"))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `s:A->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fb:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `fa:A->bool`; `fb:A->bool`]
    FINITE_GALOIS_SUBFIELDS_UPPER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `fb:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:A->A`; `w:A->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ug")
   (CONJUNCTS_THEN2 (LABEL_TAC "wg") (LABEL_TAC "ag"))) THEN
  USE_THEN "wg" (MP_TAC o MATCH_MP PERMUTES_INVERSES o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "w2")) THEN
  SUBGOAL_THEN
   `inverse (w:A->A) o (u:A->A) IN
    group_carrier (galois_group(subfield_generated (k:A ring) {},k) I)`
   (LABEL_TAC "dg")
  THENL
   [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN
    ASM_SIMP_TAC[GALOIS_GROUP_INVERSE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN fa ==> (inverse (w:A->A) o (u:A->A)) x = x`
   (LABEL_TAC "dx")
  THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(u:A->A) x = w x` SUBST1_TAC THENL
     [USE_THEN "ag" MATCH_MP_TAC THEN
      UNDISCH_TAC `(fa:A->bool) SUBSET e` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "w2" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `y IN hecke_torsion (jzero (k:A ring) h p,hecke_module_bar k h p)
                       {ring_of_num hecke_alg n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[hecke_torsion; IN_ELIM_THM; IN_SING;
                FORALL_UNWIND_THM2] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL th]);
    ALL_TAC] THEN
  USE_THEN "lv" (MP_TAC o SPEC `inverse (w:A->A) o (u:A->A)`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_GROUP_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(MP_TAC o SPECL [`w:A->A`; `inverse (w:A->A) o (u:A->A)`] o
    el 3 o CONJUNCTS) THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th o
    CONJ (ASSUME `(w:A->A) IN group_carrier
                   (galois_group(subfield_generated (k:A ring) {},k) I)`) o
    CONJ (ASSUME `inverse (w:A->A) o (u:A->A) IN group_carrier
                   (galois_group(subfield_generated (k:A ring) {},k) I)`)))
  THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:A->A) o inverse w o (u:A->A) = u` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    USE_THEN "w1" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A conjugate of an automorphism that raises the n-th roots of unity to     *)
(* the power r does so too; the character modulo n of an automorphism that   *)
(* raises an element of order n to the power r is r.                         *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_CONJUGATION_ROOT_OF_UNITY = prove
 (`!(k:A ring) n r c f0.
        c IN group_carrier (galois_group(subfield_generated k {},k) I) /\
        (!x. x IN ring_carrier k /\ ring_pow k x n = ring_1 k
             ==> f0 x = ring_pow k x r)
        ==> !x. x IN ring_carrier k /\ ring_pow k x n = ring_1 k
                ==> group_conjugation
                     (galois_group(subfield_generated k {},k) I) c f0 x =
                    ring_pow k x r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cg") (LABEL_TAC "fp")) THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  REWRITE_TAC[group_conjugation; GALOIS_GROUP; o_THM] THEN
  USE_THEN "cg" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  USE_THEN "cg" (MP_TAC o MATCH_MP GALOIS_GROUP_INVERSE) THEN
  DISCH_THEN(MP_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k) (c:A->A) /\
    ring_homomorphism (k,k) (inverse c:A->A)`
   (CONJUNCTS_THEN2 (LABEL_TAC "hc") (LABEL_TAC "hi"))
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  DISCH_THEN(LABEL_TAC "pi" o CONJUNCT1) THEN
  ABBREV_TAC `y = inverse (c:A->A) x` THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (y:A) n = ring_1 k` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    USE_THEN "hi" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                   MATCH_MP RING_HOMOMORPHISM_1 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->A) y = x` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN USE_THEN "pi" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "fp" (fun th -> REWRITE_TAC[MATCH_MP th
   (CONJ (ASSUME `(y:A) IN ring_carrier k`)
         (ASSUME `ring_pow k (y:A) n = ring_1 k`))]) THEN
  USE_THEN "hc" (fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]));;

let CYCLOTOMIC_CHARACTER_CONG_OF_ROOT_POW = prove
 (`!(k:A ring) n z f r.
        integral_domain k /\ z IN ring_carrier k /\ ring_order k z = n /\
        ~(n = 0) /\ ring_automorphism k f /\ f z = ring_pow k z r
        ==> (&r == cyclotomic_character k n f) (mod &n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:A`; `f:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `z:A`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `cyclotomic_character (k:A ring) n f IN
    group_carrier (unit_group (integer_mod_ring n))` THEN
  ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num`
   (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC))) THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; GSYM num_congruent] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `r:num`; `b:num`] RING_POW_EQ_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The relation f(f x) - t (f x) + n x = 0 passes from f0 at c^-1 x to the   *)
(* conjugate c f0 c^-1 at x; and it says that f(f x) + n x - (1 + n) (f x)   *)
(* is (t - (1 + n)) (f x).                                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_MODULE_CONJUGATION_QUADRATIC = prove
 (`!r (G:K group) (M:B group) (e:A->B->B) (act:K->B->B) c f0 t n x.
        group_module r G (M,e) act /\
        c IN group_carrier G /\ f0 IN group_carrier G /\
        t IN ring_carrier r /\ x IN group_carrier M /\
        group_mul M
         (group_mul M (act f0 (act f0 (act (group_inv G c) x)))
                      (group_inv M (e t (act f0 (act (group_inv G c) x)))))
         (group_pow M (act (group_inv G c) x) n) = group_id M
        ==> group_mul M
             (group_mul M
               (act (group_conjugation G c f0)
                    (act (group_conjugation G c f0) x))
               (group_inv M (e t (act (group_conjugation G c f0) x))))
             (group_pow M x n) = group_id M`,
  REPEAT GEN_TAC THEN INTRO_TAC "gm cg fg tr xm ey" THEN
  USE_THEN "gm" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  REWRITE_TAC[FST] THEN DISCH_THEN(LABEL_TAC "ga") THEN
  USE_THEN "gm" (MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[FST; SND] THEN INTRO_TAC "md a1 a2 a3 am ai aid ae" THEN
  SUBGOAL_THEN `group_inv G (c:K) IN group_carrier G` (LABEL_TAC "dg") THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN group_carrier M
          ==> (act:K->B->B) (group_conjugation G c f0) z =
              act c (act f0 (act (group_inv G c) z))`
   (LABEL_TAC "fz")
  THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "a3" (K ALL_TAC) THEN
  ABBREV_TAC `y = (act:K->B->B) (group_inv G c) x` THEN
  SUBGOAL_THEN `(y:B) IN group_carrier M` (LABEL_TAC "ym") THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(act:K->B->B) c y = x` (LABEL_TAC "cy") THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC GROUP_ACTION_RINV THEN
    EXISTS_TAC `group_carrier (M:B group)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) f0 y IN group_carrier M /\
    act f0 (act f0 y) IN group_carrier M /\
    act c (act f0 y) IN group_carrier M`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) (group_conjugation G c f0) x = act c (act f0 y)`
   (LABEL_TAC "e1")
  THENL
   [USE_THEN "fz" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(x:B) IN group_carrier M`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:K->B->B) (group_conjugation G c f0) (act c (act f0 y)) =
    act c (act f0 (act f0 y))`
   (LABEL_TAC "e2")
  THENL
   [USE_THEN "fz" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(act:K->B->B) c (act f0 y) IN group_carrier M`)]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC GROUP_ACTION_LINV THEN
    EXISTS_TAC `group_carrier (M:B group)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "e1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "e2" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `group_homomorphism (M,M) ((act:K->B->B) c)` ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) t ((act:K->B->B) f0 y) IN group_carrier M`
  ASSUME_TAC THENL
   [USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ey" (MP_TAC o AP_TERM `(act:K->B->B) c`) THEN
  USE_THEN "md" (fun mth -> FIRST_ASSUM(fun hth ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL mth;
                 MATCH_MP GROUP_HOMOMORPHISM_POW hth;
                 GROUP_MUL; GROUP_INV; GROUP_POW])));;

let MODULE_QUADRATIC_SUB_SMUL = prove
 (`!r (M:B group) (e:A->B->B) t a b x n.
        module r (M,e) /\ t IN ring_carrier r /\
        a IN group_carrier M /\ b IN group_carrier M /\
        x IN group_carrier M /\
        group_mul M (group_mul M a (group_inv M (e t b)))
                    (group_pow M x n) = group_id M
        ==> group_div M (group_mul M a (group_zpow M x (&n)))
                        (group_zpow M b (&1 + &n)) =
            e (ring_sub r t (ring_of_int r (&1 + &n))) b`,
  REPEAT GEN_TAC THEN INTRO_TAC "md tr am bm xm ey" THEN
  SUBGOAL_THEN `abelian_group (M:B group)` (LABEL_TAC "ab") THENL
   [USE_THEN "md" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) t b IN group_carrier M` (LABEL_TAC "tm") THENL
   [USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "md" (fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th;
                 MATCH_MP MODULE_OF_INT_SMUL th; RING_OF_INT]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GROUP_NPOW] THEN
  REMOVE_THEN "ey" MP_TAC THEN
  ABBREV_TAC `u = (e:A->B->B) t b` THEN
  ABBREV_TAC `w = group_pow M (x:B) n` THEN
  SUBGOAL_THEN `(w:B) IN group_carrier M` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul M (group_mul M a (group_inv M u)) (w:B) =
    group_div M (group_mul M a w) u`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_div] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV] THEN AP_TERM_TAC THEN
    USE_THEN "ab" (MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID; GROUP_MUL]]);;

the_interface := mg_eisenstein_chain_setting_saved_interface;;
type_invention_error := mg_eisenstein_chain_setting_saved_tie;;
