(* ========================================================================= *)
(* THE CHAIN OF THE EISENSTEIN PART OF J_0(p)[q^m].                          *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, p and q distinct primes,  *)
(* J = jzero k h p, and W = jzero_eisenstein_part k h p {p,q} (q EXP m): the *)
(* classes killed by q^m and by every product of some number d of operators  *)
(* T_s - (1 + s), s a prime other than p and q. The file proves, from the    *)
(* commutation of the Hecke operators (CB1_J0_COMM of FLT/                   *)
(* mg_bridge_hecke.ml) and the quadratic equation of the Frobenius elements  *)
(* (FROBENIUS_QUADRATIC_JZERO of FLT/mg_j0_frobquad.ml):                     *)
(*  - JZERO_FROBENIUS_GENERATOR: every automorphism a of k has an f, a       *)
(*    conjugate of a Frobenius element at a place over a prime r other than  *)
(*    p and q, such that a acts on the classes killed by q^m as a power of   *)
(*    f, the characters modulo q of a and f are powers of each other, f      *)
(*    raises the q^m-th roots of unity to the power r, and f(f x) / T_r(f x) *)
(*    * x^r = 1 on the classes killed by q^m. (The classes killed by q^m and *)
(*    a primitive q-th root of unity live at a finite level;                 *)
(*    Frobenius's density theorem there; the quadratic equation of the       *)
(*    Frobenius elements, carried to the conjugate.)                         *)
(*  - JZERO_EISENSTEIN_PART_CHAIN: W is the end of a chain 1 = wc 0, ...,    *)
(*    wc n = W of subgroups mapped to themselves by the automorphisms of k,  *)
(*    with steps of order q that carry the trivial action or the action      *)
(*    through the cyclotomic character modulo q (jzero_cyclotomic_chain).    *)
(*    The filtration of W by the number d has (f - 1)(f - r) = (T_r - 1 - r) *)
(*    f carrying its (d + 1)-st set into its d-th, and                       *)
(*    GROUP_ACTION_CHARACTER_CHAIN refines it.                               *)
(* No new definitions. Numeral priority: num, then int, then real, pinned    *)
(* after the needs lines; the interface is restored at the end.              *)
(* ========================================================================= *)

let mg_eisenstein_chain_main_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_j0_frobquad.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_group.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_setting.ml";;
type_invention_error := false;;
needs "FLT/frobdensity.ml";;
type_invention_error := false;;
needs "FLT/valuationtr23.ml";;
type_invention_error := false;;
needs "FLT/mg_rb_jzero.ml";;
type_invention_error := false;;
needs "FLT/modcurve_specialization.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;

let mg_eisenstein_chain_main_saved_interface = !the_interface;;
prioritize_real();;
prioritize_int();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The generator.                                                            *)
(* ------------------------------------------------------------------------- *)

let JZERO_FROBENIUS_GENERATOR = prove
 (`!(k:A ring) (h:real->A) p q m a.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\
    a IN group_carrier (galois_group(subfield_generated k {},k) I)
    ==> ?f i j r.
          f IN group_carrier (galois_group(subfield_generated k {},k) I) /\
          prime r /\ ~(r = p) /\ ~(r = q) /\
          (&r == cyclotomic_character k q f) (mod &q) /\
          (cyclotomic_character k q f ==
           cyclotomic_character k q
            (group_pow (galois_group(subfield_generated k {},k) I) a i))
          (mod &q) /\
          (cyclotomic_character k q a ==
           cyclotomic_character k q
            (group_pow (galois_group(subfield_generated k {},k) I) f j))
          (mod &q) /\
          (!x. x IN group_carrier (jzero k h p) /\
               group_pow (jzero k h p) x (q EXP m) = group_id (jzero k h p)
               ==> mg_jzero_act k a x =
                   mg_jzero_act k
                    (group_pow (galois_group(subfield_generated k {},k) I)
                               f j) x) /\
          (!z. z IN ring_carrier k /\ ring_pow k z (q EXP m) = ring_1 k
               ==> f z = ring_pow k z r) /\
          (!x. x IN group_carrier (jzero k h p) /\
               group_pow (jzero k h p) x (q EXP m) = group_id (jzero k h p)
               ==> group_mul (jzero k h p)
                    (group_mul (jzero k h p)
                      (mg_jzero_act k f (mg_jzero_act k f x))
                      (group_inv (jzero k h p)
                        (hecke_module_bar k h p (hecke_gen r)
                          (mg_jzero_act k f x))))
                    (group_pow (jzero k h p) x r) =
                   group_id (jzero k h p))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac c0 ge hh pp pq nqp ag" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "fk ae md ab" THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [USE_THEN "pp" MP_TAC THEN USE_THEN "pq" MP_TAC THEN MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:A ring) (h:real->A) p`
   (LABEL_TAC "cb")
  THENL
   [MATCH_MP_TAC(INST_TYPE [`:A`,`:B`] CB1_J0_COMM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `torsion_frobenius_quadratic (subfield_generated (k:A ring) {},k) I p q
      (jzero k h p,hecke_module_bar k h p) (mg_jzero_act k)`
   MP_TAC
  THENL
   [MATCH_MP_TAC FROBENIUS_QUADRATIC_JZERO THEN ASM_REWRITE_TAC[qbar_setting];
    REWRITE_TAC[torsion_frobenius_quadratic] THEN
    DISCH_THEN(LABEL_TAC "fq")] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A`
   (CONJUNCTS_THEN2 (LABEL_TAC "zk") (LABEL_TAC "zo")) o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q EXP m`; `{z:A}`]
    JZERO_TORSION_GALOIS_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[EXP_EQ_0; FINITE_SING; SING_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "eg")
     (CONJUNCTS_THEN2 (LABEL_TAC "ze") (LABEL_TAC "lv")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `a:A->A`; `{p:num,q}`]
    FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; frobenius_density] THEN
    MATCH_MP_TAC FINITE_GALOIS_SUBFIELD_FROBENIUS_DENSITY THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `mv:A->bool` (X_CHOOSE_THEN `f0:A->A`
     (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `j:num` MP_TAC)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pr") (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "nrp") (LABEL_TAC "nrq"))
   (CONJUNCTS_THEN2 (LABEL_TAC "vl") (CONJUNCTS_THEN2 (LABEL_TAC "fr")
    (CONJUNCTS_THEN2 (LABEL_TAC "cg") (CONJUNCTS_THEN2 (LABEL_TAC "aj")
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` (LABEL_TAC "ai"))
       (K ALL_TAC)))))))) THEN
  SUBGOAL_THEN
   `(f0:A->A) IN
    group_carrier (galois_group(subfield_generated (k:A ring) {},k) I)`
   (LABEL_TAC "f0g")
  THENL
   [USE_THEN "fr" MP_TAC THEN
    REWRITE_TAC[is_frobenius_at; decomposition_group] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r divides q) /\ ~(r divides p)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ~(r divides q EXP n)` (LABEL_TAC "nd") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `r:num`; `q:num`] PRIME_DIVEXP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r divides p * q)` (LABEL_TAC "npq") THENL
   [ASM_SIMP_TAC[PRIME_DIVPROD_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (k:A ring)` (LABEL_TAC "idk") THENL
   [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  LABEL_TAC "gm" (SPEC `p:num` (MATCH_MP JZERO_GALOIS_GROUP_MODULE_GEN
   (CONJ (ASSUME `field (k:A ring)`)
         (ASSUME `ring_homomorphism (rational_field,k) (h:real->A)`)))) THEN
  MP_TAC(SPEC `p:num` (MATCH_MP JZERO_GALOIS_HECKE_CLAUSES
   (CONJ (ASSUME `field (k:A ring)`)
         (ASSUME `ring_homomorphism (rational_field,k) (h:real->A)`)))) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "cl" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "hm" (el 5 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `hecke_gen r IN ring_carrier hecke_alg` (LABEL_TAC "hg")
  THENL
   [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (galois_group(subfield_generated (k:A ring) {},k) I) c IN
    group_carrier (galois_group(subfield_generated k {},k) I)`
   (LABEL_TAC "ci")
  THENL [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `f = group_conjugation
         (galois_group(subfield_generated (k:A ring) {},k) I) c
         (f0:A->A)` THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier (galois_group(subfield_generated (k:A ring) {},k) I)`
   (LABEL_TAC "fg")
  THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC GROUP_CONJUGATION THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (galois_group(subfield_generated (k:A ring) {},k) I) f j IN
    group_carrier (galois_group(subfield_generated k {},k) I) /\
    group_pow (galois_group(subfield_generated (k:A ring) {},k) I) a i IN
    group_carrier (galois_group(subfield_generated k {},k) I)`
   (CONJUNCTS_THEN2 (LABEL_TAC "pj") (LABEL_TAC "pi"))
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x:A. x IN ring_carrier k /\ ring_pow k x (q EXP n) = ring_1 k
            ==> f x = ring_pow k x r`
   (LABEL_TAC "fn")
  THENL
   [X_GEN_TAC `n:num` THEN EXPAND_TAC "f" THEN
    MATCH_MP_TAC GALOIS_GROUP_CONJUGATION_ROOT_OF_UNITY THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `v:A->bool`; `mv:A->bool`; `r:num`; `q EXP n`; `f0:A->A`; `x:A`]
     IS_FROBENIUS_AT_ROOT_OF_UNITY_NOT_DIVIDES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) z = ring_pow k z r` (LABEL_TAC "fz1") THENL
   [USE_THEN "fn" (MATCH_MP_TAC o SPEC `1`) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
    ASM_REWRITE_TAC[EXP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism k (a:A->A) /\ ring_automorphism k (f:A->A) /\
    ring_automorphism k
     (group_pow (galois_group(subfield_generated (k:A ring) {},k) I) f j) /\
    ring_automorphism k
     (group_pow (galois_group(subfield_generated (k:A ring) {},k) I) a i)`
   STRIP_ASSUME_TAC
  THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(ISPEC `I:A->A` GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    EXISTS_TAC `subfield_generated (k:A ring) {}` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN e
          ==> a x =
              group_pow (galois_group(subfield_generated (k:A ring) {},k) I)
                        f j x`
   (LABEL_TAC "ej")
  THENL
   [MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) {},k) I`; `c:A->A`;
      `f0:A->A`; `j:num`] GROUP_CONJUGATION_GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`f:A->A`; `i:num`; `j:num`; `r:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_CONG_OF_ROOT_POW THEN
    EXISTS_TAC `z:A` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN
     `cyclotomic_character (k:A ring) q f =
      cyclotomic_character k q
       (group_pow (galois_group(subfield_generated k {},k) I) a i)`
     SUBST1_TAC
    THENL
     [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_EQ_OF_ROOT THEN
      EXISTS_TAC `z:A` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "ai" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`]];
    SUBGOAL_THEN
     `cyclotomic_character (k:A ring) q a =
      cyclotomic_character k q
       (group_pow (galois_group(subfield_generated k {},k) I) f j)`
     SUBST1_TAC
    THENL
     [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_EQ_OF_ROOT THEN
      EXISTS_TAC `z:A` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "ej" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`]];
    USE_THEN "lv" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fn" (ACCEPT_TAC o SPEC `m:num`);
    GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "f" THEN
    MATCH_MP_TAC GROUP_MODULE_CONJUGATION_QUADRATIC THEN
    EXISTS_TAC `hecke_alg` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "fq" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `mv:A->bool`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "cl" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `m:num` THEN
      USE_THEN "hm" (MP_TAC o SPEC
       `group_inv (galois_group(subfield_generated (k:A ring) {},k) I)
                  (c:A->A)`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        FIRST_ASSUM(fun xth -> REWRITE_TAC[GSYM(MATCH_MP
          (MATCH_MP GROUP_HOMOMORPHISM_POW th) xth)]) THEN
        ASM_REWRITE_TAC[] THEN MP_TAC th) THEN
      REWRITE_TAC[group_homomorphism] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)]]);;

(* ------------------------------------------------------------------------- *)
(* The chain of the Eisenstein part, through the generator. The last         *)
(* antecedent (q divides p - 1) is not used.                                 *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_PART_CHAIN = prove
 (`!(k:A ring) (h:real->A) p q m.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1
    ==> ?n wc. jzero_cyclotomic_chain k h p q n wc
                (jzero_eisenstein_part k h p {p,q} (q EXP m))`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac c0 ge hh pp pq nqp dv" THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_EISENSTEIN_SETTING) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  INTRO_TAC "fk ae md ab" THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [USE_THEN "pp" MP_TAC THEN USE_THEN "pq" MP_TAC THEN MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  LABEL_TAC "gm" (SPEC `p:num` (MATCH_MP JZERO_GALOIS_GROUP_MODULE_GEN
   (CONJ (ASSUME `field (k:A ring)`)
         (ASSUME `ring_homomorphism (rational_field,k) (h:real->A)`)))) THEN
  MP_TAC(SPEC `p:num` (MATCH_MP JZERO_GALOIS_HECKE_CLAUSES
   (CONJ (ASSUME `field (k:A ring)`)
         (ASSUME `ring_homomorphism (rational_field,k) (h:real->A)`)))) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "cl" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "hm" (el 5 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `group_action (galois_group(subfield_generated (k:A ring) {},k) I)
      (group_carrier (jzero k h p)) (mg_jzero_act k)`
   (LABEL_TAC "ga")
  THENL
   [USE_THEN "gm" MP_TAC THEN REWRITE_TAC[group_module; FST] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    QBAR_CYCLOTOMIC_CHARACTER_MULTIPLICATIVE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "cm")) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `{p:num,q}`; `q EXP m`]
    JZERO_EISENSTEIN_PART_FILTRATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `fil:num->(((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "f0") (CONJUNCTS_THEN2 (LABEL_TAC "f1")
     (CONJUNCTS_THEN2 (LABEL_TAC "f2") (CONJUNCTS_THEN2 (LABEL_TAC "f3")
       (LABEL_TAC "f4")))))) THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated (k:A ring) {},k) I`;
    `jzero (k:A ring) h p`; `mg_jzero_act (k:A ring)`;
    `cyclotomic_character (k:A ring) q`; `q:num`;
    `fil:num->(((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)->bool`]
   GROUP_ACTION_CHARACTER_CHAIN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`; `a:A->A`]
     JZERO_FROBENIUS_GENERATOR) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:A->A` (X_CHOOSE_THEN `i:num`
     (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `r:num` MP_TAC)))) THEN
    INTRO_TAC "fg pr nrp nrq cr ki kj ax rt qd" THEN
    SUBGOAL_THEN `hecke_gen r IN ring_carrier hecke_alg` (LABEL_TAC "hg")
    THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `eisenstein_system p r = &1 + &r` (LABEL_TAC "es") THENL
     [REWRITE_TAC[eisenstein_system] THEN
      MP_TAC(SPECL [`r:num`; `p:num`] DIVIDES_PRIME_PRIME) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`f:A->A`; `i:num`; `j:num`; `&r:int`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REPEAT STRIP_TAC THEN USE_THEN "ax" MATCH_MP_TAC THEN
      USE_THEN "f2" MATCH_MP_TAC THEN EXISTS_TAC `d:num` THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "f2" (MP_TAC o SPEC `SUC d`) THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    SUBGOAL_THEN `mg_jzero_act (k:A ring) f x IN fil (SUC d)`
     (LABEL_TAC "fx")
    THENL
     [USE_THEN "f1"
       (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o SPEC `SUC d`) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `mg_jzero_act (k:A ring) f x IN group_carrier (jzero k h p) /\
      mg_jzero_act k f (mg_jzero_act k f x) IN group_carrier (jzero k h p)`
     STRIP_ASSUME_TAC
    THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [USE_THEN "cl" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN USE_THEN "cl" MATCH_MP_TAC THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[] `!s (y:B) z. y = z /\ z IN s ==> y IN s`) THEN
    EXISTS_TAC
     `hecke_module_bar (k:A ring) h p
       (ring_sub hecke_alg (hecke_gen r)
         (ring_of_int hecke_alg (eisenstein_system p r)))
       (mg_jzero_act k f x)` THEN
    CONJ_TAC THENL
     [USE_THEN "es" SUBST1_TAC THEN
      MATCH_MP_TAC MODULE_QUADRATIC_SUB_SMUL THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "qd" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "f3" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m)`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `hecke_alg` SUBMODULE_IMP_SUBGROUP) THEN
      EXISTS_TAC `hecke_module_bar (k:A ring) h p` THEN
      MATCH_MP_TAC JZERO_EISENSTEIN_PART_SUBMODULE THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{y | y IN group_carrier (jzero (k:A ring) h p) /\
             group_pow (jzero k h p) y (q EXP m) =
             group_id (jzero k h p)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[EXP_EQ_0];
        REWRITE_TAC[SUBSET; IN_JZERO_EISENSTEIN_PART; IN_ELIM_THM] THEN
        SIMP_TAC[]];
      USE_THEN "f4" (fun th -> REWRITE_TAC[th]);
      REWRITE_TAC[IN_JZERO_EISENSTEIN_PART] THEN REPEAT STRIP_TAC THEN
      EXISTS_TAC `m:num` THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC JZERO_EISENSTEIN_PART_GALOIS THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[jzero_cyclotomic_chain]);;

the_interface := mg_eisenstein_chain_main_saved_interface;;
type_invention_error := mg_eisenstein_chain_main_saved_tie;;
