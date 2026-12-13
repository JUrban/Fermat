(* ========================================================================= *)
(* The realization: the p-torsion of a curve inside the torsion of J_0(M)    *)
(* at a maximal ideal of the Hecke algebra.                                  *)
(*                                                                           *)
(* Setting as in FLT/mg_ribet_jzero.ml: k an algebraic closure of the        *)
(* rationals (qbar_setting k), J_0(M) = jzero k h M with the actions of      *)
(* hecke_alg and of the automorphisms of k. For an integral model with       *)
(* nonzero discriminant whose p-torsion is irreducible, p odd, that is       *)
(* residually modular of the level M, MG_RB_REAL gives a maximal ideal m of  *)
(* hecke_alg over p that holds the T_l - a_l at the good primes l outside    *)
(* M p, and an injective homomorphism of the p-torsion of the curve into the *)
(* m-torsion of J_0(M) that commutes with the automorphisms of k.            *)
(*                                                                           *)
(* The proof. (1) A maximal ideal of the Hecke algebra of the cusp forms     *)
(* away from the bad primes (EC_RESIDUALLY_MODULAR_OF_LEVEL_IFF_EXISTS_      *)
(* HECKE_MAXIMAL_IDEAL) is lifted to the full Hecke algebra and pulled back  *)
(* to hecke_alg (FLT/mg_rb_jzero.ml). (2) THE SUPPORT, JZERO_HECKE_          *)
(* TORSION_NONTRIVIAL: J_0(M) has a class other than 0 that this ideal       *)
(* kills. For an element a of hecke_alg that kills the classes of order p    *)
(* and a + i = 1, i in the ideal, every element u of the period lattice is   *)
(* p v + i w with v, w in the lattice (JZERO_TORSION_KILLER_LATTICE_         *)
(* DECOMPOSITION of FLT/mg_jzero_period_exchange.ml, by the comparison       *)
(* of the Tate module with the lattice up to a power of p); so the lattice   *)
(* would be the ideal times itself, which GAMMA0_PERIOD_LATTICE_MAXIMAL_     *)
(* IDEAL_PRODUCT excludes; so MODULE_FINITE_IDEAL_TORSION_NONTRIVIAL applies *)
(* to the classes of order p. (3) JZERO_TORSION_EMBEDDING_OF_HECKE_MAXIMAL_  *)
(* IDEAL: the embedding by EXISTS_TORSION_EMBEDDING_OF_CONGRUENCES of        *)
(* FLT/torsionembedding.ml.                                                  *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs lines;  *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)

let mg_rb_real_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_j0_frobquad.ml";;
type_invention_error := false;;
needs "FLT/mg_rb_jzero.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_rb_finmod.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/torsionembedding.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_num();;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/cohperiodlattice.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_jzero_tatehecke.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_specialization.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_jzero.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_period_exchange.ml";;

let mg_rb_real_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* THE SUPPORT: for a maximal ideal mA over p of the Hecke algebra of the    *)
(* cusp forms, J_0(M) has a class other than 0 that every element of         *)
(* hecke_alg with image in mA kills.                                         *)
(* ------------------------------------------------------------------------- *)

let JZERO_HECKE_TORSION_NONTRIVIAL = prove
 (`!(k:A ring) (h:real->A) M p mA.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime p /\
        hecke_operators_commute_bar k h M /\
        maximal_ideal (gamma0_hecke_algebra M {}) mA /\
        ring_of_num (gamma0_hecke_algebra M {}) p IN mA
        ==> ?x. x IN group_carrier (jzero k h M) /\
                ~(x = group_id (jzero k h M)) /\
                !t. t IN ring_carrier hecke_alg /\ gamma0_hecke_proj M t IN mA
                    ==> hecke_module_bar k h M t x = group_id (jzero k h M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `p:num`]
    JZERO_TORSION_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `jz = jzero (k:A ring) h M` THEN
  ABBREV_TAC `hm = hecke_module_bar (k:A ring) h M` THEN
  (* The classes of order p: the kernel w of the scalar p. *)
  MP_TAC(ISPECL
   [`hecke_alg`; `jz:mg_jzero_class group`;
    `hm:((num->num)->int)->mg_jzero_class->mg_jzero_class`;
    `ring_of_num hecke_alg p`] SUBMODULE_KERNEL_SMUL) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  SUBGOAL_THEN
   `group_kernel (jz,jz)
      ((hm:((num->num)->int)->mg_jzero_class->mg_jzero_class)
       (ring_of_num hecke_alg p)) =
    {y | y IN group_carrier jz /\ group_pow jz y p = group_id jz}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
    DISCH_TAC THEN FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `w = {y | y IN group_carrier jz /\
             group_pow jz y p = group_id (jz:mg_jzero_class group)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN (w:mg_jzero_class->bool) <=>
        y IN group_carrier jz /\ group_pow jz y p = group_id jz`
  (LABEL_TAC "wm") THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `jz:mg_jzero_class group`;
    `hm:((num->num)->int)->mg_jzero_class->mg_jzero_class`;
    `w:mg_jzero_class->bool`] MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier (subgroup_generated jz (w:mg_jzero_class->bool)) = w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  ABBREV_TAC
   `m = {t | t IN ring_carrier hecke_alg /\
             gamma0_hecke_proj M t IN
             (mA:((complex->complex)->complex->complex)->bool)}` THEN
  SUBGOAL_THEN `maximal_ideal hecke_alg (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC HECKE_ALG_MAXIMAL_IDEAL_PREIMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `hm:((num->num)->int)->mg_jzero_class->mg_jzero_class`;
    `m:((num->num)->int)->bool`;
    `subgroup_generated jz (w:mg_jzero_class->bool)`]
    MODULE_FINITE_IDEAL_TORSION_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:(num->num)->int`; `i:(num->num)->int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
      (LABEL_TAC "kill"))) THEN
    EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`M:num`; `mA:((complex->complex)->complex->complex)->bool`]
      GAMMA0_PERIOD_LATTICE_MAXIMAL_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `M:num` GAMMA0_PERIOD_LATTICE_MODULE) THEN
    ASM_REWRITE_TAC[gamma0_period_lattice_module] THEN
    DISCH_THEN(LABEL_TAC "lm") THEN
    LABEL_TAC "ph" (SPEC `M:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
    SUBGOAL_THEN
     `gamma0_hecke_proj M a IN ring_carrier (gamma0_hecke_algebra M {}) /\
      gamma0_hecke_proj M i IN ring_carrier (gamma0_hecke_algebra M {})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM GAMMA0_HECKE_PROJ_IMAGE] THEN CONJ_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[module_ideal_product] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `u:(complex->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `M:num`; `p:num`; `a:(num->num)->int`;
      `i:(num->num)->int`; `u:(complex->complex)->complex`]
      JZERO_TORSION_KILLER_LATTICE_DECOMPOSITION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(complex->complex)->complex`
     (X_CHOOSE_THEN `w':(complex->complex)->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         SUBST1_TAC)))) THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`gamma0_hecke_algebra M {}`;
        `(gamma0_period_lattice_group M,gamma0_period_lattice_hecke_end M)`;
        `{gamma0_period_lattice_hecke_end M c x | c,x |
          c IN (mA:((complex->complex)->complex->complex)->bool) /\
          x IN group_carrier (gamma0_period_lattice_group M)}`]
        SUBMODULE_MODULE_SPAN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP);
      ALL_TAC] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
    (CONJ_TAC THENL
      [USE_THEN "lm" (MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
       ASM_REWRITE_TAC[RING_OF_NUM];
       REWRITE_TAC[IN_ELIM_THM]]) THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_of_num (gamma0_hecke_algebra M {}) p`;
        `v:(complex->complex)->complex`];
      MAP_EVERY EXISTS_TAC
       [`gamma0_hecke_proj M i`; `w':(complex->complex)->complex`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:mg_jzero_class` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:mg_jzero_class` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:(num->num)->int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "m" THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The embedding at a maximal ideal mS of the Hecke algebra of the cusp      *)
(* forms away from a set sp of primes that holds p and the T_l - a_l, l      *)
(* outside M and sp: the ideal m of hecke_alg over mS, a class of J_0(M)     *)
(* other than 0 that m kills (the support), and                              *)
(* EXISTS_TORSION_EMBEDDING_OF_CONGRUENCES (FLT/torsionembedding.ml)         *)
(* with a finite set s outside of which the good primes are outside M and    *)
(* sp; the quadratic relation of a Frobenius element on J_0(M) is            *)
(* FROBENIUS_QUADRATIC_JZERO (FLT/mg_j0_frobquad.ml).                        *)
(* ------------------------------------------------------------------------- *)

let JZERO_TORSION_EMBEDDING_OF_HECKE_MAXIMAL_IDEAL = prove
 (`!(k:A ring) (h:real->A) a1 a2 a3 a4 a6 p M sp s mS.
        qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
        prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
        ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p /\ ~(M = 0) /\
        hecke_operators_commute_bar k h M /\ FINITE s /\
        (!l. prime l /\ ~(l IN s) /\ ec_good_prime_for (a1,a2,a3,a4,a6) l
             ==> ~(l divides M) /\ ~(l IN sp)) /\
        maximal_ideal (gamma0_hecke_algebra M sp) mS /\
        ring_of_num (gamma0_hecke_algebra M sp) p IN mS /\
        (!l. prime l /\ ~(l divides M) /\ ~(l IN sp)
             ==> ring_sub (gamma0_hecke_algebra M sp) (heckerest M (hecke l 2))
                   (ring_of_int (gamma0_hecke_algebra M sp)
                      (ec_ap (a1,a2,a3,a4,a6) l)) IN mS)
        ==> ?m iota.
              maximal_ideal hecke_alg m /\ ring_of_num hecke_alg p IN m /\
              (!l. prime l /\ ~(l divides M) /\ ~(l IN sp)
                   ==> ring_sub hecke_alg (hecke_gen l)
                         (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) l))
                       IN m) /\
              group_homomorphism
               (subgroup_generated
                 (ec_group (k,ring_of_int k a1,ring_of_int k a2,
                            ring_of_int k a3,ring_of_int k a4,
                            ring_of_int k a6))
                 (ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                           ring_of_int k a3,ring_of_int k a4,
                           ring_of_int k a6) p),
                jzero k h M) iota /\
              (!R R'. R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                                    ring_of_int k a3,ring_of_int k a4,
                                    ring_of_int k a6) p /\
                      R' IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                                     ring_of_int k a3,ring_of_int k a4,
                                     ring_of_int k a6) p /\
                      iota R = iota R'
                      ==> R = R') /\
              (!sg R. sg IN group_carrier
                              (galois_group (subfield_generated k {},k) I) /\
                      R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                                    ring_of_int k a3,ring_of_int k a4,
                                    ring_of_int k a6) p
                      ==> iota (ec_map sg R) = mg_jzero_act k sg (iota R)) /\
              (!R. R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                                 ring_of_int k a3,ring_of_int k a4,
                                 ring_of_int k a6) p
                   ==> iota R IN
                       hecke_torsion (jzero k h M,hecke_module_bar k h M) m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `prime 0` THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  (* The maximal ideal m of hecke_alg over mS. *)
  MP_TAC(SPECL
   [`M:num`; `sp:num->bool`;
    `mS:((complex->complex)->complex->complex)->bool`]
    GAMMA0_HECKE_ALGEBRA_MAXIMAL_IDEAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `mA:((complex->complex)->complex->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ms"))) THEN
  ABBREV_TAC
   `m = {t | t IN ring_carrier hecke_alg /\
             gamma0_hecke_proj M t IN
             (mA:((complex->complex)->complex->complex)->bool)}` THEN
  SUBGOAL_THEN `maximal_ideal hecke_alg (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN MATCH_MP_TAC HECKE_ALG_MAXIMAL_IDEAL_PREIMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num hecke_alg p IN (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    REWRITE_TAC[SPECL [`M:num`; `sp:num->bool`] GAMMA0_HECKE_PROJ_OF_NUM] THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M) /\ ~(l IN sp)
        ==> ring_sub hecke_alg (hecke_gen l)
              (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) l)) IN
            (m:((num->num)->int)->bool)`
  (LABEL_TAC "cong") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN EXPAND_TAC "m" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_OF_INT] THEN
      ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SPECL [`M:num`; `sp:num->bool`]
      GAMMA0_HECKE_PROJ_GEN_SUB_OF_INT] THEN
    SUBGOAL_THEN
     `ring_sub (gamma0_hecke_algebra M sp) (heckerest M (hecke l 2))
        (ring_of_int (gamma0_hecke_algebra M sp)
           (ec_ap (a1,a2,a3,a4,a6) l)) IN
      ring_carrier (gamma0_hecke_algebra M sp)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_OF_INT] THEN
      MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* The support: a class x0 other than 0 that m kills. *)
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `M:num`; `p:num`;
    `mA:((complex->complex)->complex->complex)->bool`]
    JZERO_HECKE_TORSION_NONTRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`M:num`; `{}:num->bool`; `p:num`]
      GAMMA0_HECKE_PROJ_OF_NUM) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `ring_of_num hecke_alg p IN (m:((num->num)->int)->bool)` THEN
    EXPAND_TAC "m" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:mg_jzero_class` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(x0:mg_jzero_class) IN
    hecke_torsion (jzero (k:A ring) h M,hecke_module_bar k h M) m`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN EXPAND_TAC "m" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(hecke_torsion (jzero (k:A ring) h M,hecke_module_bar k h M) m =
      {group_id (jzero k h M)})`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `(x0:mg_jzero_class) IN {group_id (jzero (k:A ring) h M)}` THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  (* The antecedents of the embedding theorem. *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`]
    JZERO_GALOIS_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `p:num`]
    FROBENIUS_QUADRATIC_JZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `p:num`;
                 `m:((num->num)->int)->bool`]
    JZERO_HECKE_TORSION_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN s) /\ ec_good_prime_for (a1,a2,a3,a4,a6) l
        ==> ring_sub hecke_alg (hecke_gen l)
              (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) l)) IN
            (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "cong" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `!l. prime l /\ ~(l IN s) /\ ec_good_prime_for (a1,a2,a3,a4,a6) l
          ==> ~(l divides M) /\ ~(l IN sp)` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `m:((num->num)->int)->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EXISTS_TORSION_EMBEDDING_OF_CONGRUENCES THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `s:num->bool`] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* REALIZATION. For an odd prime p, a model with nonzero discriminant whose  *)
(* p-torsion is irreducible, and a level M <> 0 with RM(M): a maximal ideal  *)
(* m of hecke_alg that holds p and T_l - a_l at the good primes l outside    *)
(* M p, and an injective homomorphism iota of the p-torsion of the curve     *)
(* into the m-torsion of J_0(M) that commutes with the automorphisms of k.   *)
(* It serves at M = N p (the step at p) and at M = N q (Mazur's principle    *)
(* at q).                                                                    *)
(* RM(M) stands for ec_residually_modular_of_level (a1,a2,a3,a4,a6) p M. The *)
(* proof: a curve that is residually modular of the level M gives a maximal  *)
(* ideal of the Hecke algebra away from the set of the primes that are bad,  *)
(* equal to p or in the level                                                *)
(* (EC_RESIDUALLY_MODULAR_OF_LEVEL_IFF_EXISTS_HECKE_MAXIMAL_IDEAL of         *)
(* FLT/ecresmodhecke.ml); the good primes outside the finite set of p        *)
(* and the divisors of M are outside that set.                               *)
(* ------------------------------------------------------------------------- *)

let MG_RB_REAL = prove
 (`!(k:A ring) (h:real->A) (a1:int) (a2:int) (a3:int) (a4:int) (a6:int)
    (p:num) (M:num).
       qbar_setting k /\ ring_homomorphism (rational_field,k) h /\
       prime p /\ ~(p = 2) /\
       ~(ec_disc(integer_ring,a1,a2,a3,a4,a6) = &0) /\
       ec_mod_rep_irreducible k (a1,a2,a3,a4,a6) p /\
       ~(M = 0) /\ ec_residually_modular_of_level (a1,a2,a3,a4,a6) p M
       ==> ?m iota.
             maximal_ideal hecke_alg m /\ ring_of_num hecke_alg p IN m /\
             (!l. prime l /\ ec_good_prime_for (a1,a2,a3,a4,a6) l /\
                  ~(l divides M) /\ ~(l = p)
                  ==> ring_sub hecke_alg (hecke_gen l)
                        (ring_of_int hecke_alg (ec_ap (a1,a2,a3,a4,a6) l))
                      IN m) /\
             group_homomorphism
              (subgroup_generated
                (ec_group (k,ring_of_int k a1,ring_of_int k a2,
                           ring_of_int k a3,ring_of_int k a4,
                           ring_of_int k a6))
                (ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                          ring_of_int k a3,ring_of_int k a4,
                          ring_of_int k a6) p),
               jzero k h M) iota /\
             (!R R'. R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                                   ring_of_int k a3,ring_of_int k a4,
                                   ring_of_int k a6) p /\
                     R' IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                                    ring_of_int k a3,ring_of_int k a4,
                                    ring_of_int k a6) p /\
                     iota R = iota R'
                     ==> R = R') /\
             (!sg R. sg IN group_carrier
                             (galois_group (subfield_generated k {},k) I) /\
                     R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                                   ring_of_int k a3,ring_of_int k a4,
                                   ring_of_int k a6) p
                     ==> iota (ec_map sg R) = mg_jzero_act k sg (iota R)) /\
             (!R. R IN ec_tors (k,ring_of_int k a1,ring_of_int k a2,
                                ring_of_int k a3,ring_of_int k a4,
                                ring_of_int k a6) p
                  ==> iota R IN
                      hecke_torsion (jzero k h M,hecke_module_bar k h M) m)`,
  GEN_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`] CB1_J0_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(a1:int,a2:int,a3:int,a4:int,a6:int)`; `p:num`; `M:num`]
    EC_RESIDUALLY_MODULAR_OF_LEVEL_IFF_EXISTS_HECKE_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `mS:((complex->complex)->complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `a1:int`; `a2:int`; `a3:int`; `a4:int`;
    `a6:int`; `p:num`; `M:num`;
    `{l | ~ec_good_prime_for (a1,a2,a3,a4,a6) l \/ l = p \/ l divides M}`;
    `p INSERT {l | l divides M}`;
    `mS:((complex->complex)->complex->complex)->bool`]
    JZERO_TORSION_EMBEDDING_OF_HECKE_MAXIMAL_IDEAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FINITE_INSERT; IN_INSERT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN GEN_TAC THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

the_interface := mg_rb_real_saved_interface;;
type_invention_error := mg_rb_real_saved_tie;;
