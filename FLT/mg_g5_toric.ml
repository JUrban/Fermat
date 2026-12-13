(* ========================================================================= *)
(* A NEWFORM OF WEIGHT 2 AT A PRIME q THAT DIVIDES ITS LEVEL ONCE: THE LINE  *)
(* OF THE DISPLACEMENTS UNDER THE INERTIA GROUP AT q IN A LATTICE OF THE     *)
(* TATE MODULE OF J_0(N q).                                                  *)
(*                                                                           *)
(* k is an algebraic closure of the rationals (through h), N is prime to the *)
(* prime q, lam is a prime other than q, (v,m) a place of k over q, f a      *)
(* normalized newform of weight 2 and level N q, O a complete discrete       *)
(* valuation ring of characteristic 0 with lam in its maximal ideal, rc a    *)
(* representation of the Galois group in GL_2(O) and lat a saturated lattice *)
(* of O^2 in a power of the Tate module of J_0(N q) at lam on which the      *)
(* Galois group acts through rc, the Hecke operator at q through an integer  *)
(* a among 0, 1, -1, and which the eigen-ideal of f kills; a Frobenius       *)
(* element at (v,m) has determinant q.                                       *)
(*                                                                           *)
(*  - MG_G5_ABQ_TOWER_TRIVIAL: for the subgroups fin n of J_0(N q) and the   *)
(*    maps abq n from fin n to J_0(N) x J_0(N) of the statement on the toric *)
(*    and the finite part at q (stable under the Hecke algebra, compatible   *)
(*    in n, commuting with the Hecke operators at the primes not dividing    *)
(*    N q): a tower wt n in fin (lam^n) with wt (n + 1)^lam = wt n that the  *)
(*    eigen-ideal of f kills goes to the identity under every abq (lam^n).   *)
(*    Otherwise one of the two components gives a tower in J_0(N) that is    *)
(*    not trivial; the subgroup that it generates is divisible               *)
(*    (ABELIAN_GROUP_PRIME_TOWER_DIVISIBLE) and killed by the eigen-ideal    *)
(*    (HECKE_ALG_SMUL_COMM_ON_SUBGROUP_OF_FORALL_GEN), so the eigensystem of *)
(*    f occurs at the level N, which a newform of level N q excludes.        *)
(*  - MG_G5_TORIC_LINE: some element of the inertia group at (v,m) moves a   *)
(*    vector; a is 1 or -1; and there is a matrix P with invertible          *)
(*    determinant whose first column spans a line that a set dg of elements  *)
(*    normalizing the inertia group keeps, that the inertia group fixes,     *)
(*    that contains s x - x for s in the inertia group, on which a Frobenius *)
(*    element acts by a q and modulo which it acts by a. (If the inertia     *)
(*    group fixed every vector, the points of c x would lie in the finite    *)
(*    part and, by the first theorem, in the toric part, where a Frobenius   *)
(*    element is q times the Hecke operator at q: it would be the scalar a q *)
(*    with determinant q q a a, not q.)                                      *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_g5_toric_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_atq.ml";;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/toricdichotomy.ml";;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;
type_invention_error := false;;
needs "FLT/mf_newformnotions.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_eigenplane_good.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_g5_lattice.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/finabelian.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/eiskernelkills.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/ml_inputs_transport.ml";;
type_invention_error := true;;

let mg_g5_toric_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* The elements of J_0 over a field on Q (for this file only).               *)

new_type_abbrev("mgt_jz",
 `:((((1->num)->Q)#((1->num)->Q)->bool)->bool)frag->bool`);;

(* ------------------------------------------------------------------------- *)
(* A tower in the finite part that the eigen-ideal kills has trivial image   *)
(* in J_0(N) x J_0(N).                                                       *)
(* ------------------------------------------------------------------------- *)

let MG_G5_ABQ_TOWER_TRIVIAL = prove
 (`!(k:Q ring) (h:real->Q) N q lam (f:complex->complex)
    (fin:num->mgt_jz->bool) (abq:num->mgt_jz->mgt_jz#mgt_jz)
    (wt:num->mgt_jz).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ prime lam /\ ~(q = lam) /\
     newform (N * q) 2 f /\ qcoefficient (&1) f 1 = Cx(&1) /\
     (!n. fin n subgroup_of jzero k h (N * q)) /\
     (!n t x. t IN ring_carrier hecke_alg /\ x IN fin n
              ==> hecke_module_bar k h (N * q) t x IN fin n) /\
     (!n. coprime(n,q)
          ==> group_homomorphism
               (subgroup_generated (jzero k h (N * q)) (fin n),
                prod_group (jzero k h N) (jzero k h N)) (abq n)) /\
     (!n n2 x. coprime(n,q) /\ coprime(n2,q) /\ x IN fin n /\ x IN fin n2
               ==> abq n2 x = abq n x) /\
     (!n l x. coprime(n,q) /\ prime l /\ ~(l divides N * q) /\ x IN fin n
              ==> abq n (hecke_module_bar k h (N * q) (hecke_gen l) x) =
                  (hecke_module_bar k h N (hecke_gen l) (FST(abq n x)),
                   hecke_module_bar k h N (hecke_gen l) (SND(abq n x)))) /\
     (!n. wt n IN fin (lam EXP n) /\ wt n IN fin (lam EXP (n + 1))) /\
     (!n. group_pow (jzero k h (N * q)) (wt (n + 1)) lam = wt n) /\
     (!n. group_pow (jzero k h (N * q)) (wt n) (lam EXP n) =
          group_id (jzero k h (N * q))) /\
     (!t n. t IN ring_carrier hecke_alg /\
            t IN eigen_ideal complex_ring (\l. qcoefficient (&1) f l)
            ==> hecke_module_bar k h (N * q) t (wt n) =
                group_id (jzero k h (N * q)))
     ==> !n. abq (lam EXP n) (wt n) =
             group_id (prod_group (jzero k h N) (jzero k h N))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["acf"; "alg"; "nz"; "pq"; "qn"; "pl"; "ql"; "nf"; "a1"; "fsub"; "t7";
    "t9"; "t11"; "t12"; "wf"; "wp"; "wk"; "kil"]) THEN
  SUBGOAL_THEN
   `field (k:Q ring) /\ ring_homomorphism (rational_field,k) (h:real->Q)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fld") (LABEL_TAC "hom")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      USE_THEN "acf" ACCEPT_TAC;
      USE_THEN "alg" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [algebraic_extension]) THEN
      REWRITE_TAC[field_extension] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  USE_THEN "fld" (fun fld ->
    LABEL_TAC "mq" (ISPECL [`h:real->Q`; `N * q`]
      (MATCH_MP MODULE_HECKE_MODULE_BAR fld)) THEN
    LABEL_TAC "mn" (ISPECL [`h:real->Q`; `N:num`]
      (MATCH_MP MODULE_HECKE_MODULE_BAR fld))) THEN
  SUBGOAL_THEN `!n. coprime(lam EXP n,q)` (LABEL_TAC "cop") THENL
   [GEN_TAC THEN REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
    mg_line_cong_uses ["pl"; "pq"] REWRITE_TAC THEN
    USE_THEN "ql" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n0:num` THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_THEN(LABEL_TAC "ne") THEN
  (* one of the two components is not the identity *)
  SUBGOAL_THEN
   `?pr:mgt_jz#mgt_jz->mgt_jz.
        (pr = FST \/ pr = SND) /\
        ~(pr ((abq:num->mgt_jz->mgt_jz#mgt_jz) (lam EXP n0) (wt n0)) =
          group_id (jzero (k:Q ring) (h:real->Q) N))`
  (X_CHOOSE_THEN `pr:mgt_jz#mgt_jz->mgt_jz`
    (CONJUNCTS_THEN2 (LABEL_TAC "prc") (LABEL_TAC "prn"))) THENL
   [USE_THEN "ne" MP_TAC THEN REWRITE_TAC[PROD_GROUP] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[PAIR_EQ; DE_MORGAN_THM] THEN STRIP_TAC THENL
     [EXISTS_TAC `FST:mgt_jz#mgt_jz->mgt_jz`;
      EXISTS_TAC `SND:mgt_jz#mgt_jz->mgt_jz`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (prod_group (jzero k h N) (jzero k h N),jzero (k:Q ring) (h:real->Q) N)
     (pr:mgt_jz#mgt_jz->mgt_jz) /\
    (!(u:mgt_jz->mgt_jz) a b. pr (u a,u b) = u (pr (a,b)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "prh") (LABEL_TAC "pre")) THENL
   [USE_THEN "prc" (DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_FST; GROUP_HOMOMORPHISM_SND; FST; SND];
    ALL_TAC] THEN
  (* the composite homomorphisms from the finite parts to J_0(N) *)
  SUBGOAL_THEN
   `!n. group_homomorphism
         (subgroup_generated (jzero (k:Q ring) (h:real->Q) (N * q))
            (fin (lam EXP n)),jzero k h N)
         ((pr:mgt_jz#mgt_jz->mgt_jz) o
          (abq:num->mgt_jz->mgt_jz#mgt_jz) (lam EXP n))`
  (LABEL_TAC "phh") THENL
   [GEN_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `prod_group (jzero (k:Q ring) (h:real->Q) N) (jzero k h N)` THEN
    USE_THEN "prh" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "t9" MATCH_MP_TAC THEN
    USE_THEN "cop" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_carrier
         (subgroup_generated (jzero (k:Q ring) (h:real->Q) (N * q))
            ((fin:num->mgt_jz->bool) n)) = fin n`
  (LABEL_TAC "fcar") THENL
   [GEN_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    USE_THEN "fsub" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the tower in J_0(N) *)
  SUBGOAL_THEN
   `!n. (pr:mgt_jz#mgt_jz->mgt_jz)
          ((abq:num->mgt_jz->mgt_jz#mgt_jz) (lam EXP n)
             (group_id (jzero (k:Q ring) (h:real->Q) (N * q)))) =
        group_id (jzero k h N)`
  (LABEL_TAC "tw0") THENL
   [GEN_TAC THEN
    USE_THEN "phh" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism] o SPEC `n:num`) THEN
    REWRITE_TAC[o_THM; CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (pr:mgt_jz#mgt_jz->mgt_jz)
          ((abq:num->mgt_jz->mgt_jz#mgt_jz) (lam EXP n) (wt n)) IN
        group_carrier (jzero (k:Q ring) (h:real->Q) N)`
  (LABEL_TAC "tw1") THENL
   [GEN_TAC THEN
    USE_THEN "phh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism] o SPEC `n:num`) THEN
    USE_THEN "fcar" (fun th ->
      REWRITE_TAC[th; SUBSET; FORALL_IN_IMAGE; o_THM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "wf" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow (jzero (k:Q ring) (h:real->Q) N)
          ((pr:mgt_jz#mgt_jz->mgt_jz)
             ((abq:num->mgt_jz->mgt_jz#mgt_jz) (lam EXP (n + 1))
                (wt (n + 1)))) lam =
        pr (abq (lam EXP n) (wt n))`
  (LABEL_TAC "tw2") THENL
   [GEN_TAC THEN USE_THEN "phh" (MP_TAC o SPEC `n + 1`) THEN
    DISCH_THEN(MP_TAC o SPECL [`(wt:num->mgt_jz) (n + 1)`; `lam:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    USE_THEN "fcar" (fun th ->
      REWRITE_TAC[th; o_THM; GROUP_POW_SUBGROUP_GENERATED]) THEN
    USE_THEN "wf" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "wp" (fun th -> REWRITE_TAC[th]) THEN
    AP_TERM_TAC THEN USE_THEN "t11" MATCH_MP_TAC THEN
    USE_THEN "cop" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "wf" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_pow (jzero (k:Q ring) (h:real->Q) N)
          ((pr:mgt_jz#mgt_jz->mgt_jz)
             ((abq:num->mgt_jz->mgt_jz#mgt_jz) (lam EXP n) (wt n)))
          (lam EXP n) =
        group_id (jzero k h N)`
  (LABEL_TAC "tw3") THENL
   [GEN_TAC THEN USE_THEN "phh" (MP_TAC o SPEC `n:num`) THEN
    DISCH_THEN(MP_TAC o SPECL [`(wt:num->mgt_jz) n`; `lam EXP n`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    USE_THEN "fcar" (fun th ->
      REWRITE_TAC[th; o_THM; GROUP_POW_SUBGROUP_GENERATED]) THEN
    USE_THEN "wf" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "wk" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "tw0" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`jzero (k:Q ring) (h:real->Q) N`;
    `\n. (pr:mgt_jz#mgt_jz->mgt_jz)
           ((abq:num->mgt_jz->mgt_jz#mgt_jz) (lam EXP n) (wt n))`;
    `lam:num`]
   (INST_TYPE [`:mgt_jz`,`:B`] ABELIAN_GROUP_PRIME_TOWER_DIVISIBLE))) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["pl"; "tw1"; "tw2"; "tw3"] REWRITE_TAC THEN
    EXISTS_TAC `n0:num` THEN USE_THEN "prn" ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `dv = group_carrier
          (subgroup_generated (jzero (k:Q ring) (h:real->Q) N)
            (IMAGE (\n. (pr:mgt_jz#mgt_jz->mgt_jz)
                          ((abq:num->mgt_jz->mgt_jz#mgt_jz) (lam EXP n)
                             (wt n))) (:num)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1")
   (CONJUNCTS_THEN2 (LABEL_TAC "d2") (LABEL_TAC "d3"))) THEN
  (* the eigensystem of f occurs at the level N *)
  MP_TAC(ISPECL
   [`k:Q ring`; `h:real->Q`; `N:num`; `q:num`; `f:complex->complex`;
    `dv:mgt_jz->bool`] MG_GOOD_EIGENSYSTEM_OCCURS_AT_OF_DIVISIBLE) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["acf"; "alg"; "nz"; "d1"; "d2"] REWRITE_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pq" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC HECKE_INPUTS_ALONG_OF_PRIME THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `N:num`] CB1_J0_COMM) THEN
      ANTS_TAC THENL
       [mg_line_cong_uses ["acf"; "alg"; "nz"] REWRITE_TAC;
        DISCH_THEN ACCEPT_TAC];
      MATCH_MP_TAC NORMNEW_GAMMA0_NORMALIZED_EIGENFORM THEN
      ASM_REWRITE_TAC[normnew; MULT_EQ_0; ARITH] THEN
      USE_THEN "pq" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
      EXPAND_TAC "dv" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
      MAP_EVERY X_GEN_TAC [`t:(num->num)->int`; `y:mgt_jz`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `t IN ring_carrier hecke_alg` ASSUME_TAC THENL
       [REWRITE_TAC[hecke_alg] THEN MATCH_MP_TAC POLY_RING_MONO THEN
        EXISTS_TAC `{l | prime l /\ ~(l divides N * q)}` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        ALL_TAC] THEN
      USE_THEN "d3" (MP_TAC o SPECL
       [`jzero (k:Q ring) (h:real->Q) N`;
        `hecke_module_bar (k:Q ring) (h:real->Q) N t`]) THEN
      ANTS_TAC THENL
       [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`hecke_alg`; `jzero (k:Q ring) (h:real->Q) N`;
          `hecke_module_bar (k:Q ring) (h:real->Q) N`;
          `t:(num->num)->int`] MODULE_HOMOMORPHISM_SCALAR) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        SIMP_TAC[module_homomorphism];
        ALL_TAC] THEN
      X_GEN_TAC `n:num` THEN
      MP_TAC(ISPECL
       [`jzero (k:Q ring) (h:real->Q) (N * q)`;
        `hecke_module_bar (k:Q ring) (h:real->Q) (N * q)`;
        `jzero (k:Q ring) (h:real->Q) N`;
        `hecke_module_bar (k:Q ring) (h:real->Q) N`;
        `{l | prime l /\ ~(l divides N * q)}`;
        `(fin:num->mgt_jz->bool) (lam EXP n)`;
        `(pr:mgt_jz#mgt_jz->mgt_jz) o
         (abq:num->mgt_jz->mgt_jz#mgt_jz) (lam EXP n)`]
       HECKE_ALG_SMUL_COMM_ON_SUBGROUP_OF_FORALL_GEN) THEN
      ANTS_TAC THENL
       [mg_line_cong_uses ["mq"; "mn"; "fsub"; "phh"] REWRITE_TAC THEN
        REPEAT CONJ_TAC THENL
         [SET_TAC[];
          REPEAT STRIP_TAC THEN USE_THEN "t7" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          MAP_EVERY X_GEN_TAC [`l:num`; `x:mgt_jz`] THEN
          REWRITE_TAC[IN_ELIM_THM; o_THM] THEN STRIP_TAC THEN
          USE_THEN "t12" (MP_TAC o SPECL
           [`lam EXP n`; `l:num`; `x:mgt_jz`]) THEN
          ANTS_TAC THENL
           [USE_THEN "cop" (fun th -> ASM_REWRITE_TAC[th]);
            DISCH_THEN SUBST1_TAC] THEN
          USE_THEN "pre" (fun th -> REWRITE_TAC[th; PAIR])];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`t:(num->num)->int`; `(wt:num->mgt_jz) n`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "wf" (fun th -> REWRITE_TAC[th]);
        ALL_TAC] THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "kil" (MP_TAC o SPECL [`t:(num->num)->int`; `n:num`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "tw0" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  (* which a newform of level N q excludes *)
  DISCH_TAC THEN
  SUBGOAL_THEN `gamma0_is_newform (N * q) 2 (f:complex->complex)`
  MP_TAC THENL
   [MP_TAC(SPECL [`N * q`; `2`; `f:complex->complex`]
      GAMMA0_IS_NEWFORM_IFF_NORMNEW) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MULT_EQ_0; ARITH] THEN
      USE_THEN "nz" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pq" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[normnew] THEN
      mg_line_cong_uses ["nf"; "a1"] REWRITE_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GAMMA0_IS_NEWFORM_GOOD_EIGENSYSTEM] THEN
  DISCH_THEN(MP_TAC o SPEC `N:num` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `1`; `q:num`] EQ_MULT_LCANCEL) THEN
  REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  USE_THEN "pq" MP_TAC THEN REWRITE_TAC[PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* An integer among 0, 1, -1 and a prime q: (a q)(a q) is not q.             *)
(* ------------------------------------------------------------------------- *)

let MG_G5_SCALAR_DET_NE = prove
 (`!(a:int) q.
        (a = &0 \/ a = &1 \/ a = -- &1) /\ 2 <= q
        ==> ~((a * &q) * (a * &q) = &q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_LID; INT_MUL_LNEG; INT_MUL_RNEG;
                  INT_NEG_NEG; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
  TRY(MP_TAC(SPECL [`q:num`; `q:num`; `1`] EQ_MULT_LCANCEL) THEN
      REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE LINE.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MG_G5_TORIC_LINE = prove
 (`!(k:Q ring) (h:real->Q) (O:B ring) j N q lam v m (f:complex->complex)
    (rc:(Q->Q)->B^2^2) d (lat:(num->B)->num->num->mgt_jz) (a:int)
    (dg:(Q->Q)->bool).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ prime lam /\ ~(q = lam) /\
     valuation_lies_over k (v,m) q /\
     newform (N * q) 2 f /\ qcoefficient (&1) f 1 = Cx(&1) /\
     DVR O /\ maximal_ideal O j /\ adically_complete O j /\
     ring_char O = 0 /\ ring_of_num O lam IN j /\
     group_homomorphism
      (galois_group (rational_field,k) h,general_linear_group O) rc /\
     (!sg. is_frobenius_at (rational_field,k) h (v,m) q sg
           ==> ring_matrix_det O (rc sg) = ring_of_num O q) /\
     (?sg. is_frobenius_at (rational_field,k) h (v,m) q sg) /\
     group_homomorphism
      (FST(free_module O {i:num | i < dimindex(:2)}),
       product_group {i:num | i < d}
         (\i. tate_module (jzero k h (N * q)) lam)) lat /\
     (!x n. x IN group_carrier
                  (FST(free_module O {i:num | i < dimindex(:2)}))
            ==> ((!i. i < d ==> lat x i n = group_id(jzero k h (N * q))) <=>
                 ?y. y IN group_carrier
                           (FST(free_module O {i:num | i < dimindex(:2)})) /\
                     x = SND(free_module O {i:num | i < dimindex(:2)})
                           (ring_of_num O (lam EXP n)) y)) /\
     (!sg x i n.
         sg IN group_carrier(galois_group(rational_field,k) h) /\
         x IN group_carrier
               (FST(free_module O {i:num | i < dimindex(:2)})) /\
         i < d
         ==> lat (matrix_action O rc sg x) i n =
             IMAGE (frag_extend
                     (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
                   (lat x i n)) /\
     (a = &0 \/ a = &1 \/ a = -- &1) /\
     (!x i n.
         x IN group_carrier
               (FST(free_module O {i:num | i < dimindex(:2)})) /\
         i < d
         ==> lat (SND(free_module O {i:num | i < dimindex(:2)})
                   (ring_of_int O a) x) i n =
             hecke_operator_along k h (N * q) q (lat x i n)) /\
     (!t x i n.
         t IN ring_carrier hecke_alg /\
         t IN eigen_ideal complex_ring (\l. qcoefficient (&1) f l) /\
         x IN group_carrier
               (FST(free_module O {i:num | i < dimindex(:2)})) /\
         i < d
         ==> hecke_module_bar k h (N * q) t (lat x i n) =
             group_id(jzero k h (N * q))) /\
     (!s. s IN dg ==> ring_matrix O (rc s)) /\
     (!e s. e IN dg /\
            s IN group_carrier
                  (inertia_group (rational_field,k) h
                     (subring_generated k v) m)
            ==> ?s'. s' IN group_carrier
                            (inertia_group (rational_field,k) h
                               (subring_generated k v) m) /\
                     ring_matrix_mul O (rc e) (rc s) =
                     ring_matrix_mul O (rc s') (rc e))
     ==> (?s x. s IN group_carrier
                      (inertia_group (rational_field,k) h
                         (subring_generated k v) m) /\
                ring_vector O x /\
                ~(ring_matrix_vector_mul O (rc s) x = x)) /\
         ?(P:B^2^2) ep.
           ((a = &1 /\ ep = ring_1 O) \/
            (a = -- &1 /\ ep = ring_neg O (ring_1 O))) /\
           ring_matrix O P /\ ring_unit O (ring_matrix_det O P) /\
           (!s. s IN dg
                ==> ring_matrix_vector_mul O (rc s) (lambda i. P$i$1) IN
                    ring_vector_line O (lambda i. P$i$1)) /\
           (!s. s IN group_carrier
                      (inertia_group (rational_field,k) h
                         (subring_generated k v) m)
                ==> ring_matrix_vector_mul O (rc s) (lambda i. P$i$1) =
                    (lambda i. P$i$1)) /\
           (!s x. s IN group_carrier
                        (inertia_group (rational_field,k) h
                           (subring_generated k v) m) /\
                  ring_vector O x
                  ==> ((lambda i. ring_sub O
                          ((ring_matrix_vector_mul O (rc s) x)$i)
                          (x$i)):B^2) IN
                      ring_vector_line O (lambda i. P$i$1)) /\
           (!s. is_frobenius_at (rational_field,k) h (v,m) q s
                ==> ring_matrix_vector_mul O (rc s) (lambda i. P$i$1) =
                    (lambda i. ring_mul O
                                (ring_mul O ep (ring_of_num O q))
                                (P$i$1))) /\
           (!s x. is_frobenius_at (rational_field,k) h (v,m) q s /\
                  ring_vector O x
                  ==> ((lambda i. ring_sub O
                          ((ring_matrix_vector_mul O (rc s) x)$i)
                          (ring_mul O ep (x$i))):B^2) IN
                      ring_vector_line O (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["acf"; "alg"; "nz"; "pq"; "qn"; "pl"; "ql"; "vlo"; "nf"; "a1"; "dvr";
    "max"; "cpl"; "ch0"; "pj"; "rhom"; "fdet"; "fex"; "lhom"; "sat"; "gal";
    "ac"; "uq"; "kill"; "dgm"; "cj"]) THEN
  SUBGOAL_THEN
   `field (k:Q ring) /\ ring_homomorphism (rational_field,k) (h:real->Q)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fld") (LABEL_TAC "hom")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      USE_THEN "acf" ACCEPT_TAC;
      USE_THEN "alg" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [algebraic_extension]) THEN
      REWRITE_TAC[field_extension] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  USE_THEN "fld" (fun fld ->
    LABEL_TAC "mq" (ISPECL [`h:real->Q`; `N * q`]
      (MATCH_MP MODULE_HECKE_MODULE_BAR fld))) THEN
  USE_THEN "mq" (LABEL_TAC "abq" o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "max" (LABEL_TAC "jid" o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  USE_THEN "dvr" (LABEL_TAC "dom" o MATCH_MP PID_IMP_INTEGRAL_DOMAIN o
    CONJUNCT1 o GEN_REWRITE_RULE I [DVR]) THEN
  SUBGOAL_THEN `!n. coprime(lam EXP n,q)` (LABEL_TAC "cop") THENL
   [GEN_TAC THEN REWRITE_TAC[COPRIME_LEXP] THEN DISJ1_TAC THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
    mg_line_cong_uses ["pl"; "pq"] REWRITE_TAC THEN
    USE_THEN "ql" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_operators_commute_bar (k:Q ring) (h:real->Q) (N * q)`
  (LABEL_TAC "comq") THENL
   [MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `N * q`] CB1_J0_COMM) THEN
    ANTS_TAC THENL
     [mg_line_cong_uses ["acf"; "alg"; "nz"] (fun ths ->
        REWRITE_TAC(MULT_EQ_0 :: ths)) THEN
      USE_THEN "pq" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ);
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`jzero (k:Q ring) (h:real->Q) (N * q)`; `lam:num`; `d:num`;
    `FST(free_module (O:B ring) {i:num | i < dimindex(:2)})`;
    `lat:(num->B)->num->num->mgt_jz`]
   TATE_MODULE_PRODUCT_LATTICE_LEVELS) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["abq"; "lhom"] REWRITE_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lev") (LABEL_TAC "homs")) THEN
  SUBGOAL_THEN
   `module (O:B ring)
      (FST(free_module O {i:num | i < dimindex(:2)}),
       SND(free_module O {i:num | i < dimindex(:2)}))`
  (LABEL_TAC "fmod") THENL
   [REWRITE_TAC[PAIR; MODULE_FREE_MODULE]; ALL_TAC] THEN
  ABBREV_TAC
   `ig = group_carrier
          (inertia_group (rational_field,k:Q ring) (h:real->Q)
             (subring_generated k v) m)` THEN
  SUBGOAL_THEN
   `(!s:Q->Q. s IN ig
              ==> s IN group_carrier
                        (galois_group (rational_field,k:Q ring)
                           (h:real->Q))) /\
    (!s:Q->Q. is_frobenius_at (rational_field,k:Q ring) (h:real->Q)
                (v,m) q s
              ==> s IN group_carrier(galois_group (rational_field,k) h))`
  (CONJUNCTS_THEN2 (LABEL_TAC "igg") (LABEL_TAC "fgg")) THENL
   [EXPAND_TAC "ig" THEN MESON_TAC[MLTT_GALOIS_SUBSETS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:Q->Q. s IN group_carrier
                    (galois_group (rational_field,k:Q ring) (h:real->Q))
             ==> ring_matrix (O:B ring) ((rc:(Q->Q)->B^2^2) s)`
  (LABEL_TAC "rcm") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (rational_field,k:Q ring) (h:real->Q)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the toric and the finite part at q *)
  MP_TAC(ISPECL
   [`k:Q ring`; `h:real->Q`; `N:num`; `q:num`; `v:Q->bool`; `m:Q->bool`]
   X0NQ_TORIC_FIN_TORSION) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["acf"; "alg"; "nz"; "pq"; "qn"; "vlo"] REWRITE_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(X_CHOOSE_THEN `toric:num->mgt_jz->bool`
   (X_CHOOSE_THEN `fin:num->mgt_jz->bool` (X_CHOOSE_THEN `c:num`
   (X_CHOOSE_THEN `abq:num->mgt_jz->mgt_jz#mgt_jz`
     (mg_line_cong_labels
       ["t1"; "t2"; "t3"; "t4"; "t5"; "t6"; "t7"; "t8"; "t9"; "t10"; "t11";
        "t12"; "t13"; "t14"]))))) THEN
  (* the toric vectors of the lattice *)
  MP_TAC(BETA_RULE(ISPECL
   [`jzero (k:Q ring) (h:real->Q) (N * q)`; `lam:num`; `q:num`; `d:num`;
    `O:B ring`; `j:B->bool`; `rc:(Q->Q)->B^2^2`;
    `lat:(num->B)->num->num->mgt_jz`;
    `\(sg:Q->Q). IMAGE (frag_extend
        (frag_of o IMAGE (laurent_coeffmap (k:Q ring,k) sg))):
       mgt_jz->mgt_jz`;
    `hecke_module_bar (k:Q ring) (h:real->Q) (N * q) (hecke_gen q)`;
    `toric:num->mgt_jz->bool`; `fin:num->mgt_jz->bool`;
    `ig:(Q->Q)->bool`;
    `{sg:Q->Q | is_frobenius_at (rational_field,k:Q ring) (h:real->Q)
                  (v,m) q sg}`;
    `ring_of_int (O:B ring) a`]
   SATURATED_LATTICE_TORIC_VECTORS)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "abq" ACCEPT_TAC;
      USE_THEN "jid" ACCEPT_TAC;
      USE_THEN "cpl" ACCEPT_TAC;
      USE_THEN "pj" ACCEPT_TAC;
      REWRITE_TAC[RING_OF_INT];
      USE_THEN "lhom" ACCEPT_TAC;
      USE_THEN "sat" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`s:Q->Q`; `x:num->B`; `i:num`; `n:num`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THENL
       [USE_THEN "igg" MATCH_MP_TAC; USE_THEN "fgg" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`x:num->B`; `i:num`; `n:num`] THEN STRIP_TAC THEN
      USE_THEN "uq" (MP_TAC o SPECL [`x:num->B`; `i:num`; `n:num`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC HECKE_MODULE_BAR_HECKE_GEN THEN
      mg_line_cong_uses ["fld"; "comq"; "pq"] REWRITE_TAC THEN
      USE_THEN "lev" (MP_TAC o SPECL [`x:num->B`; `i:num`; `n:num`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      GEN_TAC THEN USE_THEN "t1" (fun th -> REWRITE_TAC[th]);
      USE_THEN "t2" ACCEPT_TAC;
      USE_THEN "t3" ACCEPT_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "t5" ACCEPT_TAC;
      USE_THEN "t6" ACCEPT_TAC;
      USE_THEN "cop" ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor0") (LABEL_TAC "torw")) THEN
  (* some element of the inertia group moves a vector *)
  SUBGOAL_THEN
   `?s x. s IN ig /\ ring_vector (O:B ring) x /\
          ~(ring_matrix_vector_mul O ((rc:(Q->Q)->B^2^2) s) x = x)`
  (LABEL_TAC "ram") THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "triv" o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
    SUBGOAL_THEN
     `!s x. s IN ig /\
            x IN group_carrier
                  (FST(free_module (O:B ring) {i:num | i < dimindex(:2)}))
            ==> matrix_action O (rc:(Q->Q)->B^2^2) s x = x`
    (LABEL_TAC "fix") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[matrix_action] THEN
      USE_THEN "triv" (MP_TAC o SPECL
       [`s:Q->Q`; `shift_vector (x:num->B):B^2`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE THEN
      EXISTS_TAC `O:B ring` THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    (* the points of c x lie in the finite part *)
    SUBGOAL_THEN
     `!x i n.
        x IN group_carrier
              (FST(free_module (O:B ring) {i:num | i < dimindex(:2)})) /\
        i < d
        ==> (lat:(num->B)->num->num->mgt_jz)
              (SND(free_module O {i:num | i < dimindex(:2)})
                  (ring_of_num O c) x) i n =
            group_pow (jzero (k:Q ring) (h:real->Q) (N * q)) (lat x i n) c /\
            group_pow (jzero k h (N * q)) (lat x i n) c IN
            (fin:num->mgt_jz->bool) (lam EXP n) /\
            group_pow (jzero k h (N * q)) (lat x i n) c IN
            fin (lam EXP (n + 1))`
    (LABEL_TAC "finc") THENL
     [MAP_EVERY X_GEN_TAC [`x:num->B`; `i:num`; `n:num`] THEN STRIP_TAC THEN
      USE_THEN "lev" (MP_TAC o SPECL [`x:num->B`; `i:num`; `n:num`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      SUBGOAL_THEN
       `!sg. sg IN ig
             ==> IMAGE (frag_extend
                   (frag_of o IMAGE (laurent_coeffmap (k:Q ring,k) sg)))
                   ((lat:(num->B)->num->num->mgt_jz) x i n) = lat x i n`
      (LABEL_TAC "fp") THENL
       [X_GEN_TAC `sg:Q->Q` THEN DISCH_TAC THEN
        USE_THEN "gal" (MP_TAC o SPECL
         [`sg:Q->Q`; `x:num->B`; `i:num`; `n:num`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "igg" MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        USE_THEN "fix" (MP_TAC o SPECL [`sg:Q->Q`; `x:num->B`]) THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
        REFL_TAC;
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "fmod" (fun th ->
          ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL th]) THEN
        USE_THEN "homs" (MP_TAC o SPECL [`i:num`; `n:num`]) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`x:num->B`; `c:num`] o
          MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[];
        USE_THEN "t14" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "cop" (fun th -> REWRITE_TAC[th]);
        USE_THEN "t14" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "cop" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[EXP_ADD; EXP_1] THEN
        ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]];
      ALL_TAC] THEN
    (* and so in the toric part *)
    SUBGOAL_THEN
     `!x i n.
        x IN group_carrier
              (FST(free_module (O:B ring) {i:num | i < dimindex(:2)})) /\
        i < d
        ==> (lat:(num->B)->num->num->mgt_jz)
              (SND(free_module O {i:num | i < dimindex(:2)})
                  (ring_of_num O c) x) i n IN
            (toric:num->mgt_jz->bool) (lam EXP n)`
    (LABEL_TAC "allt") THENL
     [MAP_EVERY X_GEN_TAC [`x0:num->B`; `i0:num`; `n1:num`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `SND(free_module (O:B ring) {i:num | i < dimindex(:2)})
           (ring_of_num O c) x0 IN
        group_carrier(FST(free_module O {i:num | i < dimindex(:2)}))`
      (LABEL_TAC "cx") THENL
       [USE_THEN "fmod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
        ASM_REWRITE_TAC[RING_OF_NUM];
        ALL_TAC] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`k:Q ring`; `h:real->Q`; `N:num`; `q:num`; `lam:num`;
        `f:complex->complex`; `fin:num->mgt_jz->bool`;
        `abq:num->mgt_jz->mgt_jz#mgt_jz`;
        `\n. (lat:(num->B)->num->num->mgt_jz)
               (SND(free_module (O:B ring) {i:num | i < dimindex(:2)})
                   (ring_of_num O c) x0) i0 n`]
       MG_G5_ABQ_TOWER_TRIVIAL)) THEN
      ANTS_TAC THENL
       [mg_line_cong_uses
         ["acf"; "alg"; "nz"; "pq"; "qn"; "pl"; "ql"; "nf"; "a1"; "t7"; "t9";
          "t11"; "t12"] REWRITE_TAC THEN
        REPEAT CONJ_TAC THENL
         [GEN_TAC THEN USE_THEN "t1" (fun th -> REWRITE_TAC[th]);
          X_GEN_TAC `n:num` THEN
          USE_THEN "finc" (MP_TAC o SPECL
           [`x0:num->B`; `i0:num`; `n:num`]) THEN
          ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[th]);
          X_GEN_TAC `n:num` THEN
          MP_TAC(ISPECL
           [`jzero (k:Q ring) (h:real->Q) (N * q)`; `lam:num`; `d:num`;
            `FST(free_module (O:B ring) {i:num | i < dimindex(:2)})`;
            `lat:(num->B)->num->num->mgt_jz`]
           TATE_MODULE_PRODUCT_LATTICE_COMPONENT_POW) THEN
          ANTS_TAC THENL
           [mg_line_cong_uses ["abq"; "lhom"] REWRITE_TAC; ALL_TAC] THEN
          DISCH_THEN(MP_TAC o SPECL
           [`SND(free_module (O:B ring) {i:num | i < dimindex(:2)})
                (ring_of_num O c) x0`; `i0:num`; `n:num`; `1`]) THEN
          ANTS_TAC THENL
           [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[EXP_1]];
          X_GEN_TAC `n:num` THEN
          USE_THEN "lev" (MP_TAC o SPECL
           [`SND(free_module (O:B ring) {i:num | i < dimindex(:2)})
                (ring_of_num O c) x0`; `i0:num`; `n:num`]) THEN
          ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
          MAP_EVERY X_GEN_TAC [`t:(num->num)->int`; `n:num`] THEN
          STRIP_TAC THEN USE_THEN "kill" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o SPEC `n1:num`) THEN
      USE_THEN "finc" (MP_TAC o SPECL [`x0:num->B`; `i0:num`; `n1:num`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASSUME_TAC
       (REWRITE_RULE[GSYM(CONJUNCT1 th)] (CONJUNCT1(CONJUNCT2 th)))) THEN
      USE_THEN "t10" (MP_TAC o SPECL
       [`lam EXP n1`;
        `(lat:(num->B)->num->num->mgt_jz)
           (SND(free_module (O:B ring) {i:num | i < dimindex(:2)})
               (ring_of_num O c) x0) i0 n1`]) THEN
      ANTS_TAC THENL
       [USE_THEN "cop" (fun th -> ASM_REWRITE_TAC[th]);
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    (* so a Frobenius element is the scalar a q, of determinant (a q)(a q) *)
    USE_THEN "fex" (X_CHOOSE_THEN `fb:Q->Q` (LABEL_TAC "frf")) THEN
    SUBGOAL_THEN `ring_matrix (O:B ring) ((rc:(Q->Q)->B^2^2) fb)`
    (LABEL_TAC "frm") THENL
     [USE_THEN "rcm" MATCH_MP_TAC THEN USE_THEN "fgg" MATCH_MP_TAC THEN
      USE_THEN "frf" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:B^2. ring_vector O x
              ==> ring_matrix_vector_mul O ((rc:(Q->Q)->B^2^2) fb) x =
                  lambda i. ring_mul O
                              (ring_mul O (ring_of_int O a) (ring_of_num O q))
                              (x$i)`
    (LABEL_TAC "scal") THENL
     [X_GEN_TAC `x:B^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_VECTOR_SMUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`O:B ring`; `ring_of_num (O:B ring) c`] THEN
      USE_THEN "dom" (fun th ->
        REWRITE_TAC[th; RING_OF_NUM; RING_VECTOR_MATRIX_VECTOR_MUL]) THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "ch0" (fun th ->
          REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
        USE_THEN "t13" ACCEPT_TAC;
        UNDISCH_TAC `ring_vector (O:B ring) (x:B^2)` THEN
        REWRITE_TAC[ring_vector] THEN
        SIMP_TAC[LAMBDA_BETA; RING_MUL; RING_OF_INT; RING_OF_NUM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `unshift_vector (x:B^2) IN
        group_carrier(FST(free_module (O:B ring) {i:num | i < dimindex(:2)}))`
      (LABEL_TAC "ux") THENL
       [MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "torw" (MP_TAC o SPEC
       `SND(free_module (O:B ring) {i:num | i < dimindex(:2)})
           (ring_of_num O c) (unshift_vector (x:B^2))`) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "fmod" (fun th ->
            MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
          ASM_REWRITE_TAC[RING_OF_NUM];
          REPEAT STRIP_TAC THEN USE_THEN "allt" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `fb:Q->Q` o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [USE_THEN "frf" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->B)->B^2`) THEN
      REWRITE_TAC[SHIFT_VECTOR_MATRIX_ACTION; SHIFT_VECTOR_FREE_MODULE_SMUL;
                  SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
      MP_TAC(ISPECL
       [`O:B ring`; `(rc:(Q->Q)->B^2^2) fb`; `ring_of_num (O:B ring) c`;
        `x:B^2`] RING_MATRIX_VECTOR_MUL_LMUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM]; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `ring_vector (O:B ring) (x:B^2)` THEN
      REWRITE_TAC[ring_vector] THEN DISCH_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `!u1 u2 u3:B.
          u1 IN ring_carrier O /\ u2 IN ring_carrier O /\
          u3 IN ring_carrier O
          ==> ring_mul O u1 (ring_mul O u2 u3) =
              ring_mul O u2 (ring_mul O u1 u3)`
      (fun th -> MATCH_MP_TAC th) THENL
       [REPEAT STRIP_TAC THEN MG_LINE_CONG_RING_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_INT; RING_OF_NUM];
      ALL_TAC] THEN
    MP_TAC(SPECL [`a:int`; `q:num`] MG_G5_SCALAR_DET_NE) THEN
    ANTS_TAC THENL
     [USE_THEN "ac" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pq" (ACCEPT_TAC o MATCH_MP PRIME_GE_2);
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`O:B ring`; `(a * &q) * (a * &q):int`; `&q:int`]
      RING_OF_INT_EQ) THEN
    USE_THEN "ch0" (fun th -> REWRITE_TAC[th; INT_CONG_MOD_0]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
    MP_TAC(ISPECL
     [`O:B ring`; `(rc:(Q->Q)->B^2^2) fb`;
      `ring_mul O (ring_of_int O a) (ring_of_num O q):B`]
     RING_MATRIX_DET_SCALAR_ALL_2) THEN
    ANTS_TAC THENL
     [USE_THEN "frm" (fun t1 -> USE_THEN "scal" (fun t2 ->
        REWRITE_TAC[t1; t2])) THEN
      SIMP_TAC[RING_MUL; RING_OF_INT; RING_OF_NUM];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "fdet" MATCH_MP_TAC THEN USE_THEN "frf" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the line *)
  MP_TAC(BETA_RULE(ISPECL
   [`O:B ring`; `j:B->bool`; `rc:(Q->Q)->B^2^2`;
    `\w:num->B. !i n. i < d
                      ==> (lat:(num->B)->num->num->mgt_jz) w i n IN
                          (toric:num->mgt_jz->bool) (lam EXP n)`;
    `dg:(Q->Q)->bool`; `ig:(Q->Q)->bool`;
    `{sg:Q->Q | is_frobenius_at (rational_field,k:Q ring) (h:real->Q)
                  (v,m) q sg}`;
    `a:int`; `q:num`] SATURATED_LATTICE_TORIC_LINE)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [mg_line_cong_uses
     ["dvr"; "max"; "ch0"; "ac"; "cj"; "fex"; "fdet"; "torw"; "ram"]
     REWRITE_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pq" (ACCEPT_TAC o MATCH_MP PRIME_GE_2);
      GEN_TAC THEN STRIP_TAC THENL
       [USE_THEN "dgm" MATCH_MP_TAC;
        USE_THEN "rcm" MATCH_MP_TAC THEN USE_THEN "igg" MATCH_MP_TAC;
        USE_THEN "rcm" MATCH_MP_TAC THEN USE_THEN "fgg" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "tor0" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "ram" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]);;

do_list remove_type_abbrev ["mgt_jz"];;
the_interface := mg_g5_toric_saved_interface;;
type_invention_error := mg_g5_toric_saved_tie;;
