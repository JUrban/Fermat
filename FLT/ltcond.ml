(* ========================================================================= *)
(* Langlands-Tunnell, the conditions on the level: the definitions           *)
(* formal_hecke_eigensystem and weight_one_chi3_realized and ds_invariants,  *)
(* ds_invariants_dim and ds_invariants_trace, with sanity lemmas, and the    *)
(* lemmas from which the conditions on the level are derived.                *)
(*                                                                           *)
(* The conditions themselves (LT_COND3_OF_WT1_DS and LT_COND9_OF_WT1_DS: the *)
(* level and the Hecke eigensystem of weight one from the weight one         *)
(* statement and the tame conductor statement of Deligne and Serre) and the  *)
(* lemmas that only they use are in FLT/no2bridgewiring.ml.                  *)
(*                                                                           *)
(* The complex lift s |-> iota(psi(rho s)) of a representation rho onto      *)
(* GL2(F3), for a section psi into GL2(Z[sqrt -2]) and a ring homomorphism   *)
(* iota of Z[sqrt -2] into C: LT_LIFTC_HOMOMORPHISM, LT_LIFTC_TRACE_DET,     *)
(* LT_DET_LIFT_CHI3, LT_LIFTC_INJECTIVE_IMAGE, LT_DS_TAME_INPUT. For a form  *)
(* f1 of level N1 with the tame level clause of the lift, the exponent of N1 *)
(* at a prime q <> 3 is read off the inertia invariants                      *)
(* (LT_FROBENIUS_EXISTS, LT_INERTIA_CARD_LIFT, LT_TAME_LEVEL_FACTS): q^3     *)
(* does not divide N1, and the coefficient at q is 0 when q^2 divides N1     *)
(* (DS_INVARIANTS_TRACE_DIM_ZERO). The coefficients of a depleted form form  *)
(* a Hecke eigensystem (FORMAL_HECKE_EIGENSYSTEM_DEPLETE,                    *)
(* LT_HECKE_SEQUENCE_EIGENSYSTEM), lie in the image of iota                  *)
(* (LT_HECKE_IOTA_IMAGE) and pull back to Z[sqrt -2]                         *)
(* (LT_HECKE_IOTA_TRANSFER).                                                 *)
(*                                                                           *)
(* At 3, for a valuation over 3 whose inertia group has an image of order 2  *)
(* under rho: an inertia element with a nontrivial cyclotomic character mod  *)
(* 3 (LT_INERTIA_THREE_CYCLOTOMIC_NONTRIVIAL) maps to the involution of that *)
(* image (GROUP_HOMOMORPHISM_IMAGE_ORDER_TWO,                                *)
(* GROUP_HOMOMORPHISM_SQUARE_LIFT). So the complex lift has invariants of    *)
(* dimension 1 (DS_INVARIANTS_DIM_NONZERO, DS_INVARIANTS_DIM_FULL,           *)
(* DS_INVARIANTS_FIXED_VECTOR, COMPLEX_MATRIX_INVOLUTION_FIXED_VECTOR), and  *)
(* the trace of an involution on a line                                      *)
(* (GROUP_HOMOMORPHISM_CONJUGATE_COMMUTE, GL2_F3_INVOLUTION_CENTRALIZER,     *)
(* DS_INVARIANTS_TRACE_INVOLUTION, MODULE_TRACE_INVOLUTION_DIM_ONE,          *)
(* FIELD_SQUARE_EQ_ONE) is 1 or -1. CUSP_FORM_GAMMA1_QCOEFF_0 gives the      *)
(* coefficient at 0 of a cusp form.                                          *)
(*                                                                           *)
(* Generic lemmas that stay here: LT_PRIME_MUL_DIV (arithmetic) and          *)
(* LT_MODULE_TRACE_DIMENSION_ZERO (a trace on a module of dimension 0); also *)
(* FIELD_SQUARE_EQ_ONE, MODULE_TRACE_INVOLUTION_DIM_ONE,                     *)
(* GROUP_HOMOMORPHISM_CONJUGATE_COMMUTE, GROUP_HOMOMORPHISM_IMAGE_ORDER_TWO, *)
(* GROUP_HOMOMORPHISM_SQUARE_LIFT, COMPLEX_MATRIX_INVOLUTION_FIXED_VECTOR,   *)
(* GL2_F3_INVOLUTION_CENTRALIZER and CUSP_FORM_GAMMA1_QCOEFF_0. The file     *)
(* needs FLT/ltgalois.ml, FLT/mf_forms.ml, FLT/galrepmatrix2.ml and          *)
(* FLT/mf_nebentypus.ml.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 35 of the 37 theorems of this file are kept.  *)

needs "FLT/ltgalois.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/galrepmatrix2.ml";;
needs "FLT/mf_nebentypus.ml";;

(* ------------------------------------------------------------------------- *)
(* Formal Hecke eigensystems and weight-one realizations.                    *)
(* ------------------------------------------------------------------------- *)

let formal_hecke_eigensystem = new_definition
 `formal_hecke_eigensystem (r:R ring) (e:num->R) (a:num->R) <=>
        (!n. a n IN ring_carrier r) /\ a 1 = ring_1 r /\
        !l n. prime l
              ==> ring_add r (a(l * n))
                    (ring_mul r (e l)
                       (if l divides n then a(n DIV l) else ring_0 r)) =
                  ring_mul r (a l) (a n)`;;

let FORMAL_HECKE_EIGENSYSTEM_DEPLETE = prove
 (`!(r:R ring) (e:num->R) (a:num->R) (m:num).
        (!l. e l IN ring_carrier r) /\ formal_hecke_eigensystem r e a
        ==> formal_hecke_eigensystem r
              (\l. if l divides m then ring_0 r else e l)
              (\n. if coprime(n,m) then a n else ring_0 r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[formal_hecke_eigensystem] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[NUMBER_RULE `!m:num. coprime(1,m)`] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ASM_CASES_TAC `(l:num) divides m` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~coprime((l:num) * n,m) /\ ~coprime(l,m)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ;
        NUMBER_RULE `!l n m:num. coprime(l * n,m) ==> coprime(l,m)`];
      ALL_TAC] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(l:num,m)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!k:num. coprime(l * k,m) <=> coprime(k,m)` ASSUME_TAC THENL
   [GEN_TAC THEN UNDISCH_TAC `coprime(l:num,m)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(l:num) divides n` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    ASM_SIMP_TAC[DIV_MULT] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `l * k:num`]) THEN
      ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `!l k:num. l divides l * k`];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0]];
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `n:num`]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0]]]);;

let LT_HECKE_SEQUENCE_EIGENSYSTEM = prove
 (`!(a:num->complex) (N:num).
        a 1 = Cx(&1) /\
        (!p. prime p /\ ~(p divides N)
             ==> ?c. !n. a(p * n) +
                         c * (if p divides n then a(n DIV p) else Cx(&0)) =
                         a p * a n) /\
        (!l n. prime l /\ l divides N ==> a(l * n) = a l * a n)
        ==> formal_hecke_eigensystem complex_ring
              (\l. if l divides N then Cx(&0) else a l * a l - a(l * l)) a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1")
   (CONJUNCTS_THEN2 (LABEL_TAC "hk") (LABEL_TAC "ml"))) THEN
  REWRITE_TAC[formal_hecke_eigensystem; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  BETA_TAC THEN
  CONJ_TAC THENL [USE_THEN "a1" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(l:num) divides N` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THENL
   [USE_THEN "ml" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "hk" (MP_TAC o SPEC `l:num`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "c")) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(a:num->complex) l * a l - a(l * l) = c` SUBST1_TAC THENL
   [USE_THEN "c" (MP_TAC o SPEC `l:num`) THEN
    REWRITE_TAC[DIVIDES_REFL] THEN
    SIMP_TAC[DIV_REFL; ASSUME `~(l = 0)`;
             ASSUME `(a:num->complex) 1 = Cx(&1)`; COMPLEX_MUL_RID] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING;
    USE_THEN "c" (ACCEPT_TAC o SPEC `n:num`)]);;

let weight_one_chi3_realized = new_definition
 `weight_one_chi3_realized M (b:num->int#int) <=>
        ?iota f. ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
                 cusp_form 1 (congruence_subgroup_1 M) f /\
                 !n. qcoefficient (&1) f n = iota(b n)`;;

let CUSP_FORM_GAMMA1_QCOEFF_0 = prove
 (`!k N (f:complex->complex).
        cusp_form k (congruence_subgroup_1 N) f
            ==> qcoefficient (&1) f 0 = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORM_ALT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\n. qcoefficient (&1) f n * nome (&1) z pow n) sums f z)
            (from 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF THEN REWRITE_TAC[REAL_LT_01] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cusp_form_mult]) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPECL [`sl2_t`; `z:complex`]) THEN
      ASM_REWRITE_TAC[SLASH_T; COMPLEX_MUL_LID] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION];
      MATCH_MP_TAC MODULAR_FORM_MULT_BOUNDED THEN
      MAP_EVERY EXISTS_TAC
      [`k:num`; `congruence_subgroup_1 N`; `\A:mat2. Cx(&1)`] THEN
      MATCH_MP_TAC CUSP_FORM_MULT_IMP_MODULAR_FORM_MULT THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `qcoefficient (&1) f`]
    QEXPANSION_VANISHING) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CUSP_FORM_MULT_VANISHING THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `congruence_subgroup_1 N`; `\A:mat2. Cx(&1)`]
  THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Invariants of a group acting through matrices (Deligne-Serre data).       *)
(* ------------------------------------------------------------------------- *)

let ds_invariants = new_definition
 `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N) =
        group_invariants H (free_module a {i | i < dimindex(:N)})
                         (matrix_action a r)`;;

let DS_INVARIANTS_SUBMODULE = prove
 (`!(a:R ring) (H:K group) (r:K->R^N^N).
        group_homomorphism (H,general_linear_group a) r
        ==> submodule a (free_module a {i | i < dimindex(:N)})
                      (ds_invariants a H r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ds_invariants] THEN
  MATCH_MP_TAC SUBMODULE_GROUP_INVARIANTS THEN
  MATCH_MP_TAC GROUP_MODULE_MATRIX_ACTION THEN ASM_REWRITE_TAC[]);;

let DS_INVARIANTS_TRIVIAL = prove
 (`!(a:R ring) (G:K group) (H:K group) (r:K->R^N^N).
        group_homomorphism (G,general_linear_group a) r /\
        (!h. h IN group_carrier H
             ==> r h = group_id(general_linear_group a))
        ==> ds_invariants a H r =
            group_carrier(FST(free_module a {i | i < dimindex(:N)}))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_MATRIX_ACTION) THEN
  REWRITE_TAC[group_module; group_action] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[ds_invariants; group_invariants; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:num->R` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `matrix_action (a:R ring) (r:K->R^N^N) h =
                matrix_action a r (group_id G)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let ds_invariants_dim = new_definition
 `ds_invariants_dim (a:R ring) (H:K group) (r:K->R^N^N) =
        module_dimension a
          (submodule_generated a (free_module a {i | i < dimindex(:N)})
                               (ds_invariants a H r))`;;

let DS_INVARIANTS_DIM_TRIVIAL = prove
 (`!(a:R ring) (G:K group) (H:K group) (r:K->R^N^N).
        field a /\ group_homomorphism (G,general_linear_group a) r /\
        (!h. h IN group_carrier H
             ==> r h = group_id(general_linear_group a))
        ==> ds_invariants_dim a H r = dimindex(:N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ds_invariants_dim] THEN
  SUBGOAL_THEN `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N) =
                group_carrier(FST(free_module a {i | i < dimindex(:N)}))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DS_INVARIANTS_TRIVIAL THEN EXISTS_TAC `G:K group` THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[SUBMODULE_GENERATED_CARRIER; MODULE_FREE_MODULE] THEN
    ASM_SIMP_TAC[MODULE_DIMENSION_FREE_MODULE; FINITE_NUMSEG_LT;
                 CARD_NUMSEG_LT]]);;

let ds_invariants_trace = new_definition
 `ds_invariants_trace (a:R ring) (H:K group) (r:K->R^N^N) (s:K) =
        module_trace a
          (submodule_generated a (free_module a {i | i < dimindex(:N)})
                               (ds_invariants a H r))
          (matrix_action a r s)`;;

let DS_INVARIANTS_TRACE_TRIVIAL = prove
 (`!(a:R ring) (G:K group) (H:K group) (r:K->R^N^N) (s:K).
        ~(ring_1 a = ring_0 a) /\
        group_homomorphism (G,general_linear_group a) r /\
        (!h. h IN group_carrier H
             ==> r h = group_id(general_linear_group a)) /\
        s IN group_carrier G
        ==> ds_invariants_trace a H r s = ring_matrix_trace a (r s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ds_invariants_trace] THEN
  SUBGOAL_THEN `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N) =
                group_carrier(FST(free_module a {i | i < dimindex(:N)}))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DS_INVARIANTS_TRIVIAL THEN EXISTS_TAC `G:K group` THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[SUBMODULE_GENERATED_CARRIER; MODULE_FREE_MODULE] THEN
    MP_TAC(ISPECL [`a:R ring`; `G:K group`; `r:K->R^N^N`; `s:K`]
      GROUP_CHARACTER_MATRIX_ACTION) THEN
    ASM_REWRITE_TAC[group_character]]);;

let LT_MODULE_TRACE_DIMENSION_ZERO = prove
 (`!(a:R ring) (G:B group) (e:R->B->B) (f:B->B).
        field a /\ module a (G,e) /\ finitely_generated_module a (G,e) /\
        module_dimension a (G,e) = 0
        ==> module_trace a (G,e) f = ring_0 a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. FINITE b /\ module_basis (a:R ring) (G:B group,e:R->B->B) b
        ==> b = {}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `G:B group`; `e:R->B->B`; `b:B->bool`]
      MODULE_DIMENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    ASM_SIMP_TAC[CARD_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_basis (a:R ring) (G:B group,e:R->B->B) {}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `G:B group`; `e:R->B->B`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `b:B->bool = {}` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[module_trace] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `t:R` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPECL [`{}:B->bool`; `\y:B z:B. ring_0(a:R ring)`]) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; RING_SUM_CLAUSES] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY X_GEN_TAC [`b:B->bool`; `c:B->B->R`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `b:B->bool = {}` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_SUM_CLAUSES]]]);;

let DS_INVARIANTS_TRACE_DIM_ZERO = prove
 (`!(a:R ring) (H:K group) (r:K->R^N^N) (s:K).
        field a /\ group_homomorphism (H,general_linear_group a) r /\
        ds_invariants_dim a H r = 0
        ==> ds_invariants_trace a H r s = ring_0 a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ds_invariants_dim; ds_invariants_trace] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `H:K group`; `r:K->R^N^N`]
    DS_INVARIANTS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `free_module (a:R ring) {i | i < dimindex(:N)}`;
                 `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N)`]
    MODULE_SUBMODULE_GENERATED) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  MP_TAC(ISPECL [`a:R ring`; `free_module (a:R ring) {i | i < dimindex(:N)}`;
                 `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N)`]
    FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_NUMSEG_LT] THEN
  UNDISCH_TAC
   `module_dimension (a:R ring)
     (submodule_generated a (free_module a {i | i < dimindex(:N)})
       (ds_invariants a (H:K group) (r:K->R^N^N))) = 0` THEN
  SPEC_TAC(`submodule_generated (a:R ring)
             (free_module a {i | i < dimindex(:N)})
             (ds_invariants a (H:K group) (r:K->R^N^N))`,
           `M:(num->R)group#(R->(num->R)->(num->R))`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LT_MODULE_TRACE_DIMENSION_ZERO THEN ASM_REWRITE_TAC[]);;

let FIELD_SQUARE_EQ_ONE = prove
 (`!(a:R ring) (c:R).
        field a /\ c IN ring_carrier a /\ ring_mul a c c = ring_1 a
        ==> c = ring_1 a \/ c = ring_neg a (ring_1 a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`a:R ring`; `ring_sub a c (ring_1 a):R`;
                 `ring_add a c (ring_1 a):R`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_1] THEN
  SUBGOAL_THEN
   `ring_mul a (ring_sub a c (ring_1 a)) (ring_add a c (ring_1 a)) =
    ring_0 (a:R ring)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r (c:A). c IN ring_carrier r /\ ring_mul r c c = ring_1 r
                ==> ring_mul r (ring_sub r c (ring_1 r))
                      (ring_add r c (ring_1 r)) = ring_0 r`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [DISJ1_TAC THEN MATCH_MP_TAC(RING_RULE
     `!r (c:A). c IN ring_carrier r /\ ring_sub r c (ring_1 r) = ring_0 r
                ==> c = ring_1 r`) THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC THEN MATCH_MP_TAC(RING_RULE
     `!r (c:A). c IN ring_carrier r /\ ring_add r c (ring_1 r) = ring_0 r
                ==> c = ring_neg r (ring_1 r)`) THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_TRACE_INVOLUTION_DIM_ONE = prove
 (`!(a:R ring) (G:B group) (e:R->B->B) (f:B->B).
        field a /\ module a (G,e) /\ finitely_generated_module a (G,e) /\
        module_dimension a (G,e) = 1 /\
        module_homomorphism a ((G,e),(G,e)) f /\
        (!x. x IN group_carrier G ==> f(f x) = x)
        ==> module_trace a (G,e) f = ring_1 a \/
            module_trace a (G,e) f = ring_neg a (ring_1 a)`,
  let lt_modth (th:thm) =
    MATCH_MP th (ASSUME `module (a:R ring) (G:B group,e:R->B->B)`) in
  let lt_mods () = map lt_modth [MODULE_SMUL; MODULE_SUB_SMUL; MODULE_1_SMUL] in
  let lt_mmul () = map lt_modth [MODULE_MUL_SMUL] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `G:B group`; `e:R->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`a:R ring`; `G:B group`; `e:R->B->B`; `b:B->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:B->bool) HAS_SIZE 1` MP_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE]; CONV_TAC(LAND_CONV HAS_SIZE_CONV)] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` SUBST_ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_independent]) THEN
  SUBGOAL_THEN `(x0:B) IN group_carrier (G:B group)` ASSUME_TAC THENL
   [UNDISCH_TAC `{x0:B} SUBSET group_carrier (G:B group)` THEN
    REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `?c:R. c IN ring_carrier (a:R ring) /\
        (f:B->B) x0 = (e:R->B->B) c x0`
  (X_CHOOSE_THEN `c:R` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `(f:B->B) x0 IN
       module_span (a:R ring) (G:B group,e:R->B->B) {x0:B}` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [module_homomorphism]) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      SIMP_TAC[MODULE_SPAN_SING; ASSUME `module a (G:B group,e:R->B->B)`;
               ASSUME `(x0:B) IN group_carrier (G:B group)`; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_trace (a:R ring) (G:B group,e:R->B->B) (f:B->B) = (c:R)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`a:R ring`; `(G:B group,e:R->B->B)`; `f:B->B`;
                   `{x0:B}`; `\y:B z:B. (c:R)`] MODULE_TRACE_BASIS) THEN
    ASM_REWRITE_TAC[FINITE_SING; IN_SING; FST; SND; FORALL_UNWIND_THM2] THEN
    ASM_SIMP_TAC(lt_mods() @ [GROUP_SUM_SING; RING_SUM_SING]);
    ALL_TAC] THEN
  MATCH_MP_TAC FIELD_SQUARE_EQ_ONE THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e:R->B->B) (ring_mul (a:R ring) (c:R) c) (x0:B) = x0`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `!x:B. x IN group_carrier (G:B group) ==> (f:B->B)(f x) = x` THEN
    DISCH_THEN(MP_TAC o SPEC `x0:B`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [module_homomorphism]) THEN
    DISCH_THEN(MP_TAC o SPECL [`c:R`; `x0:B`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC(lt_mmul());
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`{x0:B}`; `\x:B. ring_sub (a:R ring) (ring_mul a (c:R) c) (ring_1 a)`]) THEN
  REWRITE_TAC[FINITE_SING; SUBSET_REFL; IN_SING; FORALL_UNWIND_THM2] THEN
  BETA_TAC THEN
  ASM_SIMP_TAC(lt_mods() @ [GROUP_SUM_SING; RING_SUB; RING_MUL; RING_1;
                           GROUP_DIV_REFL; GROUP_ID; RING_SUB_EQ_0]));;

let DS_INVARIANTS_DIM_NONZERO = prove
 (`!(a:R ring) (H:K group) (r:K->R^N^N) (x:num->R).
        field a /\ group_homomorphism (H,general_linear_group a) r /\
        x IN ds_invariants a H r /\
        ~(x = group_id(FST(free_module a {i | i < dimindex(:N)})))
        ==> ~(ds_invariants_dim a H r = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`; `FST(free_module (a:R ring) {i | i < dimindex(:N)})`;
    `SND(free_module (a:R ring) {i | i < dimindex(:N)})`;
    `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N)`]
   SUBMODULE_DIMENSION_EQ_0) THEN
  REWRITE_TAC[PAIR; GSYM ds_invariants_dim] THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_NUMSEG_LT; DS_INVARIANTS_SUBMODULE] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC `(x:num->R) IN ds_invariants (a:R ring) (H:K group)
                   (r:K->R^N^N)` THEN
    REWRITE_TAC[th; IN_SING]) THEN
  ASM_REWRITE_TAC[]);;

let DS_INVARIANTS_DIM_FULL = prove
 (`!(a:R ring) (H:K group) (r:K->R^N^N) (h:K).
        field a /\ group_homomorphism (H,general_linear_group a) r /\
        ds_invariants_dim a H r = dimindex(:N) /\ h IN group_carrier H
        ==> r h = ring_matrix_1 a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`; `FST(free_module (a:R ring) {i | i < dimindex(:N)})`;
    `SND(free_module (a:R ring) {i | i < dimindex(:N)})`;
    `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N)`]
   SUBMODULE_DIMENSION_EQ_IMP_CARRIER) THEN
  REWRITE_TAC[PAIR; GSYM ds_invariants_dim] THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_NUMSEG_LT; DS_INVARIANTS_SUBMODULE;
               MODULE_DIMENSION_FREE_MODULE; CARD_NUMSEG_LT] THEN
  REWRITE_TAC[ds_invariants; group_invariants; EXTENSION; IN_ELIM_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix (a:R ring) ((r:K->R^N^N) h)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `H:K group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MATRIX_VECTOR_MUL_FIXES_FREE_MODULE) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  X_GEN_TAC `x:num->R` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num->R`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `h:K`) THEN ASM_REWRITE_TAC[matrix_action]);;

let DS_INVARIANTS_FIXED_VECTOR = prove
 (`!(H:K group) (r:K->complex^2^2) (B:complex^2^2) (w:complex^2).
        (!h. h IN group_carrier H
             ==> r h = ring_matrix_1 complex_ring \/ r h = B) /\
        ring_matrix_vector_mul complex_ring B w = w /\
        ~(w = lambda i. Cx(&0))
        ==> unshift_vector w IN ds_invariants complex_ring H r /\
            ~(unshift_vector w =
              group_id(FST(free_module complex_ring
                             {i | i < dimindex(:2)})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_vector complex_ring (w:complex^2)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE] THEN
    X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o C MATCH_MP
      (ASSUME `(h:K) IN group_carrier (H:K group)`)) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1];
    ALL_TAC] THEN
  UNDISCH_TAC `~(w = (lambda i. Cx(&0)):complex^2)` THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; FST;
              unshift_vector; DIMINDEX_2] THEN
  BETA_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)) THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH] THEN BETA_TAC THEN
  REWRITE_TAC[ARITH; COMPLEX_RING_CLAUSES] THEN
  REPEAT DISCH_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ARITH] THEN
  ASM_REWRITE_TAC[]);;

let DS_INVARIANTS_TRACE_INVOLUTION = prove
 (`!(H:K group) (r:K->complex^2^2) (s:K).
        group_homomorphism (H,general_linear_group complex_ring) r /\
        ds_invariants_dim complex_ring H r = 1 /\
        (!x. x IN ds_invariants complex_ring H r
             ==> matrix_action complex_ring r s x IN
                 ds_invariants complex_ring H r) /\
        ring_matrix_mul complex_ring (r s) (r s) = ring_matrix_1 complex_ring
        ==> ds_invariants_trace complex_ring H r s = Cx(&1) \/
            ds_invariants_trace complex_ring H r s = --Cx(&1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ds_invariants_dim; ds_invariants_trace] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!m:complex^2^2. ring_matrix complex_ring m` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:complex^2. ring_vector complex_ring w` ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `H:K group`; `r:K->complex^2^2`]
    DS_INVARIANTS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `free_module complex_ring {i | i < dimindex(:2)}`;
                 `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`]
    FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_NUMSEG_LT; FIELD_COMPLEX_RING] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `free_module complex_ring {i | i < dimindex(:2)}`;
                 `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`]
    MODULE_SUBMODULE_GENERATED) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `free_module complex_ring {i | i < dimindex(:2)}`;
                 `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`]
    SUBMODULE_GENERATED_OF_SUBMODULE) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (FST(free_module complex_ring {i | i < dimindex(:2)}))
      (ds_invariants complex_ring (H:K group) (r:K->complex^2^2))) =
    ds_invariants complex_ring H r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`complex_ring`;
      `FST(free_module complex_ring {i | i < dimindex(:2)})`;
      `SND(free_module complex_ring {i | i < dimindex(:2)})`;
      `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`;
    `subgroup_generated (FST(free_module complex_ring {i | i < dimindex(:2)}))
       (ds_invariants complex_ring (H:K group) (r:K->complex^2^2))`;
    `SND(free_module complex_ring {i | i < dimindex(:2)})`;
    `matrix_action complex_ring (r:K->complex^2^2) (s:K)`]
      MODULE_TRACE_INVOLUTION_DIM_ONE) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; FIELD_COMPLEX_RING] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:num->complex) IN
    group_carrier(FST(free_module complex_ring {i | i < dimindex(:2)}))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(x:num->complex) IN
      ds_invariants complex_ring (H:K group) (r:K->complex^2^2)` THEN
    REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_VECTOR_MUL_1] THEN
  MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE THEN
  EXISTS_TAC `complex_ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic of levels.                                                     *)
(* ------------------------------------------------------------------------- *)

let LT_PRIME_MUL_DIV = prove
 (`!p m. prime p /\ ~(m = 0)
         ==> m < p * m /\
             (p divides m ==> m DIV p < p * m /\ ~(m DIV p = 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((p:num) = 0) /\ 2 <= (p:num)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:num. ~(x = 0) ==> x < (p:num) * x` (LABEL_TAC "lt") THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `1 * (x:num) < (p:num) * x ==> x < p * x`) THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
    UNDISCH_TAC `2 <= (p:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "lt" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
  SIMP_TAC[DIV_MULT; ASSUME `~((p:num) = 0)`] THEN
  SUBGOAL_THEN `~((j:num) = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((p:num) * (j:num) = 0)` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `(p:num) * (j:num)` THEN
  CONJ_TAC THEN USE_THEN "lt" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MULT_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Z[sqrt -2] and ring homomorphisms iota from it into C.                    *)
(* ------------------------------------------------------------------------- *)

let LT_ZSQRTD_RING_OF_INT = prove
 (`!e n. ring_of_int (zsqrtd_ring e) n = (n,&0)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(integer_ring,zsqrtd_ring e) (\n:int. (n,&0))`
  MP_TAC THENL
   [REWRITE_TAC[ring_homomorphism; ZSQRTD_RING; INTEGER_RING; SUBSET_UNIV;
                FST; SND; PAIR_EQ; IN_UNIV] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:int` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  REWRITE_TAC[INTEGER_RING_OF_INT; I_THM] THEN MESON_TAC[]);;

let LT_IOTA_PAIR_CLAUSES = prove
 (`!(iota:int#int->complex).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota
        ==> (!a b c d. iota(a + c,b + d) = iota(a,b) + iota(c,d)) /\
            (!a b c d. iota(a * c + --(&2) * b * d,a * d + b * c) =
                       iota(a,b) * iota(c,d)) /\
            (!n. iota(n,&0) = Cx(real_of_int n))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring)
                       (iota:int#int->complex)` THEN
    REWRITE_TAC[ring_homomorphism; ZSQRTD_RING; COMPLEX_RING_CLAUSES;
                IN_UNIV; FORALL_PAIR_THM; FST; SND] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring)
                       (iota:int#int->complex)` THEN
    REWRITE_TAC[ring_homomorphism; ZSQRTD_RING; COMPLEX_RING_CLAUSES;
                IN_UNIV; FORALL_PAIR_THM; FST; SND] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
   `ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring)
                     (iota:int#int->complex)`)) THEN
  REWRITE_TAC[LT_ZSQRTD_RING_OF_INT; COMPLEX_RING_OF_INT] THEN MESON_TAC[]);;

let LT_IOTA_INJECTIVE = prove
 (`!(iota:int#int->complex) x y.
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        iota x = iota y
        ==> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`iota:int#int->complex`; `u1:int`; `v1:int`;
                       `u2:int`; `v2:int`] THEN
  STRIP_TAC THEN
  MP_TAC(MATCH_MP LT_IOTA_PAIR_CLAUSES (ASSUME
   `ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring)
                     (iota:int#int->complex)`)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`u1 - u2:int`; `v1 - v2:int`; `u1 - u2:int`;
                  `--(v1 - v2):int`] (CONJUNCT1(CONJUNCT2 th))) THEN
    MP_TAC(SPECL [`u1 - u2:int`; `v1 - v2:int`; `u2:int`; `v2:int`]
                 (CONJUNCT1 th)) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
  REWRITE_TAC[INT_SUB_ADD] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `(iota:int#int->complex)(u1 - u2,v1 - v2) = Cx(&0)`
    SUBST1_TAC THENL [MP_TAC th THEN CONV_TAC COMPLEX_RING; ALL_TAC]) THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  SUBGOAL_THEN
   `!u w:int. (u * u + --(&2) * w * --w,u * --w + w * u) =
              (u * u + &2 * w * w,&0)`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[PAIR_EQ] THEN INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[CX_INJ] THEN
  SUBGOAL_THEN `!x. real_of_int x = &0 <=> x = &0`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[int_eq; int_of_num_th]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:int. x * x + &2 * y * y = &0 ==> x = &0 /\ y = &0`
   (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:int) * x = &0 /\ (y:int) * y = &0` MP_TAC THENL
     [MP_TAC(SPEC `x:int` INT_LE_SQUARE) THEN
      MP_TAC(SPEC `y:int` INT_LE_SQUARE) THEN
      POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
      REWRITE_TAC[INT_ENTIRE] THEN SIMP_TAC[]];
    REWRITE_TAC[PAIR_EQ] THEN INT_ARITH_TAC]);;

let LT_HECKE_IOTA_IMAGE = prove
 (`!(iota:int#int->complex) (c:num->complex) (a:num->complex).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        formal_hecke_eigensystem complex_ring c a /\
        (!l. prime l ==> (?x. c l = iota x) /\ (?x. a l = iota x))
        ==> !n. ~(n = 0) ==> ?x. a n = iota x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "io")
   (CONJUNCTS_THEN2 (LABEL_TAC "fe") (LABEL_TAC "pr"))) THEN
  USE_THEN "io" (fun th ->
    let cl = MATCH_MP LT_IOTA_PAIR_CLAUSES th in
    LABEL_TAC "padd" (CONJUNCT1 cl) THEN
    LABEL_TAC "pmul" (CONJUNCT1(CONJUNCT2 cl)) THEN
    LABEL_TAC "pint" (CONJUNCT2(CONJUNCT2 cl))) THEN
  SUBGOAL_THEN `!x y. ?z. (iota:int#int->complex) x * iota y = iota z`
   (LABEL_TAC "cmul") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u1:int`; `v1:int`; `u2:int`; `v2:int`] THEN
    EXISTS_TAC
     `(u1 * u2 + --(&2:int) * v1 * v2:int,u1 * v2 + v1 * u2:int)` THEN
    USE_THEN "pmul" (fun th -> REWRITE_TAC[GSYM th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y. ?z. (iota:int#int->complex) x - iota y = iota z`
   (LABEL_TAC "csub") THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u1:int`; `v1:int`; `u2:int`; `v2:int`] THEN
    EXISTS_TAC `(u1 - u2:int,v1 - v2:int)` THEN
    USE_THEN "padd" (MP_TAC o SPECL
     [`u1 - u2:int`; `v1 - v2:int`; `u2:int`; `v2:int`]) THEN
    REWRITE_TAC[INT_SUB_ADD] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&0) = (iota:int#int->complex)(&0,&0) /\
                Cx(&1) = iota(&1,&0)`
   (CONJUNCTS_THEN2 (LABEL_TAC "i0") (LABEL_TAC "i1")) THENL
   [USE_THEN "pint" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `real_of_int(&0) = &0 /\ real_of_int(&1) = &1`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[REAL_OF_INT_CLAUSES];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih" o REWRITE_RULE[IMP_IMP]) THEN DISCH_TAC THEN
  ASM_CASES_TAC `(n:num) = 1` THENL
   [POP_ASSUM SUBST1_TAC THEN EXISTS_TAC `(&1:int,&0:int)` THEN
    USE_THEN "fe" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [formal_hecke_eigensystem]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "i1" ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  UNDISCH_TAC `(p:num) divides n` THEN
  GEN_REWRITE_TAC LAND_CONV [divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~((p:num) = 0) /\ ~((m:num) = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((p:num) * (m:num) = 0)` THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `m:num`] LT_PRIME_MUL_DIV) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mlt") (LABEL_TAC "dlt")) THEN
  USE_THEN "ih" (MP_TAC o SPEC `m:num`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:int#int` (LABEL_TAC "x2")) THEN
  USE_THEN "pr" (MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x3:int#int` (LABEL_TAC "x3"))
    (X_CHOOSE_THEN `x1:int#int` (LABEL_TAC "x1"))) THEN
  SUBGOAL_THEN `?y. (if p divides m then (a:num->complex)(m DIV p)
                     else Cx(&0)) = (iota:int#int->complex) y`
   (X_CHOOSE_THEN `x4:int#int` (LABEL_TAC "x4")) THENL
   [COND_CASES_TAC THENL
     [USE_THEN "ih" MATCH_MP_TAC THEN USE_THEN "dlt" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `(&0:int,&0:int)` THEN USE_THEN "i0" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "fe" (MP_TAC o SPECL [`p:num`; `m:num`] o CONJUNCT2 o
    CONJUNCT2 o GEN_REWRITE_RULE I [formal_hecke_eigensystem]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "x4" (fun th4 -> USE_THEN "x1" (fun th1 ->
    USE_THEN "x2" (fun th2 -> USE_THEN "x3" (fun th3 ->
      REWRITE_TAC[th4; th1; th2; th3])))) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP
    (COMPLEX_RING `x + y = z ==> x = z - (y:complex)`)) THEN
  USE_THEN "cmul" (X_CHOOSE_TAC `z1:int#int` o
    SPECL [`x1:int#int`; `x2:int#int`]) THEN
  USE_THEN "cmul" (X_CHOOSE_TAC `z2:int#int` o
    SPECL [`x3:int#int`; `x4:int#int`]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "csub" (MATCH_ACCEPT_TAC o SPECL [`z1:int#int`; `z2:int#int`]));;

let LT_HECKE_IOTA_TRANSFER = prove
 (`!(iota:int#int->complex) (e:num->int#int) (b:num->int#int)
    (c:num->complex) (a:num->complex).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        formal_hecke_eigensystem complex_ring c a /\
        (!n. a n = iota(b n)) /\
        (!l. prime l ==> iota(e l) = c l)
        ==> formal_hecke_eigensystem (zsqrtd_ring(--(&2))) e b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "io")
   (CONJUNCTS_THEN2 (LABEL_TAC "fe")
    (CONJUNCTS_THEN2 (LABEL_TAC "ab") (LABEL_TAC "ec")))) THEN
  SUBGOAL_THEN
   `(iota:int#int->complex)(&0,&0) = Cx(&0) /\ iota(&1,&0) = Cx(&1) /\
    (!x y. iota(ring_add (zsqrtd_ring(--(&2))) x y) = iota x + iota y) /\
    (!x y. iota(ring_mul (zsqrtd_ring(--(&2))) x y) = iota x * iota y)`
   (CONJUNCTS_THEN2 (LABEL_TAC "h0") (CONJUNCTS_THEN2 (LABEL_TAC "h1")
     (CONJUNCTS_THEN2 (LABEL_TAC "hadd") (LABEL_TAC "hmul")))) THENL
   [USE_THEN "io" (fun th -> MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    REWRITE_TAC[CONJUNCT1(SPEC `--(&2):int` ZSQRTD_RING);
                CONJUNCT1(CONJUNCT2(SPEC `--(&2):int` ZSQRTD_RING));
                CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC `--(&2):int` ZSQRTD_RING)));
                COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "fe" (MP_TAC o REWRITE_RULE[COMPLEX_RING_CLAUSES; IN_UNIV] o
    GEN_REWRITE_RULE I [formal_hecke_eigensystem]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "rel")) THEN
  REWRITE_TAC[formal_hecke_eigensystem] THEN
  REWRITE_TAC[CONJUNCT1(SPEC `--(&2):int` ZSQRTD_RING);
              CONJUNCT1(CONJUNCT2(SPEC `--(&2):int` ZSQRTD_RING));
              CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC `--(&2):int` ZSQRTD_RING)));
              IN_UNIV] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LT_IOTA_INJECTIVE THEN
    EXISTS_TAC `iota:int#int->complex` THEN
    CONJ_TAC THENL [USE_THEN "io" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ab" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "h1" SUBST1_TAC THEN USE_THEN "a1" ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC LT_IOTA_INJECTIVE THEN EXISTS_TAC `iota:int#int->complex` THEN
  CONJ_TAC THENL [USE_THEN "io" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "hadd" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "hmul" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(iota:int#int->complex)
      (if l divides n then (b:num->int#int)(n DIV l) else (&0,&0)) =
    (if l divides n then (a:num->complex)(n DIV l) else Cx(&0))`
   SUBST1_TAC THENL
   [COND_CASES_TAC THENL
     [USE_THEN "ab" (fun th -> REWRITE_TAC[th]);
      USE_THEN "h0" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  USE_THEN "ab" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "ec" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `prime l`)]) THEN
  USE_THEN "rel" (MP_TAC o SPECL [`l:num`; `n:num`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The complex lift s |-> iota(psi(rho s)) of rho.                           *)
(* ------------------------------------------------------------------------- *)

let LT_LIFTC_HOMOMORPHISM = prove
 (`!(G:K group) (iota:int#int->complex) (rho:K->int^2^2)
    (psi:int^2^2->(int#int)^2^2).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        group_homomorphism (G,general_linear_group(integer_mod_ring 3)) rho /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi
        ==> group_homomorphism (G,general_linear_group complex_ring)
              (\s. ring_matrix_map iota (psi(rho s)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `zsqrtd_ring(--(&2))`; `complex_ring`;
                 `iota:int#int->complex`;
                 `(psi:int^2^2->(int#int)^2^2) o (rho:K->int^2^2)`]
    GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
  ASM_REWRITE_TAC[]);;

let LT_LIFTC_TRACE_DET = prove
 (`!(iota:int#int->complex) (psi:int^2^2->(int#int)^2^2) x.
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ring_matrix_trace complex_ring (ring_matrix_map iota (psi x)) =
            iota(ring_matrix_trace (zsqrtd_ring(--(&2))) (psi x)) /\
            ring_matrix_det complex_ring (ring_matrix_map iota (psi x)) =
            iota(ring_matrix_det (zsqrtd_ring(--(&2))) (psi x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (zsqrtd_ring(--(&2))) ((psi:int^2^2->(int#int)^2^2) x)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (general_linear_group(integer_mod_ring 3),
                          general_linear_group(zsqrtd_ring(--(&2))))
                         (psi:int^2^2->(int#int)^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:int^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `complex_ring`;
                 `iota:int#int->complex`;
                 `(psi:int^2^2->(int#int)^2^2) x`] RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `complex_ring`;
                 `iota:int#int->complex`;
                 `(psi:int^2^2->(int#int)^2^2) x`] RING_MATRIX_DET_MAP) THEN
  ASM_SIMP_TAC[]);;

let LT_DET_LIFT_CHI3 = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    p v m s.
        qbar_setting k /\
        group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group(integer_mod_ring 3)) rho /\
        (!t. t IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho t) =
                 cyclotomic_character k 3 t) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        prime p /\ ~(p = 3) /\ valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p s
        ==> s IN group_carrier
                   (galois_group(subfield_generated k {},k) I) /\
            ring_matrix_det (zsqrtd_ring(--(&2))) (psi(rho s)) =
            (chi_neg_three p,&0)`,
  REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p
        (s:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `s:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `3`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `3`;
                 `z:A`; `s:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_3]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3) ((rho:(A->A)->int^2^2) s) =
    &(p MOD 3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM INT_OF_NUM_REM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(A->A)->int^2^2) s IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group(integer_mod_ring 3)) (rho:(A->A)->int^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `(rho:(A->A)->int^2^2) s`]
    LT_SECTION_DET) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p MOD 3 = 1 \/ p MOD 3 = 2` MP_TAC THENL
   [SUBGOAL_THEN `~(p MOD 3 = 0)` MP_TAC THENL
     [SIMP_TAC[GSYM DIVIDES_MOD; ARITH_EQ] THEN
      ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_3];
      ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[chi_neg_three; ARITH_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[]);;

let LT_LIFTC_INJECTIVE_IMAGE = prove
 (`!(iota:int#int->complex) (psi:int^2^2->(int#int)^2^2) (rho:K->int^2^2)
    (h:K->bool).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        IMAGE rho h SUBSET
        group_carrier(general_linear_group(integer_mod_ring 3))
        ==> CARD(IMAGE (\s. ring_matrix_map iota (psi(rho s))) h) =
            CARD(IMAGE rho h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sec") (LABEL_TAC "sub"))) THEN
  SUBGOAL_THEN
   `IMAGE (\s. ring_matrix_map (iota:int#int->complex)
                 ((psi:int^2^2->(int#int)^2^2) ((rho:K->int^2^2) s))) h =
    IMAGE (\x. ring_matrix_map iota (psi x)) (IMAGE rho h)`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:int^2^2`; `y:int^2^2`] THEN BETA_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(psi:int^2^2->(int#int)^2^2) x = psi y` ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC I [CART_EQ] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC LT_IOTA_INJECTIVE THEN
      EXISTS_TAC `iota:int#int->complex` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o AP_TERM `\m:complex^2^2. m$i$j`) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map lt_red ((psi:int^2^2->(int#int)^2^2) x) = x /\
      ring_matrix_map lt_red ((psi:int^2^2->(int#int)^2^2) y) = y`
    (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
     [CONJ_TAC THEN USE_THEN "sec" MATCH_MP_TAC THEN
      USE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(general_linear_group(integer_mod_ring 3):
                               (int^2^2)group)` THEN
    CONJ_TAC THENL
     [MP_TAC LT_GL2_F3_HAS_SIZE THEN SIMP_TAC[HAS_SIZE];
      USE_THEN "sub" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The input of DS_TAME and the tame level.                                  *)
(* ------------------------------------------------------------------------- *)

let LT_DS_TAME_INPUT = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) N0 (b0:num->int#int) (f0:complex->complex)
    (f:complex->complex).
        qbar_setting k /\
        group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group(integer_mod_ring 3)) rho /\
        (!t. t IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho t) =
                 cyclotomic_character k 3 t) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
          (\l. if l divides N0 then (&0,&0) else (chi_neg_three l,&0)) b0 /\
        (!n. qcoefficient (&1) f0 n = iota(b0 n)) /\
        (!p v m t.
           prime p /\ ~(p divides 3 * N0) /\
           valuation_lies_over k (v,m) p /\
           is_frobenius_at (subfield_generated k {},k) I (v,m) p t
           ==> b0 p = ring_matrix_trace (zsqrtd_ring(--(&2))) (psi(rho t))) /\
        (!n. qcoefficient (&1) f n =
             if coprime(n,3 * N0) then qcoefficient (&1) f0 n else Cx(&0))
        ==> qcoefficient (&1) f 1 = Cx(&1) /\
            (!p v m s n.
               prime p /\ ~(p divides N0 * (3 * N0) EXP 2) /\
               valuation_lies_over k (v,m) p /\
               is_frobenius_at (subfield_generated k {},k) I (v,m) p s
               ==> qcoefficient (&1) f p =
                   ring_matrix_trace complex_ring
                     (ring_matrix_map iota (psi(rho s))) /\
                   qcoefficient (&1) f (p * n) +
                   ring_matrix_det complex_ring
                     (ring_matrix_map iota (psi(rho s))) *
                   (if p divides n then qcoefficient (&1) f (n DIV p)
                    else Cx(&0)) =
                   qcoefficient (&1) f p * qcoefficient (&1) f n) /\
            (!l n. prime l /\ l divides N0 * (3 * N0) EXP 2
                   ==> qcoefficient (&1) f (l * n) =
                       qcoefficient (&1) f l * qcoefficient (&1) f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x y. (iota:int#int->complex) (ring_add (zsqrtd_ring(--(&2))) x y) =
           iota x + iota y) /\
    (!x y. iota (ring_mul (zsqrtd_ring(--(&2))) x y) = iota x * iota y) /\
    iota (ring_0 (zsqrtd_ring(--(&2)))) = Cx(&0) /\
    iota (ring_1 (zsqrtd_ring(--(&2)))) = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; ZSQRTD_RING; IN_UNIV] THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
      (\l. if l divides N0 then (&0,&0) else (chi_neg_three l,&0))
      (b0:num->int#int)` THEN
  REWRITE_TAC[formal_hecke_eigensystem] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hecke"))) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[NUMBER_RULE `!m. coprime(1,m)`]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~coprime(l,3 * N0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
      ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP; DIVIDES_LMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~coprime(l * n,3 * N0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[NUMBER_RULE
       `!l n (m:num). coprime(l * n,m) ==> coprime(l,m)`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides 3 * N0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(p divides N0 * (3 * N0) EXP 2)` THEN
    REWRITE_TAC[CONTRAPOS_THM; EXP_2] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p,3 * N0) /\ ~(p = 3) /\ ~(p divides N0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN CONJ_TAC THEN
    UNDISCH_TAC `~(p divides 3 * N0)` THEN
    REWRITE_TAC[CONTRAPOS_THM] THENL
     [DISCH_THEN SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
                 `psi:int^2^2->(int#int)^2^2`; `p:num`; `v:A->bool`;
                 `m:A->bool`; `s:A->A`] LT_DET_LIFT_CHI3) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(rho:(A->A)->int^2^2) s IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group(integer_mod_ring 3)) (rho:(A->A)->int^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`iota:int#int->complex`; `psi:int^2^2->(int#int)^2^2`;
                 `(rho:(A->A)->int^2^2) s`] LT_LIFTC_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN
   `(b0:num->int#int) p =
    ring_matrix_trace (zsqrtd_ring(--(&2)))
      ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `coprime(n,3 * N0)` THENL
   [SUBGOAL_THEN `coprime(p * n,3 * N0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[NUMBER_RULE
       `!p n (m:num). coprime(p,m) /\ coprime(n,m) ==> coprime(p * n,m)`];
      ALL_TAC] THEN
    USE_THEN "hecke" (fun th ->
      MP_TAC(MP (SPECL [`p:num`; `n:num`] th) (ASSUME `prime p`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `iota:int#int->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(p:num) divides n` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(n DIV p,3 * N0)` ASSUME_TAC THENL
     [UNDISCH_TAC `(p:num) divides n` THEN REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
      ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ] THEN
      ASM_SMT_TAC[NUMBER_RULE
        `!p q (m:num). coprime(p * q,m) ==> coprime(q,m)`];
      ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `~coprime(p * n,3 * N0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[NUMBER_RULE
       `!p n (m:num). coprime(p * n,m) ==> coprime(n,m)`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `~coprime(n DIV p,3 * N0)` ASSUME_TAC THENL
     [UNDISCH_TAC `(p:num) divides n` THEN REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
      ASM_SIMP_TAC[DIV_MULT; PRIME_IMP_NZ] THEN
      ASM_SMT_TAC[NUMBER_RULE
        `!p q (m:num). coprime(p,m) /\ coprime(q,m) ==> coprime(p * q,m)`];
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]]]);;

let LT_FROBENIUS_EXISTS = prove
 (`!(k:A ring) p.
        qbar_setting k /\ prime p
        ==> ?v m s. valuation_lies_over k (v,m) p /\
                    is_frobenius_at (subfield_generated k {},k) I
                      (v,m) p s`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) p` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[valuation_lies_over; INT_DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let LT_INERTIA_CARD_LIFT = prove
 (`!(k:A ring) (iota:int#int->complex) (rho:(A->A)->int^2^2)
    (psi:int^2^2->(int#int)^2^2) (v:A->bool) (m:A->bool) (q:num).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group(integer_mod_ring 3)) rho /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        coprime(CARD(IMAGE rho
                  (group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m))),q)
        ==> coprime(CARD(IMAGE (\s. ring_matrix_map iota (psi(rho s)))
                  (group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m))),q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "io")
   (CONJUNCTS_THEN2 (LABEL_TAC "rh")
    (CONJUNCTS_THEN2 (LABEL_TAC "sec") (LABEL_TAC "cp")))) THEN
  MP_TAC(ISPECL
   [`iota:int#int->complex`; `psi:int^2^2->(int#int)^2^2`;
    `rho:(A->A)->int^2^2`;
    `group_carrier(inertia_group (subfield_generated k {},k) I
       (subring_generated (k:A ring) v) (m:A->bool))`]
   LT_LIFTC_INJECTIVE_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "io" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "sec" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE (rho:(A->A)->int^2^2)
      (group_carrier(galois_group(subfield_generated k {},
                                  (k:A ring)) I))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_SUBSET THEN
      REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
      USE_THEN "rh" (ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM])];
    DISCH_THEN SUBST1_TAC THEN USE_THEN "cp" ACCEPT_TAC]);;

let LT_TAME_LEVEL_FACTS = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (N:num) (f:complex->complex)
    (q:num).
        qbar_setting k /\
        group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group complex_ring) r /\
        prime q /\
        (!v m. valuation_lies_over k (v,m) q
               ==> coprime(CARD(IMAGE r
                     (group_carrier
                       (inertia_group (subfield_generated k {},k) I
                          (subring_generated k v) m))),q)) /\
        (!l v m.
           prime l /\ valuation_lies_over k (v,m) l /\
           coprime(CARD(IMAGE r
                    (group_carrier
                      (inertia_group
                         (subfield_generated k {},k) I
                         (subring_generated k v) m))),l)
           ==> (!e. l EXP e divides N <=>
                    e + ds_invariants_dim complex_ring
                          (inertia_group
                             (subfield_generated k {},k) I
                             (subring_generated k v) m) r <= 2) /\
               (!s. is_frobenius_at
                      (subfield_generated k {},k) I (v,m) l s
                    ==> (!x. x IN ds_invariants complex_ring
                                   (inertia_group
                                      (subfield_generated k {},k) I
                                      (subring_generated k v) m) r
                             ==> matrix_action complex_ring r s x IN
                                 ds_invariants complex_ring
                                   (inertia_group
                                      (subfield_generated k {},k) I
                                      (subring_generated k v) m) r) /\
                        qcoefficient (&1) f l =
                        ds_invariants_trace complex_ring
                          (inertia_group
                             (subfield_generated k {},k) I
                             (subring_generated k v) m) r s))
        ==> ~(q EXP 3 divides N) /\
            (q EXP 2 divides N ==> qcoefficient (&1) f q = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qb")
   (CONJUNCTS_THEN2 (LABEL_TAC "rh") (CONJUNCTS_THEN2 (LABEL_TAC "pq")
    (CONJUNCTS_THEN2 (LABEL_TAC "cp") (LABEL_TAC "ds"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] LT_FROBENIUS_EXISTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    (X_CHOOSE_THEN `s:A->A` (CONJUNCTS_THEN2 (LABEL_TAC "lo")
      (LABEL_TAC "fr"))))) THEN
  USE_THEN "ds" (MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "pq" ACCEPT_TAC; USE_THEN "lo" ACCEPT_TAC;
      USE_THEN "cp" MATCH_MP_TAC THEN USE_THEN "lo" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iff") (MP_TAC o SPEC `s:A->A`)) THEN
  ANTS_TAC THENL [USE_THEN "fr" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tr" o CONJUNCT2) THEN
  CONJ_TAC THENL
   [USE_THEN "iff" (fun th -> REWRITE_TAC[th]) THEN ARITH_TAC; ALL_TAC] THEN
  USE_THEN "iff" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  USE_THEN "tr" SUBST1_TAC THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 COMPLEX_RING_CLAUSES))] THEN
  MATCH_MP_TAC DS_INVARIANTS_TRACE_DIM_ZERO THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    USE_THEN "rh" ACCEPT_TAC;
    POP_ASSUM MP_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Involutions: commuting elements, images of order two, F3 and C.           *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_CONJUGATE_COMMUTE = prove
 (`!(G:A group) (G':B group) (f:A->B) (H:A->bool) (s:A) (t:A).
        group_homomorphism (G,G') f /\ H SUBSET group_carrier G /\
        IMAGE f H = {group_id G', f t} /\ ~(f t = group_id G') /\
        s IN group_carrier G /\ t IN H /\
        group_mul G s (group_mul G t (group_inv G s)) IN H
        ==> group_mul G' (f s) (f t) = group_mul G' (f t) (f s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(H:A->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->B) s IN group_carrier G' /\ f t IN group_carrier G'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G:A group,G':B group) (f:A->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B) (group_mul G s (group_mul G t (group_inv G s))) IN IMAGE f H`
  MP_TAC THENL [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
    `group_homomorphism (G:A group,G':B group) (f:A->B)`);
    MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
    `group_homomorphism (G:A group,G':B group) (f:A->B)`);
    GROUP_MUL; GROUP_INV] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [ASM_SIMP_TAC[GROUP_RULE
     `!G x y:B. x IN group_carrier G /\ y IN group_carrier G
       ==> (group_mul G x (group_mul G y (group_inv G x)) = group_id G <=>
            y = group_id G)`];
    ASM_SIMP_TAC[GROUP_RULE
     `!G x y:B. x IN group_carrier G /\ y IN group_carrier G
       ==> (group_mul G x (group_mul G y (group_inv G x)) = y <=>
            group_mul G x y = group_mul G y x)`]]);;

let GROUP_HOMOMORPHISM_IMAGE_ORDER_TWO = prove
 (`!(G:A group) (G':B group) (f:A->B) (H:A->bool) (t:A).
        group_homomorphism (G,G') f /\ H subgroup_of G /\
        FINITE(IMAGE f H) /\ CARD(IMAGE f H) = 2 /\
        t IN H /\ ~(f t = group_id G')
        ==> IMAGE f H = {group_id G', f t} /\
            group_mul G' (f t) (f t) = group_id G'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(H:A->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->B) t IN group_carrier G'` ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G:A group,G':B group) (f:A->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(group_id G' = (f:A->B) t)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((f:A->B) t = group_id G')` THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->B) H = {group_id G', f t}` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `group_id (G':B group) = (f:A->B)(group_id G)`
        SUBST1_TAC THENL
         [UNDISCH_TAC
           `group_homomorphism (G:A group,G':B group) (f:A->B)` THEN
          SIMP_TAC[group_homomorphism];
          MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY; ARITH]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_mul G' ((f:A->B) t) (f t) IN IMAGE f H` MP_TAC THENL
   [SUBGOAL_THEN `group_mul G' ((f:A->B) t) (f t) = f(group_mul G t t)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
        `group_homomorphism (G:A group,G':B group) (f:A->B)`)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[GROUP_RULE
   `!G x:B. x IN group_carrier G
      ==> (group_mul G x x = x <=> x = group_id G)`]);;

let GROUP_HOMOMORPHISM_SQUARE_LIFT = prove
 (`!(G:A group) (G':B group) (G'':C group) (f:A->B) (g:B->C) (x:A).
        group_homomorphism (G,G') f /\
        group_homomorphism (G,G'') (\s. g(f s)) /\
        x IN group_carrier G /\
        group_mul G' (f x) (f x) = group_id G'
        ==> group_mul G'' (g(f x)) (g(f x)) = group_id G''`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_homomorphism] THEN BETA_TAC THEN
  STRIP_TAC THEN ASM_SMT_TAC[]);;

let COMPLEX_MATRIX_INVOLUTION_FIXED_VECTOR = prove
 (`!B:complex^2^2.
        ring_matrix_mul complex_ring B B = ring_matrix_1 complex_ring /\
        ring_matrix_det complex_ring B = --Cx(&1)
        ==> ?w:complex^2. ~(w = lambda i. Cx(&0)) /\
                          ring_matrix_vector_mul complex_ring B w = w`,
  let lt_cart2 = GENL [`x:complex^2`; `y:complex^2`]
    (REWRITE_RULE[DIMINDEX_2; FORALL_2]
      (ISPECL [`x:complex^2`; `y:complex^2`] CART_EQ)) in
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`p:complex`; `q:complex`; `r:complex`; `s:complex`] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2; RING_MATRIX_DET_MAT2;
           RING_MAT2_EQ; COMPLEX_RING_CLAUSES; IN_UNIV; ring_sub] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:complex^2.
      ring_matrix_vector_mul complex_ring
        (ring_mat2 (p:complex) q r s) w =
      lambda i. if i = 1 then p * w$1 + q * w$2 else r * w$1 + s * w$2`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ARITH;
             RING_MATRIX_VECTOR_MUL_2; RING_MATRIX_MAT2; ring_vector;
             RING_MAT2_COMPONENT; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:complex) + Cx(&1) = Cx(&0) /\ (r:complex) = Cx(&0)` THENL
   [EXISTS_TAC `(lambda i. if i = 1 then q else s + Cx(&1)):complex^2`;
    EXISTS_TAC `(lambda i. if i = 1 then p + Cx(&1) else r):complex^2`] THEN
  REWRITE_TAC[lt_cart2] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (not o is_neg o concl))) THEN
  CONV_TAC COMPLEX_RING);;

let GL2_F3_INVOLUTION_CENTRALIZER = prove
 (`!g:int^2^2.
        g IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_mul (integer_mod_ring 3) g g =
        ring_matrix_1 (integer_mod_ring 3) /\
        ~(ring_matrix_det (integer_mod_ring 3) g = (&1:int))
        ==> !x:int^2^2.
              x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
              ring_matrix_mul (integer_mod_ring 3) x g =
              ring_matrix_mul (integer_mod_ring 3) g x
              ==> ring_matrix_mul (integer_mod_ring 3) x x =
                  ring_matrix_1 (integer_mod_ring 3)`,
  let lt_la = INTEGRAL_DOMAIN_RULE
   `!a b c d:A.
      integral_domain (R:A ring) /\ ~(ring_char R divides 2) /\
      a IN ring_carrier R /\ b IN ring_carrier R /\
      c IN ring_carrier R /\ d IN ring_carrier R /\
      ring_add R (ring_mul R a a) (ring_mul R b c) = ring_1 R /\
      ring_add R (ring_mul R c b) (ring_mul R d d) = ring_1 R /\
      ring_sub R (ring_mul R a d) (ring_mul R b c) = ring_neg R (ring_1 R)
      ==> ring_add R a d = ring_0 R` in
  let lt_lb = INTEGRAL_DOMAIN_RULE
   `!a b c d p q r s h u v:A.
      integral_domain (R:A ring) /\ ~(ring_char R divides 2) /\
      a IN ring_carrier R /\ b IN ring_carrier R /\
      c IN ring_carrier R /\ d IN ring_carrier R /\
      p IN ring_carrier R /\ q IN ring_carrier R /\
      r IN ring_carrier R /\ s IN ring_carrier R /\
      h IN ring_carrier R /\ u IN ring_carrier R /\ v IN ring_carrier R /\
      ring_add R h h = ring_1 R /\ ring_add R a d = ring_0 R /\
      ring_add R (ring_mul R a a) (ring_mul R b c) = ring_1 R /\
      ring_add R (ring_mul R p a) (ring_mul R q c) =
      ring_add R (ring_mul R a p) (ring_mul R b r) /\
      ring_add R (ring_mul R p b) (ring_mul R q d) =
      ring_add R (ring_mul R a q) (ring_mul R b s) /\
      ring_add R (ring_mul R r a) (ring_mul R s c) =
      ring_add R (ring_mul R c p) (ring_mul R d r) /\
      ring_mul R h (ring_add R p s) = u /\
      ring_mul R h
       (ring_add R (ring_add R (ring_mul R p a) (ring_mul R q c))
                   (ring_add R (ring_mul R r b) (ring_mul R s d))) = v
      ==> p = ring_add R u (ring_mul R v a) /\ q = ring_mul R v b /\
          r = ring_mul R v c /\ s = ring_add R u (ring_mul R v d)` in
  let lt_lc = INTEGRAL_DOMAIN_RULE
   `!u v:A.
      integral_domain (R:A ring) /\ ~(ring_char R divides 2) /\
      u IN ring_carrier R /\ v IN ring_carrier R /\
      ring_mul R u (ring_mul R u u) = u /\
      ring_mul R v (ring_mul R v v) = v /\
      ~(ring_sub R (ring_mul R u u) (ring_mul R v v) = ring_0 R)
      ==> ring_mul R u v = ring_0 R /\
          ring_add R (ring_mul R u u) (ring_mul R v v) = ring_1 R` in
  let lt_ld = INTEGRAL_DOMAIN_RULE
   `!a b c d p q r s u v:A.
      integral_domain (R:A ring) /\ ~(ring_char R divides 2) /\
      a IN ring_carrier R /\ b IN ring_carrier R /\
      c IN ring_carrier R /\ d IN ring_carrier R /\
      p IN ring_carrier R /\ q IN ring_carrier R /\
      r IN ring_carrier R /\ s IN ring_carrier R /\
      u IN ring_carrier R /\ v IN ring_carrier R /\
      ring_add R a d = ring_0 R /\
      ring_sub R (ring_mul R a d) (ring_mul R b c) = ring_neg R (ring_1 R) /\
      p = ring_add R u (ring_mul R v a) /\ q = ring_mul R v b /\
      r = ring_mul R v c /\ s = ring_add R u (ring_mul R v d)
      ==> ring_sub R (ring_mul R p s) (ring_mul R q r) =
          ring_sub R (ring_mul R u u) (ring_mul R v v)` in
  let lt_le = INTEGRAL_DOMAIN_RULE
   `!a b c d p q r s u v:A.
      integral_domain (R:A ring) /\ ~(ring_char R divides 2) /\
      a IN ring_carrier R /\ b IN ring_carrier R /\
      c IN ring_carrier R /\ d IN ring_carrier R /\
      p IN ring_carrier R /\ q IN ring_carrier R /\
      r IN ring_carrier R /\ s IN ring_carrier R /\
      u IN ring_carrier R /\ v IN ring_carrier R /\
      ring_add R a d = ring_0 R /\
      ring_add R (ring_mul R a a) (ring_mul R b c) = ring_1 R /\
      ring_add R (ring_mul R c b) (ring_mul R d d) = ring_1 R /\
      p = ring_add R u (ring_mul R v a) /\ q = ring_mul R v b /\
      r = ring_mul R v c /\ s = ring_add R u (ring_mul R v d) /\
      ring_mul R u v = ring_0 R /\
      ring_add R (ring_mul R u u) (ring_mul R v v) = ring_1 R
      ==> ring_add R (ring_mul R p p) (ring_mul R q r) = ring_1 R /\
          ring_add R (ring_mul R p q) (ring_mul R q s) = ring_0 R /\
          ring_add R (ring_mul R r p) (ring_mul R s r) = ring_0 R /\
          ring_add R (ring_mul R r q) (ring_mul R s s) = ring_1 R` in
  let lt_alg = prove
   (`!R:A ring a b c d p q r s h:A.
      integral_domain R /\ ~(ring_char R divides 2) /\
      a IN ring_carrier R /\ b IN ring_carrier R /\
      c IN ring_carrier R /\ d IN ring_carrier R /\
      p IN ring_carrier R /\ q IN ring_carrier R /\
      r IN ring_carrier R /\ s IN ring_carrier R /\
      h IN ring_carrier R /\ ring_add R h h = ring_1 R /\
      (!t. t IN ring_carrier R ==> ring_mul R t (ring_mul R t t) = t) /\
      ring_add R (ring_mul R a a) (ring_mul R b c) = ring_1 R /\
      ring_add R (ring_mul R c b) (ring_mul R d d) = ring_1 R /\
      ring_sub R (ring_mul R a d) (ring_mul R b c) = ring_neg R (ring_1 R) /\
      ring_add R (ring_mul R p a) (ring_mul R q c) =
      ring_add R (ring_mul R a p) (ring_mul R b r) /\
      ring_add R (ring_mul R p b) (ring_mul R q d) =
      ring_add R (ring_mul R a q) (ring_mul R b s) /\
      ring_add R (ring_mul R r a) (ring_mul R s c) =
      ring_add R (ring_mul R c p) (ring_mul R d r) /\
      ring_add R (ring_mul R r b) (ring_mul R s d) =
      ring_add R (ring_mul R c q) (ring_mul R d s) /\
      ~(ring_sub R (ring_mul R p s) (ring_mul R q r) = ring_0 R)
      ==> ring_add R (ring_mul R p p) (ring_mul R q r) = ring_1 R /\
          ring_add R (ring_mul R p q) (ring_mul R q s) = ring_0 R /\
          ring_add R (ring_mul R r p) (ring_mul R s r) = ring_0 R /\
          ring_add R (ring_mul R r q) (ring_mul R s s) = ring_1 R`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL lt_la) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ABBREV_TAC `u = ring_mul (R:A ring) h (ring_add R p s)` THEN
    ABBREV_TAC
     `v = ring_mul (R:A ring) h
           (ring_add R (ring_add R (ring_mul R p a) (ring_mul R q c))
                       (ring_add R (ring_mul R r b) (ring_mul R s d)))` THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier (R:A ring) /\ (v:A) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN REPEAT CONJ_TAC THEN
      REPEAT((MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_ADD) THEN
             CONJ_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL lt_lb) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(SPEC_ALL lt_ld) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
    SUBGOAL_THEN
     `ring_mul (R:A ring) u (ring_mul R u u) = u /\
      ring_mul R v (ring_mul R v v) = v`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL lt_lc) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(SPEC_ALL lt_le) THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]) in
  let lt_mat = prove
   (`!R:A ring a b c d p q r s h:A.
      (integral_domain R /\ ~(ring_char R divides 2) /\
       a IN ring_carrier R /\ b IN ring_carrier R /\
       c IN ring_carrier R /\ d IN ring_carrier R /\
       p IN ring_carrier R /\ q IN ring_carrier R /\
       r IN ring_carrier R /\ s IN ring_carrier R /\
       h IN ring_carrier R /\ ring_add R h h = ring_1 R /\
       (!t. t IN ring_carrier R ==> ring_mul R t (ring_mul R t t) = t)) /\
      ring_matrix_mul R (ring_mat2 a b c d) (ring_mat2 a b c d) =
      ring_matrix_1 R /\
      ring_matrix_det R (ring_mat2 a b c d) = ring_neg R (ring_1 R) /\
      ring_matrix_mul R (ring_mat2 p q r s) (ring_mat2 a b c d) =
      ring_matrix_mul R (ring_mat2 a b c d) (ring_mat2 p q r s) /\
      ~(ring_matrix_det R (ring_mat2 p q r s) = ring_0 R)
      ==> ring_matrix_mul R (ring_mat2 p q r s) (ring_mat2 p q r s) =
          ring_matrix_1 R`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_DET_MAT2;
                 RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
    STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL lt_alg) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FORALL_RING_MAT2;
              RING_MATRIX_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:int`; `q:int`; `r:int`; `s:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3) (ring_mat2 a b c d:int^2^2) =
    ring_neg (integer_mod_ring 3) (ring_1 (integer_mod_ring 3))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_neg (integer_mod_ring 3) (ring_1 (integer_mod_ring 3)) = &2`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_unit (integer_mod_ring 3)
        (ring_matrix_det (integer_mod_ring 3) (ring_mat2 a b c d:int^2^2))` THEN
    REWRITE_TAC[LT_Z3_UNIT_CASES] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_matrix_det (integer_mod_ring 3) (ring_mat2 p q r s:int^2^2) =
      ring_0 (integer_mod_ring 3))`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING] THEN MATCH_MP_TAC LT_Z3_UNIT_NONZERO THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain (integer_mod_ring 3) /\
    ~(ring_char (integer_mod_ring 3) divides 2) /\
    (&2:int) IN ring_carrier (integer_mod_ring 3) /\
    ring_add (integer_mod_ring 3) (&2) (&2) = ring_1 (integer_mod_ring 3) /\
    (!t:int. t IN ring_carrier (integer_mod_ring 3)
             ==> ring_mul (integer_mod_ring 3) t
                   (ring_mul (integer_mod_ring 3) t t) = t)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_MOD_RING; PRIME_3];
      REWRITE_TAC[INTEGER_MOD_RING_CHAR] THEN
      CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
      REWRITE_TAC[LT_Z3_CARRIER_CASES];
      REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV;
      REWRITE_TAC[LT_Z3_CARRIER_CASES] THEN GEN_TAC THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`integer_mod_ring 3`; `a:int`; `b:int`; `c:int`;
    `d:int`; `p:int`; `q:int`; `r:int`; `s:int`; `&2:int`] lt_mat) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let LT_INERTIA_THREE_CYCLOTOMIC_NONTRIVIAL = prove
 (`!(k:A ring) (v:A->bool) (m:A->bool).
        qbar_setting k /\ valuation_lies_over k (v,m) 3
        ==> ?t. t IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                ~(cyclotomic_character k 3 t = (&1:int))`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `3:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `3:num`; `v:A->bool`; `m:A->bool`;
    `\g:A->A. num_of_int(cyclotomic_character (k:A ring) 3 g)`]
    QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT)) THEN
  ASM_REWRITE_TAC[PRIME_3; ARITH_EQ] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `x:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `3:num`; `z:A`; `g:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ARITH_EQ; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                   FIELD_IMP_INTEGRAL_DOMAIN] THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:A->A` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[th; NUM_OF_INT_OF_NUM]) THEN
  CONV_TAC NUMBER_RULE);;
