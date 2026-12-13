(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE OPERATOR OF AN ENDOMORPHISM *)
(* OF THE COEFFICIENTS AND THE LEVEL MAPS.                                   *)
(*                                                                           *)
(* (xs,a,x0) a torus set of a modulus m prime to the level, k a commutative  *)
(* ring, u an endomorphism of the module k[xs] of GL2(Z/m), and              *)
(* ml_xi_op k N m xs a x0 u its operator on Hom(Gamma_0(N m^2), k): the      *)
(* image of a crossed homomorphism f of Gamma_0(N) under the map of          *)
(* Shapiro's lemma goes to the image of u o f. This file proves that the     *)
(* operator is compatible with the maps between levels.                      *)
(*                                                                           *)
(*   ML_XI_PARABOLIC           the operator maps the parabolic homomorphisms *)
(*                             of Gamma_0(N m^2) to themselves               *)
(*   ML_XI_RESTRICT_PARABOLIC  the image of f is parabolic iff the class of  *)
(*                             f is one of mlshr_parabolic_classes           *)
(*   ML_XI_IDEG, ML_XI_JDEG    the operator passes i_d and j_d between the   *)
(*                             levels N m^2 and (N e) m^2, d a divisor of e, *)
(*                             m prime to N e                                *)
(*   ML_XI_OP_DOWN             for a prime q not dividing N and an           *)
(*                             endomorphism u whose sums over xs and over    *)
(*                             the two Borel orbits of x0 are known (with    *)
(*                             constants ca, cb, cc, (q + 1) cc + cb = ca):  *)
(*                             mlrsq_down o (operator of u) = cb mlrsq_down  *)
(*   ML_XI_DOWN                for the operator ml_xi_prime k p N q of the   *)
(*                             central element of one prime q not dividing N *)
(*                             (the pairs of lines being a torus set of the  *)
(*                             modulus q): mlrsq_down o ml_xi_prime =        *)
(*                             |h| (q + 1) mlrsq_down, h = ml_xi_units p q   *)
(*                                                                           *)
(* The proofs are in FLT/ml_aut_shapiro_recipes.ml and                       *)
(* FLT/ml_aut_shapiro_sums.ml at the level of crossed homomorphisms:         *)
(* the parabolic criterion, the twists by diag(d,1) for i_d and j_d, the     *)
(* sums over xs and over the orbits for the three maps j of a square         *)
(* level. Here they are joined to the operator through its values on         *)
(* the images (ML_XI_OP_CLAUSES), and for the map down to the relations      *)
(* j_q i_1 = T_q = j_1 i_q between the levels N and N q.                     *)
(* For ML_XI_DOWN the sums of the central element over the pairs of lines    *)
(* with a given first (second) line are computed on the functions on the     *)
(* lines (MLXL_FIBRE_SUM_HOMOMORPHISM, GL2_AFFINE_SUM_PROJLINE), and those   *)
(* pairs are the orbits of the base pair under the triangular matrices.      *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 24 theorems of this file are kept.  *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_xi_levels_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_xi.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro_sums.ml";;
type_invention_error := true;;

let ml_aut_xi_levels_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. THE OPERATOR ON THE IMAGE OF A CROSSED HOMOMORPHISM. For a crossed     *)
(* homomorphism f of Gamma_0(N) with values in k[xs], s |-> u (f s),         *)
(* restricted to Gamma_0(N), is again one, and its image under the map of    *)
(* Shapiro's lemma is the operator of u on the image of f.                   *)
(* ========================================================================= *)

let MLXL_OP_CROSSED = prove
 (list_mk_forall
     ([`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
       `k:A ring`; `u:(P->A)->(P->A)`; `f:int^2^2->P->A`],
      mlshr_ideg_ins
       (mk_imp(
       `~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
        mgs_torus_set m (xs:P->bool) a x0 /\
        group_module_homomorphism (k:A ring) gl (vm,vm)
          (mgs_fun_act m (a:int^2^2->P->P) xs,mgs_fun_act m a xs) u /\
        (f:int^2^2->P->A) IN
        crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind`,
       `RESTRICTION (group_carrier grp1)
          (\s. (u:(P->A)->(P->A)) ((f:int^2^2->P->A) s)) IN
        crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind /\
        ml_xi_restrict N m (x0:P) f IN
        group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
           (ring_module (k:A ring)))) /\
        ml_xi_op k N m (xs:P->bool) (a:int^2^2->P->P) x0 u
          (ml_xi_restrict N m x0 f) =
        ml_xi_restrict N m x0
          (RESTRICTION (group_carrier grp1) (\s. u (f s)))`))),
  let ins = mlshr_ideg_ins in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHR_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "car1" (el 1 cs) THEN LABEL_TAC "y3" (el 2 cs) THEN
    LABEL_TAC "gm1" (el 4 cs)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
    `m:num`; ins `vm:(P->A)group#(A->(P->A)->(P->A))`;
    ins `vm:(P->A)group#(A->(P->A)->(P->A))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->A)->(P->A)`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->A)->(P->A)`;
    `u:(P->A)->(P->A)`] MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`] ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `f:int^2^2->P->A` (el 2 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  REMOVE_THEN "car1" (fun car ->
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CROSSED_HOMOMORPHISMS_POSTCOMPOSE THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; ins `vm:(P->A)group#(A->(P->A)->(P->A))`;
        ins `ind:int^2^2->(P->A)->(P->A)`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ml_xi_restrict; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; car]]));;

(* ========================================================================= *)
(* 2. THE PARABOLIC CLASSES. The image of a crossed homomorphism f under the *)
(* map of Shapiro's lemma is a parabolic homomorphism of Gamma_0(N m^2) iff  *)
(* f is principal on every element of trace +-2 (the class of f is one of    *)
(* mlshr_parabolic_classes); hence the operator of an endomorphism of the    *)
(* coefficients maps the parabolic homomorphisms to themselves.              *)
(* ========================================================================= *)

let MLXL_RESTRICT_PARABOLIC_CROSSED = prove
 (list_mk_forall
     ([`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
       `k:A ring`; `f:int^2^2->P->A`],
      mlshr_ideg_ins
       (mk_imp(
       `~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
        mgs_torus_set m (xs:P->bool) a x0 /\
        (f:int^2^2->P->A) IN
        crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind`,
       `ml_xi_restrict N m (x0:P) (f:int^2^2->P->A) IN
        period_parabolic_homs g31 (ring_module (k:A ring)) <=>
        mlshr_parabolic_crossed grp1
          (vm:(P->A)group#(A->(P->A)->(P->A))) ind f`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `\w:P->A. w`] ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `f:int^2^2->P->A` (el 2 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * m EXP 2`;
    `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`;
    `ring_module (k:A ring)`] CARRIER_COHCARRIER_H1) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ml_xi_restrict] THEN
  MATCH_MP_TAC MLSHR_TORUS_PARABOLIC_CROSSED THEN ASM_REWRITE_TAC[]);;

let ML_XI_PARABOLIC = prove
 (`!N m (xs:P->bool) a x0 (k:A ring) u z.
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0 /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module k),
        product_module xs (\x:P. ring_module k))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) u /\
     z IN period_parabolic_homs
            (cohcarrier_gamma_h (N * m EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))))
            (ring_module k)
     ==> ml_xi_op k N m xs a x0 u z IN
         period_parabolic_homs
            (cohcarrier_gamma_h (N * m EXP 2)
              (group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))))
            (ring_module k)`,
  let ins = mlshr_ideg_ins in
  let uf_t = ins
   `RESTRICTION (group_carrier grp1)
      (\s. (u:(P->A)->(P->A)) ((f:int^2^2->P->A) s))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zp")))))) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHR_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gm1" o el 4 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `(z:int^2^2->A) IN
    group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
       (ring_module (k:A ring))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `N * m EXP 2`;
      `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`;
      `ring_module (k:A ring)`] CARRIER_COHCARRIER_H1) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN USE_THEN "zp" MP_TAC THEN
    REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`] ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `z:int^2^2->A` (el 3 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->P->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`; `f:int^2^2->P->A`]
    MLXL_OP_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; uf_t] MLXL_RESTRICT_PARABOLIC_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC MLSHR_PARABOLIC_CROSSED_POSTCOMPOSE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; ins `vm:(P->A)group#(A->(P->A)->(P->A))`;
    ins `ind:int^2^2->(P->A)->(P->A)`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gm1" ACCEPT_TAC;
    MATCH_MP_TAC MLCOEFF_GROUP_MODULE_HOMOMORPHISM THEN
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                   `x0:P`; `k:A ring`; `f:int^2^2->P->A`]
      MLXL_RESTRICT_PARABOLIC_CROSSED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "zp" ACCEPT_TAC]);;

(* ========================================================================= *)
(* 3. THE OPERATOR PASSES i_d: levels N m^2 and (N e) m^2, d a divisor of e, *)
(* m prime to N e. With z the image of f: the operator of u on z is the      *)
(* image of u o f, i_d of an image is the image of the twisted crossed       *)
(* homomorphism g |-> D^-1 . f (conj_lower d g), and the twist commutes with *)
(* u.                                                                        *)
(* ========================================================================= *)

let ML_XI_IDEG = prove
 (`!N e m d (xs:P->bool) a x0 (k:A ring) u z.
     ~(N = 0) /\ ~(e = 0) /\ ~(m = 0) /\ d divides e /\ coprime(m,N * e) /\
     mgs_torus_set m xs a x0 /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module k),
        product_module xs (\x:P. ring_module k))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) u /\
     z IN group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
            (ring_module k)))
     ==> cohcarrier_i_deg ((N * e) * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring ((N * e) * m EXP 2))))
           d (ml_xi_op k N m xs a x0 u z) =
         ml_xi_op k (N * e) m xs a x0 u
           (cohcarrier_i_deg ((N * e) * m EXP 2)
             (group_carrier(unit_group
               (integer_mod_ring ((N * e) * m EXP 2))))
             d z)`,
  let ins = mlshr_ideg_ins in
  let uf_t = ins
   `RESTRICTION (group_carrier grp1)
      (\s. (u:(P->A)->(P->A)) ((f:int^2^2->P->A) s))`
  and tw_t =
   `mlshr_ideg_twist (N * e) m d (a:int^2^2->P->P) (xs:P->bool)
      (f:int^2^2->P->A)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * e = 0) /\ coprime(m,N)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN UNDISCH_TAC `coprime(m,N * e)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`] MLSHR_IDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "car2" (el 7 cs) THEN LABEL_TAC "y32" (el 9 cs)) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`] ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `z:int^2^2->A` (el 3 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->P->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`; `f:int^2^2->P->A`]
    MLXL_OP_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)) THEN
  REWRITE_TAC[ml_xi_restrict] THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`; uf_t]
    MLSHR_IDEG_TWIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`; `f:int^2^2->P->A`]
    MLSHR_IDEG_TWIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(REWRITE_RULE[ml_xi_restrict]
   (ISPECL [`N * e`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
            `k:A ring`; `u:(P->A)->(P->A)`; tw_t] MLXL_OP_CROSSED)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "y32" (fun th ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP th (ASSUME (ins `(y:int^2^2) IN g32`)))))
  THEN
  USE_THEN "car2" (fun th -> ASM_REWRITE_TAC[RESTRICTION; th]) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`; `u:(P->A)->(P->A)`;
                 `f:int^2^2->P->A`] MLSHR_IDEG_TWIST_NATURAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `cohcarrier_conj_lower m y`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ========================================================================= *)
(* 4. THE OPERATOR PASSES j_d: levels (N e) m^2 and N m^2, d a divisor of e, *)
(* m prime to N e. With z the image of a crossed homomorphism f of           *)
(* Gamma_0(N e): j_d of an image is the image of the corestriction of the    *)
(* twisted crossed homomorphism s |-> D . f (conj_upper d s), and the        *)
(* corestriction and the twist commute with u.                               *)
(* ========================================================================= *)

let ML_XI_JDEG = prove
 (`!N e m d (xs:P->bool) a x0 (k:A ring) u z.
     ~(N = 0) /\ ~(e = 0) /\ ~(m = 0) /\ d divides e /\ coprime(m,N * e) /\
     mgs_torus_set m xs a x0 /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module k),
        product_module xs (\x:P. ring_module k))
       (mgs_fun_act m a xs,mgs_fun_act m a xs) u /\
     z IN group_carrier(FST(cohcarrier_h1 ((N * e) * m EXP 2)
            (group_carrier(unit_group
              (integer_mod_ring ((N * e) * m EXP 2))))
            (ring_module k)))
     ==> cohcarrier_j_deg (N * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
           ((N * e) * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring ((N * e) * m EXP 2))))
           d (ring_module k) (ml_xi_op k (N * e) m xs a x0 u z) =
         ml_xi_op k N m xs a x0 u
           (cohcarrier_j_deg (N * m EXP 2)
             (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
             ((N * e) * m EXP 2)
             (group_carrier(unit_group
               (integer_mod_ring ((N * e) * m EXP 2))))
             d (ring_module k) z)`,
  let ins = mlshr_jdeg_ins in
  let uf_t = ins
   `RESTRICTION (group_carrier grp2)
      (\s. (u:(P->A)->(P->A)) ((f:int^2^2->P->A) s))`
  and cor_t = ins
   `mlshr_cor grp1 s2 (rr:(int^2^2->bool)->int^2^2)
      (vm:(P->A)group#(A->(P->A)->(P->A))) ind
      (mlshr_jdeg_twist m d (a:int^2^2->P->P) (xs:P->bool)
         (f:int^2^2->P->A))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * e = 0) /\ coprime(m,N)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN UNDISCH_TAC `coprime(m,N * e)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHR_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "car1" (el 1 cs) THEN LABEL_TAC "y3" (el 2 cs)) THEN
  MP_TAC(ISPECL [`N * e`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`] ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `z:int^2^2->A` (el 3 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->P->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`N * e`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`; `f:int^2^2->P->A`]
    MLXL_OP_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`] MLSHR_JDEG_COR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:(int^2^2->bool)->int^2^2`
    (CONJUNCTS_THEN2 (LABEL_TAC "sec") (LABEL_TAC "jc"))) THEN
  REWRITE_TAC[ml_xi_restrict] THEN
  USE_THEN "jc" (MP_TAC o SPEC uf_t) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "jc" (MP_TAC o SPEC `f:int^2^2->P->A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (SUBST1_TAC o SYM o CONJUNCT2)) THEN
  MP_TAC(REWRITE_RULE[ml_xi_restrict]
   (ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
            `k:A ring`; `u:(P->A)->(P->A)`; cor_t] MLXL_OP_CROSSED)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "y3" (fun th ->
    ASSUME_TAC(MATCH_MP th (ASSUME (ins `(y:int^2^2) IN g31`)))) THEN
  REMOVE_THEN "car1" (fun th -> ASM_REWRITE_TAC[RESTRICTION; th]) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`; `u:(P->A)->(P->A)`;
                 `rr:(int^2^2->bool)->int^2^2`; `f:int^2^2->P->A`;
                 `cohcarrier_conj_lower m y`] MLSHR_JDEG_COR_NATURAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ========================================================================= *)
(* 5. THE OPERATOR AND THE MAP DOWN OF A PRIME q NOT DIVIDING N. Let u be an *)
(* endomorphism of the module k[xs] of GL2(Z/q) with                         *)
(*    sum over xs of u w               = ca (sum over xs of w),              *)
(*    sum over a Borel orbit of u w    = cb (that sum of w) + cc (sum over   *)
(*                                       xs of w)                            *)
(* for the orbits of the base point under the upper and the lower triangular *)
(* matrices, and (q + 1) cc + cb = ca. With z the image of f:                *)
(*    j_q (op z) = ca j_q z,                                                 *)
(*    j_(q^2) (op z) = cb j_(q^2) z + cc T_q (j_q z),                        *)
(*    j_1 (op z)     = cb j_1 z     + cc T_q (j_q z)                         *)
(* (the sums of section 11 of the first file, and j_q i_1 = T_q = j_1 i_q    *)
(* between the levels N and N q), so that                                    *)
(*    mlrsq_down (op z) = q j_(q^2) (op z) - T_q j_q (op z) + j_1 (op z)     *)
(*                      = cb mlrsq_down z.                                   *)
(* ========================================================================= *)

(* A homomorphism of modules that are not given as pairs.                    *)
let MLXL_MODULE_HOMOMORPHISM_SMUL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_homomorphism r (M,N) f
        ==> !a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                  ==> f (SND M a x) = SND N a (f x)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_homomorphism; FST; SND] THEN
  SIMP_TAC[]);;

(* The values of an element of Hom(Gamma_0(M), k).                           *)
let MLXL_H1_VALUES = prove
 (`!(k:A ring) M x i.
        x IN group_carrier(FST(cohcarrier_h1 M
               (group_carrier(unit_group(integer_mod_ring M)))
               (ring_module k))) /\
        i IN cohcarrier_gamma_h M
               (group_carrier(unit_group(integer_mod_ring M)))
        ==> x i IN ring_carrier k`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `group_carrier(unit_group(integer_mod_ring M))`;
    `ring_module (k:A ring)`] CARRIER_COHCARRIER_H1) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_ELIM_THM; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[MLCOEFF_GAMMA_H_CARRIER; CARRIER_SUBGROUP_OF] THEN
  REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN MESON_TAC[]);;

(* The identity of the map down, pointwise in k.                             *)
let MLXL_H1_DOWN_IDENTITY = prove
 (`!(k:A ring) M (H:int->bool) qq ca cb cc (x2:int^2^2->A) x1 t.
        qq IN ring_carrier k /\ cb IN ring_carrier k /\
        cc IN ring_carrier k /\
        (!i. i IN cohcarrier_gamma_h M H
             ==> x2 i IN ring_carrier k /\ x1 i IN ring_carrier k /\
                 t i IN ring_carrier k) /\
        ring_add k (ring_mul k (ring_add k qq (ring_1 k)) cc) cb = ca
        ==> group_mul (FST(cohcarrier_h1 M H (ring_module k)))
             (group_div (FST(cohcarrier_h1 M H (ring_module k)))
               (SND(cohcarrier_h1 M H (ring_module k)) qq
                 (group_mul (FST(cohcarrier_h1 M H (ring_module k)))
                   (SND(cohcarrier_h1 M H (ring_module k)) cb x2)
                   (SND(cohcarrier_h1 M H (ring_module k)) cc t)))
               (SND(cohcarrier_h1 M H (ring_module k)) ca t))
             (group_mul (FST(cohcarrier_h1 M H (ring_module k)))
               (SND(cohcarrier_h1 M H (ring_module k)) cb x1)
               (SND(cohcarrier_h1 M H (ring_module k)) cc t)) =
            SND(cohcarrier_h1 M H (ring_module k)) cb
             (group_mul (FST(cohcarrier_h1 M H (ring_module k)))
               (group_div (FST(cohcarrier_h1 M H (ring_module k)))
                 (SND(cohcarrier_h1 M H (ring_module k)) qq x2) t) x1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "val")
     (SUBST1_TAC o SYM))))) THEN
  REWRITE_TAC[cohcarrier_h1; ring_module; product_module; group_div;
              CONJUNCT2 SUBGROUP_GENERATED; PRODUCT_GROUP;
              RING_ADDITIVE_GROUP; FST; SND] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `i:int^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "val" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(i:int^2^2) IN cohcarrier_gamma_h M H`)) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC(RING_RULE
   `!(k:A ring) qq cb cc a b c.
        qq IN ring_carrier k /\ cb IN ring_carrier k /\
        cc IN ring_carrier k /\ a IN ring_carrier k /\
        b IN ring_carrier k /\ c IN ring_carrier k
        ==> ring_add k
             (ring_add k
               (ring_mul k qq
                 (ring_add k (ring_mul k cb a) (ring_mul k cc c)))
               (ring_neg k
                 (ring_mul k
                   (ring_add k (ring_mul k (ring_add k qq (ring_1 k)) cc) cb)
                   c)))
             (ring_add k (ring_mul k cb b) (ring_mul k cc c)) =
            ring_mul k cb
             (ring_add k (ring_add k (ring_mul k qq a) (ring_neg k c)) b)`)
  THEN ASM_REWRITE_TAC[]);;

(* A sum of combinations cb b + cc i.                                        *)
let MLXL_RING_SUM_COMBINATION = prove
 (`!(k:A ring) (s:K->bool) cb cc b i w.
        FINITE s /\ cb IN ring_carrier k /\ cc IN ring_carrier k /\
        (!x. x IN s
             ==> b x IN ring_carrier k /\ i x IN ring_carrier k /\
                 w x = ring_add k (ring_mul k cb (b x)) (ring_mul k cc (i x)))
        ==> ring_sum k s w =
            ring_add k (ring_mul k cb (ring_sum k s b))
                       (ring_mul k cc (ring_sum k s i))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k s
      (\x:K. ring_add k (ring_mul k cb (b x)) (ring_mul k cc (i x)):A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\x:K. ring_mul k cb (b x):A`;
    `\x:K. ring_mul k cc (i x):A`; `s:K->bool`] RING_SUM_ADD) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[]);;

(* The map j_d of a combination of two functions (they need not be           *)
(* homomorphisms).                                                           *)
let MLXL_J_DEG_COMBINATION = prove
 (`!(k:A ring) M (H:int->bool) M' (H':int->bool) d cb cc
    (b:int^2^2->A) i.
        cohcarrier_level_le M M' H H' d /\ ~(M' = 0) /\ ~(d = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        H' subgroup_of unit_group(integer_mod_ring M') /\
        cb IN ring_carrier k /\ cc IN ring_carrier k /\
        (!y. y IN cohcarrier_gamma_h M' H'
             ==> b y IN ring_carrier k /\ i y IN ring_carrier k)
        ==> cohcarrier_j_deg M H M' H' d (ring_module k)
              (RESTRICTION (cohcarrier_gamma_h M' H')
                (\y. ring_add k (ring_mul k cb (b y))
                                (ring_mul k cc (i y)))) =
            group_mul (FST(cohcarrier_h1 M H (ring_module k)))
              (SND(cohcarrier_h1 M H (ring_module k)) cb
                (cohcarrier_j_deg M H M' H' d (ring_module k)
                   (RESTRICTION (cohcarrier_gamma_h M' H') b)))
              (SND(cohcarrier_h1 M H (ring_module k)) cc
                (cohcarrier_j_deg M H M' H' d (ring_module k)
                   (RESTRICTION (cohcarrier_gamma_h M' H') i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `M':num`; `H':int->bool`; `d:num`]
    COHCARRIER_J_DEG_COSETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cu")) THEN
  REWRITE_TAC[cohcarrier_h1; cohcarrier_j_deg; ring_module; product_module;
              CONJUNCT2 SUBGROUP_GENERATED; PRODUCT_GROUP;
              RING_ADDITIVE_GROUP; FST; SND] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[MATCH_MP
   (MESON[RESTRICTION]
     `x IN s ==> !f:int^2^2->A. RESTRICTION s f x = f x`)
   (ASSUME `(g:int^2^2) IN cohcarrier_gamma_h M H`)] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC MLXL_RING_SUM_COMBINATION THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `X:int^2^2->bool` THEN DISCH_TAC THEN
  USE_THEN "cu" (fun th ->
    ASSUME_TAC(MATCH_MP th (CONJ
     (ASSUME `(g:int^2^2) IN cohcarrier_gamma_h M H`)
     (ASSUME `(X:int^2^2->bool) IN
              {left_coset (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h M H)) x
                 (IMAGE (cohcarrier_conj_lower d)
                        (cohcarrier_gamma_h M' H')) |x|
               x IN cohcarrier_gamma_h M H}`)))) THEN
  ASM_SIMP_TAC[RESTRICTION]);;

(* The setting of the three lemmas on j_q, j_(q^2), j_1 of the operator, and *)
(* the terms of their statements (the modulus is the prime q).               *)
let mlxl_down_ins tm = vsubst [`q:num`,`m:num`] (mlshr_jsum_ins tm);;

let mlxl_fold = REWRITE_RULE[GSYM ring_module];;

let mlxl_down_hyps = mlxl_down_ins
 `~(N = 0) /\ prime m /\ ~(m divides N) /\
  mgs_torus_set m (xs:P->bool) a x0 /\
  group_module_homomorphism (k:A ring)
    (general_linear_group (integer_mod_ring m))
    (vm:(P->A)group#(A->(P->A)->(P->A)),vm)
    (mgs_fun_act m (a:int^2^2->P->P) xs,mgs_fun_act m a xs) u /\
  (f:int^2^2->P->A) IN crossed_homomorphisms grp1 vm ind`;;

let mlxl_down_uf = mlxl_down_ins
 `RESTRICTION (group_carrier grp1)
    (\s. (u:(P->A)->(P->A)) ((f:int^2^2->P->A) s))`;;

let mlxl_down_j d ft =
  mk_comb(mk_comb(mk_comb(
   `cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
      (N * q EXP 2)
      (group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))):
      num->A group#(A->A->A)->(int^2^2->A)->int^2^2->A`,d),
   `ring_module (k:A ring)`),
   mk_comb(`ml_xi_restrict N q (x0:P):(int^2^2->P->A)->int^2^2->A`,ft));;

let mlxl_down_setup_tac =
  let ins = mlxl_down_ins in
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,N)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHR_JSUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "car1" (el 0 cs) THEN LABEL_TAC "yL" (el 8 cs)) THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_JSUM_STABILIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "yf" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`; `f:int^2^2->P->A`]
    MLXL_OP_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "zin" (el 1 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   (ins `!g. g IN gam1
             ==> (f:int^2^2->P->A) g IN
                 group_carrier(FST(vm:(P->A)group#(A->(P->A)->(P->A)))) /\
                 RESTRICTION (group_carrier grp1)
                   (\s. (u:(P->A)->(P->A)) (f s)) g = u (f g)`)
  (LABEL_TAC "fv") THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CROSSED_HOMOMORPHISMS_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC
       [ins `grp1:(int^2^2)group`; ins `ind:int^2^2->(P->A)->(P->A)`] THEN
      USE_THEN "car1" (fun th -> ASM_REWRITE_TAC[th]);
      USE_THEN "car1" (fun th -> ASM_REWRITE_TAC[RESTRICTION; th])];
    ALL_TAC];;

(* j_q of the operator.                                                      *)
let MLXL_DOWN_Q = prove
 (list_mk_forall
   ([`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `k:A ring`;
     `u:(P->A)->(P->A)`; `ca:A`; `f:int^2^2->P->A`],
    mk_imp(mk_conj(mlxl_down_hyps,
      mlxl_down_ins
       `!w. w IN group_carrier(FST(vm:(P->A)group#(A->(P->A)->(P->A))))
            ==> ring_sum (k:A ring) (xs:P->bool) ((u:(P->A)->(P->A)) w) =
                ring_mul k ca (ring_sum k xs w)`),
     mk_eq(mlxl_down_j `q:num` mlxl_down_uf,
           mk_comb(mk_comb(
            `SND(cohcarrier_h1 N
                   (group_carrier(unit_group(integer_mod_ring N)))
                   (ring_module (k:A ring)))`,`ca:A`),
            mlxl_down_j `q:num` `f:int^2^2->P->A`)))),
  let ins = mlxl_down_ins in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "sums")) THEN
  mlxl_down_setup_tac THEN REWRITE_TAC[ml_xi_restrict] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; mlxl_down_uf] MLSHR_JDEG_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `f:int^2^2->P->A`] MLSHR_JDEG_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[cohcarrier_h1; ring_module; product_module; SND] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "fv" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(g:int^2^2) IN gam1`)))) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  USE_THEN "sums" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The two ways between the levels N and N q after j_q of an image are T_q:  *)
(* j_q i_1 = T_q and j_1 i_q = the lower operator = T_q at the full unit     *)
(* group.                                                                    *)
let MLXL_DOWN_TABLE = prove
 (list_mk_forall
   ([`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `k:A ring`;
     `f:int^2^2->P->A`],
    mlxl_down_ins
     (mk_imp(
      `~(N = 0) /\ prime m /\ ~(m divides N) /\
       mgs_torus_set m (xs:P->bool) a x0 /\
       (f:int^2^2->P->A) IN
       crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A))) ind /\
       ml_xi_restrict N m (x0:P) f IN
       group_carrier(FST(cohcarrier_h1 (N * m EXP 2)
          (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
          (ring_module (k:A ring))))`,
      `cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
         (N * m) (group_carrier(unit_group(integer_mod_ring (N * m))))
         m (ring_module (k:A ring))
         (RESTRICTION gamL (\y. ring_sum k (xs:P->bool)
                                  ((f:int^2^2->P->A) y))) =
       cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N)))
         m (ring_module k)
         (cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
           (N * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
           m (ring_module k) (ml_xi_restrict N m (x0:P) f)) /\
       cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
         (N * m) (group_carrier(unit_group(integer_mod_ring (N * m))))
         1 (ring_module k)
         (RESTRICTION gamL (\y. ring_sum k xs
                                  (f (cohcarrier_conj_lower m y)))) =
       cohcarrier_hecke_t N (group_carrier(unit_group(integer_mod_ring N)))
         m (ring_module k)
         (cohcarrier_j_deg N (group_carrier(unit_group(integer_mod_ring N)))
           (N * m EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
           m (ring_module k) (ml_xi_restrict N m x0 f))`))),
  let ins = mlxl_down_ins in
  let a_t = ins
   `RESTRICTION gam1 (\g. ring_sum (k:A ring) (xs:P->bool)
                            ((f:int^2^2->P->A) g))` in
  let topn_t = `group_carrier(unit_group(integer_mod_ring N))`
  and rm_ts = [`ring_additive_group (k:A ring)`; `ring_mul (k:A ring)`] in
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_xi_restrict] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,N)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`] MLSHR_JSUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "yL" o el 8 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_JSUM_STABILIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "yf" o CONJUNCT2) THEN
  MP_TAC(SPECL [`N:num`; `q EXP 2`; `q:num`] MLSHR_LEVEL_LE_TOP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE; DISCH_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `f:int^2^2->P->A`] MLSHR_JDEG_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "jq")] THEN
  MP_TAC(mlxl_fold(ISPECL
   ([`k:A ring`; `N:num`; topn_t; `N * q EXP 2`;
     `group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))`; `q:num`] @
    rm_ts @
    [ins `RESTRICTION g3
           (\y. (f:int^2^2->P->A) (cohcarrier_conj_lower m y) (x0:P))`])
   COHCARRIER_J_DEG_IN_H1)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE; MULT_EQ_0;
                    EXP_EQ_0];
    ALL_TAC] THEN
  USE_THEN "jq" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (mk_conj(
     mk_eq(ins `RESTRICTION gamL (\y. ring_sum (k:A ring) (xs:P->bool)
                                        ((f:int^2^2->P->A) y))`,
           mk_comb(ins `cohcarrier_i_deg (N * m)
                          (group_carrier(unit_group
                            (integer_mod_ring (N * m)))) 1:
                        (int^2^2->A)->int^2^2->A`,a_t)),
     mk_eq(ins `RESTRICTION gamL (\y. ring_sum (k:A ring) (xs:P->bool)
                  ((f:int^2^2->P->A) (cohcarrier_conj_lower m y)))`,
           mk_comb(ins `cohcarrier_i_deg (N * m)
                          (group_carrier(unit_group
                            (integer_mod_ring (N * m)))) m:
                        (int^2^2->A)->int^2^2->A`,a_t))))
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [REWRITE_TAC[cohcarrier_i_deg; COHCARRIER_CONJ_LOWER_1;
                RESTRICTION_EXTENSION; o_THM; I_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "yL" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(y:int^2^2) IN gamL`)))) THEN
    USE_THEN "yf" (fun th ->
      ASSUME_TAC(CONJUNCT1(MATCH_MP th
        (ASSUME (ins `(y:int^2^2) IN gamL`))))) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE
   [MATCH_MP MLSHAP_PRE_H_TOP (ASSUME `~(N = 0)`)]
   (mlxl_fold(ISPECL
     ([`k:A ring`; `N:num`; `q:num`; topn_t] @ rm_ts @ [a_t])
     COHCARRIER_DEGENERACY_TABLE_PRIME))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 0 (CONJUNCTS th); el 3 (CONJUNCTS th)]) THEN
  MATCH_MP_TAC(mlxl_fold(ISPECL
   ([`k:A ring`; `N:num`; `q:num`] @ rm_ts @ [a_t])
   COHCARRIER_HECKE_SYM_TOP)) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE]);;

(* j_(q^2) and j_1 of the operator. The statements: jdu = j_d of the image   *)
(* of u o f, jdf = j_d of the image of f, jqf = j_q of the image of f.       *)
let mlxl_down_stmt d orb_tm =
  let mh_t =
   `cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
                  (ring_module (k:A ring))` in
  mk_imp(mk_conj(mlxl_down_hyps,
    mlxl_down_ins(vsubst [orb_tm,`orb:P->bool`]
     `cb IN ring_carrier (k:A ring) /\ cc IN ring_carrier k /\
      (!w. w IN group_carrier(FST(vm:(P->A)group#(A->(P->A)->(P->A))))
           ==> ring_sum k (orb:P->bool) ((u:(P->A)->(P->A)) w) =
               ring_add k (ring_mul k cb (ring_sum k orb w))
                          (ring_mul k cc (ring_sum k (xs:P->bool) w)))`)),
   vsubst
    [mlxl_down_j d mlxl_down_uf,`jdu:int^2^2->A`;
     mlxl_down_j d `f:int^2^2->P->A`,`jdf:int^2^2->A`;
     mlxl_down_j `q:num` `f:int^2^2->P->A`,`jqf:int^2^2->A`;
     mh_t,`mh:(int^2^2->A)group#(A->(int^2^2->A)->(int^2^2->A))`]
    `(jdu:int^2^2->A) =
     group_mul
      (FST(mh:(int^2^2->A)group#(A->(int^2^2->A)->(int^2^2->A))))
      (SND mh (cb:A) (jdf:int^2^2->A))
      (SND mh (cc:A)
        (cohcarrier_hecke_t N
          (group_carrier(unit_group(integer_mod_ring N))) q
          (ring_module (k:A ring)) (jqf:int^2^2->A)))`);;

let mlxl_down_vars =
  [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `k:A ring`;
   `u:(P->A)->(P->A)`; `cb:A`; `cc:A`; `f:int^2^2->P->A`];;

let MLXL_DOWN_Q2 = prove
 (list_mk_forall(mlxl_down_vars,
    mlxl_down_stmt `q EXP 2` `mlshr_upper_orbit q (a:int^2^2->P->P) (x0:P)`),
  let ins = mlxl_down_ins in
  let b_t =
   `\y:int^2^2. ring_sum (k:A ring)
                 (mlshr_upper_orbit q (a:int^2^2->P->P) (x0:P))
                 ((f:int^2^2->P->A) y)`
  and i_t =
   `\y:int^2^2. ring_sum (k:A ring) (xs:P->bool) ((f:int^2^2->P->A) y)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sums")))) THEN
  mlxl_down_setup_tac THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `f:int^2^2->P->A`] MLXL_DOWN_TABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
  REWRITE_TAC[ml_xi_restrict] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; mlxl_down_uf] MLSHR_JDEG_UPPER_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `f:int^2^2->P->A`] MLSHR_JDEG_UPPER_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `q:num`] MLSHR_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
    `N * q`; `group_carrier(unit_group(integer_mod_ring (N * q)))`; `q:num`;
    `cb:A`; `cc:A`; b_t; i_t] MLXL_J_DEG_COMBINATION)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; RING_SUM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "yL" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS(MATCH_MP th
      (ASSUME (ins `(y:int^2^2) IN gamL`)))))) THEN
  USE_THEN "fv" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(y:int^2^2) IN gam1`)))) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN USE_THEN "sums" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let MLXL_DOWN_1 = prove
 (list_mk_forall(mlxl_down_vars,
    mlxl_down_stmt `1` `mlshr_lower_orbit q (a:int^2^2->P->P) (x0:P)`),
  let ins = mlxl_down_ins in
  let b_t =
   `\y:int^2^2. ring_sum (k:A ring)
                 (mlshr_lower_orbit q (a:int^2^2->P->P) (x0:P))
                 ((f:int^2^2->P->A) (cohcarrier_conj_lower q y))`
  and i_t =
   `\y:int^2^2. ring_sum (k:A ring) (xs:P->bool)
                 ((f:int^2^2->P->A) (cohcarrier_conj_lower q y))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sums")))) THEN
  mlxl_down_setup_tac THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `f:int^2^2->P->A`] MLXL_DOWN_TABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  REWRITE_TAC[ml_xi_restrict] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; mlxl_down_uf] MLSHR_JDEG_LOWER_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `f:int^2^2->P->A`] MLSHR_JDEG_LOWER_SUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`; `1`] MLSHR_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[DIVIDES_1] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
    `N * q`; `group_carrier(unit_group(integer_mod_ring (N * q)))`; `1`;
    `cb:A`; `cc:A`; b_t; i_t] MLXL_J_DEG_COMBINATION)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; RING_SUM; ARITH_EQ];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "yf" (fun th ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP th
      (ASSUME (ins `(y:int^2^2) IN gamL`))))) THEN
  USE_THEN "fv" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME (ins `cohcarrier_conj_lower m (y:int^2^2) IN gam1`)))) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN USE_THEN "sums" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* THE THEOREM: the map down after the operator of u.                        *)
let ML_XI_OP_DOWN = prove
 (`!N q (xs:P->bool) a x0 (k:A ring) u ca cb cc z.
     ~(N = 0) /\ prime q /\ ~(q divides N) /\ mgs_torus_set q xs a x0 /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring q))
       (product_module xs (\x:P. ring_module k),
        product_module xs (\x:P. ring_module k))
       (mgs_fun_act q a xs,mgs_fun_act q a xs) u /\
     ca IN ring_carrier k /\ cb IN ring_carrier k /\ cc IN ring_carrier k /\
     ring_add k (ring_mul k (ring_of_num k (q + 1)) cc) cb = ca /\
     (!w. w IN group_carrier(FST(product_module xs (\x:P. ring_module k)))
          ==> ring_sum k xs (u w) = ring_mul k ca (ring_sum k xs w) /\
              ring_sum k (mlshr_upper_orbit q a x0) (u w) =
              ring_add k
               (ring_mul k cb (ring_sum k (mlshr_upper_orbit q a x0) w))
               (ring_mul k cc (ring_sum k xs w)) /\
              ring_sum k (mlshr_lower_orbit q a x0) (u w) =
              ring_add k
               (ring_mul k cb (ring_sum k (mlshr_lower_orbit q a x0) w))
               (ring_mul k cc (ring_sum k xs w))) /\
     z IN group_carrier(FST(cohcarrier_h1 (N * q EXP 2)
            (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
            (ring_module k)))
     ==> mlrsq_down k N q (ring_module k) (ml_xi_op k N q xs a x0 u z) =
         SND(cohcarrier_h1 N (group_carrier(unit_group(integer_mod_ring N)))
              (ring_module k))
           cb (mlrsq_down k N q (ring_module k) z)`,
  let topn_t = `group_carrier(unit_group(integer_mod_ring N))`
  and top3_t = `group_carrier(unit_group(integer_mod_ring (N * q EXP 2)))`
  and rm_ts = [`ring_additive_group (k:A ring)`; `ring_mul (k:A ring)`]
  and zf_t = `ml_xi_restrict N q (x0:P) (f:int^2^2->P->A)` in
  let jf d = mlxl_down_j d `f:int^2^2->P->A` in
  let jin_tac d dvd_tac =
    MP_TAC(mlxl_fold(ISPECL
     ([`k:A ring`; `N:num`; topn_t; `N * q EXP 2`; top3_t; d] @ rm_ts @
      [zf_t]) COHCARRIER_J_DEG_IN_H1)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MLSHR_LEVEL_LE_TOP THEN ASM_REWRITE_TAC[] THEN dvd_tac;
        ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE; MULT_EQ_0;
                        EXP_EQ_0; ARITH_EQ]];
      DISCH_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "rel")
        (CONJUNCTS_THEN2 (LABEL_TAC "sums") ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,N)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`] ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `z:int^2^2->A` (el 3 (CONJUNCTS th)))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int^2^2->P->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`; `f:int^2^2->P->A`]
    MLXL_OP_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[mlrsq_down] THEN
  jin_tac `q:num` (REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE) THEN
  jin_tac `q EXP 2` (REWRITE_TAC[DIVIDES_REFL]) THEN
  jin_tac `1` (REWRITE_TAC[DIVIDES_1]) THEN
  MP_TAC(mlxl_fold(ISPECL
   ([`k:A ring`; `N:num`; topn_t; `q:num`] @ rm_ts @ [jf `q:num`])
   COHCARRIER_HECKE_T_IN_H1)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`; `ca:A`; `f:int^2^2->P->A`]
    MLXL_DOWN_Q) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "sums" (fun s ->
      ACCEPT_TAC(el 0 (CONJUNCTS(MATCH_MP s th)))));
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`; `cb:A`; `cc:A`;
                 `f:int^2^2->P->A`] MLXL_DOWN_Q2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "sums" (fun s ->
      ACCEPT_TAC(el 1 (CONJUNCTS(MATCH_MP s th)))));
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `q:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `k:A ring`; `u:(P->A)->(P->A)`; `cb:A`; `cc:A`;
                 `f:int^2^2->P->A`] MLXL_DOWN_1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "sums" (fun s ->
      ACCEPT_TAC(el 2 (CONJUNCTS(MATCH_MP s th)))));
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(mlxl_fold(ISPECL
   ([`k:A ring`; `N:num`; topn_t; `q:num`] @ rm_ts)
   COHCARRIER_HECKE_T_HOMOMORPHISM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`ca:A`; jf `q:num`] o
    MATCH_MP MLXL_MODULE_HOMOMORPHISM_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC MLXL_H1_DOWN_IDENTITY THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:int^2^2` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC MLXL_H1_VALUES THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    USE_THEN "rel" (fun th ->
      REWRITE_TAC[REWRITE_RULE[RING_OF_NUM_ADD; RING_OF_NUM_1] th])]);;

(* ========================================================================= *)
(* 6. THE CENTRAL ELEMENT OF ONE PRIME. On the functions on the ordered      *)
(* pairs of distinct lines of (Z/q)^2 the central element of GL2(Z/q) for a  *)
(* subgroup h of the units has known sums: the sums over the pairs with a    *)
(* given first line, and with a given second line, are homomorphisms of      *)
(* modules to the functions on the lines, where the central element is       *)
(*   fn |-> |h| ((q + 1) fn + (q - 1) (sum of fn)).                          *)
(* The pairs with the first (second) line of the base pair are its orbit     *)
(* under the upper (lower) triangular matrices. So ML_XI_OP_DOWN applies to  *)
(* the operator ml_xi_prime, with cb = |h| (q + 1): ML_XI_DOWN.              *)
(* ========================================================================= *)

(* The sums over the fibres of an equivariant map of finite G-sets are a     *)
(* homomorphism of the modules of functions.                                 *)
let MLXL_FIBRE_SUM_HOMOMORPHISM = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (ys:Q->bool) (a:K->P->P)
    (b:K->Q->Q) (act:K->(P->A)->(P->A)) (act':K->(Q->A)->(Q->A)) (pr:P->Q).
        FINITE xs /\ group_action G xs a /\ group_action G ys b /\
        (!gm fn. gm IN group_carrier G
                 ==> act gm fn =
                     RESTRICTION xs (\x. fn (a (group_inv G gm) x))) /\
        (!gm fn. gm IN group_carrier G
                 ==> act' gm fn =
                     RESTRICTION ys (\y. fn (b (group_inv G gm) y))) /\
        (!x. x IN xs ==> pr x IN ys) /\
        (!gm x. gm IN group_carrier G /\ x IN xs
                ==> pr (a gm x) = b gm (pr x))
        ==> group_module_homomorphism k G
             (product_module xs (\x:P. ring_module k),
              product_module ys (\y:Q. ring_module k))
             (act,act')
             (\fn. RESTRICTION ys
                    (\y. ring_sum k {x | x IN xs /\ pr x = y} fn))`,
  let linv = REWRITE_RULE[IMP_CONJ] GROUP_ACTION_LINV
  and rinv = REWRITE_RULE[IMP_CONJ] GROUP_ACTION_RINV
  and clos = CONJUNCT1 o GEN_REWRITE_RULE I [group_action] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ga")
   (CONJUNCTS_THEN2 (LABEL_TAC "gb") (CONJUNCTS_THEN2 (LABEL_TAC "act")
     (CONJUNCTS_THEN2 (LABEL_TAC "act'")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqv"))))))) THEN
  SUBGOAL_THEN `!y:Q. FINITE {x:P | x IN xs /\ pr x = y}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              PERMUTATION_MODULE_CARRIER; PERMUTATION_MODULE_OPERATIONS;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `fn:P->A` THEN STRIP_TAC THEN X_GEN_TAC `y:Q` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; RING_SUM];
    MAP_EVERY X_GEN_TAC [`fn:P->A`; `fm:P->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:Q` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {x:P | x IN xs /\ pr x = (y:Q)}
        (\x. ring_add k (fn x) (fm x):A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_SIMP_TAC[IN_ELIM_THM]];
    MAP_EVERY X_GEN_TAC [`c:A`; `fn:P->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:Q` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {x:P | x IN xs /\ pr x = (y:Q)}
        (\x. ring_mul k c (fn x):A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM; RESTRICTION];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`gm:K`; `fn:P->A`] THEN STRIP_TAC THEN
  USE_THEN "act" (fun th -> ASM_SIMP_TAC[th]) THEN
  USE_THEN "act'" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `y:Q` THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_inv G (gm:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:P. x IN xs
           ==> (a:K->P->P) (group_inv G gm) x IN xs /\ a gm x IN xs /\
               a gm (a (group_inv G gm) x) = x /\
               a (group_inv G gm) (a gm x) = x) /\
    (b:K->Q->Q) (group_inv G gm) y IN ys /\
    b gm (b (group_inv G gm) y) = y`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ga" (fun ga -> USE_THEN "gb" (fun gb ->
      ASM_SIMP_TAC[MATCH_MP linv ga; MATCH_MP rinv ga; MATCH_MP rinv gb;
                   clos ga; clos gb]));
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k {x:P | x IN xs /\ pr x = (y:Q)}
      ((fn:P->A) o (a:K->P->P) (group_inv G gm))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(a:K->P->P) (group_inv G gm)`; `fn:P->A`;
    `{x:P | x IN xs /\ pr x = (y:Q)}`] RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x1:P`; `x2:P`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `(a:K->P->P) gm`) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `z:P` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:P` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
    STRIP_TAC THEN EXISTS_TAC `(a:K->P->P) gm z` THEN ASM_SIMP_TAC[]]);;

(* The sum over a finite set is the sum of the sums over the fibres of a map *)
(* into ys.                                                                  *)
let MLXL_RING_SUM_FIBRES = prove
 (`!(k:A ring) (xs:P->bool) (ys:Q->bool) (pr:P->Q) g.
        FINITE xs /\ (!x. x IN xs ==> pr x IN ys)
        ==> ring_sum k ys (\y. ring_sum k {x | x IN xs /\ pr x = y} g) =
            ring_sum k xs g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:P->Q`; `g:P->A`; `xs:P->bool`]
    RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_SUPERSET THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:Q` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{x:P | x IN xs /\ pr x = (y:Q)} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    REWRITE_TAC[RING_SUM_CLAUSES]]);;

(* The central element on the functions on a finite set with an action of    *)
(* GL2(Z/q) and an equivariant map pr to the lines: its sums over the fibres *)
(* of pr.                                                                    *)
let MLXL_AFFINE_SUM_FIBRES = prove
 (`!q (k:A ring) h (xs:P->bool) (a:int^2^2->P->P) (pr:P->int^2->bool) w y.
        prime q /\ h subgroup_of unit_group(integer_mod_ring q) /\
        FINITE xs /\
        group_action (general_linear_group (integer_mod_ring q)) xs a /\
        (!x. x IN xs ==> pr x IN cuspidal_projline q) /\
        (!s x. s IN group_carrier(general_linear_group (integer_mod_ring q)) /\
               x IN xs
               ==> pr (a s x) =
                   IMAGE (ring_matrix_vector_mul (integer_mod_ring q) s)
                         (pr x)) /\
        w IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
        y IN cuspidal_projline q
        ==> ring_sum k {x | x IN xs /\ pr x = y}
              (gl2_affine_sum (integer_mod_ring q) h
                (FST(product_module xs (\x:P. ring_module k)))
                (mgs_fun_act q a xs) w) =
            ring_mul k (ring_of_num k (CARD h))
             (ring_add k
               (ring_mul k (ring_of_num k (q + 1))
                  (ring_sum k {x | x IN xs /\ pr x = y} w))
               (ring_mul k (ring_of_int k (&q - &1)) (ring_sum k xs w)))`,
  let gl = `general_linear_group(integer_mod_ring q):(int^2^2)group`
  and b_t = `\(gg:int^2^2) (L:int^2->bool).
                IMAGE (ring_matrix_vector_mul (integer_mod_ring q) gg) L`
  and act_t = `mgs_fun_act q (a:int^2^2->P->P) (xs:P->bool):
               int^2^2->(P->A)->(P->A)`
  and ps_t = `\fn:P->A. RESTRICTION (cuspidal_projline q)
               (\y. ring_sum (k:A ring)
                      {x | x IN xs /\ (pr:P->int^2->bool) x = y} fn)` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; gl; `\x:int^2^2. x`]
    MLSHAP_PROJLINE_GROUP_ACTION) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gb") (LABEL_TAC "act'")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; gl; `xs:P->bool`; `cuspidal_projline q`; `a:int^2^2->P->P`;
    b_t; act_t; `cuspidal_ind q (k:A ring)`; `pr:P->int^2->bool`]
   MLXL_FIBRE_SUM_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV];
    DISCH_THEN(LABEL_TAC "hom")] THEN
  MP_TAC(ISPECL [`k:A ring`; gl; `xs:P->bool`; `a:int^2^2->P->P`; act_t]
    MLSHAP_PERM_GROUP_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; gl; `cuspidal_projline q`; b_t;
                 `cuspidal_ind q (k:A ring)`] MLSHAP_PERM_GROUP_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring q`; `h:int->bool`;
    `product_module (xs:P->bool) (\x:P. ring_module (k:A ring))`;
    `product_module (cuspidal_projline q)
       (\y:int^2->bool. ring_module (k:A ring))`;
    act_t; `cuspidal_ind q (k:A ring)`; ps_t; `w:P->A`]
   GL2_AFFINE_SUM_NATURAL) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING] THEN
  MP_TAC(ISPECL [`q:num`; `k:A ring`; `h:int->bool`;
    `RESTRICTION (cuspidal_projline q)
      (\y. ring_sum (k:A ring)
             {x | x IN xs /\ (pr:P->int^2->bool) x = y} (w:P->A))`]
    GL2_AFFINE_SUM_PROJLINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
                    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; RING_SUM];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `y:int^2->bool`) THEN
  ASM_SIMP_TAC[RESTRICTION] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (cuspidal_projline q)
      (\y. ring_sum (k:A ring)
             {x | x IN xs /\ (pr:P->int^2->bool) x = y} (w:P->A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[RESTRICTION];
    MATCH_MP_TAC MLXL_RING_SUM_FIBRES THEN ASM_REWRITE_TAC[]]);;

(* A matrix of GL2(Z/q) fixes the first (second) line of the base pair iff   *)
(* it is upper (lower) triangular: it moves the base pair as the reduction   *)
(* of a matrix of SL2(Z) does, for which this is known.                      *)
let MLXL_PAIRS_FIX = prove
 (`!q (s:int^2^2).
        prime q /\
        mgs_torus_set q (ml_line_pairs q) (mgs_pairs_act q)
                      (ml_line_pairs_base q) /\
        s IN group_carrier(general_linear_group (integer_mod_ring q))
        ==> (IMAGE (ring_matrix_vector_mul (integer_mod_ring q) s)
                   (FST(ml_line_pairs_base q)) =
             FST(ml_line_pairs_base q) <=>
             s$2$1 = ring_0 (integer_mod_ring q)) /\
            (IMAGE (ring_matrix_vector_mul (integer_mod_ring q) s)
                   (SND(ml_line_pairs_base q)) =
             SND(ml_line_pairs_base q) <=>
             s$1$2 = ring_0 (integer_mod_ring q))`,
  let r_t =
   `ring_matrix_map (ring_of_int (integer_mod_ring q)) (g:int^2^2):int^2^2` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `mgs_pairs_act q s (ml_line_pairs_base q) IN ml_line_pairs q`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> MATCH_MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I
      [group_action] (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [mgs_torus_set]
        th)))))) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[el 2 (CONJUNCTS(GEN_REWRITE_RULE I
      [mgs_torus_set] th))]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
                 `ml_line_pairs_base q`] MLSHR_TORUS_GAMMA_TRANSITIVE) THEN
  ASM_REWRITE_TAC[ARITH_EQ; COPRIME_1] THEN
  DISCH_THEN(MP_TAC o SPEC `mgs_pairs_act q s (ml_line_pairs_base q)`) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring q)) (g:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring q))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MLSHAP_RED_IN_GL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
                 `ml_line_pairs_base q`; `s:int^2^2`; r_t]
    MLSHR_TORUS_TRIANGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
                 `ml_line_pairs_base q`; r_t; `s:int^2^2`]
    MLSHR_TORUS_TRIANGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `mgs_pairs_act q
      (ring_matrix_map (ring_of_int (integer_mod_ring q)) (g:int^2^2))
      (ml_line_pairs_base q) =
    mgs_pairs_act q s (ml_line_pairs_base q)` THEN
  REWRITE_TAC[mgs_pairs_act; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[ml_line_pairs_base; FST; SND] THEN
  ASM_SIMP_TAC[MLSHAP_LINE1_FIX_EQ; MLSHAP_LINE2_FIX_EQ; MLSHAP_RED_21;
               MLSHR_RED_12] THEN
  SMT_TAC[]);;

(* The pairs with the first (second) line of the base pair are its orbit     *)
(* under the upper (lower) triangular matrices.                              *)
let MLXL_PAIRS_ORBITS = prove
 (`!q. prime q /\
       mgs_torus_set q (ml_line_pairs q) (mgs_pairs_act q)
                     (ml_line_pairs_base q)
       ==> {x | x IN ml_line_pairs q /\ FST x = FST(ml_line_pairs_base q)} =
           mlshr_upper_orbit q (mgs_pairs_act q) (ml_line_pairs_base q) /\
           {x | x IN ml_line_pairs q /\ SND x = SND(ml_line_pairs_base q)} =
           mlshr_lower_orbit q (mgs_pairs_act q) (ml_line_pairs_base q)`,
  let x_t = `x:(int^2->bool)#(int^2->bool)` in
  let is_x th = is_eq(concl th) && rand(concl th) = x_t in
  let fix = SPECL [`q:num`; `s:int^2^2`] MLXL_PAIRS_FIX in
  let half sel proj_eq =
    X_GEN_TAC x_t THEN EQ_TAC THENL
     [STRIP_TAC THEN
      USE_THEN "trans" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(x:(int^2->bool)#(int^2->bool)) IN ml_line_pairs q`))) THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC fix THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o sel) THEN
      UNDISCH_TAC proj_eq THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check is_x) THEN
      REWRITE_TAC[mgs_pairs_act; FST; SND];
      DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN CONJ_TAC THENL
       [USE_THEN "act" (MATCH_MP_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [group_action]) THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[mgs_pairs_act; FST; SND] THEN MP_TAC fix THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]]] in
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [mgs_torus_set] th) in
    LABEL_TAC "act" (el 1 cs) THEN ASSUME_TAC(el 2 cs) THEN
    LABEL_TAC "trans" (el 3 cs)) THEN
  REWRITE_TAC[mlshr_upper_orbit; mlshr_lower_orbit] THEN
  GEN_REWRITE_TAC BINOP_CONV [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [half CONJUNCT1
     `FST(x:(int^2->bool)#(int^2->bool)) = FST(ml_line_pairs_base q)`;
    half CONJUNCT2
     `SND(x:(int^2->bool)#(int^2->bool)) = SND(ml_line_pairs_base q)`]);;

(* The same with the constants in the form of ML_XI_OP_DOWN, and the sum     *)
(* over the whole set (the lines are q + 1 in number).                       *)
let MLXL_AFFINE_SUM_SUMS = prove
 (`!q (k:A ring) h (xs:P->bool) (a:int^2^2->P->P) (pr:P->int^2->bool) w.
        prime q /\ h subgroup_of unit_group(integer_mod_ring q) /\
        FINITE xs /\
        group_action (general_linear_group (integer_mod_ring q)) xs a /\
        (!x. x IN xs ==> pr x IN cuspidal_projline q) /\
        (!s x. s IN group_carrier(general_linear_group (integer_mod_ring q)) /\
               x IN xs
               ==> pr (a s x) =
                   IMAGE (ring_matrix_vector_mul (integer_mod_ring q) s)
                         (pr x)) /\
        w IN group_carrier(FST(product_module xs (\x:P. ring_module k)))
        ==> (!y. y IN cuspidal_projline q
                 ==> ring_sum k {x | x IN xs /\ pr x = y}
                       (gl2_affine_sum (integer_mod_ring q) h
                         (FST(product_module xs (\x:P. ring_module k)))
                         (mgs_fun_act q a xs) w) =
                     ring_add k
                      (ring_mul k (ring_of_num k (CARD h * (q + 1)))
                         (ring_sum k {x | x IN xs /\ pr x = y} w))
                      (ring_mul k
                        (ring_mul k (ring_of_num k (CARD h))
                                    (ring_of_int k (&q - &1)))
                        (ring_sum k xs w))) /\
            ring_sum k xs
              (gl2_affine_sum (integer_mod_ring q) h
                (FST(product_module xs (\x:P. ring_module k)))
                (mgs_fun_act q a xs) w) =
            ring_mul k
             (ring_add k
               (ring_mul k (ring_of_num k (q + 1))
                 (ring_mul k (ring_of_num k (CARD h))
                             (ring_of_int k (&q - &1))))
               (ring_of_num k (CARD h * (q + 1))))
             (ring_sum k xs w)`,
  let u_t =
   `gl2_affine_sum (integer_mod_ring q) h
      (FST(product_module (xs:P->bool) (\x:P. ring_module (k:A ring))))
      (mgs_fun_act q (a:int^2^2->P->P) xs) (w:P->A)`
  and cb_t = `ring_of_num (k:A ring) (CARD(h:int->bool) * (q + 1))`
  and cc_t = `ring_mul (k:A ring) (ring_of_num k (CARD(h:int->bool)))
                       (ring_of_int k (&q - &1))`
  and fw_t = `\y:int^2->bool. ring_sum (k:A ring)
                {x | x IN xs /\ (pr:P->int^2->bool) x = y} (w:P->A)` in
  let fu_t = vsubst [u_t,`w:P->A`] fw_t in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CUSPIDAL_PROJLINE_FINITE) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `y:int^2->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`q:num`; `k:A ring`; `h:int->bool`; `xs:P->bool`;
                   `a:int^2^2->P->P`; `pr:P->int^2->bool`; `w:P->A`;
                   `y:int^2->bool`] MLXL_AFFINE_SUM_FIBRES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_OF_NUM_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!(k:A ring) n m z f t.
          n IN ring_carrier k /\ m IN ring_carrier k /\
          z IN ring_carrier k /\ f IN ring_carrier k /\
          t IN ring_carrier k
          ==> ring_mul k n (ring_add k (ring_mul k m f) (ring_mul k z t)) =
              ring_add k (ring_mul k (ring_mul k n m) f)
                         (ring_mul k (ring_mul k n z) t)`) THEN
    REWRITE_TAC[RING_OF_NUM; RING_OF_INT; RING_SUM];
    DISCH_THEN(LABEL_TAC "fib")] THEN
  MP_TAC(ISPECL [`k:A ring`; `xs:P->bool`; `cuspidal_projline q`;
                 `pr:P->int^2->bool`; u_t] MLXL_RING_SUM_FIBRES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `cuspidal_projline q`; cb_t; cc_t; fw_t;
    `\y:int^2->bool. ring_sum (k:A ring) (xs:P->bool) (w:P->A)`; fu_t]
   MLXL_RING_SUM_COMBINATION)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_SUM] THEN
    SIMP_TAC[RING_MUL; RING_OF_NUM; RING_OF_INT] THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `xs:P->bool`; `cuspidal_projline q`;
                 `pr:P->int^2->bool`; `w:P->A`] MLXL_RING_SUM_FIBRES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_sum (k:A ring) (xs:P->bool) (w:P->A)`;
                 `cuspidal_projline q`] RING_SUM_CONST) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!(k:A ring) cb cc n t.
        cb IN ring_carrier k /\ cc IN ring_carrier k /\
        n IN ring_carrier k /\ t IN ring_carrier k
        ==> ring_add k (ring_mul k cb t) (ring_mul k cc (ring_mul k n t)) =
            ring_mul k (ring_add k (ring_mul k n cc) cb) t`) THEN
  SIMP_TAC[RING_MUL; RING_OF_NUM; RING_OF_INT; RING_SUM]);;

(* The central element of one prime on the functions on the pairs of lines   *)
(* is an endomorphism of the module of GL2(Z/q), with the sums that          *)
(* ML_XI_OP_DOWN asks for. First that instance of ML_XI_OP_DOWN:             *)
(*   cb = |h| (q + 1),  cc = |h| (q - 1),  ca = (q + 1) cc + cb,             *)
(* h = ml_xi_units p q.                                                      *)
let mlxl_elt_inst =
  let cb_t = `ring_of_num (k:A ring) (CARD(ml_xi_units p q) * (q + 1))`
  and cc_t = `ring_mul (k:A ring) (ring_of_num k (CARD(ml_xi_units p q)))
                       (ring_of_int k (&q - &1))` in
  let ca_t = vsubst [cb_t,`cb:A`; cc_t,`cc:A`]
   `ring_add (k:A ring) (ring_mul k (ring_of_num k (q + 1)) cc) cb` in
  ISPECL [`N:num`; `q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
          `ml_line_pairs_base q`; `k:A ring`; `ml_xi_elt (k:A ring) p q`;
          ca_t; cb_t; cc_t; `z:int^2^2->A`] ML_XI_OP_DOWN;;

let MLXL_ELT_FACTS = prove
 (let cs = conjuncts(lhand(concl mlxl_elt_inst)) in
  list_mk_forall([`k:A ring`; `p:num`; `q:num`],
    mk_imp(`prime q /\
            mgs_torus_set q (ml_line_pairs q) (mgs_pairs_act q)
                          (ml_line_pairs_base q)`,
           mk_conj(el 4 cs,el 9 cs))),
  let sums pr_t =
    ISPECL [`q:num`; `k:A ring`; `ml_xi_units p q`; `ml_line_pairs q`;
            `mgs_pairs_act q`; pr_t;
            `w:(int^2->bool)#(int^2->bool)->A`] MLXL_AFFINE_SUM_SUMS in
  let hyp_tac =
    ASM_REWRITE_TAC[ML_XI_UNITS_SUBGROUP; mgs_pairs_act; FST; SND] THEN
    SIMP_TAC[ml_line_pairs; IN_ELIM_THM]
  and base_tac =
    UNDISCH_TAC `ml_line_pairs_base q IN ml_line_pairs q` THEN
    SIMP_TAC[ml_line_pairs; IN_ELIM_THM] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [mgs_torus_set] th) in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs]) THEN
  MP_TAC(SPEC `q:num` MLXL_PAIRS_ORBITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ml_xi_elt] THEN MATCH_MP_TAC GL2_AFFINE_SUM_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                    ML_XI_UNITS_SUBGROUP] THEN
    MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN
    EXISTS_TAC `mgs_pairs_act q` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV];
    ALL_TAC] THEN
  X_GEN_TAC `w:(int^2->bool)#(int^2->bool)->A` THEN DISCH_TAC THEN
  REWRITE_TAC[ml_xi_elt] THEN
  MP_TAC(sums `FST:(int^2->bool)#(int^2->bool)->(int^2->bool)`) THEN
  ANTS_TAC THENL [hyp_tac; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `FST(ml_line_pairs_base q)`) ASSUME_TAC) THEN
  ANTS_TAC THENL [base_tac; DISCH_TAC] THEN
  MP_TAC(sums `SND:(int^2->bool)#(int^2->bool)->(int^2->bool)`) THEN
  ANTS_TAC THENL [hyp_tac; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `SND(ml_line_pairs_base q)` o CONJUNCT1) THEN
  ANTS_TAC THENL [base_tac; DISCH_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* THE MAP DOWN AND THE OPERATOR OF ONE PRIME: for a prime q not dividing N  *)
(* (and the pairs of lines a torus set of the modulus q),                    *)
(*   mlrsq_down o ml_xi_prime k p N q = |h| (q + 1) mlrsq_down,              *)
(* h = ml_xi_units p q the units modulo q of order prime to p.               *)
let ML_XI_DOWN = prove
 (`!(k:A ring) p N q z.
        ~(N = 0) /\ prime q /\ ~(q divides N) /\
        mgs_torus_set q (ml_line_pairs q) (mgs_pairs_act q)
                      (ml_line_pairs_base q) /\
        z IN group_carrier(FST(cohcarrier_h1 (N * q EXP 2)
               (group_carrier(unit_group(integer_mod_ring (N * q EXP 2))))
               (ring_module k)))
        ==> mlrsq_down k N q (ring_module k) (ml_xi_prime k p N q z) =
            SND(cohcarrier_h1 N
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (ring_module k))
              (ring_of_num k (CARD(ml_xi_units p q) * (q + 1)))
              (mlrsq_down k N q (ring_module k) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_xi_prime] THEN
  MP_TAC mlxl_elt_inst THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `p:num`; `q:num`] MLXL_ELT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM; RING_OF_INT]);;

the_interface := ml_aut_xi_levels_saved_interface;;
type_invention_error := ml_aut_xi_levels_saved_tie;;
