(* ========================================================================= *)
(* Langlands-Tunnell, the annihilator: FINITE. The spherical Hecke algebra   *)
(* of GL2 at a prime of a number field acting on functions on GL2 of the     *)
(* adeles that are left invariant under the upper unipotent group (the       *)
(* horocycle kernels cbd_horocycle of FLT/cbd_ann_defs.ml); the power        *)
(* sums cbd_hecke_power_sum of the spherical Hecke algebra; invariance under *)
(* diagonal elements of a level.                                             *)
(*                                                                           *)
(* Notation of this header, at a nonzero prime v of the integers of k: O_v   *)
(* the completed ring, K_v its field of fractions, G_v = GL2(K_v), U_v =     *)
(* local_integral_set k v = the image of GL2(O_v), pu an irreducible element *)
(* of O_v, q the cardinality of the residue field, n(z) = [[1,z],[0,1]],     *)
(* d(m,n) = diag(pu,1)^m diag(1,pu)^n, CT = gl2_hecke_constant_term (the     *)
(* sum over the cosets n(z) d(m,n) U_v, z in K_v), E_v the embedding of G_v  *)
(* into GL2 of the adeles (finite_gl_embedding o local_gl_embedding).        *)
(*                                                                           *)
(* The statements proved here:                                               *)
(*  ANN_PLACE_DATUM        the completion at v as a plain datum of           *)
(*                         FLT/localgl2.ml, with local_haar.                 *)
(*  ANN_SATAKE_ACTION      the integral of y(g) psi(t g) over G_v is the     *)
(*                         sum over (m,n) of CT y (m,n) psi(t d(m,n)), for   *)
(*                         y spherical, psi left invariant under n(z) and    *)
(*                         right invariant under U_v, t diagonal.            *)
(*  ANN_SATAKE_ADELIC      the same on GL2 of the adeles: the integral of    *)
(*                         hf(g) psi(y E_v(g)) is the sum of                 *)
(*                         CT hf (m,n) psi(E_v(d(m,n)) y).                   *)
(*  ANN_POWER_SUM_CLAUSES, ANN_POWER_SUM_SPHERICAL, ANN_POWER_SUM_UNIQUE,    *)
(*  ANN_POWER_SUM_CT       the power sums: the three clauses, they are       *)
(*                         spherical, the clauses determine them for any     *)
(*                         irreducible element, and for 1 <= n the constant  *)
(*                         term of the n-th one is q^n at (n,0), 1 at (0,n). *)
(*  ANN_LEVEL_INVARIANT    a function that is left invariant under n(t) and  *)
(*                         right invariant under a level is left invariant   *)
(*                         under the finite elements whose component at      *)
(*                         every prime is 1 or (for a outside the prime)     *)
(*                         diag(a,1), a an element of an annihilator.        *)
(* NOT proved here: ANN_SATAKE_KERNEL, ANN_POWER_SUM_KERNEL,                 *)
(* ANN_HOROCYCLE_PRINCIPAL. PART 6 has two building blocks for them:         *)
(*  CBDANN2_HOROCYCLE_UNIPOTENT   the kernel cbd_horocycle k f x y of ANY    *)
(*                         function f is invariant under y -> n(t) y.        *)
(*  CBDANN2_DIAGONAL_PRINCIPAL_INVARIANT   a function that is left invariant *)
(*                         under n(t) and right invariant under a set that   *)
(*                         contains the principal level of mi in the finite  *)
(*                         adelic group is left invariant under the DIAGONAL *)
(*                         elements of that principal level.                 *)
(*                                                                           *)
(* Method. PART 1: the Haar integral of a function that                      *)
(* is right invariant under a compact subgroup u and vanishes off finitely   *)
(* many left cosets of u is the measure of u times the sum of its values on  *)
(* these cosets (from MEASURE_INTEGRAL_INDICATOR_CONST and the invariance of *)
(* the measure, FLT/haarmeasure.ml); as a corollary the Haar integral        *)
(* of f1(y) f2(y^-1 x) is the coset sum hecke_convolution. PART 2: the       *)
(* place. PART 3: ANN_SATAKE_ACTION by regrouping the left cosets of U_v     *)
(* according to their Iwasawa type (GL2_SATAKE_IWASAWA_EXISTS, _UNIQUE of    *)
(* FLT/localgl2.ml). PART 4: the power sums, with the Satake map of          *)
(* GL2_EXISTS_HECKE_SATAKE_ALGHOM. PART 5: GL2 of the adeles (components,    *)
(* the embedding E_v, the conjugation y E_v(g) = E_v(y_v g y_v^-1) y) and    *)
(* ANN_SATAKE_ADELIC. PART 6: the two building blocks (translation          *)
(* invariance of the Haar integral over the adeles; the Iwasawa              *)
(* decomposition ADELE_GL2_IWASAWA and the normality of the principal level  *)
(* in the maximal compact group, ADELIC_PRINCIPAL_LEVEL_CONJ_MAXIMAL_COMPACT *)
(* of FLT/adelicprincipalunit.ml), and ANN_LEVEL_INVARIANT: its element      *)
(* d is diag((1,x),1) with x a unit of the finite adeles whose components    *)
(* are 1 or those of a; x and x^-1 are integral and congruent to 1 modulo    *)
(* mi, so d lies in the principal level of mi (6c, 6d).                      *)
(*                                                                           *)
(* type_invention_error is switched off before every needs line and on for   *)
(* the text of this file; the entry value is put back at the end. The file   *)
(* pins the numeral priorities after the needs lines and restores the        *)
(* interface at the end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 53 of the 62 theorems of this file are kept.  *)

let cbd_ann_finite_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "FLT/adelicprincipalunit.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := true;;

let cbd_ann_finite_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Label the conjuncts of the antecedent of the goal h1, h2, ...             *)

let CBDANN2_LABEL_HYPS_TAC : tactic =
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    EVERY(map2 (fun i c -> LABEL_TAC ("h" ^ string_of_int i) c)
               (1--length cs) cs));;

(* ------------------------------------------------------------------------- *)
(* PART 1. General lemmas.                                                   *)
(*                                                                           *)
(* 1a. Haar integrals of functions that are constant on the left cosets of   *)
(* a compact subgroup and vanish off finitely many of them.                  *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_INTEGRAL_FINITE_LEFT_COSETS = prove
 (`!(G:A group) top m u (f:A->complex) cs.
        haar_measure G top m /\ u subgroup_of G /\ compact_in top u /\
        FINITE cs /\
        (!c. c IN cs ==> ?x. x IN group_carrier G /\ c = left_coset G x u) /\
        (!x y. x IN group_carrier G /\ y IN u
               ==> f(group_mul G x y) = f x) /\
        (!x. x IN group_carrier G /\ ~(left_coset G x u IN cs)
             ==> f x = Cx(&0))
        ==> measure_integrable m f /\
            measure_integral m f =
            Cx(measure_value m u) * vsum cs (\c. f(@y. y IN c))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  USE_THEN "h1" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `left_invariant_measure (G:A group) m` THEN
    SIMP_TAC[left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [UNDISCH_TAC `radon_measure (top:A topology) m` THEN
    REWRITE_TAC[radon_measure] THEN
    DISCH_THEN(MP_TAC o SPEC `u:A->bool` o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [USE_THEN "h2" MP_TAC THEN SIMP_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A->bool. c IN cs
        ==> c IN measure_finite m /\ measure_value m c = measure_value m u`
  (LABEL_TAC "mc") THENL
   [X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    USE_THEN "h5" (MP_TAC o SPEC `c:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `u:A->bool`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN measure_carrier m
          ==> f x = vsum cs (\c. if x IN c then f(@y. y IN c) else Cx(&0))`
  (LABEL_TAC "pt") THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!c:A->bool. c IN cs ==> (x IN c <=> c = left_coset G x u)`
    ASSUME_TAC THENL
     [X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
      USE_THEN "h5" (MP_TAC o SPEC `c:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[IN_LEFT_COSET; LEFT_COSET_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum cs (\c:A->bool. if c = left_coset G x u
                          then (f:A->complex)(@y. y IN left_coset G x u)
                          else Cx(&0))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA] THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN `(@y:A. y IN left_coset G x u) IN left_coset G x u`
        MP_TAC THENL
         [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN
          REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
          EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID] THEN
          USE_THEN "h2" MP_TAC THEN SIMP_TAC[subgroup_of];
          REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
          DISCH_THEN(X_CHOOSE_THEN `y:A`
            (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
          CONV_TAC SYM_CONV THEN USE_THEN "h6" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        REWRITE_TAC[COMPLEX_VEC_0] THEN USE_THEN "h7" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A->bool. c IN cs
        ==> measure_integrable m
              (\x:A. if x IN c then (f:A->complex)(@y. y IN c) else Cx(&0)) /\
            measure_integral m
              (\x:A. if x IN c then (f:A->complex)(@y. y IN c) else Cx(&0)) =
            Cx(measure_value m u) * f(@y. y IN c)`
  (LABEL_TAC "ic") THENL
   [X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `c:A->bool`;
                   `(f:A->complex)(@y. y IN c)`]
      MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_CMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `f:A->complex`;
    `\x:A. vsum cs (\c:A->bool. if x IN c then (f:A->complex)(@y. y IN c)
                               else Cx(&0))`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN USE_THEN "pt" MATCH_ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\(c:A->bool) (x:A). if x IN c then (f:A->complex)(@y. y IN c)
                         else Cx(&0)`;
    `cs:(A->bool)->bool`]
   MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum cs (\c:A->bool. Cx(measure_value (m:A measure_space) u) *
                        (f:A->complex)(@y. y IN c))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL]]);;

(* The Haar integral of a function is invariant under left translation       *)
(* (HAAR_MEASURE_INTEGRAL_LEFT_TRANSLATE of FLT/cbd_real_twistedorb.ml,      *)
(* a file that is not under the needs lines of this one: proved again).      *)

let CBDANN2_HAAR_INTEGRAL_LEFT_TRANSLATE = prove
 (`!(G:A group) top m (f:A->real^N) a.
        haar_measure G top m /\ a IN group_carrier G
        ==> measure_integral m (\x. f(group_mul G a x)) =
            measure_integral m f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2) THEN
  REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`group_mul (G:A group) a`; `group_carrier (G:A group)`;
                 `m:A measure_space`; `f:A->real^N`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_MUL; o_DEF] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REFL_TAC);;

(* The Haar integral of f1(y) f2(y^-1 x), f1 a Hecke function of (G,u) and   *)
(* f2 left invariant under u, is the measure of u times the coset sum        *)
(* hecke_convolution (this is HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN of         *)
(* FLT/cbd_reg_vanish.ml, without the hypothesis that u is open and          *)
(* with integrability).                                                      *)

let HAAR_MEASURE_INTEGRAL_HECKE_CONVOLUTION = prove
 (`!(G:A group) top m u (f1:A->complex) (f2:A->complex) x.
        haar_measure G top m /\ u subgroup_of G /\ compact_in top u /\
        f1 IN hecke_functions G u complex_ring /\
        (!y z. y IN u /\ z IN group_carrier G
               ==> f2(group_mul G y z) = f2 z) /\
        x IN group_carrier G
        ==> measure_integrable m
              (\y. f1 y * f2(group_mul G (group_inv G y) x)) /\
            measure_integral m
              (\y. f1 y * f2(group_mul G (group_inv G y) x)) =
            Cx(measure_value m u) *
            hecke_convolution G u complex_ring f1 f2 x`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  USE_THEN "h4" (STRIP_ASSUME_TAC o REWRITE_RULE
   [hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV]) THEN
  USE_THEN "h2" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `u:A->bool`;
    `\y:A. (f1:A->complex) y * f2(group_mul G (group_inv G y) x)`;
    `{left_coset G y u | y |
      y IN group_carrier G /\ ~((f1:A->complex) y = Cx(&0))}`]
   HAAR_MEASURE_INTEGRAL_FINITE_LEFT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`y:A`; `w:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      BINOP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G (group_mul G y w)) x:A =
        group_mul G (group_inv G w) (group_mul G (group_inv G y) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL];
        USE_THEN "h5" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]];
      X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ1_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[hecke_convolution; COMPLEX_RING_CLAUSES] THEN
  ASM_SIMP_TAC[GSYM COMPLEX_RING_SUM] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `c:A->bool`]
    GL2_LEFT_COSET_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_ENTIRE] THEN DISJ1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [IN_ELIM_THM]) THEN
  REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 1b. Left cosets and Hecke functions.                                      *)
(* ------------------------------------------------------------------------- *)

(* The chosen element of a left coset.                                       *)

let LEFT_COSET_SELECT_FORM = prove
 (`!(G:A group) u x.
        u subgroup_of G /\ x IN group_carrier G
        ==> ?w. w IN u /\ (@y. y IN left_coset G x u) = group_mul G x w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(@y:A. y IN left_coset G x u) IN left_coset G x u`
  MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
    EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[GROUP_MUL_RID] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SIMP_TAC[];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN MESON_TAC[]]);;

(* The indicator of a double coset u x0 u does not change when x0 is         *)
(* multiplied on the right by an element of u.                               *)

let HECKE_INDICATOR_RIGHT_MUL = prove
 (`!(G:A group) u (r0:R ring) x0 c.
        u subgroup_of G /\ x0 IN group_carrier G /\ c IN u
        ==> hecke_indicator G u r0 (group_mul G x0 c) =
            hecke_indicator G u r0 x0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[hecke_indicator; FUN_EQ_THM; IN_DOUBLE_COSET] THEN
  X_GEN_TAC `z:A` THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G c b:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
    MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G (group_inv G c) b:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_RULE
     `group_mul (G:A group) (group_mul G a (group_mul G x0 c))
                (group_mul G (group_inv G c) b) =
      group_mul G (group_mul G a x0) b`]]);;

(* ------------------------------------------------------------------------- *)
(* PART 3 (local, for an abstract pair of a ring and its field). A function  *)
(* psi on GL2(k) that is left invariant under the unipotent matrices and     *)
(* right invariant under a subgroup u: psi(t (n(z) d) w) = psi(t d) for a    *)
(* diagonal matrix t, d in GL2(k) and w in u.                                *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_PSI_IWASAWA = prove
 (`!(k:B ring) (u:B^2^2->bool) (psi:B^2^2->complex) t1 t2 z d w.
        u subgroup_of general_linear_group k /\
        (!z g. z IN ring_carrier k /\
               g IN group_carrier(general_linear_group k)
               ==> psi(group_mul (general_linear_group k)
                         (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) g) =
                   psi g) /\
        (!g c. g IN group_carrier(general_linear_group k) /\ c IN u
               ==> psi(group_mul (general_linear_group k) g c) = psi g) /\
        ring_unit k t1 /\ ring_unit k t2 /\ z IN ring_carrier k /\
        d IN group_carrier(general_linear_group k) /\ w IN u
        ==> psi(group_mul (general_linear_group k)
                  (ring_mat2 t1 (ring_0 k) (ring_0 k) t2)
                  (group_mul (general_linear_group k)
                     (group_mul (general_linear_group k)
                        (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) d)
                     w)) =
            psi(group_mul (general_linear_group k)
                  (ring_mat2 t1 (ring_0 k) (ring_0 k) t2) d)`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN `(t1:B) IN ring_carrier k /\ t2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?z':B. z' IN ring_carrier k /\ ring_mul k z' t2 = ring_mul k t1 z`
  (X_CHOOSE_THEN `z':B` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `ring_mul k (ring_mul k t1 z) (ring_inv k (t2:B))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; GSYM RING_MUL_ASSOC; RING_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 t1 (ring_0 k) (ring_0 k) t2 IN
    group_carrier(general_linear_group (k:B ring)) /\
    ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
    group_carrier(general_linear_group k) /\
    ring_mat2 (ring_1 k) z' (ring_0 k) (ring_1 k) IN
    group_carrier(general_linear_group k) /\
    (w:B^2^2) IN group_carrier(general_linear_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1;
                    RING_0] THEN
    USE_THEN "h1" MP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group k)
      (ring_mat2 t1 (ring_0 k) (ring_0 k) t2)
      (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) =
    group_mul (general_linear_group k)
      (ring_mat2 (ring_1 k) z' (ring_0 k) (ring_1 k))
      (ring_mat2 (t1:B) (ring_0 k) (ring_0 k) t2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MAT2_EQ; RING_MUL_RID; RING_MUL_LID; RING_MUL_RZERO;
                 RING_MUL_LZERO; RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group k)
      (ring_mat2 t1 (ring_0 k) (ring_0 k) t2)
      (group_mul (general_linear_group k)
         (group_mul (general_linear_group k)
            (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) d) w) =
    group_mul (general_linear_group k)
      (group_mul (general_linear_group k)
         (ring_mat2 (ring_1 k) z' (ring_0 k) (ring_1 k))
         (group_mul (general_linear_group k)
            (ring_mat2 (t1:B) (ring_0 k) (ring_0 k) t2) d)) w`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `(psi:B^2^2->complex)
      (group_mul (general_linear_group k)
         (ring_mat2 (ring_1 k) z' (ring_0 k) (ring_1 k))
         (group_mul (general_linear_group k)
            (ring_mat2 t1 (ring_0 k) (ring_0 k) t2) d))` THEN
  CONJ_TAC THENL
   [USE_THEN "h3" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    USE_THEN "h2" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]]);;

(* The Haar integral of a Hecke function y of (G,u) against a function ph   *)
(* that is constant on classes of left cosets of u: the cosets are sorted    *)
(* into families sc i with representatives e i, and the integral is the      *)
(* measure of u times the sum of (the sum of y over sc i) ph(e i).          *)

let CBDANN2_HECKE_INTEGRAL_REGROUP = prove
 (`!(G:A group) top m u (y:A->complex) (ph:A->complex)
    (sc:K->(A->bool)->bool) (e:K->A).
        haar_measure G top m /\ u subgroup_of G /\ compact_in top u /\
        y IN hecke_functions G u complex_ring /\
        (!x w. x IN group_carrier G /\ w IN u
               ==> ph(group_mul G x w) = ph x) /\
        (!i c. c IN sc i ==> ?x. x IN group_carrier G /\
                                 c = left_coset G x u) /\
        (!x. x IN group_carrier G ==> ?i. left_coset G x u IN sc i) /\
        (!i j c. c IN sc i /\ c IN sc j ==> i = j) /\
        (!i x. x IN group_carrier G /\ left_coset G x u IN sc i
               ==> ph x = ph(e i))
        ==> measure_integral m (\g. y g * ph g) =
            Cx(measure_value m u) *
            vsum {i | ~(ring_sum complex_ring (sc i) (\c. y(@x. x IN c)) =
                        Cx(&0))}
                 (\i. ring_sum complex_ring (sc i) (\c. y(@x. x IN c)) *
                      ph(e i))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  USE_THEN "h4" (STRIP_ASSUME_TAC o REWRITE_RULE
   [hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV]) THEN
  USE_THEN "h2" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  ABBREV_TAC
   `cs = {left_coset G x u | x |
          x IN group_carrier G /\ ~((y:A->complex) x = Cx(&0))}` THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> (y:A->complex)(@z. z IN left_coset G x u) = y x /\
              (ph:A->complex)(@z. z IN left_coset G x u) = ph x`
  (LABEL_TAC "k1") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x:A`]
      LEFT_COSET_SELECT_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A->bool. c IN cs
        ==> (?x. x IN group_carrier G /\ c = left_coset G x u) /\
            ~((y:A->complex)(@z. z IN c) = Cx(&0))`
  (LABEL_TAC "k2a") THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G /\ ~((y:A->complex) x = Cx(&0))
          ==> left_coset G x u IN cs`
  (LABEL_TAC "k2b") THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(i:K) (c:A->bool).
        c IN sc i /\ ~((y:A->complex)(@x. x IN c) = Cx(&0)) ==> c IN cs`
  (LABEL_TAC "k3") THENL
   [MAP_EVERY X_GEN_TAC [`i:K`; `c:A->bool`] THEN STRIP_TAC THEN
    USE_THEN "h6" (MP_TAC o SPECL [`i:K`; `c:A->bool`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    USE_THEN "k2b" MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `u:A->bool`;
    `\g:A. (y:A->complex) g * ph g`; `cs:(A->bool)->bool`]
   HAAR_MEASURE_INTEGRAL_FINITE_LEFT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ1_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\(c:A->bool) (i:K). c IN (sc:K->(A->bool)->bool) i`;
    `\c:A->bool. (y:A->complex)(@z. z IN c) * (ph:A->complex)(@z. z IN c)`;
    `cs:(A->bool)->bool`;
    `{i:K | ?c:A->bool. c IN cs /\ c IN sc i}`]
   VSUM_GROUP_RELATION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [USE_THEN "k2a" (MP_TAC o SPEC `c:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
       (K ALL_TAC)) THEN
      USE_THEN "h7" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `i:K`) THEN ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "h8" MATCH_MP_TAC THEN
      EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {i:K | ?c:A->bool. c IN cs /\ c IN sc i}
         (\i. ring_sum complex_ring ((sc:K->(A->bool)->bool) i)
                (\c. (y:A->complex)(@x. x IN c)) *
              (ph:A->complex)((e:K->A) i))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_SUPERSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`complex_ring`; `\c:A->bool. (y:A->complex)(@x. x IN c)`;
        `(sc:K->(A->bool)->bool) i`] RING_SUM_EQ_0) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      USE_THEN "k3" (MP_TAC o SPECL [`i:K`; `c:A->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]]] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `FINITE {c:A->bool | c IN cs /\ c IN (sc:K->(A->bool)->bool) i}`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `cs:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{c:A->bool | c IN cs /\ c IN (sc:K->(A->bool)->bool) i} =
    {c | c IN sc i /\ ~((y:A->complex)(@x. x IN c) = Cx(&0))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `c:A->bool` THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "k2a" (MP_TAC o SPEC `c:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "k3" MATCH_MP_TAC THEN EXISTS_TAC `i:K` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum complex_ring ((sc:K->(A->bool)->bool) i)
      (\c. (y:A->complex)(@x. x IN c)) =
    vsum {c | c IN sc i /\ ~(y(@x. x IN c) = Cx(&0))}
         (\c. y(@x. x IN c))`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[GSYM RING_SUM_SUPPORT] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    MATCH_MP_TAC COMPLEX_RING_SUM THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {c:A->bool | c IN (sc:K->(A->bool)->bool) i /\
                      ~((y:A->complex)(@x. x IN c) = Cx(&0))}
         (\c. y(@x. x IN c) * (ph:A->complex)((e:K->A) i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `c:A->bool` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    USE_THEN "h6" (MP_TAC o SPECL [`i:K`; `c:A->bool`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    USE_THEN "k1" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "h9" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL]]);;

(* Matrix products in GL2 as group products.                                 *)

let CBDANN2_GL_MUL = prove
 (`!r:A ring. ring_matrix_mul r =
              group_mul(general_linear_group r:(A^N^N)group)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* The setting of a plain datum (r,k,h,p): the facts used below.             *)

let CBDANN2_DATUM_FACTS = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> field k /\ ring_homomorphism(r,k) h /\
            IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group r:(A^2^2)group))
            subgroup_of general_linear_group k /\
            h p IN ring_carrier k /\ ring_unit k (h p) /\
            ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k) IN
            group_carrier(general_linear_group k) /\
            ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) IN
            group_carrier(general_linear_group k) /\
            (!z. z IN ring_carrier k
                 ==> ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
                     group_carrier(general_linear_group k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `field (k:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (r:A ring,k:B ring) h` THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible r (p:A)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP) THEN ASM_SIMP_TAC[]);;

(* The diagonal elements d(m,n) and their unipotent translates lie in GL2.   *)

let CBDANN2_DATUM_DZ = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> (!m n. group_mul (general_linear_group k)
                     (group_zpow (general_linear_group k)
                        (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
                     (group_zpow (general_linear_group k)
                        (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) n)
                   IN group_carrier(general_linear_group k)) /\
            (!z m n. z IN ring_carrier k
                     ==> group_mul (general_linear_group k)
                           (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
                           (group_mul (general_linear_group k)
                              (group_zpow (general_linear_group k)
                                 (ring_mat2 (h p) (ring_0 k) (ring_0 k)
                                            (ring_1 k)) m)
                              (group_zpow (general_linear_group k)
                                 (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                                            (h p)) n))
                         IN group_carrier(general_linear_group k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDANN2_DATUM_FACTS) THEN
  REPEAT STRIP_TAC THEN
  REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[GROUP_ZPOW]);;

(* The integral of a spherical function y against psi(t g), psi left         *)
(* invariant under the unipotent matrices and right invariant under the      *)
(* image u of GL2(r), t diagonal: the measure of u times the sum over (m,n)  *)
(* of the constant term of y at (m,n) times psi(t d(m,n)). (A general        *)
(* statement on a plain datum.)                                              *)

let GL2_SPHERICAL_INTEGRAL_CONSTANT_TERM = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) top m
    (y:B^2^2->complex) (psi:B^2^2->complex) t1 t2.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        haar_measure (general_linear_group k) top m /\
        compact_in top
          (IMAGE (ring_matrix_map h)
                 (group_carrier(general_linear_group r))) /\
        y IN hecke_functions (general_linear_group k)
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group r))) complex_ring /\
        (!z g. z IN ring_carrier k /\
               g IN group_carrier(general_linear_group k)
               ==> psi(ring_matrix_mul k
                         (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) g) =
                   psi g) /\
        (!g c. g IN group_carrier(general_linear_group k) /\
               c IN IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))
               ==> psi(ring_matrix_mul k g c) = psi g) /\
        ring_unit k t1 /\ ring_unit k t2
        ==> measure_integral m
              (\g. y g *
                   psi(ring_matrix_mul k
                         (ring_mat2 t1 (ring_0 k) (ring_0 k) t2) g)) =
            Cx(measure_value m
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r)))) *
            vsum {mn | ~(gl2_hecke_constant_term k
                           (IMAGE (ring_matrix_map h)
                                  (group_carrier(general_linear_group r)))
                           (h p) complex_ring y mn = Cx(&0))}
                 (\mn. gl2_hecke_constant_term k
                         (IMAGE (ring_matrix_map h)
                                (group_carrier(general_linear_group r)))
                         (h p) complex_ring y mn *
                       psi(ring_matrix_mul k
                             (ring_mat2 t1 (ring_0 k) (ring_0 k) t2)
                             (group_mul (general_linear_group k)
                                (group_zpow (general_linear_group k)
                                   (ring_mat2 (h p) (ring_0 k) (ring_0 k)
                                              (ring_1 k)) (FST mn))
                                (group_zpow (general_linear_group k)
                                   (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                                              (h p)) (SND mn)))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CBDANN2_GL_MUL; gl2_hecke_constant_term] THEN
  CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    CBDANN2_DATUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "sub"; "hp"; "hpu"; "d1"; "d2"; "nz"]
          (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `ring_mat2 t1 (ring_0 k) (ring_0 k) t2 IN
    group_carrier(general_linear_group (k:B ring))`
  (LABEL_TAC "tg") THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    CBDANN2_DATUM_DZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dz1") (LABEL_TAC "dz2")) THEN
  MP_TAC(ISPECL
   [`general_linear_group (k:B ring):(B^2^2)group`;
    `top:(B^2^2)topology`; `m:(B^2^2)measure_space`;
    `IMAGE (ring_matrix_map (h:A->B))
           (group_carrier(general_linear_group (r:A ring):(A^2^2)group))`;
    `y:B^2^2->complex`;
    `\g:B^2^2. (psi:B^2^2->complex)
                (group_mul (general_linear_group k)
                   (ring_mat2 t1 (ring_0 k) (ring_0 k) t2) g)`;
    `\mn:int#int.
        {left_coset (general_linear_group (k:B ring))
           (group_mul (general_linear_group k)
              (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
              (group_mul (general_linear_group k)
                 (group_zpow (general_linear_group k)
                    (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                    (FST mn))
                 (group_zpow (general_linear_group k)
                    (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
                    (SND mn))))
           (IMAGE (ring_matrix_map h)
                  (group_carrier
                     (general_linear_group (r:A ring):(A^2^2)group))) | z |
         z IN ring_carrier k}`;
    `\mn:int#int.
        group_mul (general_linear_group (k:B ring))
          (group_zpow (general_linear_group k)
             (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
             (FST mn))
          (group_zpow (general_linear_group k)
             (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
             (SND mn))`]
   CBDANN2_HECKE_INTEGRAL_REGROUP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`x:B^2^2`; `w:B^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:B^2^2) IN group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [USE_THEN "sub" MP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group k)
        (ring_mat2 t1 (ring_0 k) (ring_0 k) t2)
        (group_mul (general_linear_group k) x w) =
      group_mul (general_linear_group k)
        (group_mul (general_linear_group k)
           (ring_mat2 (t1:B) (ring_0 k) (ring_0 k) t2) x) w`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC];
      USE_THEN "h8" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `x:B^2^2`]
      GL2_SATAKE_IWASAWA_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; EXISTS_PAIR_THM] THEN MESON_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC
     [`m1:int`; `n1:int`; `m2:int`; `n2:int`; `c:B^2^2->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `z1:B` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `z2:B` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `z1:B`; `z2:B`;
      `m1:int`; `n1:int`; `m2:int`; `n2:int`]
     GL2_SATAKE_IWASAWA_UNIQUE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`mn:int#int`; `x:B^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SYM)))) THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MATCH_MP_TAC CBDANN2_PSI_IWASAWA THEN
  USE_THEN "sub" (fun th -> EXISTS_TAC(lhand(concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The place: the completion of a number field at a nonzero prime    *)
(* of its integers as a plain datum of the local theory, with local_haar.    *)
(* ------------------------------------------------------------------------- *)

let cbdann2_has (c:string) (t:term) =
  can (find_term (fun u -> is_const u && fst(dest_const u) = c)) t;;

let ANN_PLACE_DATUM = prove
 (`!(k:A ring) (v:A->bool). number_field k /\ (prime_ideal (ring_of_integers
     k) (v) /\ ~((v) = {ring_0 k})) ==> DVR (adic_completion_ring
    (ring_of_integers k) (v)) /\ field_of_fractions ((adic_completion_ring
     (ring_of_integers k) (v)),(fraction_ring(adic_completion_ring
      (ring_of_integers k) (v)))) (ring_fractionate (adic_completion_ring
     (ring_of_integers k) (v)) {a | ring_regular (adic_completion_ring
     (ring_of_integers k) (v)) a}) /\ ring_irreducible (adic_completion_ring
    (ring_of_integers k) (v)) (@wq. ring_irreducible (adic_completion_ring
     (ring_of_integers k) (v)) wq) /\ FINITE(ring_carrier(quotient_ring
     (adic_completion_ring (ring_of_integers k) (v)) (ideal_generated
      (adic_completion_ring (ring_of_integers k) (v)) {(@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers k) (v)) wq)}))) /\
   local_integral_set k v = IMAGE (ring_matrix_map (ring_fractionate
     (adic_completion_ring (ring_of_integers k) (v)) {a | ring_regular
     (adic_completion_ring (ring_of_integers k) (v)) a}))
   (group_carrier(general_linear_group (adic_completion_ring
      (ring_of_integers k) (v)))) /\ haar_measure (general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
   (general_linear_topology (fraction_ring(adic_completion_ring
      (ring_of_integers k) (v))) (adic_completion_field_topology
     (ring_of_integers k) v)) (local_haar k v) /\ measure_value (local_haar k
    v) (local_integral_set k v) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `v:A->bool`]
           DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  SUBGOAL_THEN
   `ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring)) v)
      (@wq. ring_irreducible
              (adic_completion_ring (ring_of_integers k) v) wq)`
   ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN MATCH_MP_TAC DVR_EXISTS_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_RESIDUE_FINITE THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    FIRST_X_ASSUM(MP_TAC o check
      (fun th -> cbdann2_has "ring_irreducible" (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o check
      (fun th -> cbdann2_has "DVR" (concl th))) THEN
    REWRITE_TAC[DVR] THEN
    MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL]]);;

(* The facts about the place in the form used below.                         *)

let CBDANN2_PLACE_FACTS = prove
 (`!(k:A ring) (v:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k})
        ==> DVR (adic_completion_ring (ring_of_integers k) v) /\
            field_of_fractions
              (adic_completion_ring (ring_of_integers k) v,
               fraction_ring(adic_completion_ring (ring_of_integers k) v))
              (ring_fractionate (adic_completion_ring (ring_of_integers k) v)
                 {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) v) a}) /\
            local_integral_set k v =
            IMAGE (ring_matrix_map
                    (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) v)
                       {a | ring_regular
                              (adic_completion_ring (ring_of_integers k) v)
                              a}))
                  (group_carrier
                    (general_linear_group
                      (adic_completion_ring (ring_of_integers k) v))) /\
            haar_measure
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
              (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (adic_completion_field_topology (ring_of_integers k) v))
              (local_haar k v) /\
            measure_value (local_haar k v) (local_integral_set k v) = &1 /\
            compact_in
              (general_linear_topology
                (fraction_ring(adic_completion_ring (ring_of_integers k) v))
                (adic_completion_field_topology (ring_of_integers k) v))
              (local_integral_set k v) /\
            local_integral_set k v subgroup_of
            general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC RING_MATRIX_MAP_GL_SUBGROUP) THEN
  ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* PART 4. The power sums of the spherical Hecke algebra.                    *)
(*                                                                           *)
(* 4a. Sums over all pairs of integers of a function with one or two points  *)
(* of support.                                                               *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_RING_SUM_ONE = prove
 (`!(f:int#int->complex) a.
        (!x. ~(x = a) ==> f x = Cx(&0))
        ==> ring_sum complex_ring (:int#int) f = f a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `f:int#int->complex`; `{a:int#int}`;
                 `(:int#int)`] RING_SUM_SUPERSET) THEN
  ASM_SIMP_TAC[SUBSET_UNIV; IN_UNIV; IN_SING; COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_SING; VSUM_SING]);;

let CBDANN2_RING_SUM_TWO = prove
 (`!(f:int#int->complex) a b.
        ~(a = b) /\ (!x. ~(x = a) /\ ~(x = b) ==> f x = Cx(&0))
        ==> ring_sum complex_ring (:int#int) f = f a + f b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `f:int#int->complex`; `{a:int#int,b}`;
                 `(:int#int)`] RING_SUM_SUPERSET) THEN
  REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM;
              COMPLEX_RING_CLAUSES] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_INSERT; FINITE_EMPTY; VSUM_CLAUSES;
           IN_INSERT; NOT_IN_EMPTY; COMPLEX_VEC_0; COMPLEX_ADD_RID] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 4b. The constant term on the spherical Hecke algebra of a plain datum     *)
(* (r,k,h,p) with finite residue field, for complex values: it is the map    *)
(* of GL2_EXISTS_HECKE_SATAKE_ALGHOM, so linear, with the values there, and  *)
(* convolution with the indicators of the double cosets of diag(p,1) and of  *)
(* diag(p,p) acts by q (shift by (1,0)) + (shift by (0,1)), by the shift by  *)
(* (1,1). The group u is a variable with u = the image of GL2(r) as a        *)
(* hypothesis (at a place it is local_integral_set).                         *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_CT_CLAUSES = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) u.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
        u = IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r))
        ==> u subgroup_of general_linear_group k /\
            (!g. g IN group_carrier(general_linear_group k)
                 ==> hecke_indicator (general_linear_group k) u complex_ring g
                     IN hecke_functions (general_linear_group k) u
                          complex_ring) /\
            (!f c. f IN hecke_functions (general_linear_group k) u
                          complex_ring
                   ==> gl2_hecke_constant_term k u (h p) complex_ring
                         (\x. c * f x) =
                       (\mn. c * gl2_hecke_constant_term k u (h p)
                                   complex_ring f mn)) /\
            (!f f2 c. f IN hecke_functions (general_linear_group k) u
                             complex_ring /\
                      f2 IN hecke_functions (general_linear_group k) u
                              complex_ring
                      ==> gl2_hecke_constant_term k u (h p) complex_ring
                            (\x. f x - c * f2 x) =
                          (\mn. gl2_hecke_constant_term k u (h p)
                                  complex_ring f mn -
                                c * gl2_hecke_constant_term k u (h p)
                                      complex_ring f2 mn)) /\
            gl2_hecke_constant_term k u (h p) complex_ring
              (hecke_indicator (general_linear_group k) u complex_ring
                 (group_id(general_linear_group k))) =
            (\mn. if mn = (&0,&0) then Cx(&1) else Cx(&0)) /\
            gl2_hecke_constant_term k u (h p) complex_ring
              (hecke_indicator (general_linear_group k) u complex_ring
                 (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))) =
            (\mn. if mn = (&1,&0)
                  then Cx(&(CARD(ring_carrier
                             (quotient_ring r (ideal_generated r {p})))))
                  else if mn = (&0,&1) then Cx(&1) else Cx(&0)) /\
            (!f. f IN hecke_functions (general_linear_group k) u complex_ring
                 ==> gl2_hecke_constant_term k u (h p) complex_ring
                       (hecke_convolution (general_linear_group k) u
                          complex_ring
                          (hecke_indicator (general_linear_group k) u
                             complex_ring
                             (ring_mat2 (h p) (ring_0 k) (ring_0 k)
                                        (ring_1 k))) f) =
                     (\mn. Cx(&(CARD(ring_carrier
                             (quotient_ring r (ideal_generated r {p}))))) *
                           gl2_hecke_constant_term k u (h p) complex_ring f
                             (FST mn - &1,SND mn) +
                           gl2_hecke_constant_term k u (h p) complex_ring f
                             (FST mn,SND mn - &1))) /\
            (!f. f IN hecke_functions (general_linear_group k) u complex_ring
                 ==> gl2_hecke_constant_term k u (h p) complex_ring
                       (hecke_convolution (general_linear_group k) u
                          complex_ring
                          (hecke_indicator (general_linear_group k) u
                             complex_ring
                             (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)))
                          f) =
                     (\mn. gl2_hecke_constant_term k u (h p) complex_ring f
                             (FST mn - &1,SND mn - &1)))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  USE_THEN "h5" (fun th ->
    MP_TAC(REWRITE_RULE[GSYM th]
     (ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
        CBDANN2_DATUM_FACTS)) THEN
    MP_TAC(REWRITE_RULE[GSYM th]
     (ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
        GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON)) THEN
    MP_TAC(REWRITE_RULE
     [GSYM th; COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_OF_NUM]
     (ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `complex_ring`]
        GL2_EXISTS_HECKE_SATAKE_ALGHOM))) THEN
  REMOVE_THEN "h5" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sat:(B^2^2->complex)->int#int->complex`
   (fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["s1"; "s2"; "s3"; "s4"; "s5"; "s6"; "s7"] (CONJUNCTS th)))) THEN
  DISCH_THEN(LABEL_TAC "fin") THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "sub"; "hp"; "hpu"; "d1"; "d2"; "nz"]
          (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!g:B^2^2. g IN group_carrier(general_linear_group k)
        ==> hecke_indicator (general_linear_group k) u complex_ring g IN
            hecke_functions (general_linear_group k) u complex_ring`
  (LABEL_TAC "ind") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B^2^2->complex.
        f IN hecke_functions (general_linear_group k) u complex_ring
        ==> gl2_hecke_constant_term k u ((h:A->B) p) complex_ring f = sat f`
  (LABEL_TAC "ct") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; gl2_hecke_constant_term] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "s1" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `hecke_indicator (general_linear_group k) u complex_ring
      (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) IN
    hecke_functions (general_linear_group k) u complex_ring /\
    hecke_indicator (general_linear_group k) u complex_ring
      (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)) IN
    hecke_functions (general_linear_group k) u complex_ring /\
    hecke_indicator (general_linear_group k) u complex_ring
      (group_id(general_linear_group (k:B ring))) IN
    hecke_functions (general_linear_group k) u complex_ring`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "ind" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                    RING_UNIT_1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sub" ACCEPT_TAC;
    USE_THEN "ind" ACCEPT_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:B^2^2. c * (f:B^2^2->complex) x) IN
      hecke_functions (general_linear_group k) u complex_ring`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (k:B ring):(B^2^2)group`; `u:B^2^2->bool`;
        `complex_ring`; `c:complex`; `f:B^2^2->complex`]
       HECKE_FUNCTIONS_MUL) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x:B^2^2. (f:B^2^2->complex) x - c * f2 x) = (\x. f x + --c * f2 x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:B^2^2. --c * (f2:B^2^2->complex) x) IN
      hecke_functions (general_linear_group k) u complex_ring`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (k:B ring):(B^2^2)group`; `u:B^2^2->bool`;
        `complex_ring`; `--c:complex`; `f2:B^2^2->complex`]
       HECKE_FUNCTIONS_MUL) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\x:B^2^2. (f:B^2^2->complex) x + --c * f2 x) IN
      hecke_functions (general_linear_group k) u complex_ring`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (k:B ring):(B^2^2)group`; `u:B^2^2->bool`;
        `complex_ring`; `f:B^2^2->complex`;
        `\x:B^2^2. --c * (f2:B^2^2->complex) x`]
       HECKE_FUNCTIONS_ADD) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `f:B^2^2->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `hecke_convolution (general_linear_group k) u complex_ring
        (hecke_indicator (general_linear_group k) u complex_ring
           (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)))
        (f:B^2^2->complex) IN
      hecke_functions (general_linear_group k) u complex_ring`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `mn:int#int` THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
      [rand(lhand w); `(&1:int,&0:int)`; `(&0:int,&1:int)`]
      CBDANN2_RING_SUM_TWO)) THEN
    REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ; ARITH_EQ] THEN
    ANTS_TAC THENL
     [SIMP_TAC[COMPLEX_MUL_LZERO];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_SUB_RZERO; COMPLEX_MUL_LID]];
    X_GEN_TAC `f:B^2^2->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `hecke_convolution (general_linear_group k) u complex_ring
        (hecke_indicator (general_linear_group k) u complex_ring
           (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p)))
        (f:B^2^2->complex) IN
      hecke_functions (general_linear_group k) u complex_ring`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `mn:int#int` THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
      [rand(lhand w); `(&1:int,&1:int)`] CBDANN2_RING_SUM_ONE)) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [SIMP_TAC[COMPLEX_MUL_LZERO];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID]]]);;

(* ------------------------------------------------------------------------- *)
(* 4c. Complex multiples and differences of Hecke functions; the             *)
(* indicators of the double cosets of diag(p,1) and diag(p,p) and the        *)
(* residue cardinality do not depend on the irreducible element p.           *)
(* ------------------------------------------------------------------------- *)

let HECKE_FUNCTIONS_COMPLEX_LMUL = prove
 (`!(G:A group) u c (f:A->complex).
        f IN hecke_functions G u complex_ring
        ==> (\x. c * f x) IN hecke_functions G u complex_ring`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `complex_ring`; `c:complex`;
                 `f:A->complex`] HECKE_FUNCTIONS_MUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]);;

let HECKE_FUNCTIONS_COMPLEX_SUB_LMUL = prove
 (`!(G:A group) u c (f:A->complex) f2.
        f IN hecke_functions G u complex_ring /\
        f2 IN hecke_functions G u complex_ring
        ==> (\x. f x - c * f2 x) IN hecke_functions G u complex_ring`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A. (f:A->complex) x - c * f2 x) = (\x. f x + --c * f2 x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `complex_ring`;
                 `f:A->complex`; `\x:A. --c * (f2:A->complex) x`]
    HECKE_FUNCTIONS_ADD) THEN
  ASM_SIMP_TAC[HECKE_FUNCTIONS_COMPLEX_LMUL; COMPLEX_RING_CLAUSES]);;

let CBDANN2_INDICATOR_ASSOCIATE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) w u (r0:R ring).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        ring_irreducible r w /\
        u = IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r))
        ==> hecke_indicator (general_linear_group k) u r0
              (ring_mat2 (h w) (ring_0 k) (ring_0 k) (ring_1 k)) =
            hecke_indicator (general_linear_group k) u r0
              (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) /\
            hecke_indicator (general_linear_group k) u r0
              (ring_mat2 (h w) (ring_0 k) (ring_0 k) (h w)) =
            hecke_indicator (general_linear_group k) u r0
              (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) /\
            ideal_generated r {w} = ideal_generated r {p}`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `w:A`] DVR_IRREDUCIBLE_ASSOCIATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    CBDANN2_DATUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "sub"; "hp"; "hpu"; "d1"; "d2"; "nz"]
          (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
   [USE_THEN "h3" MP_TAC THEN SIMP_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_mul r p e) = ring_mul k (h p) (h e) /\
    h e IN ring_carrier k /\
    h (ring_0 r) = ring_0 k /\ h (ring_1 r) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_0;
                  RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mat2 ((h:A->B) (ring_mul r p e)) (ring_0 k) (ring_0 k) (ring_1 k) =
      group_mul (general_linear_group k)
        (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))
        (ring_matrix_map h (ring_mat2 e (ring_0 r) (ring_0 r) (ring_1 r)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MAP_MAT2;
                   RING_MATRIX_MUL_MAT2_DIAGONAL; RING_0; RING_1;
                   RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_LID];
      MATCH_MP_TAC HECKE_INDICATOR_RIGHT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                      RING_UNIT_1]];
    SUBGOAL_THEN
     `ring_mat2 ((h:A->B) (ring_mul r p e)) (ring_0 k) (ring_0 k)
                (h (ring_mul r p e)) =
      group_mul (general_linear_group k)
        (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))
        (ring_matrix_map h (ring_mat2 e (ring_0 r) (ring_0 r) e))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MAP_MAT2;
                   RING_MATRIX_MUL_MAT2_DIAGONAL; RING_0; RING_1;
                   RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_LID];
      MATCH_MP_TAC HECKE_INDICATOR_RIGHT_MUL THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0]];
    ASM_SIMP_TAC[IDEALS_GENERATED_SING_EQ; RING_MUL;
                 RING_ASSOCIATES_RMUL]]);;

(* ------------------------------------------------------------------------- *)
(* 4d. The lemmas of 4b and 4c at a place, by modus ponens with the          *)
(* conjuncts of ANN_PLACE_DATUM (r, k, h, p, u := the completed ring, its    *)
(* field of fractions, ring_fractionate, the chosen irreducible element,     *)
(* local_integral_set k v). Each is of the form                              *)
(*   !k v. number_field k /\ prime_ideal (ring_of_integers k) v /\           *)
(*         ~(v = {ring_0 k}) ==> (the conclusion of the lemma);              *)
(* CBDANN2_PLACE_ASSOC has the further variable pv and the hypothesis that   *)
(* pv is irreducible in the completed ring.                                  *)
(* ------------------------------------------------------------------------- *)

let cbdann2_place_terms =
  [`adic_completion_ring (ring_of_integers (k:A ring)) v`;
   `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
   `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) v)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) v) a}`;
   `@wq. ring_irreducible
           (adic_completion_ring (ring_of_integers (k:A ring)) v) wq`];;

let CBDANN2_PLACE_CT =
  let pd = UNDISCH(SPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) in
  let cs = CONJUNCTS pd in
  GENL [`k:A ring`; `v:A->bool`] (DISCH (hd(hyp pd))
   (MP (ISPECL (cbdann2_place_terms @ [`local_integral_set (k:A ring) v`])
          CBDANN2_CT_CLAUSES)
       (end_itlist CONJ [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs])));;

let CBDANN2_PLACE_DIAG =
  let pd = UNDISCH(SPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) in
  let cs = CONJUNCTS pd in
  GENL [`k:A ring`; `v:A->bool`] (DISCH (hd(hyp pd))
   (MP (ISPECL cbdann2_place_terms CBDANN2_DATUM_FACTS)
       (end_itlist CONJ [el 0 cs; el 1 cs; el 2 cs])));;

let CBDANN2_PLACE_ASSOC =
  let pd = UNDISCH(SPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) in
  let cs = CONJUNCTS pd in
  let it =
   `ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring)) v)
                     (pv:num->A->bool)` in
  GENL [`k:A ring`; `v:A->bool`; `pv:num->A->bool`]
   (DISCH (hd(hyp pd)) (DISCH it
     (MP (ISPECL (cbdann2_place_terms @
                  [`pv:num->A->bool`; `local_integral_set (k:A ring) v`;
                   `complex_ring`])
            CBDANN2_INDICATOR_ASSOCIATE)
         (end_itlist CONJ [el 0 cs; el 1 cs; el 2 cs; ASSUME it; el 4 cs]))));;

(* ------------------------------------------------------------------------- *)
(* 4e. ANN_POWER_SUM_CLAUSES: the three clauses of the power sums, from      *)
(* the recursion on pairs.                                                   *)
(* ------------------------------------------------------------------------- *)

let ANN_POWER_SUM_CLAUSES = prove
 (`!(k:A ring) (v:A->bool). ((cbd_hecke_power_sum k v) 0 = (\x. Cx(&2) *
     hecke_indicator (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
     (local_integral_set k (v)) complex_ring (group_id (general_linear_group
       (fraction_ring (adic_completion_ring (ring_of_integers k) (v))))) x)
    /\ (cbd_hecke_power_sum k v) 1 = hecke_indicator (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
    (local_integral_set k (v)) complex_ring (ring_mat2 (ring_fractionate
      (adic_completion_ring (ring_of_integers k) (v)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) (v)) a} ((@wq.
        ring_irreducible (adic_completion_ring (ring_of_integers k) (v))
        wq))) (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
         k) (v)))) (ring_0 (fraction_ring(adic_completion_ring
        (ring_of_integers k) (v)))) (ring_1
      (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))) /\
    (!i. (cbd_hecke_power_sum k v) (i + 2) = (\x. hecke_convolution
      (general_linear_group (fraction_ring (adic_completion_ring
         (ring_of_integers k) (v)))) (local_integral_set k (v)) complex_ring
      (hecke_indicator (general_linear_group (fraction_ring
         (adic_completion_ring (ring_of_integers k) (v))))
       (local_integral_set k (v)) complex_ring (ring_mat2 (ring_fractionate
         (adic_completion_ring (ring_of_integers k) (v)) {a | ring_regular
         (adic_completion_ring (ring_of_integers k) (v)) a} ((@wq.
           ring_irreducible (adic_completion_ring (ring_of_integers k) (v))
           wq))) (ring_0 (fraction_ring (adic_completion_ring
           (ring_of_integers k) (v)))) (ring_0 (fraction_ring
          (adic_completion_ring (ring_of_integers k) (v)))) (ring_1
         (fraction_ring (adic_completion_ring (ring_of_integers k) (v))))))
      ((cbd_hecke_power_sum k v) (i + 1)) x - Cx(&(CARD(ring_carrier
         (quotient_ring (adic_completion_ring (ring_of_integers k) (v))
          (ideal_generated (adic_completion_ring (ring_of_integers k) (v))
           {((@wq. ring_irreducible (adic_completion_ring (ring_of_integers
               k) (v)) wq))}))))) * hecke_convolution (general_linear_group
       (fraction_ring (adic_completion_ring (ring_of_integers k) (v))))
      (local_integral_set k (v)) complex_ring (hecke_indicator
       (general_linear_group (fraction_ring (adic_completion_ring
          (ring_of_integers k) (v)))) (local_integral_set k (v)) complex_ring
       (ring_mat2 (ring_fractionate (adic_completion_ring (ring_of_integers
           k) (v)) {a | ring_regular (adic_completion_ring (ring_of_integers
           k) (v)) a} ((@wq. ring_irreducible (adic_completion_ring
            (ring_of_integers k) (v)) wq))) (ring_0 (fraction_ring
          (adic_completion_ring (ring_of_integers k) (v)))) (ring_0
         (fraction_ring (adic_completion_ring (ring_of_integers k) (v))))
        (ring_fractionate (adic_completion_ring (ring_of_integers k) (v)) {a
         | ring_regular (adic_completion_ring (ring_of_integers k) (v)) a}
         ((@wq. ring_irreducible (adic_completion_ring (ring_of_integers k)
            (v)) wq))))) ((cbd_hecke_power_sum k v) i) x)))`,
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cbd_hecke_power_sum; cbd_hecke_power_pair; FST];
    REWRITE_TAC[cbd_hecke_power_sum; num_CONV `1:num`;
                cbd_hecke_power_pair; FST; SND];
    GEN_TAC THEN
    REWRITE_TAC[cbd_hecke_power_sum;
                ARITH_RULE `(i:num) + 2 = SUC(SUC i)`;
                ARITH_RULE `(i:num) + 1 = SUC i`] THEN
    REWRITE_TAC[cbd_hecke_power_pair; FST; SND]]);;

(* ------------------------------------------------------------------------- *)
(* 4f. ANN_POWER_SUM_SPHERICAL: the power sums are spherical (induction in   *)
(* steps of two on the clauses).                                             *)
(* ------------------------------------------------------------------------- *)

let ANN_POWER_SUM_SPHERICAL = prove
 (`!(k:A ring) (v:A->bool) n. number_field k /\ (prime_ideal (ring_of_integers
     k) (v) /\ ~((v) = {ring_0 k})) ==> cbd_hecke_power_sum k v n IN
   cbd_local_spherical k v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] CBDANN2_PLACE_CT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "sub" (CONJUNCT1 th) THEN
                       LABEL_TAC "ind" (CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] CBDANN2_PLACE_DIAG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "subi"; "hp"; "hpu"; "d1"; "d2"; "nz"]
          (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] ANN_POWER_SUM_CLAUSES) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["c0"; "c1"; "c2"] (CONJUNCTS th))) THEN
  REWRITE_TAC[cbd_local_spherical] THEN
  SUBGOAL_THEN
   `!n. cbd_hecke_power_sum (k:A ring) v n IN
        hecke_functions
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          (local_integral_set k v) complex_ring /\
        cbd_hecke_power_sum k v (n + 1) IN
        hecke_functions
          (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
          (local_integral_set k v) complex_ring`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN
    USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c1" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_FUNCTIONS_COMPLEX_LMUL THEN
      CONV_TAC(LAND_CONV ETA_CONV) THEN
      USE_THEN "ind" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_ID];
      USE_THEN "ind" MATCH_MP_TAC THEN USE_THEN "d1" ACCEPT_TAC];
    REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2 /\ SUC n = n + 1`] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC HECKE_FUNCTIONS_COMPLEX_SUB_LMUL THEN CONJ_TAC THEN
    CONV_TAC(LAND_CONV ETA_CONV) THEN
    MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "ind" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* 4g. ANN_POWER_SUM_UNIQUE: the three clauses for any irreducible element   *)
(* determine the power sums.                                                 *)
(* ------------------------------------------------------------------------- *)

let ANN_POWER_SUM_UNIQUE = prove
 (`!(k:A ring) (v:A->bool) pp
   (pw:num->((num->A->bool)#(num->A->bool)->bool)^2^2->complex). number_field
   k /\ (prime_ideal (ring_of_integers k) (v) /\ ~((v) = {ring_0 k})) /\
   ring_irreducible (adic_completion_ring (ring_of_integers k) (v)) pp /\
   ((pw) 0 = (\x. Cx(&2) * hecke_indicator (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
     (local_integral_set k (v)) complex_ring (group_id (general_linear_group
       (fraction_ring (adic_completion_ring (ring_of_integers k) (v))))) x)
    /\ (pw) 1 = hecke_indicator (general_linear_group
     (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
    (local_integral_set k (v)) complex_ring (ring_mat2 (ring_fractionate
      (adic_completion_ring (ring_of_integers k) (v)) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) (v)) a} (pp)) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers k) (v)))) (ring_0
      (fraction_ring(adic_completion_ring (ring_of_integers k) (v)))) (ring_1
      (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))) /\
    (!i. (pw) (i + 2) = (\x. hecke_convolution (general_linear_group
       (fraction_ring (adic_completion_ring (ring_of_integers k) (v))))
      (local_integral_set k (v)) complex_ring (hecke_indicator
       (general_linear_group (fraction_ring (adic_completion_ring
          (ring_of_integers k) (v)))) (local_integral_set k (v)) complex_ring
       (ring_mat2 (ring_fractionate (adic_completion_ring (ring_of_integers
           k) (v)) {a | ring_regular (adic_completion_ring (ring_of_integers
           k) (v)) a} (pp)) (ring_0 (fraction_ring (adic_completion_ring
           (ring_of_integers k) (v)))) (ring_0 (fraction_ring
          (adic_completion_ring (ring_of_integers k) (v)))) (ring_1
         (fraction_ring (adic_completion_ring (ring_of_integers k) (v))))))
      ((pw) (i + 1)) x - Cx(&(CARD(ring_carrier (quotient_ring
          (adic_completion_ring (ring_of_integers k) (v)) (ideal_generated
           (adic_completion_ring (ring_of_integers k) (v)) {(pp)}))))) *
      hecke_convolution (general_linear_group (fraction_ring
        (adic_completion_ring (ring_of_integers k) (v)))) (local_integral_set
       k (v)) complex_ring (hecke_indicator (general_linear_group
        (fraction_ring (adic_completion_ring (ring_of_integers k) (v))))
       (local_integral_set k (v)) complex_ring (ring_mat2 (ring_fractionate
         (adic_completion_ring (ring_of_integers k) (v)) {a | ring_regular
         (adic_completion_ring (ring_of_integers k) (v)) a} (pp)) (ring_0
         (fraction_ring (adic_completion_ring (ring_of_integers k) (v))))
        (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers k)
           (v)))) (ring_fractionate (adic_completion_ring (ring_of_integers
           k) (v)) {a | ring_regular (adic_completion_ring (ring_of_integers
           k) (v)) a} (pp)))) ((pw) i) x))) ==> pw = cbd_hecke_power_sum k v`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `v:A->bool`; `pv:num->A->bool`;
    `pw:num->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`; `pv:num->A->bool`]
    CBDANN2_PLACE_ASSOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `v:A->bool`] ANN_POWER_SUM_CLAUSES) THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  SUBGOAL_THEN
   `!n. (pw:num->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) n =
        cbd_hecke_power_sum (k:A ring) v n /\
        pw (n + 1) = cbd_hecke_power_sum k v (n + 1)`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2 /\ SUC n = n + 1`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* PART 5. GL2 of the adeles.                                                *)
(*                                                                           *)
(* 5a. Components and the embedding at a prime. (CBDANN2_HOM,                *)
(* CBDANN2_LOCAL_AT_EVAL, CBDANN2_LOCAL_AT_HOM and CBDANN2_ADELE_GL_EQ are   *)
(* the lemmas ORBA_HOM, ORBA_LOCAL_AT_EVAL, ORBA_LOCAL_AT_HOMOMORPHISM and   *)
(* ORBA_ADELE_GL_EQ of FLT/cbd_orb_adelic.ml, which is not under the         *)
(* needs lines of this file: proved again with its proofs.)                  *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_MEASURE_INTEGRAL_EQ = prove
 (`!m (f:A->real^N) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o MATCH_MP MEASURE_INTEGRAL_EQ_ON));;

let CBDANN2_GL_ID = prove
 (`!r:A ring. group_id(general_linear_group r:(A^N^N)group) =
              ring_matrix_1 r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let CBDANN2_HOM = prove
 (`!(G:A group) (G':B group) (f:A->B).
     group_homomorphism (G,G') f
     ==> (!x. x IN group_carrier G ==> f x IN group_carrier G') /\
         f(group_id G) = group_id G' /\
         (!x. x IN group_carrier G
              ==> f(group_inv G x) = group_inv G' (f x)) /\
         (!x y. x IN group_carrier G /\ y IN group_carrier G
                ==> f(group_mul G x y) = group_mul G' (f x) (f y))`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]);;

let CBDANN2_LOCAL_AT_EVAL = prove
 (`!(k:A ring) p x.
     local_at k p x = ring_matrix_map (\y. y p) (ring_matrix_map SND x)`,
  REWRITE_TAC[local_at; ring_matrix_map] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

let CBDANN2_LOCAL_AT = prove
 (`!(k:A ring) p x. local_at k p x = ring_matrix_map (\a. SND a p) x`,
  REWRITE_TAC[local_at; ring_matrix_map]);;

let CBDANN2_LOCAL_AT_HOM = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k})
     ==> group_homomorphism
          (general_linear_group(adele_ring k),
           general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
          (local_at k p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `local_at (k:A ring) p = ring_matrix_map (\a. SND a p)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; local_at; ring_matrix_map]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GL2_ADELE_LOCAL]);;

let CBDANN2_ADELE_GL_EQ = prove
 (`!(k:A ring) x y.
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     ring_matrix_map FST x = ring_matrix_map FST y /\
     (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
          ==> local_at k q x = local_at k q y)
     ==> x = y`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CBDANN2_LOCAL_AT_EVAL]) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  MATCH_MP_TAC ADELICGL2_FINITE_ADELE_MATRIX_EQ_IMP THEN
  EXISTS_TAC `ring_of_integers (k:A ring)` THEN
  ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP; ADELICGL2_SND_GL;
               RING_OF_INTEGERS]);;

(* The embedding of GL2 of the completion at p into GL2 of the adeles.       *)

let CBDANN2_EMB_FACTS = prove
 (`!(k:A ring) p.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> (!(x:((num->A->bool)#(num->A->bool)->bool)^2^2).
              x IN group_carrier
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))
              ==> finite_gl_embedding k
                    (local_gl_embedding (ring_of_integers k) p x) IN
                  group_carrier(general_linear_group(adele_ring k)) /\
                  ring_matrix_map FST
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) p x)) =
                  group_id(general_linear_group(infinite_adele_ring k))) /\
         (!(x:((num->A->bool)#(num->A->bool)->bool)^2^2) y.
                x IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p))) /\
                y IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p)))
                ==> finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) p
                        (group_mul
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) p)))
                          x y)) =
                    group_mul (general_linear_group(adele_ring k))
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) p x))
                      (finite_gl_embedding k
                        (local_gl_embedding (ring_of_integers k) p y))) /\
         (!q (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
              prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
              ==> local_at k q
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) p x)) =
                  if q = p then x
                  else group_id
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL; FINITE_GL_EMBEDDING_COMPONENTS;
                 CBDANN2_GL_ID];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CBDANN2_GL_MUL] THEN
    ASM_SIMP_TAC[ADELICGL2_LGE_MUL; ADELICGL2_FGE_MUL;
                 ADELICGL2_LGE_RING_MATRIX;
                 RING_MATRIX_GENERAL_LINEAR_GROUP];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[CBDANN2_LOCAL_AT_EVAL; FINITE_GL_EMBEDDING_COMPONENTS] THEN
    ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT; RING_OF_INTEGERS;
                 CBDANN2_GL_ID]]);;

(* An element of GL2 of the adeles moves the embedding at v to its           *)
(* conjugate by the component at v: y E(g) = E(y_v g y_v^-1) y.              *)

let CBDANN2_EMB_CONJUGATE = prove
 (`!(k:A ring) v y x.
     number_field k /\ prime_ideal (ring_of_integers k) v /\
     ~(v = {ring_0 k}) /\
     y IN group_carrier(general_linear_group(adele_ring k)) /\
     x IN group_carrier
           (general_linear_group
             (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
     ==> group_mul (general_linear_group(adele_ring k)) y
           (finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) v x)) =
         group_mul (general_linear_group(adele_ring k))
           (finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) v
               (group_mul
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) v)))
                 (group_mul
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)))
                   (local_at k v y) x)
                 (group_inv
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)))
                   (local_at k v y)))))
           y`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDANN2_EMB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "e3"))) THEN
  MP_TAC(MATCH_MP CBDANN2_HOM
   (ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "a4")))) THEN
  SUBGOAL_THEN
   `local_at (k:A ring) v y IN
    group_carrier
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) v)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDANN2_LOCAL_AT_HOM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP CBDANN2_HOM) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
     (group_mul
       (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
       (local_at (k:A ring) v y) x)
     (group_inv
       (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
       (local_at k v y)) IN
    group_carrier
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) v)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MATCH_MP_TAC CBDANN2_ADELE_GL_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_RID; GROUP_MUL_LID] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] CBDANN2_LOCAL_AT_HOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CBDANN2_HOM) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_LID]]);;

(* The embedding at p of a unipotent matrix is the unipotent matrix of an    *)
(* adele.                                                                    *)

let CBDANN2_EMB_UNIPOTENT = prove
 (`!(k:A ring) p z.
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0 k}) /\
     z IN ring_carrier
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
     ==> ?t. t IN ring_carrier(adele_ring k) /\
             finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) p
                 (ring_mat2
                   (ring_1 (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p)))
                   z
                   (ring_0 (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p)))
                   (ring_1 (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p))))) =
             ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                       (ring_1(adele_ring k))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  EXISTS_TAC
   `(ring_0(infinite_adele_ring (k:A ring)),
     finite_adele_splice (ring_of_integers k) p
       (ring_0(finite_adele_ring(ring_of_integers k))) z)` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
    MATCH_MP_TAC FINITE_ADELE_SPLICE_IN_CARRIER THEN
    ASM_REWRITE_TAC[RING_0];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDANN2_EMB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1")
   (CONJUNCTS_THEN2 (LABEL_TAC "e2") (LABEL_TAC "e3"))) THEN
  SUBGOAL_THEN
   `ring_mat2
     (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
     z
     (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
     (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
    IN group_carrier
        (general_linear_group
          (fraction_ring
            (adic_completion_ring (ring_of_integers (k:A ring)) p)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDANN2_ADELE_GL_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2; CBDANN2_GL_ID; RING_MATRIX_1_MAT2;
                adele_ring; PROD_RING];
    ALL_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
  REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  USE_THEN "e3" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[CBDANN2_LOCAL_AT; RING_MATRIX_MAP_MAT2; adele_ring;
              PROD_RING] THEN
  ASM_SIMP_TAC[FINITE_ADELE_SPLICE_COMPONENT; RING_OF_INTEGERS] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[CBDANN2_GL_ID; RING_MATRIX_1_MAT2]);;

(* ------------------------------------------------------------------------- *)
(* 5b. The local theorem for translation by any element of GL2(k): the       *)
(* integral of y(x) psi(g0 x) is the measure of u times the sum of the       *)
(* constant term of y at (m,n) times psi(d(m,n) g0). (From the diagonal      *)
(* case by the Iwasawa decomposition g0 = n(z) t c, c in u, and the          *)
(* invariance of the integral under x -> c x.)                               *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_COMMUTE_MUL = prove
 (`!(G:A group) x y t.
        x IN group_carrier G /\ y IN group_carrier G /\
        t IN group_carrier G /\
        group_mul G x t = group_mul G t x /\
        group_mul G y t = group_mul G t y
        ==> group_mul G (group_mul G x y) t =
            group_mul G t (group_mul G x y)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `group_mul G x (group_mul G t y):A` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC]; ASM_SIMP_TAC[GROUP_MUL_ASSOC]]);;

let CBDANN2_DIAG_COMMUTE = prove
 (`!(k:B ring) a1 a2 b1 b2.
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k
        ==> group_mul (general_linear_group k)
              (ring_mat2 a1 (ring_0 k) (ring_0 k) a2)
              (ring_mat2 b1 (ring_0 k) (ring_0 k) b2) =
            group_mul (general_linear_group k)
              (ring_mat2 b1 (ring_0 k) (ring_0 k) b2)
              (ring_mat2 a1 (ring_0 k) (ring_0 k) a2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CBDANN2_GL_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ; RING_MUL_RZERO;
               RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL] THEN
  ASM_MESON_TAC[RING_MUL_SYM]);;

let CBDANN2_PSI_DIAG_SWAP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (psi:B^2^2->complex)
    z a1 a2 c m n.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        (!z x. z IN ring_carrier k /\
               x IN group_carrier(general_linear_group k)
               ==> psi(group_mul (general_linear_group k)
                         (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) x) =
                   psi x) /\
        (!x c. x IN group_carrier(general_linear_group k) /\
               c IN IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))
               ==> psi(group_mul (general_linear_group k) x c) = psi x) /\
        z IN ring_carrier k /\ ring_unit k a1 /\ ring_unit k a2 /\
        c IN IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group r))
        ==> psi(group_mul (general_linear_group k)
                  (group_mul (general_linear_group k)
                     (group_zpow (general_linear_group k)
                        (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
                     (group_zpow (general_linear_group k)
                        (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) n))
                  (group_mul (general_linear_group k)
                     (group_mul (general_linear_group k)
                        (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
                        (ring_mat2 a1 (ring_0 k) (ring_0 k) a2))
                     c)) =
            psi(group_mul (general_linear_group k)
                  (ring_mat2 a1 (ring_0 k) (ring_0 k) a2)
                  (group_mul (general_linear_group k)
                     (group_zpow (general_linear_group k)
                        (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
                     (group_zpow (general_linear_group k)
                        (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))
                        n)))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    CBDANN2_DATUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "sub"; "hp"; "hpu"; "d1"; "d2"; "nz"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    CBDANN2_DATUM_DZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dz1") (LABEL_TAC "dz2")) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `m:int`; `n:int`]
    GL2_SATAKE_DIAG_NORMALIZES_UPPER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:B` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z':B` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "nrm"))) THEN
  SUBGOAL_THEN
   `ring_mat2 a1 (ring_0 k) (ring_0 k) a2 IN
    group_carrier(general_linear_group (k:B ring)) /\
    ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
    group_carrier(general_linear_group k) /\
    ring_mat2 (ring_1 k) z' (ring_0 k) (ring_1 k) IN
    group_carrier(general_linear_group k) /\
    (c:B^2^2) IN group_carrier(general_linear_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1] THEN
    USE_THEN "sub" MP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group k)
      (group_mul (general_linear_group k)
         (group_zpow (general_linear_group k)
            (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
         (group_zpow (general_linear_group k)
            (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) n))
      (group_mul (general_linear_group k)
         (group_mul (general_linear_group k)
            (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
            (ring_mat2 a1 (ring_0 k) (ring_0 k) a2))
         c) =
    group_mul (general_linear_group k)
      (group_mul (general_linear_group k)
         (ring_mat2 (ring_1 k) z' (ring_0 k) (ring_1 k))
         (group_mul (general_linear_group k)
            (group_mul (general_linear_group k)
               (group_zpow (general_linear_group k)
                  (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
               (group_zpow (general_linear_group k)
                  (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) n))
            (ring_mat2 a1 (ring_0 k) (ring_0 k) a2)))
      c`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_ZPOW]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC CBDANN2_COMMUTE_MUL THEN ASM_SIMP_TAC[GROUP_ZPOW] THEN
  CONJ_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDANN2_DIAG_COMMUTE THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_UNIT_IN_CARRIER]);;

let GL2_SPHERICAL_INTEGRAL_CONSTANT_TERM_TRANSLATE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) top m
    (y:B^2^2->complex) (psi:B^2^2->complex) g0.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        haar_measure (general_linear_group k) top m /\
        compact_in top
          (IMAGE (ring_matrix_map h)
                 (group_carrier(general_linear_group r))) /\
        y IN hecke_functions (general_linear_group k)
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group r))) complex_ring /\
        (!z x. z IN ring_carrier k /\
               x IN group_carrier(general_linear_group k)
               ==> psi(group_mul (general_linear_group k)
                         (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k)) x) =
                   psi x) /\
        (!x c. x IN group_carrier(general_linear_group k) /\
               c IN IMAGE (ring_matrix_map h)
                          (group_carrier(general_linear_group r))
               ==> psi(group_mul (general_linear_group k) x c) = psi x) /\
        g0 IN group_carrier(general_linear_group k)
        ==> measure_integral m
              (\x. y x * psi(group_mul (general_linear_group k) g0 x)) =
            Cx(measure_value m
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group r)))) *
            vsum {mn | ~(gl2_hecke_constant_term k
                           (IMAGE (ring_matrix_map h)
                                  (group_carrier(general_linear_group r)))
                           (h p) complex_ring y mn = Cx(&0))}
                 (\mn. gl2_hecke_constant_term k
                         (IMAGE (ring_matrix_map h)
                                (group_carrier(general_linear_group r)))
                         (h p) complex_ring y mn *
                       psi(group_mul (general_linear_group k)
                             (group_mul (general_linear_group k)
                                (group_zpow (general_linear_group k)
                                   (ring_mat2 (h p) (ring_0 k) (ring_0 k)
                                              (ring_1 k)) (FST mn))
                                (group_zpow (general_linear_group k)
                                   (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k)
                                              (h p)) (SND mn)))
                             g0))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    CBDANN2_DATUM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "sub"; "hp"; "hpu"; "d1"; "d2"; "nz"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `g0:B^2^2`]
    GL2_IWASAWA_DECOMPOSITION_DIAG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CBDANN2_GL_MUL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `a1:B`; `a2:B`; `c:B^2^2`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 a1 (ring_0 k) (ring_0 k) a2 IN
    group_carrier(general_linear_group (k:B ring)) /\
    ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k) IN
    group_carrier(general_linear_group k) /\
    (c:B^2^2) IN group_carrier(general_linear_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1] THEN
    USE_THEN "sub" MP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n. (psi:B^2^2->complex)
           (group_mul (general_linear_group k)
              (group_mul (general_linear_group k)
                 (group_zpow (general_linear_group k)
                    (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))
                    m)
                 (group_zpow (general_linear_group k)
                    (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) n))
              (group_mul (general_linear_group k)
                 (group_mul (general_linear_group k)
                    (ring_mat2 (ring_1 k) z (ring_0 k) (ring_1 k))
                    (ring_mat2 a1 (ring_0 k) (ring_0 k) a2))
                 c)) =
          psi(group_mul (general_linear_group k)
                (ring_mat2 a1 (ring_0 k) (ring_0 k) a2)
                (group_mul (general_linear_group k)
                   (group_zpow (general_linear_group k)
                      (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) m)
                   (group_zpow (general_linear_group k)
                      (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) n)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC CBDANN2_PSI_DIAG_SWAP THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "h4" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN
   `measure_carrier (m:(B^2^2)measure_space) =
    group_carrier(general_linear_group (k:B ring))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [left_invariant_measure]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "h6" (STRIP_ASSUME_TAC o REWRITE_RULE
   [hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV]) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (m:(B^2^2)measure_space)
     (\x. (\w. (y:B^2^2->complex) w *
               psi(group_mul (general_linear_group k)
                     (ring_mat2 a1 (ring_0 k) (ring_0 k) a2) w))
          (group_mul (general_linear_group (k:B ring)) c x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN2_MEASURE_INTEGRAL_EQ THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
    BINOP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (k:B ring):(B^2^2)group`; `top:(B^2^2)topology`;
    `m:(B^2^2)measure_space`;
    `\w. (y:B^2^2->complex) w *
         psi(group_mul (general_linear_group (k:B ring))
               (ring_mat2 a1 (ring_0 k) (ring_0 k) a2) w)`;
    `c:B^2^2`] CBDANN2_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(REWRITE_RULE[CBDANN2_GL_MUL] (ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `top:(B^2^2)topology`;
    `m:(B^2^2)measure_space`; `y:B^2^2->complex`; `psi:B^2^2->complex`;
    `a1:B`; `a2:B`] GL2_SPHERICAL_INTEGRAL_CONSTANT_TERM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* 5c. ANN_SATAKE_ADELIC: the local theorem on GL2 of the adeles. With yv    *)
(* the component of y at v, y E(x) = E(yv x yv^-1) y, and the function       *)
(* x |-> psi(E(x yv^-1) y) on GL2(K_v) is left invariant under the           *)
(* unipotent matrices and right invariant under U_v.                         *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_EMB_MEM_TAC : thm_tactic = fun th ->
  ASSUME_TAC th THEN
  USE_THEN "e1" (fun e1 -> ASSUME_TAC(CONJUNCT1(MATCH_MP e1 th)));;

let ANN_SATAKE_ADELIC = prove
 (`!(k:A ring) (v:A->bool) pu hf
   (psi:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
   y. number_field k /\ (prime_ideal (ring_of_integers k) (v) /\ ~((v) =
     {ring_0 k})) /\ ring_irreducible (adic_completion_ring (ring_of_integers
     k) (v)) pu /\ hf IN cbd_local_spherical k v /\ (!t g. t IN
    ring_carrier(adele_ring k) /\ g IN
    group_carrier(general_linear_group(adele_ring k)) ==>
    (psi)(ring_matrix_mul (adele_ring k) (ring_mat2 (ring_1(adele_ring k)) t
      (ring_0(adele_ring k)) (ring_1(adele_ring k))) g) = (psi) g) /\ (!g c.
    g IN group_carrier(general_linear_group(adele_ring k)) /\ c IN
    local_integral_set k v ==> psi (ring_matrix_mul (adele_ring k) (g)
     ((finite_gl_embedding k (local_gl_embedding (ring_of_integers k) (v)
        (c))))) = psi g) /\ y IN
   group_carrier(general_linear_group(adele_ring k)) ==> measure_integral
   (local_haar k v) (\g. hf g * psi (ring_matrix_mul (adele_ring k) (y)
     ((finite_gl_embedding k (local_gl_embedding (ring_of_integers k) (v)
        (g)))))) = vsum {mn | ~((gl2_hecke_constant_term
     (fraction_ring(adic_completion_ring (ring_of_integers k) (v)))
     (local_integral_set k (v)) (ring_fractionate (adic_completion_ring
       (ring_of_integers k) (v)) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) (v)) a} (pu)) complex_ring (hf)) mn = Cx(&0))}
   (\mn. (gl2_hecke_constant_term (fraction_ring(adic_completion_ring
       (ring_of_integers k) (v))) (local_integral_set k (v))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) (v)) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) (v)) a} (pu))
     complex_ring (hf)) mn * psi (ring_matrix_mul (adele_ring k)
     ((finite_gl_embedding k (local_gl_embedding (ring_of_integers k) (v)
        ((group_mul (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers k) (v)))) (group_zpow (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
           (ring_mat2 ((ring_fractionate (adic_completion_ring
               (ring_of_integers k) (v)) {a | ring_regular
              (adic_completion_ring (ring_of_integers k) (v)) a}) pu) (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
            (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
               (v)))) (ring_1 (fraction_ring(adic_completion_ring
               (ring_of_integers k) (v))))) (FST mn)) (group_zpow
           (general_linear_group (fraction_ring(adic_completion_ring
              (ring_of_integers k) (v)))) (ring_mat2 (ring_1
             (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
            (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
               (v)))) (ring_0 (fraction_ring(adic_completion_ring
               (ring_of_integers k) (v)))) ((ring_fractionate
              (adic_completion_ring (ring_of_integers k) (v)) {a |
              ring_regular (adic_completion_ring (ring_of_integers k) (v))
              a}) pu)) (SND mn))))))) (y)))`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `v:A->bool`; `pv:num->A->bool`;
    `hf:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `psi:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `y:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
  REWRITE_TAC[CBDANN2_GL_MUL; cbd_local_spherical] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let npn = CONJ (el 0 cs) (CONJ (el 1 cs) (el 2 cs)) in
    let pf = MATCH_MP CBDANN2_PLACE_FACTS npn in
    MP_TAC(MATCH_MP CBDANN2_DATUM_DZ
      (CONJ (el 0 (CONJUNCTS pf)) (CONJ (el 1 (CONJUNCTS pf)) (el 3 cs)))) THEN
    MP_TAC(REWRITE_RULE[GSYM(el 2 (CONJUNCTS pf))] (ISPECL
     [`adic_completion_ring (ring_of_integers (k:A ring)) v`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) v)
         {a | ring_regular (adic_completion_ring (ring_of_integers k) v) a}`;
      `pv:num->A->bool`;
      `general_linear_topology
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
         (adic_completion_field_topology (ring_of_integers k) v)
       :(((num->A->bool)#(num->A->bool)->bool)^2^2)topology`;
      `local_haar (k:A ring) v`;
      `hf:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `\x. (psi:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                ->complex)
            (group_mul (general_linear_group(adele_ring (k:A ring)))
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) v
                   (group_mul
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v)))
                     x
                     (group_inv
                       (general_linear_group
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) v)))
                       (local_at k v y)))))
               y)`;
      `local_at (k:A ring) v y`]
     GL2_SPHERICAL_INTEGRAL_CONSTANT_TERM_TRANSLATE)) THEN
    MP_TAC pf THEN
    MP_TAC(MATCH_MP CBDANN2_PLACE_DIAG npn) THEN
    MP_TAC(MATCH_MP CBDANN2_EMB_FACTS (CONJ (el 1 cs) (el 2 cs))) THEN
    MP_TAC(MATCH_MP CBDANN2_HOM (MATCH_MP CBDANN2_LOCAL_AT_HOM npn)) THEN
    MP_TAC(GEN `z:(num->A->bool)#(num->A->bool)->bool`
      (SPECL [`k:A ring`; `v:A->bool`;
              `z:(num->A->bool)#(num->A->bool)->bool`]
         CBDANN2_EMB_UNIPOTENT)) THEN
    MP_TAC(SPECL [`k:A ring`; `v:A->bool`] CBDANN2_EMB_CONJUGATE) THEN
    MP_TAC th) THEN
  ABBREV_TAC
   `gv = general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
         :(((num->A->bool)#(num->A->bool)->bool)^2^2)group` THEN
  ABBREV_TAC
   `ga = general_linear_group (adele_ring (k:A ring))
         :((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group` THEN
  ABBREV_TAC
   `emb (x:((num->A->bool)#(num->A->bool)->bool)^2^2) =
    finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) v x)` THEN
  ABBREV_TAC `yv = local_at (k:A ring) v y` THEN
  CBDANN2_LABEL_HYPS_TAC THEN
  DISCH_THEN(LABEL_TAC "cj" o MATCH_MP (TAUT `p ==> ~ ~p`)) THEN
  DISCH_THEN(LABEL_TAC "un") THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["l1"; "l2"; "l3"; "l4"] (CONJUNCTS th))) THEN
  DISCH_THEN(fun th ->
     LABEL_TAC "e1" (el 0 (CONJUNCTS th)) THEN
     LABEL_TAC "e2" (MATCH_MP (TAUT `p ==> ~ ~p`) (el 1 (CONJUNCTS th))) THEN
     LABEL_TAC "e3" (el 2 (CONJUNCTS th))) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "subi"; "hp"; "hpu"; "d1"; "d2"; "nz"]
          (CONJUNCTS th))) THEN
  DISCH_THEN(fun th -> MAP_EVERY
     (fun (l,c) -> if l = "lis" then ALL_TAC else LABEL_TAC l c)
     (zip ["dvr"; "fof"; "lis"; "haar"; "vol"; "cpt"; "sub"]
          (CONJUNCTS th))) THEN
  DISCH_THEN(LABEL_TAC "main") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dz1") (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `(yv:((num->A->bool)#(num->A->bool)->bool)^2^2) IN group_carrier gv`
  (LABEL_TAC "yvm") THENL
   [EXPAND_TAC "yv" THEN USE_THEN "l1" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv gv (yv:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
    group_carrier gv`
  (LABEL_TAC "yvi") THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (local_haar (k:A ring) v) =
    group_carrier (gv:(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`
  (LABEL_TAC "mc") THENL
   [USE_THEN "haar" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:((num->A->bool)#(num->A->bool)->bool)^2^2.
        d IN group_carrier gv
        ==> group_mul gv (group_mul gv d yv) (group_inv gv yv) = d`
  (LABEL_TAC "can") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  USE_THEN "main" MP_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC
       [`z:(num->A->bool)#(num->A->bool)->bool`;
        `x:((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN
      STRIP_TAC THEN
      USE_THEN "un" (MP_TAC o SPEC
       `z:(num->A->bool)#(num->A->bool)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN
       `t:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nut"))) THEN
      USE_THEN "nz" (MP_TAC o SPEC
       `z:(num->A->bool)#(num->A->bool)->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN
       `group_mul gv (x:((num->A->bool)#(num->A->bool)->bool)^2^2)
          (group_inv gv yv) IN group_carrier gv`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      USE_THEN "e1" (MP_TAC o SPEC
       `group_mul gv (x:((num->A->bool)#(num->A->bool)->bool)^2^2)
          (group_inv gv yv)`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      SUBGOAL_THEN
       `ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
                  (ring_1(adele_ring k)) IN group_carrier ga`
      ASSUME_TAC THENL
       [USE_THEN "nut" (SUBST1_TAC o SYM) THEN
        USE_THEN "e1" (fun th -> ASM_SIMP_TAC[th]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul ga
          (emb (group_mul gv
                 (group_mul gv
                   (ring_mat2
                     (ring_1 (fraction_ring
                       (adic_completion_ring (ring_of_integers (k:A ring)) v)))
                     z
                     (ring_0 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)))
                     (ring_1 (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v))))
                   x)
                 (group_inv gv yv))) y =
        group_mul ga
          (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                     (ring_1(adele_ring k)))
          (group_mul ga (emb (group_mul gv x (group_inv gv yv))) y)`
      SUBST1_TAC THENL
       [USE_THEN "e2" (fun th ->
          ASM_SIMP_TAC[REWRITE_RULE[] th; GSYM GROUP_MUL_ASSOC; GROUP_MUL]);
        USE_THEN "h6" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
      MAP_EVERY X_GEN_TAC
       [`x:((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `c:((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(c:((num->A->bool)#(num->A->bool)->bool)^2^2) IN group_carrier gv`
      CBDANN2_EMB_MEM_TAC THENL
       [USE_THEN "sub" MP_TAC THEN REWRITE_TAC[subgroup_of; SUBSET] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      USE_THEN "cj" (MP_TAC o SPECL
       [`y:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
        `c:((num->A->bool)#(num->A->bool)->bool)^2^2`] o REWRITE_RULE[]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(LABEL_TAC "cjc" o MATCH_MP (TAUT `p ==> ~ ~p`)) THEN
      SUBGOAL_THEN
       `group_mul gv (x:((num->A->bool)#(num->A->bool)->bool)^2^2)
          (group_inv gv yv) IN group_carrier gv`
      CBDANN2_EMB_MEM_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul gv
          (group_mul gv yv (c:((num->A->bool)#(num->A->bool)->bool)^2^2))
          (group_inv gv yv) IN group_carrier gv`
      CBDANN2_EMB_MEM_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul gv
          (group_mul gv (x:((num->A->bool)#(num->A->bool)->bool)^2^2) c)
          (group_inv gv yv) =
        group_mul gv (group_mul gv x (group_inv gv yv))
          (group_mul gv (group_mul gv yv c) (group_inv gv yv))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_RULE
         `group_mul (G:A group) (group_mul G x (group_inv G w))
            (group_mul G (group_mul G w c) (group_inv G w)) =
          group_mul G (group_mul G x c) (group_inv G w)`];
        ALL_TAC] THEN
      W(fun (asl,w) ->
        let ab = rand(lhand(rand(lhand w))) in
        USE_THEN "e2" (MP_TAC o SPECL [lhand ab; rand ab] o
                       REWRITE_RULE[])) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      W(fun (asl,w) ->
        let t = rand(lhand w) in
        MP_TAC(ISPECL [rand(rator(rator t)); lhand(lhand t); rand(lhand t);
                       rand t] GROUP_MUL_ASSOC)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "cjc" (fun th -> REWRITE_TAC[GSYM(REWRITE_RULE[] th)]) THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "res") THEN
  USE_THEN "res" (fun th ->
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC(lhand(concl th))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDANN2_MEASURE_INTEGRAL_EQ THEN
    USE_THEN "mc" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
    DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "cj" (MP_TAC o SPECL
     [`y:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `x:((num->A->bool)#(num->A->bool)->bool)^2^2`] o REWRITE_RULE[]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[];
    USE_THEN "res" SUBST1_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* PART 6. The horocycle kernel.                                             *)
(*                                                                           *)
(* 6a. The kernel of ANY function f is invariant in its second variable      *)
(* under left translation by the unipotent matrices: n(s) n(t) = n(t + s)    *)
(* and the Haar integral over the adeles is translation invariant. (This is  *)
(* the first conjunct of ANN_HOROCYCLE_INVARIANT of                          *)
(* FLT/cbd_ann_kernel.ml, without the hypothesis that f is continuous        *)
(* with compact support.)                                                    *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_HOROCYCLE_UNIPOTENT = prove
 (`!(k:A ring)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    x y t.
        number_field k /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        t IN ring_carrier(adele_ring k)
        ==> cbd_horocycle k f x
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) y) =
            cbd_horocycle k f x y`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  REWRITE_TAC[cbd_horocycle; CBDANN2_GL_MUL] THEN
  MP_TAC(ISPEC `k:A ring` ADELE_RING_HAAR_EXISTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `hm = @m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
                          (adele_topology k) m` THEN
  DISCH_THEN(LABEL_TAC "hm") THEN
  SUBGOAL_THEN
   `measure_carrier
     (hm:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space) =
    ring_carrier(adele_ring (k:A ring))`
  (LABEL_TAC "mc") THENL
   [USE_THEN "hm" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group(adele_ring (k:A ring))`; `adele_topology (k:A ring)`;
    `hm:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space`;
    `\u. (f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
         (group_mul (general_linear_group(adele_ring (k:A ring)))
            (group_mul (general_linear_group(adele_ring k))
               (group_inv (general_linear_group(adele_ring k)) x)
               (ring_mat2 (ring_1(adele_ring k)) u (ring_0(adele_ring k))
                          (ring_1(adele_ring k))))
            y)`;
    `t:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   CBDANN2_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CBDANN2_MEASURE_INTEGRAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1(adele_ring (k:A ring))) (ring_add (adele_ring k) t s)
              (ring_0(adele_ring k)) (ring_1(adele_ring k)) =
    group_mul (general_linear_group(adele_ring k))
      (ring_mat2 (ring_1(adele_ring k)) s (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CBDANN2_GL_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_UNIPOTENT; RING_0; RING_1;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID;
                 RING_ADD_RZERO; RING_ADD_LZERO; RING_ADD; RING_MUL];
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                 IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1]]);;

(* ------------------------------------------------------------------------- *)
(* 6b. The Iwasawa argument for diagonal elements of a principal level: a    *)
(* function psi on GL2 of the adeles that is left invariant under the        *)
(* unipotent matrices and right invariant under a set ul that contains the   *)
(* principal level of mi inside the finite adelic group is left invariant    *)
(* under every DIAGONAL element d of that principal level: y = b c with b    *)
(* upper triangular and c in the maximal compact group (ADELE_GL2_IWASAWA),  *)
(* d b = n(t) b d, and c^-1 d c is again in the principal level              *)
(* (ADELIC_PRINCIPAL_LEVEL_CONJ_MAXIMAL_COMPACT). This is the common core    *)
(* of ANN_LEVEL_INVARIANT and of the finite part of ANN_HOROCYCLE_PRINCIPAL. *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_GL_INV = prove
 (`!r:A ring. ring_matrix_inv r =
              group_inv(general_linear_group r:(A^N^N)group)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let CBDANN2_RING_ADD_SUB = prove
 (`!r (x:A) y.
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_add r y (ring_sub r x y) = x`,
  RING_TAC);;

let CBDANN2_CONJ_SWAP = prove
 (`!G (x:A) y z.
        x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G
        ==> group_mul G (group_mul G x z) y =
            group_mul G (group_mul G x y)
              (group_mul G (group_mul G (group_inv G y) z) y)`,
  GROUP_TAC);;

let CBDANN2_DIAGONAL_PRINCIPAL_INVARIANT = prove
 (`!(k:A ring) ul mi
    (psi:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) y.
        number_field k /\
        (!t g. t IN ring_carrier(adele_ring k) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> psi(ring_matrix_mul (adele_ring k)
                         (ring_mat2 (ring_1(adele_ring k)) t
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k))) g) = psi g) /\
        (!g u. g IN group_carrier(general_linear_group(adele_ring k)) /\
               u IN ul
               ==> psi(ring_matrix_mul (adele_ring k) g u) = psi g) /\
        adelic_principal_level k mi INTER finite_adelic_gl_subgroup k
        SUBSET ul /\
        d IN adelic_principal_level k mi INTER finite_adelic_gl_subgroup k /\
        d$1$2 = ring_0(adele_ring k) /\ d$2$1 = ring_0(adele_ring k) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> psi(ring_matrix_mul (adele_ring k) d y) = psi y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDANN2_GL_MUL] THEN
  CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   ADELE_GL2_IWASAWA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CBDANN2_GL_MUL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `c:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bg") (CONJUNCTS_THEN2
   (LABEL_TAC "b21") (CONJUNCTS_THEN2 (LABEL_TAC "cm") SUBST_ALL_TAC))) THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_MAXIMAL_COMPACT_SUBGROUP_OF_GL) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    group_inv (general_linear_group(adele_ring k)) c IN
    adelic_maximal_compact k`
  (CONJUNCTS_THEN2 (LABEL_TAC "cg") (LABEL_TAC "cim")) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "dg") THENL
   [USE_THEN "h5" MP_TAC THEN
    REWRITE_TAC[IN_INTER; finite_adelic_gl_subgroup; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k))
      (group_mul (general_linear_group(adele_ring k))
         (group_inv (general_linear_group(adele_ring k)) c) d)
      (c:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN ul`
  (LABEL_TAC "uu") THENL
   [USE_THEN "cim" (fun cim -> USE_THEN "h5" (fun h5 ->
      MP_TAC(MATCH_MP ADELIC_PRINCIPAL_LEVEL_CONJ_MAXIMAL_COMPACT
              (CONJ cim h5)))) THEN
    REWRITE_TAC[CBDANN2_GL_MUL; CBDANN2_GL_INV] THEN
    ASM_SIMP_TAC[GROUP_INV_INV] THEN
    USE_THEN "h4" MP_TAC THEN REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `b11 = (b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$1` THEN
  ABBREV_TAC `b12 = (b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$2` THEN
  ABBREV_TAC `b22 = (b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$2` THEN
  ABBREV_TAC `d11 = (d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$1` THEN
  ABBREV_TAC `d22 = (d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$2` THEN
  SUBGOAL_THEN
   `(b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    ring_mat2 b11 b12 (ring_0(adele_ring k)) b22 /\
    (d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    ring_mat2 d11 (ring_0(adele_ring k)) (ring_0(adele_ring k)) d22`
  (CONJUNCTS_THEN2 (LABEL_TAC "be" o MATCH_MP (TAUT `p ==> ~ ~p`))
                   (LABEL_TAC "de" o MATCH_MP (TAUT `p ==> ~ ~p`))) THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) b11 /\
    b12 IN ring_carrier(adele_ring k) /\
    ring_unit (adele_ring k) b22 /\
    ring_unit (adele_ring k) d11 /\ ring_unit (adele_ring k) d22`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "bg" MP_TAC THEN USE_THEN "dg" MP_TAC THEN
    USE_THEN "be" (fun th -> USE_THEN "de" (fun th' ->
      REWRITE_TAC[REWRITE_RULE[] th; REWRITE_RULE[] th'])) THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `b11 IN ring_carrier(adele_ring (k:A ring)) /\
    b22 IN ring_carrier(adele_ring k) /\
    d11 IN ring_carrier(adele_ring k) /\
    d22 IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?t. t IN ring_carrier(adele_ring (k:A ring)) /\
        ring_mul (adele_ring k) t (ring_mul (adele_ring k) b22 d22) =
        ring_sub (adele_ring k) (ring_mul (adele_ring k) d11 b12)
                                (ring_mul (adele_ring k) b12 d22)`
  (X_CHOOSE_THEN
    `t:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tq"))) THENL
   [EXISTS_TAC
     `ring_mul (adele_ring (k:A ring))
        (ring_sub (adele_ring k) (ring_mul (adele_ring k) d11 b12)
                                 (ring_mul (adele_ring k) b12 d22))
        (ring_inv (adele_ring k) (ring_mul (adele_ring k) b22 d22))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_INV; GSYM RING_MUL_ASSOC;
                 RING_MUL_LINV; RING_UNIT_MUL; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k)) d b =
    group_mul (general_linear_group(adele_ring k))
      (ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (group_mul (general_linear_group(adele_ring k)) b d)`
  (LABEL_TAC "db") THENL
   [USE_THEN "be" (fun th -> USE_THEN "de" (fun th' ->
      REWRITE_TAC[REWRITE_RULE[] th; REWRITE_RULE[] th'])) THEN
    REWRITE_TAC[GSYM CBDANN2_GL_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_0; RING_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_UNIPOTENT; RING_0; RING_1; RING_MUL;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_RZERO] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDANN2_RING_ADD_SUB THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k))) IN
    group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "ng") THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring k)) d
      (group_mul (general_linear_group(adele_ring k)) b c) =
    group_mul (general_linear_group(adele_ring k))
      (ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (group_mul (general_linear_group(adele_ring k))
        (group_mul (general_linear_group(adele_ring k)) b d) c)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_mul (general_linear_group(adele_ring (k:A ring)))
        (group_mul (general_linear_group(adele_ring k)) d b)
        (c:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_REWRITE_TAC[];
      USE_THEN "db" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(psi:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (group_mul (general_linear_group(adele_ring (k:A ring)))
        (group_mul (general_linear_group(adele_ring k)) b d) c)` THEN
  CONJ_TAC THENL
   [USE_THEN "h2" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `b:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `c:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   CBDANN2_CONJ_SWAP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "h3" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* 6c. Finite adeles by their components: extensionality, integrality, and   *)
(* the diagonal elements of the finite level one group (the general form of  *)
(* FINITE_LEVEL_ONE_DIAG_UNIT of FLT/adeliclevelrat.ml).                     *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_IN_INTEGRAL_FINITE_ADELES = prove
 (`!(r:A ring) x.
        x IN ring_carrier(finite_adele_ring r) /\
        (!q. prime_ideal r q /\ ~(q = {ring_0 r})
             ==> x q IN
                 IMAGE (ring_fractionate (adic_completion_ring r q)
                         {a | ring_regular (adic_completion_ring r q) a})
                       (ring_carrier(adic_completion_ring r q)))
        ==> x IN integral_finite_adeles r`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDANN2_SWAP_CONJ_MAT2 = prove
 (`!(r:A ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
             (ring_matrix_mul r
               ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2)
               (ring_mat2 a b c d))
             (lambda i j. if i = j then ring_0 r else ring_1 r) =
            ring_mat2 d c b a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) =
    ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LZERO;
               RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL; RING_ADD]);;

let CBDANN2_FINITE_LEVEL_ONE_DIAG = prove
 (`!(r:A ring) (n:A->bool) y1 y2.
        ring_unit (finite_adele_ring r) y1 /\
        ring_unit (finite_adele_ring r) y2 /\
        y1 IN integral_finite_adeles r /\
        ring_inv (finite_adele_ring r) y1 IN integral_finite_adeles r /\
        y2 IN integral_finite_adeles r /\
        ring_inv (finite_adele_ring r) y2 IN integral_finite_adeles r /\
        ring_sub (finite_adele_ring r) y2 (ring_1 (finite_adele_ring r)) IN
        finite_adele_ideal_ball r n /\
        ring_sub (finite_adele_ring r) (ring_inv (finite_adele_ring r) y2)
                 (ring_1 (finite_adele_ring r)) IN
        finite_adele_ideal_ball r n
        ==> ring_mat2 y1 (ring_0 (finite_adele_ring r))
                      (ring_0 (finite_adele_ring r)) y2
            IN finite_level_one r n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `y1 IN ring_carrier(finite_adele_ring (r:A ring)) /\
    y2 IN ring_carrier(finite_adele_ring r)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv (finite_adele_ring (r:A ring))
      (ring_mat2 y1 (ring_0 (finite_adele_ring r))
                    (ring_0 (finite_adele_ring r)) y2) =
    ring_mat2 (ring_inv (finite_adele_ring r) y1)
              (ring_0 (finite_adele_ring r))
              (ring_0 (finite_adele_ring r))
              (ring_inv (finite_adele_ring r) y2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CBDANN2_GL_INV] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_RINV_EQ o snd) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                 RING_UNIT_INV] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM CBDANN2_GL_MUL; CBDANN2_GL_ID; RING_MATRIX_1_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_INV; RING_0;
                 RING_MUL_LINV; RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[finite_level_one; IN_ELIM_THM;
                  IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                  ADELICGL2_LEVEL_MAT2; RING_0] THEN
  SIMP_TAC[IN_SUBRING_0; INTEGRAL_FINITE_ADELES_SUBRING;
           ADELICGL2_BALL_IDEAL]);;

(* An integer outside the prime q is a unit of the completion at q (as in    *)
(* the proof of DEDEKIND_ADIC_COMPLETION_COPRIME_IDEAL, automorphic.ml).     *)

let CBDANN2_COMPLETION_UNIT = prove
 (`!(r:A ring) q a.
        dedekind_domain r /\ prime_ideal r q /\ ~(q = {ring_0 r}) /\
        a IN ring_carrier r /\ ~(a IN q)
        ==> ring_unit (adic_completion_ring r q)
                      (adic_completion_ring_map r q a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[DVR] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_REP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `q:A->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `adic_completion_ring_map r q (a:A) IN
    ring_carrier(adic_completion_ring r q)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (q:A->bool)`;
    `ideal_generated (adic_completion_ring r q)
      (IMAGE (adic_completion_ring_map r q) (q:A->bool))`]
    LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC
     `~(adic_completion_ring_map r q (a:A) IN
        ideal_generated (adic_completion_ring r q)
         (IMAGE (adic_completion_ring_map r q) q))` THEN
    SUBST1_TAC th) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let CBDANN2_RING_INV_SUB_1 = prove
 (`!r (x:A) xv.
        x IN ring_carrier r /\ xv IN ring_carrier r /\
        ring_mul r xv x = ring_1 r
        ==> ring_sub r xv (ring_1 r) =
            ring_mul r xv
             (ring_mul r (ring_neg r (ring_1 r)) (ring_sub r x (ring_1 r)))`,
  RING_TAC);;

(* The components at a prime q of the finite adeles 1 and phi(a), a an       *)
(* integer of k (phi = finite_adele_map (ring_of_integers k,k) I).           *)

let CBDANN2_LOCAL_COMPONENT_FACTS = prove
 (`!(k:A ring) q a.
        number_field k /\
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\
        a IN ring_carrier(ring_of_integers k)
        ==> ring_homomorphism
             (finite_adele_ring(ring_of_integers k),
              fraction_ring(adic_completion_ring (ring_of_integers k) q))
             (\x. x q) /\
            ring_homomorphism
             (adic_completion_ring (ring_of_integers k) q,
              fraction_ring(adic_completion_ring (ring_of_integers k) q))
             (ring_fractionate (adic_completion_ring (ring_of_integers k) q)
               {c | ring_regular
                     (adic_completion_ring (ring_of_integers k) q) c}) /\
            adic_completion_ring_map (ring_of_integers k) q a IN
            ring_carrier(adic_completion_ring (ring_of_integers k) q) /\
            finite_adele_map (ring_of_integers k,k) I a q =
            ring_fractionate (adic_completion_ring (ring_of_integers k) q)
              {c | ring_regular
                    (adic_completion_ring (ring_of_integers k) q) c}
              (adic_completion_ring_map (ring_of_integers k) q a) /\
            ring_1 (finite_adele_ring(ring_of_integers k)) q =
            ring_1 (fraction_ring
                     (adic_completion_ring (ring_of_integers k) q)) /\
            ring_0 (finite_adele_ring(ring_of_integers k)) q =
            ring_0 (fraction_ring
                     (adic_completion_ring (ring_of_integers k) q)) /\
            (~(a IN q)
             ==> ring_unit (adic_completion_ring (ring_of_integers k) q)
                  (adic_completion_ring_map (ring_of_integers k) q a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN(LABEL_TAC "ev") THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ev" (fun th -> REWRITE_TAC
   [CONV_RULE(LAND_CONV BETA_CONV) (MATCH_MP RING_HOMOMORPHISM_1 th);
    CONV_RULE(LAND_CONV BETA_CONV) (MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
  ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL_COMPONENT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM];
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC CBDANN2_COMPLETION_UNIT THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* 6d. The elements of ANN_LEVEL_INVARIANT: they are diag((1,x),1) with x a  *)
(* unit of the finite adeles as in 6c, and lie in the principal level.       *)
(* ------------------------------------------------------------------------- *)

let CBDANN2_SND_MAT2 = prove
 (`!(a:B#C) b c e.
        ((lambda i j. SND((ring_mat2 a b c e)$i$j)):C^2^2) =
        ring_mat2 (SND a) (SND b) (SND c) (SND e)`,
  REWRITE_TAC[GSYM RING_MATRIX_MAP_MAT2; ring_matrix_map]);;

let CBDANN2_PRINCIPAL_LEVEL_DIAG = prove
 (`!(k:A ring) mi x.
        number_field k /\
        ring_unit (finite_adele_ring(ring_of_integers k)) x /\
        x IN integral_finite_adeles (ring_of_integers k) /\
        ring_inv (finite_adele_ring(ring_of_integers k)) x IN
        integral_finite_adeles (ring_of_integers k) /\
        ring_sub (finite_adele_ring(ring_of_integers k)) x
                 (ring_1 (finite_adele_ring(ring_of_integers k))) IN
        finite_adele_ideal_ball (ring_of_integers k) mi /\
        ring_sub (finite_adele_ring(ring_of_integers k))
                 (ring_inv (finite_adele_ring(ring_of_integers k)) x)
                 (ring_1 (finite_adele_ring(ring_of_integers k))) IN
        finite_adele_ideal_ball (ring_of_integers k) mi
        ==> ring_mat2 (ring_1 (infinite_adele_ring k),x)
                      (ring_0 (adele_ring k)) (ring_0 (adele_ring k))
                      (ring_1 (adele_ring k))
            IN adelic_principal_level k mi`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (ring_1 (infinite_adele_ring (k:A ring)),x)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  REWRITE_TAC[adelic_principal_level; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CBDANN2_SWAP_CONJ_MAT2; RING_0; RING_1] THEN
  REWRITE_TAC[adelic_level_one; IN_ELIM_THM; CBDANN2_SND_MAT2] THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1;
                  RING_0] THEN
  REWRITE_TAC[adele_ring; PROD_RING; SND] THEN
  CONJ_TAC THEN MATCH_MP_TAC CBDANN2_FINITE_LEVEL_ONE_DIAG THEN
  ASM_SIMP_TAC[RING_UNIT_1; IN_SUBRING_1; INTEGRAL_FINITE_ADELES_SUBRING;
               RING_INV_1; RING_SUB_REFL; RING_1; ADELICGL2_BALL_IDEAL]);;

(* @@PART6@@ *)

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_ann_finite_saved_interface;;
type_invention_error := cbd_ann_finite_saved_tie;;
