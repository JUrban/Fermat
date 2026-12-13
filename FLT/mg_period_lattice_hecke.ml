(* ========================================================================= *)
(* The period lattice of Gamma_0(N) as a module over the Hecke algebra of    *)
(* the cusp forms of weight 2.                                               *)
(*                                                                           *)
(* The period lattice of Gamma_0(N) (the integer span of the period          *)
(* functionals f |-> eperiod f A, A in Gamma_0(N), on the cusp forms of      *)
(* weight 2) is a module over the Hecke algebra gamma0_hecke_algebra N {}    *)
(* of the cusp forms, an element s acting by x |-> x o s. Here:              *)
(*                                                                           *)
(*  - the lattice is a free module of finite rank over the integers          *)
(*    (GAMMA0_PERIOD_LATTICE_GROUP_MODULE_BASIS), and the Hecke operators    *)
(*    are linear over the integers on it;                                    *)
(*  - the action is FAITHFUL: an element s of the Hecke algebra that acts    *)
(*    as zero on the lattice is zero                                         *)
(*    (GAMMA0_PERIOD_LATTICE_HECKE_END_EQ_ZERO): every period of s f         *)
(*    vanishes, and a cusp form whose periods all vanish is zero on the      *)
(*    upper half plane (EPERIOD_INJECTIVE);                                  *)
(*  - the same after the base change to the p-adic integers                  *)
(*    (GAMMA0_PERIOD_LATTICE_HECKE_END_BASE_CHANGE_EQ_ZERO): the base        *)
(*    change of the endomorphism of s is zero exactly when s is zero,        *)
(*    because the lattice is free and Z -> Z_p is injective                  *)
(*    (BASE_CHANGE_MAP_ZERO_IMP_ZERO, for any ring monomorphism and any      *)
(*    free target of finite rank);                                           *)
(*  - an integer polynomial in the T_l, l prime, not dividing N and outside  *)
(*    a set sp, has the same value in gamma0_hecke_algebra N sp as under     *)
(*    gamma0_hecke_proj N (GAMMA0_HECKE_PROJ_POLY_EXTEND).                   *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 13 theorems of this file are kept.  *)

let mg_period_lattice_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_periodbasis.ml";;
type_invention_error := false;;
needs "FLT/eigenplanedet.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;

let mg_period_lattice_hecke_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The ring of p-adic integers has characteristic zero, so the               *)
(* integers embed in it.                                                     *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGER_RING_CHAR = prove
 (`!p. prime p ==> ring_char(padic_integer_ring p) = 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  REWRITE_TAC[GSYM INTEGER_RING_CHAR] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
  EXISTS_TAC `padic_integer_map p` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The period lattice group as a module over the integers: it has a finite   *)
(* basis. The basis is that of GAMMA0_PERIOD_LATTICE_INTEGER_BASIS; integer  *)
(* multiples and finite sums in the group are pointwise.                     *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_GROUP_INTEGER_MODULE = prove
 (`!N. module integer_ring
        (gamma0_period_lattice_group N,
         (\a x. group_zpow (gamma0_period_lattice_group N) x a))`,
  GEN_TAC THEN MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
  REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP]);;

let GAMMA0_PERIOD_LATTICE_GROUP_MODULE_BASIS =
  let lzpow = prove
   (`!N x a. group_zpow (gamma0_period_lattice_group N) x a =
             (\f. Cx(real_of_int a) * x f)`,
    SUBGOAL_THEN
     `!N x n. group_pow (gamma0_period_lattice_group N) x n =
              (\f. Cx(&n) * x f)`
    ASSUME_TAC THENL
     [GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[group_pow; GAMMA0_PERIOD_LATTICE_GROUP; FUN_EQ_THM] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[group_zpow] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP; FUN_EQ_THM] THENL
     [X_GEN_TAC `f:complex->complex` THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC[GSYM int_of_num_th; INT_OF_NUM_OF_INT];
      X_GEN_TAC `f:complex->complex` THEN
      SUBGOAL_THEN `&(num_of_int(--a)) = real_of_int(--a)` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM int_of_num_th] THEN AP_TERM_TAC THEN
        MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
        REWRITE_TAC[int_neg_th; CX_NEG] THEN CONV_TAC COMPLEX_RING]]) in
  let lsum = prove
   (`!N (fam:K->(complex->complex)->complex) t.
        FINITE t /\
        (!i. i IN t ==> fam i IN group_carrier(gamma0_period_lattice_group N))
        ==> group_sum (gamma0_period_lattice_group N) t fam =
            (\f. vsum t (\i. fam i f))`,
    GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS; VSUM_CLAUSES; COMPLEX_VEC_0;
                  GAMMA0_PERIOD_LATTICE_GROUP];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `t:K->bool`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`gamma0_period_lattice_group N`; `a:K`; `t:K->bool`;
                   `fam:K->(complex->complex)->complex`]
      ABELIAN_GROUP_SUM_CLAUSES) THEN
    ASM_SIMP_TAC[GAMMA0_PERIOD_LATTICE_GROUP; FINITE_RESTRICT] THEN
    DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[VSUM_CLAUSES]) in
  prove
   (`!N. ~(N = 0)
         ==> ?b. FINITE b /\
                 module_basis integer_ring
                  (gamma0_period_lattice_group N,
                   (\a x. group_zpow (gamma0_period_lattice_group N) x a)) b`,
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_INTEGER_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `bas:((complex->complex)->complex)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "fin") (CONJUNCTS_THEN2 (LABEL_TAC "sub")
       (CONJUNCTS_THEN2 (LABEL_TAC "can") (CONJUNCTS_THEN2
         (LABEL_TAC "span") (LABEL_TAC "ind")))))) THEN
    EXISTS_TAC `bas:((complex->complex)->complex)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    ASSUME_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_GROUP_INTEGER_MODULE) THEN
    SUBGOAL_THEN
     `bas SUBSET group_carrier(gamma0_period_lattice_group N)`
    (LABEL_TAC "bc") THENL
     [REWRITE_TAC[SUBSET; GAMMA0_PERIOD_LATTICE_GROUP; IN_ELIM_THM] THEN
      X_GEN_TAC `x:(complex->complex)->complex` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "sub" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
        USE_THEN "can" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(c:((complex->complex)->complex)->int) t.
          t SUBSET bas
          ==> group_sum (gamma0_period_lattice_group N) t
                (\x. group_zpow (gamma0_period_lattice_group N) x (c x)) =
              (\f. vsum t (\b. Cx(real_of_int(c b)) * b f))`
    (LABEL_TAC "gs") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`N:num`;
        `\x. group_zpow (gamma0_period_lattice_group N) x
               ((c:((complex->complex)->complex)->int) x)`;
        `t:((complex->complex)->complex)->bool`] lsum) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_SUBSET THEN
          EXISTS_TAC `bas:((complex->complex)->complex)->bool` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_ZPOW THEN
        USE_THEN "bc" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        UNDISCH_TAC `(t:((complex->complex)->complex)->bool) SUBSET bas` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[lzpow]];
      ALL_TAC] THEN
    REWRITE_TAC[module_basis; module_independent; INTEGER_RING; IN_UNIV] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`t:((complex->complex)->complex)->bool`;
        `c:((complex->complex)->complex)->int`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      USE_THEN "gs" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(t:((complex->complex)->complex)->bool) SUBSET bas`)]) THEN
      REWRITE_TAC[GAMMA0_PERIOD_LATTICE_GROUP; FUN_EQ_THM] THEN
      DISCH_THEN(LABEL_TAC "vz") THEN
      USE_THEN "ind" (MP_TAC o SPEC
       `\b. if b IN t then (c:((complex->complex)->complex)->int) b
            else &0`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
        USE_THEN "vz" (SUBST1_TAC o SYM o SPEC `f:complex->complex`) THEN
        TRANS_TAC EQ_TRANS
         `vsum t (\b:(complex->complex)->complex.
            Cx(real_of_int(if b IN t then c b else &0)) *
            b (f:complex->complex))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC VSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
          SIMP_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
          MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[]];
        DISCH_THEN(fun th ->
          X_GEN_TAC `x:(complex->complex)->complex` THEN DISCH_TAC THEN
          MP_TAC(SPEC `x:(complex->complex)->complex` th)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:(complex->complex)->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xo") o
      REWRITE_RULE[GAMMA0_PERIOD_LATTICE_GROUP; IN_ELIM_THM]) THEN
    USE_THEN "span" (fun th ->
      X_CHOOSE_THEN `c:((complex->complex)->complex)->int` (LABEL_TAC "xc")
       (MATCH_MP th (ASSUME
         `(x:(complex->complex)->complex) IN gamma0_period_lattice N`))) THEN
    SUBGOAL_THEN
     `x = group_sum (gamma0_period_lattice_group N) bas
           (\b. group_zpow (gamma0_period_lattice_group N) b
                  ((c:((complex->complex)->complex)->int) b))`
    SUBST1_TAC THENL
     [USE_THEN "gs" (fun th -> REWRITE_TAC[MATCH_MP th
        (ISPEC `bas:((complex->complex)->complex)->bool` SUBSET_REFL)]) THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `f:complex->complex` THEN
      ASM_CASES_TAC `cusp_form 2 (congruence_subgroup_0 N) f` THENL
       [USE_THEN "xc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "xo" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `~cusp_form 2 (congruence_subgroup_0 N) f`)]) THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `b:(complex->complex)->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN
      USE_THEN "can" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
        (ASSUME `(b:(complex->complex)->complex) IN bas`)
        (ASSUME `~cusp_form 2 (congruence_subgroup_0 N) f`))]) THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_ring`;
       `(gamma0_period_lattice_group N,
         (\a x. group_zpow (gamma0_period_lattice_group N) x a))`;
       `bas:((complex->complex)->complex)->bool`] SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule; INTEGER_RING; IN_UNIV] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:(complex->complex)->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The endomorphism of the lattice that an element of the Hecke algebra      *)
(* induces is linear over the integers.                                      *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_HECKE_END_INTEGER_LINEAR = prove
 (`!N s. ~(N = 0) /\ s IN ring_carrier(gamma0_hecke_algebra N {})
         ==> module_homomorphism integer_ring
              ((gamma0_period_lattice_group N,
                (\a x. group_zpow (gamma0_period_lattice_group N) x a)),
               (gamma0_period_lattice_group N,
                (\a x. group_zpow (gamma0_period_lattice_group N) x a)))
              (gamma0_period_lattice_hecke_end N s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
  REWRITE_TAC[FST; GAMMA0_PERIOD_LATTICE_GROUP_INTEGER_MODULE] THEN
  ASM_SIMP_TAC[GAMMA0_PERIOD_LATTICE_HECKE_END]);;

(* ------------------------------------------------------------------------- *)
(* An element of the Hecke algebra maps every function to a cusp form, and   *)
(* it is zero exactly when it kills the cusp forms on the upper half plane.  *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_CUSP = prove
 (`!N sp s f. s IN ring_carrier(gamma0_hecke_algebra N sp)
              ==> cusp_form 2 (congruence_subgroup_0 N) (s f)`,
  MESON_TAC[GAMMA0_HECKE_RING_CUSP; GAMMA0_HECKE_ALGEBRA_SUBRING; SUBSET]);;

let GAMMA0_HECKE_ALGEBRA_EQ_0 = prove
 (`!N sp s. s IN ring_carrier(gamma0_hecke_algebra N sp)
            ==> (s = ring_0(gamma0_hecke_algebra N sp) <=>
                 !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
                     z IN upper_halfplane
                       ==> s f z = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`;
                `ring_0(gamma0_hecke_algebra N sp)`] GAMMA0_HECKE_RING_EQ) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`N:num`; `sp:num->bool`] GAMMA0_HECKE_ALGEBRA_SUBRING) THEN
    REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[RING_0];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* The action of the Hecke algebra on the period lattice is faithful. If the *)
(* endomorphism of s is zero on the lattice, then every period of s f        *)
(* vanishes, f a cusp form (the period functional at a matrix of Gamma_0(N), *)
(* cut down to the cusp forms, is in the lattice); so s f is zero on the     *)
(* upper half plane by the injectivity of the period map.                    *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_PERIOD_LATTICE_HECKE_END_PERIODS = prove
 (`!N s. ~(N = 0) /\ s IN ring_carrier(gamma0_hecke_algebra N {}) /\
         (!x. x IN group_carrier(gamma0_period_lattice_group N)
              ==> gamma0_period_lattice_hecke_end N s x =
                  group_id(gamma0_period_lattice_group N))
         ==> !m f. m IN congruence_subgroup_0 N /\
             cusp_form 2 (congruence_subgroup_0 N) f
                   ==> eperiod (s f) m = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`m:mat2`; `f:complex->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 N)
       ((s:(complex->complex)->complex->complex) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_CUSP THEN
    EXISTS_TAC `{}:num->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\w. if cusp_form 2 (congruence_subgroup_0 N) w then eperiod w m else
       Cx(&0)`) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `\w:complex->complex. eperiod w m`]
      GAMMA0_PERIOD_LATTICE_RESTRICT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC GAMMA0_PERIOD_LATTICE_EPERIOD THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[gamma0_period_lattice_hecke_end; GAMMA0_PERIOD_LATTICE_GROUP;
                FUN_EQ_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `f:complex->complex`) THEN
    ASM_REWRITE_TAC[]]);;

let GAMMA0_PERIOD_LATTICE_HECKE_END_EQ_ZERO = prove
 (`!N s. ~(N = 0) /\ s IN ring_carrier(gamma0_hecke_algebra N {})
         ==> ((!x. x IN group_carrier(gamma0_period_lattice_group N)
                   ==> gamma0_period_lattice_hecke_end N s x =
                       group_id(gamma0_period_lattice_group N)) <=>
              s = ring_0(gamma0_hecke_algebra N {}))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP GAMMA0_HECKE_ALGEBRA_EQ_0 th]) THEN
    MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `(s:(complex->complex)->complex->complex) f`]
      EPERIOD_INJECTIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_CUSP THEN
        EXISTS_TAC `{}:num->bool` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `m:mat2` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`]
          GAMMA0_PERIOD_LATTICE_HECKE_END_PERIODS) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC `N:num` GAMMA0_PERIOD_LATTICE_MODULE) THEN
    ASM_REWRITE_TAC[gamma0_period_lattice_module] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP MODULE_0_SMUL)]);;

(* ------------------------------------------------------------------------- *)
(* The evaluation of an integer polynomial at elements of a generated        *)
(* subring can be computed in the ambient ring.                              *)
(* ------------------------------------------------------------------------- *)

let POLY_EXTEND_SUBRING_GENERATED_OF_INT = prove
 (`!(r:A ring) s (v:V->bool) x p.
        p IN ring_carrier(poly_ring integer_ring v) /\
        (!i. i IN v ==> x i IN ring_carrier(subring_generated r s))
        ==> poly_extend (integer_ring,subring_generated r s)
              (ring_of_int (subring_generated r s)) x p =
            poly_extend (integer_ring,r) (ring_of_int r) x p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN
  MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
  EXISTS_TAC `v:V->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `subring_generated (r:A ring) s`
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* An integer polynomial in the variables l, l prime, not dividing N and     *)
(* outside sp, has the same value at the T_l in the Hecke algebra away from  *)
(* sp as under gamma0_hecke_proj N: both are computed in gamma0_hecke_ring N *)
(* and gamma0_hecke_proj_gen N l is T_l for l not dividing N.                *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_PROJ_POLY_EXTEND = prove
 (`!N sp t.
     t IN ring_carrier
           (poly_ring integer_ring
              {l | prime l /\ ~(l divides N) /\ ~(l IN sp)})
     ==> poly_extend (integer_ring,gamma0_hecke_algebra N sp)
           (ring_of_int (gamma0_hecke_algebra N sp))
           (\l. heckerest N (hecke l 2)) t =
         gamma0_hecke_proj N t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_hecke_proj] THEN
  SUBGOAL_THEN
   `!sq x. (!i. i IN {l | prime l /\ ~(l divides N) /\ ~(l IN sp)}
                ==> x i IN ring_carrier(gamma0_hecke_algebra N sq))
           ==> poly_extend (integer_ring,gamma0_hecke_algebra N sq)
                 (ring_of_int (gamma0_hecke_algebra N sq)) x t =
               poly_extend (integer_ring,gamma0_hecke_ring N)
                 (ring_of_int (gamma0_hecke_ring N)) x t`
  (LABEL_TAC "red") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_GENERATED] THEN
    DISCH_TAC THEN MATCH_MP_TAC POLY_EXTEND_SUBRING_GENERATED_OF_INT THEN
    EXISTS_TAC `{l | prime l /\ ~(l divides N) /\ ~(l IN sp)}` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "red" (MP_TAC o SPECL
   [`{}:num->bool`; `gamma0_hecke_proj_gen N`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[gamma0_hecke_proj_gen] THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "red" (MP_TAC o SPECL
   [`sp:num->bool`; `\l:num. heckerest N (hecke l 2)`]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC POLY_EXTEND_EQ THEN
  EXISTS_TAC `{l | prime l /\ ~(l divides N) /\ ~(l IN sp)}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `l:num` THEN STRIP_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (CONJUNCT1
      (SPECL [`N:num`; `sp:num->bool`] GAMMA0_HECKE_ALGEBRA_SUBRING))) THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[gamma0_hecke_proj_gen]]);;

the_interface := mg_period_lattice_hecke_saved_interface;;
type_invention_error := mg_period_lattice_hecke_saved_tie;;
