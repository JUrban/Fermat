(* ========================================================================= *)
(* Periods of weight-2 cusp forms on Gamma0(N), the first step towards the   *)
(* Hecke ring at level N. For f holomorphic on the                           *)
(* upper half-plane,                                                         *)
(* cprim f is a primitive of f on the upper half-plane (CPRIM; it is         *)
(* convex), and for a                                                        *)
(* matrix A                                                                  *)
(*   eperiod f A = cprim f (A i) - cprim f i.                                *)
(* If A is in SL2(Z) and f|_2 A = f on the upper half-plane,                 *)
(* then eperiod f A = p(A z) - p(z)                                          *)
(* for every primitive p of f and every z in the upper half-plane            *)
(* (EPERIOD_PRIMITIVE):                                                      *)
(* d/dz p(A z) = f(A z)/(cz + d)^2 = (f|_2 A)(z) = f(z), so p o A - p is     *)
(* constant. So eperiod f is additive on the matrices that fix f             *)
(* (EPERIOD_MUL, EPERIOD_ADJ, EPERIOD_ID); for f in S_2(Gamma0(N)) it is a   *)
(* homomorphism Gamma0(N) -> C. It is linear in f (EPERIOD_LINEAR,           *)
(* EPERIOD_UHP_EQ).                                                          *)
(*                                                                           *)
(* Hecke operators act on periods by integer formulas.                       *)
(* For M in hecke_matrices n,                                                *)
(* d/dz p(M z) = n (f|_2 M)(z), so sum_(M in H) p o M is a primitive of      *)
(* n sum_(M in H) f|_2 M. If A in Gamma0(N) permutes H by                    *)
(* M -> M' = hact n A M, with M A = h_M M' and h_M = hcoc N n A M in         *)
(* Gamma0(N), then                                                           *)
(*   eperiod (n sum_(M in H) f|_2 M) A = sum_(M in H) eperiod f h_M          *)
(* (EPERIOD_HSUM). This covers T_n, (n, N) = 1, with H = hecke_matrices n    *)
(* (EPERIOD_HECKE), and U_p, p | N, with H = upmats p (EPERIOD_UOP).         *)
(* ========================================================================= *)

needs "FLT/mf_sixsq.ml";;
needs "FLT/mf_newform_level.ml";;
let mf_periods_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Primitives on the upper half-plane and the periods of a weight-2 form.    *)
(* ------------------------------------------------------------------------- *)

let cprim = new_definition
 `cprim (f:complex->complex) =
    @p. !z. z IN upper_halfplane ==> (p has_complex_derivative f z) (at z)`;;

let eperiod = new_definition
 `eperiod (f:complex->complex) A =
     cprim f (fractional_linear A ii) - cprim f ii`;;

let CPRIM = prove
 (`!f. f holomorphic_on upper_halfplane
       ==> !z. z IN upper_halfplane
           ==> (cprim f has_complex_derivative f z) (at z)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[cprim] THEN
  CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL [`f:complex->complex`; `upper_halfplane`; `{}:complex->bool`]
         HOLOMORPHIC_CONVEX_PRIMITIVE) THEN
  ASM_SIMP_TAC[CONVEX_UPPER_HALFPLANE; FINITE_EMPTY;
               HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
               INTERIOR_OPEN; OPEN_UPPER_HALFPLANE; DIFF_EMPTY] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:complex->complex`) THEN
  EXISTS_TAC `g:complex->complex` THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_WITHIN_OPEN; OPEN_UPPER_HALFPLANE]);;

let CPRIM_AT = prove
 (`!f z. f holomorphic_on upper_halfplane /\ z IN upper_halfplane
         ==> (cprim f has_complex_derivative f z) (at z)`,
  MESON_TAC[CPRIM]);;

let UHP_PRIMITIVE_UNIQUE = prove
 (`!f p q.
        (!z. z IN upper_halfplane ==> (p has_complex_derivative f z) (at z)) /\
        (!z. z IN upper_halfplane ==> (q has_complex_derivative f z) (at z))
        ==> ?c. !z. z IN upper_halfplane ==> p z = q z + c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. (p:complex->complex) z - q z`; `upper_halfplane`]
         HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Cx(&0) = (f:complex->complex) z - f z` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN EXISTS_TAC `c:complex` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let EPERIOD_PRIMITIVE = prove
 (`!f p A z.
        (!w. w IN upper_halfplane ==> (p has_complex_derivative f w) (at w)) /\
        f holomorphic_on upper_halfplane /\ A IN group_carrier modular_group /\
        (!w. w IN upper_halfplane ==> modular_slash (&2) A f w = f w) /\
            z IN upper_halfplane
        ==> eperiod f A = p(fractional_linear A z) - p z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "inv") ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane
      ==> fractional_linear A w IN upper_halfplane` (LABEL_TAC "uhp") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?c. !w. w IN upper_halfplane
      ==> p(fractional_linear A w) - p w = c`
  (X_CHOOSE_THEN `c:complex` (LABEL_TAC "c")) THENL
   [MP_TAC(ISPECL
           [`\w. (p:complex->complex)(fractional_linear A w) -
            p w`; `upper_halfplane`]
           HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
    REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(automorphy_factor A w = Cx(&0))` ASSUME_TAC THENL
     [MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `Cx(&0) =
      (f:complex->complex)(fractional_linear A w) *
      (Cx(real_of_int(ring_matrix_det integer_ring A)) /
       automorphy_factor A w pow 2) - f w`
    SUBST1_TAC THENL
     [USE_THEN "inv" (MP_TAC o SPEC `w:complex`) THEN
      REWRITE_TAC[SLASH_APPLY; int_of_num_th; ASSUME `w IN upper_halfplane`;
                  ASSUME `ring_matrix_det integer_ring (A:mat2) = &1`] THEN
      CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\w. (p:complex->complex)(fractional_linear A w)) =
           p o fractional_linear A`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
        ASM_REWRITE_TAC[];
        USE_THEN "p" MATCH_MP_TAC THEN USE_THEN "uhp" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "p" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:complex->complex`; `cprim f`; `p:complex->complex`]
         UHP_PRIMITIVE_UNIQUE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CPRIM THEN ASM_REWRITE_TAC[]; USE_THEN "p" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:complex` (LABEL_TAC "d")) THEN
  REWRITE_TAC[eperiod] THEN
  SUBGOAL_THEN `fractional_linear A ii IN upper_halfplane` ASSUME_TAC THENL
   [USE_THEN "uhp" MATCH_MP_TAC THEN
    REWRITE_TAC[II_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  USE_THEN "d" (MP_TAC o SPEC `fractional_linear A ii`) THEN
  USE_THEN "d" (MP_TAC o SPEC `ii`) THEN
  USE_THEN "c" (MP_TAC o SPEC `ii`) THEN
  USE_THEN "c" (MP_TAC o SPEC `z:complex`) THEN
  REWRITE_TAC[II_IN_UPPER_HALFPLANE; ASSUME `z IN
              upper_halfplane`; ASSUME `fractional_linear A ii IN
                  upper_halfplane`] THEN
  CONV_TAC COMPLEX_RING);;

let EPERIOD_MUL = prove
 (`!f A B.
        f holomorphic_on upper_halfplane /\ A IN group_carrier modular_group /\
            B IN group_carrier modular_group /\
        (!w. w IN upper_halfplane ==> modular_slash (&2) A f w = f w) /\
        (!w. w IN upper_halfplane ==> modular_slash (&2) B f w = f w)
        ==> eperiod f (ring_matrix_mul integer_ring A B) =
            eperiod f A + eperiod f B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1 /\
      ring_matrix_det integer_ring (B:mat2) = &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    UNDISCH_TAC `(B:mat2) IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring (A:mat2) B IN
      group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane
      ==> modular_slash (&2) (ring_matrix_mul integer_ring (A:mat2) B) f w =
          f w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SLASH_MUL; SL2Z_DET_POS; INT_LT_01] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `modular_slash (&2) B f w` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SLASH_UHP_EQ THEN ASM_SIMP_TAC[SL2Z_DET_POS; INT_LT_01];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear B ii IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[SL2Z_DET_POS; II_IN_UPPER_HALFPLANE; INT_LT_01];
    ALL_TAC] THEN
  REWRITE_TAC[eperiod] THEN
  SUBGOAL_THEN `fractional_linear (ring_matrix_mul integer_ring A B) ii =
      fractional_linear A (fractional_linear B ii)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
    ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
         [`f:complex->complex`; `cprim f`; `A:mat2`; `fractional_linear B ii`]
         EPERIOD_PRIMITIVE) THEN
  ASM_SIMP_TAC[CPRIM; eperiod] THEN CONV_TAC COMPLEX_RING);;

let EPERIOD_ID = prove
 (`!f. eperiod f (ring_matrix_1 integer_ring) = Cx(&0)`,
  REWRITE_TAC[eperiod; FRACTIONAL_LINEAR_ID; COMPLEX_SUB_REFL]);;

let EPERIOD_ADJ = prove
 (`!f A.
        f holomorphic_on upper_halfplane /\ A IN group_carrier modular_group /\
        (!w. w IN upper_halfplane ==> modular_slash (&2) A f w = f w)
        ==> eperiod f (mat2_adj A) = --eperiod f A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (A:mat2) = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `(A:mat2) IN group_carrier modular_group` THEN
    REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `mat2_adj A IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN upper_halfplane
      ==> modular_slash (&2) (mat2_adj A) f w = f w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `modular_slash (&2) (mat2_adj A) (modular_slash (&2) A f) w`
    THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SLASH_UHP_EQ THEN
      ASM_SIMP_TAC[SL2Z_DET_POS; INT_LT_01];
      ASM_SIMP_TAC[GSYM SLASH_MUL; SL2Z_DET_POS; INT_LT_01;
                   MAT2_MUL_ADJ_RIGHT; SLASH_ID]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`f:complex->complex`; `A:mat2`; `mat2_adj A`] EPERIOD_MUL) THEN
  ASM_SIMP_TAC[MAT2_MUL_ADJ_RIGHT; EPERIOD_ID] THEN CONV_TAC COMPLEX_RING);;

let EPERIOD_LINEAR = prove
 (`!f g a b A.
        f holomorphic_on upper_halfplane /\ g holomorphic_on upper_halfplane /\
            A IN group_carrier modular_group /\
        (!w. w IN upper_halfplane ==> modular_slash (&2) A f w = f w) /\
        (!w. w IN upper_halfplane ==> modular_slash (&2) A g w = g w)
        ==> eperiod (\z. a * f z + b * g z) A =
            a * eperiod f A + b * eperiod g A`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`\z. a * (f:complex->complex) z + b * g z`;
                `\z. a * cprim f z + b * cprim g z`; `A:mat2`; `ii`]
         EPERIOD_PRIMITIVE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CPRIM_AT THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL;
                   HOLOMORPHIC_ON_CONST; ETA_AX];
      ASM_SIMP_TAC[SLASH_ADD; SLASH_CMUL]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[eperiod] THEN
    CONV_TAC COMPLEX_RING]);;

let EPERIOD_UHP_EQ = prove
 (`!f g A. f holomorphic_on upper_halfplane /\
  (!z. z IN upper_halfplane ==> f z = g z) /\
           A IN group_carrier modular_group
           ==> eperiod f A = eperiod g A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(g:complex->complex) holomorphic_on
      upper_halfplane` ASSUME_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_TRANSFORM]; ALL_TAC] THEN
  MP_TAC(SPECL [`f:complex->complex`; `cprim f`; `cprim g`]
         UHP_PRIMITIVE_UNIQUE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CPRIM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN REWRITE_TAC[eperiod] THEN
  SUBGOAL_THEN `fractional_linear A ii IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[SL2Z_DET_POS; II_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[II_IN_UPPER_HALFPLANE] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Hecke operators on periods.                                               *)
(* ------------------------------------------------------------------------- *)

let hcoc = new_definition
 `hcoc N n A M =
    @h. h IN congruence_subgroup_0 N /\
        ring_matrix_mul integer_ring M A =
            ring_matrix_mul integer_ring h (hact n A M)`;;

let EPERIOD_HSUM = prove
 (`!N n H f g A.
        ~(n = 0) /\ FINITE H /\ H SUBSET hecke_matrices n /\
            f holomorphic_on upper_halfplane /\
        (!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
         ==> modular_slash (&2) B f w = f w) /\
        g holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane
         ==> g z = Cx(&n) * vsum H (\M. modular_slash (&2) M f z)) /\
        A IN congruence_subgroup_0 N /\
            (!w. w IN upper_halfplane ==> modular_slash (&2) A g w = g w) /\
        IMAGE (hact n A) H = H /\
        (!M. M IN H
             ==> ?h. h IN congruence_subgroup_0 N /\
                 ring_matrix_mul integer_ring M A =
                     ring_matrix_mul integer_ring h (hact n A M))
        ==> eperiod g A = vsum H (\M. eperiod f (hcoc N n A M))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!M. M IN (H:mat2->bool)
      ==> &0 < ring_matrix_det integer_ring M /\
          ring_matrix_det integer_ring M = &n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HNF_DET_POS; HECKE_MATRICES_DET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!M. M IN H
        ==> hcoc N n A M IN congruence_subgroup_0 N /\
            ring_matrix_mul integer_ring M A =
                ring_matrix_mul integer_ring (hcoc N n A M) (hact n A M)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[hcoc] THEN
    CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==>
        ((\z. vsum H (\M. cprim f (fractional_linear M z)))
         has_complex_derivative
             g z) (at z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `Cx(&n) * vsum H (\M. modular_slash (&2) M f z) =
      vsum H (\M. (f:complex->complex)(fractional_linear M z) *
                  (Cx(real_of_int(ring_matrix_det integer_ring M)) /
                   automorphy_factor M z pow 2))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SLASH_APPLY; int_of_num_th] THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (M:mat2)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. cprim f (fractional_linear M z)) = cprim f o fractional_linear M`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR THEN
      MATCH_MP_TAC JFAC_NONZERO_UHP THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `f:complex->complex` CPRIM) THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:complex->complex`;
                `\z. vsum H (\M. cprim f (fractional_linear M z))`; `A:mat2`;
                `ii`]
         EPERIOD_PRIMITIVE) THEN
  ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!M. M IN H
        ==> cprim f (fractional_linear M (fractional_linear A ii)) =
            cprim f (fractional_linear (hact n A M) ii) +
                eperiod f (hcoc N n A M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `M:mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `hcoc N n A M IN group_carrier modular_group /\ hact n A M IN H /\
      &0 < ring_matrix_det integer_ring(hact n A M)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET];
        ASM_SMT_TAC[IN_IMAGE];
        ASM_SMT_TAC[IN_IMAGE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `fractional_linear (hact n A M) ii IN
        upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE;
                   II_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    MP_TAC(SPECL [`f:complex->complex`; `cprim f`; `hcoc N n A M`;
                  `fractional_linear (hact n A M) ii`] EPERIOD_PRIMITIVE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CPRIM] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!B w. B IN congruence_subgroup_0 N /\ w IN upper_halfplane
           ==> modular_slash (&2) B f w = f w` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `fractional_linear M (fractional_linear A ii) =
      fractional_linear (hcoc N n A M) (fractional_linear (hact n A M) ii)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `fractional_linear (ring_matrix_mul integer_ring M (A:mat2))
          ii` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
        ASM_SIMP_TAC[SL2Z_DET_POS; II_IN_UPPER_HALFPLANE] THEN
        ASM_SMT_TAC[INT_LT_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix_mul integer_ring M A =
          ring_matrix_mul integer_ring (hcoc N n A M) (hact n A M)`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
      ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN
      ASM_SMT_TAC[SL2Z_DET_POS; INT_LT_REFL];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum H (\M. cprim f (fractional_linear M (fractional_linear A ii))) =
    vsum H (\M. cprim f (fractional_linear (hact n A M) ii) +
                eperiod f (hcoc N n A M))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_ADD] THEN
  MP_TAC(ISPECL
         [`hact n A`; `\M. cprim f (fractional_linear M ii)`; `H:mat2->bool`]
         VSUM_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HACT_INJ; SUBSET]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  CONV_TAC COMPLEX_RING);;

let EPERIOD_HECKE = prove
 (`!N n f A.
        ~(n = 0) /\ coprime(n,N) /\ cusp_form 2 (congruence_subgroup_0 N) f /\
        A IN congruence_subgroup_0 N
        ==> eperiod (hecke n 2 f) A =
            vsum (hecke_matrices n) (\M. eperiod f (hcoc N n A M))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`) THEN
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(A:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `hecke_matrices n`; `f:complex->complex`;
                `hecke n 2 f`; `A:mat2`] EPERIOD_HSUM) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FINITE_HECKE_MATRICES];
    REWRITE_TAC[SUBSET_REFL];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_HECKE];
    REWRITE_TAC[hecke] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_POW_1];
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INVARIANT_GAMMA0 THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[HACT_PERMUTES];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HACT_GAMMA0 THEN ASM_REWRITE_TAC[]]);;

let EPERIOD_UOP = prove
 (`!N p f A.
        ~(p = 0) /\ p divides N /\ cusp_form 2 (congruence_subgroup_0 N) f /\
        A IN congruence_subgroup_0 N
        ==> eperiod (uop p 2 f) A =
            vsum (upmats p) (\M. eperiod f (hcoc N p A M))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `cusp_form 2 (congruence_subgroup_0 N) f`) THEN
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) (uop p 2 f)` MP_TAC THENL
   [ASM_MESON_TAC[UOP_MODULAR_FORM]; ALL_TAC] THEN
  REWRITE_TAC[CUSP_FORM_ALT; cusp_form_mult; COMPLEX_MUL_LID] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `upmats p`; `f:complex->complex`;
                `uop p 2 f`; `A:mat2`] EPERIOD_HSUM) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[FINITE_UPMATS];
    REWRITE_TAC[UPMATS_SUBSET_HNF];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[uop] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_POW_1];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC UACT_PERMUTES THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[UACT]]);;
the_interface := mf_periods_saved_interface;;
