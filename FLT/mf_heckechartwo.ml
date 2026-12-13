(* ========================================================================= *)
(* Characters of the Hecke ring of weight 2 are eigenvalue systems: under    *)
(* the integral structure of S_2(Gamma0(N)), every ring homomorphism chi     *)
(* from gamma0_hecke_algebra N S to the complex numbers is the system of     *)
(* eigenvalues of a normalized eigenform f of weight 2 on Gamma0(N), with    *)
(* a(l) = chi(T_l) for the primes l not dividing N and outside S and         *)
(* a(q) = chi(U_q) for the primes q dividing N and outside S                 *)
(* (GAMMA0_HECKE_ALGEBRA_CHARACTER_NORMALIZED_EIGENFORM).                    *)
(*                                                                           *)
(* The proof stays in weight 2. The ring of a Hecke family acts on           *)
(* S_2(Gamma0(N)) as a commuting family of linear operators                  *)
(* (OPFAM_GAMMA0_HECKE_SUBRING, OPFAM_GAMMA0_HECKE_ALGEBRA). Under the       *)
(* integral structure, elements of the ring that are independent over Z are  *)
(* independent over C (GAMMA0_INTEGRAL_STRUCTURE_HECKE_ZC), so a ring        *)
(* homomorphism, which is Z-linear (RING_HOMOMORPHISM_COMPLEX_INT_           *)
(* COMBINATION), respects the complex relations among the elements as        *)
(* operators (GAMMA0_HECKE_ALGEBRA_COMPLEX_RELATION, from                    *)
(* GAMMA0_HECKE_SUBRING_COMPLEX_RELATION of mf_heckeduality.ml). Hence chi   *)
(* is admissible in the sense of mf_fspacechar.ml, and                       *)
(* FSPACE_CHARACTER_EIGENVECTOR gives a nonzero cusp form g with             *)
(* t g = chi(t) g for every t in the ring                                    *)
(* (GAMMA0_HECKE_ALGEBRA_CHARACTER_EIGENFORM); it is normalized by           *)
(* GAMMA0_HECKE_SUBRING_EIGENFORM_NORMALIZE of mf_heckealgeigen.ml.          *)
(*                                                                           *)
(* The numeral priority num is pinned after the needs lines and the          *)
(* interface is restored at the end of the file.                             *)
(* ========================================================================= *)

needs "FLT/mf_fspacechar.ml";;
needs "FLT/mf_heckeduality.ml";;

let mf_heckechartwo_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism to the complex numbers is linear over the integers.   *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_COMPLEX_INT_COMBINATION = prove
 (`!r (ev:A->complex) s (m:K->int) y.
        ring_homomorphism (r,complex_ring) ev /\ FINITE s /\
        (!i. i IN s ==> y i IN ring_carrier r)
        ==> ev(ring_sum r s (\i. ring_mul r (ring_of_int r (m i)) (y i))) =
            vsum s (\i. Cx(real_of_int(m i)) * ev(y i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; o_DEF] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th; RING_OF_INT]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NUMBER_RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The ring of a Hecke family as a commuting family of operators on          *)
(* S_2(Gamma0(N)).                                                           *)
(* ------------------------------------------------------------------------- *)

let OPFAM_GAMMA0_HECKE_SUBRING = prove
 (`!N Q. gamma0_hecke_family N Q
         ==> opfam {f | cusp_form 2 (congruence_subgroup_0 N) f}
                   (ring_carrier(gamma0_hecke_subring N Q))
                   (\x:(complex->complex)->complex->complex. x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[opfam; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GAMMA0_HECKE_SUBRING_CUSP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA0_HECKE_SUBRING_APPLY_LINEAR THEN
    MAP_EVERY EXISTS_TAC
     [`N:num`; `Q:((complex->complex)->complex->complex)->bool`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:(complex->complex)->complex->complex`;
      `f:complex->complex`; `g:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                  `x:(complex->complex)->complex->complex`]
      IN_GAMMA0_HECKE_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `heckeops N (s:(complex->complex)->complex->complex)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA0_HECKE_FAMILY_IN_HECKEOPS]; ALL_TAC] THEN
    SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) (g:complex->complex)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`2`; `congruence_subgroup_0 N`; `f:complex->complex`;
                     `g:complex->complex`] CUSP_FORM_EQ) THEN
      ASM_SIMP_TAC[GAMMA0_SUBSET_SL2Z];
      ALL_TAC] THEN
    ASM_SIMP_TAC[HECKEREST_UHP] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
      HECKEOPS_UHP_EQ) THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:(complex->complex)->complex->complex`;
      `y:(complex->complex)->complex->complex`; `f:complex->complex`;
      `z:complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`gamma0_hecke_subring N Q`;
      `x:(complex->complex)->complex->complex`;
      `y:(complex->complex)->complex->complex`] RING_MUL_SYM) THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_SUBRING_CLAUSES] THEN
    DISCH_THEN(MP_TAC o C AP_THM `z:complex` o C AP_THM
      `f:complex->complex`) THEN
    REWRITE_TAC[]]);;

let OPFAM_GAMMA0_HECKE_ALGEBRA = prove
 (`!N S. opfam {f | cusp_form 2 (congruence_subgroup_0 N) f}
               (ring_carrier(gamma0_hecke_algebra N S))
               (\x:(complex->complex)->complex->complex. x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gamma0_hecke_algebra] THEN
  MATCH_MP_TAC OPFAM_GAMMA0_HECKE_SUBRING THEN
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_FAMILY]);;

(* ------------------------------------------------------------------------- *)
(* Under the integral structure a ring homomorphism from the Hecke ring to   *)
(* the complex numbers respects the complex relations among its members on   *)
(* the cusp forms.                                                           *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_COMPLEX_RELATION = prove
 (`!N S (chi:((complex->complex)->complex->complex)->complex)
    (J:K->bool) x c.
        ~(N = 0) /\ gamma0_integral_structure N 2 /\
        ring_homomorphism (gamma0_hecke_algebra N S,complex_ring)
                          chi /\
        FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier(gamma0_hecke_algebra N S)) /\
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
               ==> vsum J (\j. c j * x j f z) = Cx(&0))
        ==> vsum J (\j. c j * chi(x j)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GAMMA0_HECKE_SUBRING_COMPLEX_RELATION THEN
  MAP_EVERY EXISTS_TAC [`N:num`; `gamma0_hecke_algebra_ops N S`] THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_FAMILY;
                  GSYM gamma0_hecke_algebra] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA0_INTEGRAL_STRUCTURE_HECKE_ZC THEN
    ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_FAMILY];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPLEX_INT_COMBINATION THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism from the Hecke ring to the complex numbers is the     *)
(* eigenvalue system of a nonzero cusp form, and of a normalized eigenform.  *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_CHARACTER_EIGENFORM = prove
 (`!N S (chi:((complex->complex)->complex->complex)->complex).
        ~(N = 0) /\ gamma0_integral_structure N 2 /\
        ring_homomorphism (gamma0_hecke_algebra N S,complex_ring) chi
        ==> ?f. cusp_form 2 (congruence_subgroup_0 N) f /\
                ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
                !t z. t IN ring_carrier(gamma0_hecke_algebra N S) /\
                      z IN upper_halfplane
                      ==> t f z = chi t * f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
         [`(CARD (group_cosets modular_group (congruence_subgroup_0 N)) * 2)
          DIV 12 + 1`;
                 `{f | cusp_form 2 (congruence_subgroup_0 N) f}`;
                 `ring_carrier(gamma0_hecke_algebra N S)`;
                 `chi:((complex->complex)->complex->complex)->complex`]
    FSPACE_CHARACTER_EIGENVECTOR) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FSPACE_CUSP_GAMMA0; FDIMLE_CUSP_GAMMA0;
               OPFAM_GAMMA0_HECKE_ALGEBRA] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:(complex->complex)->complex->complex`;
      `y:(complex->complex)->complex->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(\f:complex->complex. (x:(complex->complex)->complex->complex) (y f)) =
      ring_mul (gamma0_hecke_algebra N S) x y`
    SUBST1_TAC THENL
     [REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    EXISTS_TAC `ring_1(gamma0_hecke_algebra N S)` THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[GAMMA0_HECKE_ALGEBRA_CLAUSES; HECKEREST_UHP];
    REWRITE_TAC[opfam_admissible; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_COMPLEX_RELATION THEN
    MAP_EVERY EXISTS_TAC [`N:num`; `S:num->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let GAMMA0_HECKE_ALGEBRA_CHARACTER_NORMALIZED_EIGENFORM = prove
 (`!N S (chi:((complex->complex)->complex->complex)->complex).
        ~(N = 0) /\ gamma0_integral_structure N 2 /\
        ring_homomorphism (gamma0_hecke_algebra N S,complex_ring) chi
        ==> ?f. gamma0_normalized_eigenform N 2 f /\
                (!l. prime l /\ ~(l divides N) /\ ~(l IN S)
                     ==> qcoefficient (&1) f l = chi(heckerest N (hecke l 2)))
                         /\
                (!q. prime q /\ q divides N /\ ~(q IN S)
                     ==> qcoefficient (&1) f q = chi(heckerest N (uop q 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `S:num->bool`;
                 `chi:((complex->complex)->complex->complex)->complex`]
    GAMMA0_HECKE_ALGEBRA_CHARACTER_EIGENFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`N:num`; `gamma0_hecke_algebra_ops N S`;
                 `f0:complex->complex`]
    GAMMA0_HECKE_SUBRING_EIGENFORM_NORMALIZE) THEN
  ASM_REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_OPS_FAMILY;
                  GSYM gamma0_hecke_algebra] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    EXISTS_TAC `(chi:((complex->complex)->complex->complex)->complex) x` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(gamma0_hecke_algebra N S)
        ==> hecke_eigenvalue x f =
            (chi:((complex->complex)->complex->complex)->complex) x`
  (LABEL_TAC "chi") THENL
   [X_GEN_TAC `x:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
    USE_THEN "ev" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
      `(x:(complex->complex)->complex->complex) IN
       ring_carrier(gamma0_hecke_algebra N S)`)]) THEN
    MATCH_MP_TAC HECKE_EIGENVALUE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THENL
   [TRANS_TAC EQ_TRANS `hecke_eigenvalue (heckerest N (hecke p 2)) f` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_HECKEREST_HECKE THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_0];
      USE_THEN "chi" MATCH_MP_TAC THEN ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_T]];
    TRANS_TAC EQ_TRANS `hecke_eigenvalue (heckerest N (uop p 2)) f` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_HECKEREST_UOP THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_0];
      USE_THEN "chi" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GAMMA0_HECKE_ALGEBRA_U]]]);;

the_interface := mf_heckechartwo_saved_interface;;
