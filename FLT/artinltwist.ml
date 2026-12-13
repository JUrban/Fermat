(* ========================================================================= *)
(* The Artin L-series of the residual GL2(F3) lift twisted by an auxiliary   *)
(* nonprincipal Dirichlet character dchi mod a prime q >= 5, written as a    *)
(* quotient of two entire functions with a functional equation and with the  *)
(* tame conductor relation at every prime l <> q                             *)
(* (RESIDUAL_GL2_F3_TWISTED_ARTIN_LSERIES_FE), from the data of the image    *)
(* GL2(F3) (RESIDUAL_GL2_F3_INDUCED_DATA and its abelian form), the induced- *)
(* character formula for L-series (FLT/artinlinduced.ml), the functional     *)
(* equation of ramified abelian L-series (FLT/rayproperfe.ml) and the tame   *)
(* relation (RESIDUAL_GL2_F3_TWIST_TAME_RELATION); also the Euler factor at  *)
(* a prime as a polynomial with unit roots (ARTIN_EULER_FACTOR_UNIT_ROOTS)   *)
(* and its degree (ARTIN_EULER_FACTOR_DEGREE).                               *)
(*                                                                           *)
(* Layout: the general lemmas and the specific steps are top-level theorems; *)
(* only three steps that take the ramified abelian functional equation as an *)
(* antecedent stay local to RESIDUAL_GL2_F3_TWISTED_ARTIN_LSERIES_FE.        *)
(*                                                                           *)
(* Copies promoted here: GALOIS_GROUP_FIXED_SUBRING and                      *)
(* SUBRING_EQ_SUBFIELD_GENERATED_SUBFIELD (local lets of FLT/artinlmul.ml),  *)
(* INERTIA_CARRIER_RING_OF_INTEGERS and FIXED_SUBRING_FACTS (local lets of   *)
(* FLT/artinlinduced.ml), INERTIA_CONJ_CHAR_INVARIANT and                    *)
(* SUBFIELD_PRIME_BELOW_EXISTS (local lets of FLT/inducedtame.ml);           *)
(* INERTIA_GROUP_BASE_SUBSET is adapted from INERTIA_GROUP_SUBFIELD_SUBSET   *)
(* of FLT/inertiafield.ml; the local th0 of INFSUM_DIRICHLET_SERIES_CNJ is   *)
(* a copy of CNJ_CPOW_CX_POS of FLT/mf_conjform.ml (outside the closure)     *)
(* and the local finite_galois_subfields_orbit_compositum of                 *)
(* QBAR_COMPOSITUM_ROOTS_OF_UNITY is a copy of                               *)
(* FINITE_GALOIS_SUBFIELDS_ORBIT_COMPOSITUM of Library/galois.ml.            *)
(*                                                                           *)
(* No new definitions; no overloads, no infix or priority changes.           *)
(*                                                                           *)
(* Variable renaming: the variable eta is dchi here (eta is a constant of    *)
(* Autoformalization/fourier_transform.ml).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 110 of 112 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/gamma.ml";;
needs "100/dirichlet.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/products.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/linear_algebra.ml";;
(* Probability/measure.ml is loaded here because it must be read before the  *)
(* numerals default to the natural numbers.                                  *)
needs "Probability/measure.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/complex_conjugation.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/kahler.ml";;
needs "Algebra/completion.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/dickson.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/product_formula.ml";;
needs "Algebra/integral.ml";;
needs "ANT/hensel.ml";;
needs "ANT/ideal_euler.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/decomposition_field.ml";;
needs "100/fourier.ml";;
needs "ANT/regulator.ml";;
needs "ANT/hermite_inequality.ml";;
needs "ANT/hermite.ml";;
needs "ANT/different.ml";;
needs "ANT/power_basis_index.ml";;
needs "ANT/different_extension.ml";;
needs "ANT/power_basis_extension.ml";;
needs "ANT/integral_primes.ml";;
needs "Library/rational_field.ml";;
needs "Library/sl2z.ml";;
needs "ANT/different_exponent.ml";;
needs "FLT/ltlift.ml";;
needs "FLT/gl2f3induced.ml";;
needs "FLT/qbarclosure.ml";;
needs "FLT/matrixdeformations.ml";;
needs "FLT/qbar.ml";;
needs "FLT/galrep.ml";;
needs "FLT/ltgalois.ml";;
needs "FLT/ltcond.ml";;
needs "FLT/artincoeff.ml";;
needs "FLT/adele_basechange.ml";;
needs "FLT/localfield_fundamental.ml";;
needs "FLT/artinabelian.ml";;
needs "FLT/localfield_l2g.ml";;
needs "FLT/cycloinertia.ml";;
needs "FLT/artinlmul.ml";;
needs "FLT/artinlinduced.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/zbar.ml";;
needs "FLT/dedekind_zeta.ml";;
needs "FLT/mf_eis2.ml";;
needs "FLT/artinfe.ml";;
needs "FLT/inducedtame.ml";;
needs "FLT/tamecharacter.ml";;
type_invention_error := true;;

let artinltwist_saved_interface = !the_interface;;
prioritize_num();;

let GALOIS_GROUP_FIXED_SUBRING = prove
 (`!(l:B ring) (H:(B->B)->bool).
     number_field l /\
     H subgroup_of galois_group(subfield_generated l {},l) I
     ==> galois_group(subring_generated l (fixed_field l H),l) I =
         subgroup_generated
           (galois_group(subfield_generated l {},l) I) H`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                 `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD)
                   THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `galois_group(subring_generated l (fixed_field l H),l) (I:B->B) =
    galois_group(subfield_generated l (fixed_field l H),l) I`
  SUBST1_TAC THENL
   [REWRITE_TAC[galois_group] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  REWRITE_TAC[GROUPS_EQ] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; GALOIS_GROUP]);;

let INDUCED_CHARACTER_PROJECTION_FORMULA = prove
 (`!(G:A group) (H:A->bool) (chi:A->complex) (e:A->complex) (g:A).
     FINITE(group_carrier G) /\
     group_homomorphism(G,unit_group complex_ring) e /\ g IN group_carrier G
     ==> e g *
         (inv(Cx(&(CARD H))) *
          vsum (group_carrier G)
           (\x. if group_mul G (group_inv G x) (group_mul G g x) IN H
                then chi(group_mul G (group_inv G x) (group_mul G g x))
                else Cx(&0))) =
         inv(Cx(&(CARD H))) *
         vsum (group_carrier G)
          (\x. if group_mul G (group_inv G x) (group_mul G g x) IN H
               then chi(group_mul G (group_inv G x) (group_mul G g x)) *
                    e(group_mul G (group_inv G x) (group_mul G g x))
               else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> (e:A->complex)(group_mul G (group_inv G x) (group_mul G g x)) =
              e g`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `e:A->complex`] COMPLEX_CHARACTER_HOM_CLAUSES)
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `x:A` (CONJUNCT1(CONJUNCT2 th))) THEN
                         ASM_SIMP_TAC[CONJUNCT1 th; GROUP_MUL; GROUP_INV]) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(a:complex) * v = w ==> a * (c * v) = c * w`) THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO] THEN CONV_TAC COMPLEX_RING);;

let CYCLOTOMIC_CHARACTER_EQ_ON_ROOTS_OF_UNITY = prove
 (`!(k:A ring) (n:num) (f:A->A) (f':A->A).
        (!x. x IN ring_carrier k /\ ring_pow k x n = ring_1 k ==> f x = f' x)
        ==> cyclotomic_character k n f = cyclotomic_character k n f'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cyclotomic_character] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN ASM_MESON_TAC[]);;

let DIRICHLET_CHARACTER_UNIT_GROUP_HOMOMORPHISM = prove
 (`!(q:num) (dchi:num->complex).
        dirichlet_character q dchi /\ ~(q = 0)
        ==> group_homomorphism
             (unit_group(integer_mod_ring q),unit_group complex_ring)
             (\c:int. dchi(num_of_int c))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP_INTEGER_MOD_RING] THEN
  REWRITE_TAC[UNIT_GROUP; SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM;
              FORALL_IN_IMAGE; IN_ELIM_THM; INTEGER_MOD_RING_CLAUSES;
              COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:num` THEN REPEAT DISCH_TAC THEN
    REWRITE_TAC[ring_unit; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    EXISTS_TAC `inv((dchi:num->complex) a)` THEN
    MATCH_MP_TAC COMPLEX_MUL_RINV THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0];
    X_GEN_TAC `a:num` THEN REPEAT DISCH_TAC THEN
    X_GEN_TAC `b:num` THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(dchi:num->complex)(a * b)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[CONG_LMOD; CONG_REFL];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_MUL]]]);;

let QBAR_CYCLOTOMIC_TWIST_HOMOMORPHISM = prove
 (`!(k:A ring) (q:num) (dchi:num->complex).
        qbar_setting k /\ dirichlet_character q dchi /\ ~(q = 0)
        ==> group_homomorphism
             (galois_group(subfield_generated k {},k) I,
              unit_group complex_ring)
             (\g. dchi(num_of_int(cyclotomic_character k q g)))`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `q:num`; `z:A`]
    CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `dchi:num->complex`]
    DIRICHLET_CHARACTER_UNIT_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\g:A->A. (dchi:num->complex)(num_of_int(cyclotomic_character k q g))) =
    (\c:int. dchi(num_of_int c)) o cyclotomic_character k q`
  SUBST1_TAC THENL [SIMP_TAC[o_DEF; FUN_EQ_THM]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `unit_group(integer_mod_ring q)` THEN ASM_REWRITE_TAC[]);;

let QBAR_CYCLOTOMIC_TWIST_FACTORS_FINITE_GALOIS = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) (s:A->bool)
    (rF:(A->A)->complex^N^N) (s':A->bool) (q:num) (dchi:num->complex).
        qbar_setting k /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group complex_ring) r /\
        s' IN finite_galois_subfields(subfield_generated k {},k) I /\
        s SUBSET s' /\
        {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k} SUBSET s' /\
        (!g. g IN group_carrier
                  (galois_group(subfield_generated k {},k) I)
             ==> r g = rF (\x. if x IN s then g x else x)) /\
        dirichlet_character q dchi /\ ~(q = 0)
        ==> group_homomorphism
             (galois_group(subfield_generated k {},
                           subfield_generated k s') I,
              general_linear_group complex_ring)
             (\g. ring_matrix_mul complex_ring
                   (ring_matrix_scalar complex_ring
                     (dchi(num_of_int(cyclotomic_character k q g))))
                   (rF (\x. if x IN s then g x else x))) /\
            (!g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                 ==> ring_matrix_mul complex_ring
                      (ring_matrix_scalar complex_ring
                        (dchi(num_of_int(cyclotomic_character k q g))))
                      (r g) =
                     ring_matrix_mul complex_ring
                      (ring_matrix_scalar complex_ring
                        (dchi(num_of_int(cyclotomic_character k q
                              (\x. if x IN s' then g x else x)))))
                      (rF (\x. if x IN s then g x else x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:A->A. cyclotomic_character k q (\x. if x IN s' then g x else x) =
             cyclotomic_character k q g`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CYCLOTOMIC_CHARACTER_EQ_ON_ROOTS_OF_UNITY THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN s'` (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A->A. (\x. if x IN s then (if x IN s' then g x else x) else x) =
             (\x. if x IN s then g x else x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN s` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN s'` (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `dchi:num->complex`]
    QBAR_CYCLOTOMIC_TWIST_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated k {},k) (I:A->A)`;
    `complex_ring`; `r:(A->A)->complex^N^N`;
    `\g. (dchi:num->complex)(num_of_int(cyclotomic_character (k:A ring) q g))`]
   GROUP_HOMOMORPHISM_MATRIX_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[qbar_setting]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:A->A`,`:A`; `:A->A`,`:B`; `:complex^N^N`,`:C`]
      GROUP_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
    MAP_EVERY EXISTS_TAC
     [`galois_group(subfield_generated k {},k) (I:A->A)`;
      `\(f:A->A) (x:A). if x IN s' then f x else x`;
      `\g:A->A. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                   ((dchi:num->complex)
                     (num_of_int(cyclotomic_character (k:A ring) q g))))
                 ((r:(A->A)->complex^N^N) g)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

let GROUP_HOMOMORPHISM_FIBRE_LEFT_COSET = prove
 (`!(G':A group) (G:B group) (f:A->B) (x:A).
        group_homomorphism(G',G) f /\ x IN group_carrier G'
        ==> {z | z IN group_carrier G' /\ f z = f x} =
            IMAGE (group_mul G' x)
                  {z | z IN group_carrier G' /\ f z = group_id G}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!w:A. w IN group_carrier G' ==> (f:A->B) w IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G':A group,G:B group) f` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `z:A` THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `group_mul G' (group_inv G' x) (z:A)` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
                 GROUP_MUL_LID; GROUP_HOMOMORPHISM_MUL;
                 GROUP_HOMOMORPHISM_INV; GROUP_MUL_LINV];
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_HOMOMORPHISM_MUL; GROUP_MUL_RID]]);;

let GROUP_EPIMORPHISM_VSUM_COMPOSE = prove
 (`!(G':A group) (G:B group) (f:A->B) (u:B->complex).
        group_epimorphism(G',G) f /\ FINITE(group_carrier G')
        ==> vsum (group_carrier G') (\x. u(f x)) =
            Cx(&(CARD {z | z IN group_carrier G' /\ f z = group_id G})) *
            vsum (group_carrier G) u`,
  REWRITE_TAC[group_epimorphism] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier G:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A->B`; `\x:A. (u:B->complex)(f x)`;
                 `group_carrier G':A->bool`] VSUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `?x:A. x IN group_carrier G' /\ (f:A->B) x = y`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `vsum {z | z IN group_carrier G' /\ (f:A->B) z = y}
                   (\z:A. (u:B->complex) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CONST; FINITE_RESTRICT; COMPLEX_CMUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `(f:A->B) x = y` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FIBRE_LEFT_COSET] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[GROUP_MUL_LCANCEL];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier G':A->bool` THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[]]);;

let VSUM_COMPLEX_INDICATOR_CARD = prove
 (`!(s:A->bool) (P:A->bool).
        FINITE s
        ==> vsum s (\x. if P x then Cx(&1) else Cx(&0)) =
            Cx(&(CARD {x | x IN s /\ P x}))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  REWRITE_TAC[GSYM VSUM_RESTRICT_SET] THEN
  ASM_SIMP_TAC[VSUM_CONST; FINITE_RESTRICT; COMPLEX_CMUL; COMPLEX_MUL_RID]);;

let INDUCED_CHARACTER_INFLATION = prove
 (`!(G':A group) (G:B group) (f:A->B) (H:B->bool) (chi:B->complex) (g:A).
        group_epimorphism(G',G) f /\ FINITE(group_carrier G') /\
        H subgroup_of G /\ g IN group_carrier G'
        ==> inv(Cx(&(CARD {x | x IN group_carrier G' /\ f x IN H}))) *
            vsum (group_carrier G')
             (\x. if group_mul G' (group_inv G' x) (group_mul G' g x) IN
                     {x | x IN group_carrier G' /\ f x IN H}
                  then chi(f(group_mul G' (group_inv G' x) (group_mul G' g x)))
                  else Cx(&0)) =
            inv(Cx(&(CARD H))) *
            vsum (group_carrier G)
             (\y. if group_mul G (group_inv G y) (group_mul G (f g) y) IN H
                  then chi(group_mul G (group_inv G y) (group_mul G (f g) y))
                  else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  SUBGOAL_THEN `!w:A. w IN group_carrier G' ==> (f:A->B) w IN group_carrier G`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier G:B->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(H:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `{x:B | x IN group_carrier G /\ x IN H} = H` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G'
          ==> (f:A->B)(group_mul G' (group_inv G' x) (group_mul G' g x)) =
              group_mul G (group_inv G (f x)) (group_mul G (f g) (f x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ABBREV_TAC
   `K = CARD {z:A | z IN group_carrier G' /\ (f:A->B) z = group_id G}` THEN
  SUBGOAL_THEN `~(Cx(&K) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN EXPAND_TAC "K" THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_RESTRICT; GSYM MEMBER_NOT_EMPTY;
                 IN_ELIM_THM] THEN
    EXISTS_TAC `group_id G':A` THEN ASM_SMT_TAC[group_homomorphism; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&(CARD {x:A | x IN group_carrier G' /\ (f:A->B) x IN H})) =
    Cx(&K) * Cx(&(CARD (H:B->bool)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`G':A group`; `G:B group`; `f:A->B`;
                   `\y:B. if y IN H then Cx(&1) else Cx(&0)`]
      GROUP_EPIMORPHISM_VSUM_COMPOSE) THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_INDICATOR_CARD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':A group`; `G:B group`; `f:A->B`;
     `\y:B. if group_mul G (group_inv G y) (group_mul G ((f:A->B) g) y) IN H
            then (chi:B->complex)
                  (group_mul G (group_inv G y) (group_mul G (f g) y))
            else Cx(&0)`] GROUP_EPIMORPHISM_VSUM_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(COMPLEX_FIELD
     `!a b s s' t:complex.
        ~(a = Cx(&0)) /\ s = t /\ t = a * s' ==> inv(a * b) * s = inv b * s'`)
    THEN EXISTS_TAC (lhs(concl th)) THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC; ACCEPT_TAC th]) THEN
  MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM; GROUP_MUL; GROUP_INV]);;

let QBAR_CYCLOTOMIC_TWIST_HOMOMORPHISM_FINITE = prove
 (`!(k:A ring) (s':A->bool) (q:num) (dchi:num->complex).
        qbar_setting k /\
        s' IN finite_galois_subfields(subfield_generated k {},k) I /\
        {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k} SUBSET s' /\
        dirichlet_character q dchi /\ ~(q = 0)
        ==> group_homomorphism
             (galois_group(subfield_generated k {},
                           subfield_generated k s') I,
              unit_group complex_ring)
             (\g. dchi(num_of_int(cyclotomic_character k q g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:A->A`,`:A`; `:A->A`,`:B`; `:complex`,`:C`]
    GROUP_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  MAP_EVERY EXISTS_TAC
   [`galois_group(subfield_generated k {},k) (I:A->A)`;
    `\(f:A->A) (x:A). if x IN s' then f x else x`;
    `\g:A->A. (dchi:num->complex)(num_of_int(cyclotomic_character k q g))`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_RESTRICTION) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[qbar_setting]; SIMP_TAC[]];
    ASM_SIMP_TAC[QBAR_CYCLOTOMIC_TWIST_HOMOMORPHISM];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN BETA_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_EQ_ON_ROOTS_OF_UNITY THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN s'` (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[]]);;

let INDUCED_TRACE_TWIST_INFLATION = prove
 (`!(G':A group) (G:B group) (f:A->B) (e:A->complex) (rF:B->complex^N^N)
    (m:num) (H:num->B->bool) (chi:num->B->complex) (a:num->int).
        group_epimorphism(G',G) f /\ FINITE(group_carrier G') /\
        group_homomorphism(G',unit_group complex_ring) e /\
        (!i. i < m ==> H i subgroup_of G) /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace complex_ring (rF g) =
                 vsum {i | i < m}
                  (\i. Cx(real_of_int(a i)) *
                       inv(Cx(&(CARD(H i)))) *
                       vsum (group_carrier G)
                        (\x. if group_mul G (group_inv G x) (group_mul G g x)
                                IN H i
                             then chi i (group_mul G (group_inv G x)
                                           (group_mul G g x))
                             else Cx(&0))))
        ==> !g. g IN group_carrier G'
                ==> ring_matrix_trace complex_ring
                     (ring_matrix_mul complex_ring
                       (ring_matrix_scalar complex_ring (e g)) (rF (f g))) =
                    vsum {i | i < m}
                     (\i. Cx(real_of_int(a i)) *
                          inv(Cx(&(CARD {x | x IN group_carrier G' /\
                                             f x IN H i}))) *
                          vsum (group_carrier G')
                           (\x. if group_mul G' (group_inv G' x)
                                     (group_mul G' g x) IN
                                   {x | x IN group_carrier G' /\ f x IN H i}
                                then chi i (f(group_mul G' (group_inv G' x)
                                                (group_mul G' g x))) *
                                     e(group_mul G' (group_inv G' x)
                                         (group_mul G' g x))
                                else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `g:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:A->B) g IN group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_SCALAR_MUL; COMPLEX_RING_CLAUSES;
               IN_UNIV; ring_matrix] THEN
  GEN_REWRITE_TAC LAND_CONV
   [GSYM(MATCH_MP (SPEC_ALL(ISPEC `(e:A->complex) g` VSUM_COMPLEX_LMUL))
                  (SPEC `m:num` FINITE_NUMSEG_LT))] THEN
  MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`G':A group`; `G:B group`; `f:A->B`; `(H:num->B->bool) i`;
                 `(chi:num->B->complex) i`; `g:A`]
    INDUCED_CHARACTER_INFLATION) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G':A group`;
                 `{x | x IN group_carrier G' /\ (f:A->B) x IN H (i:num)}`;
                 `\x:A. (chi:num->B->complex) i (f x)`; `e:A->complex`;
                 `g:A`] INDUCED_CHARACTER_PROJECTION_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(BETA_RULE th)]) THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let INDUCED_TWIST_INFLATION_SUBGROUP = prove
 (`!(G':A group) (G:B group) (f:A->B) (e:A->complex) (H:B->bool)
    (chi:B->complex).
        group_homomorphism(G',G) f /\
        group_homomorphism(G',unit_group complex_ring) e /\
        H subgroup_of G /\
        group_homomorphism(subgroup_generated G H,unit_group complex_ring) chi
        ==> {x | x IN group_carrier G' /\ f x IN H} subgroup_of G' /\
            group_homomorphism
             (subgroup_generated G' {x | x IN group_carrier G' /\ f x IN H},
              unit_group complex_ring)
             (\x. chi(f x) * e x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `G:B group` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`(chi:B->complex) o (f:A->B)`; `e:A->complex`;
    `subgroup_generated G' {x | x IN group_carrier G' /\ (f:A->B) x IN H}`;
    `unit_group complex_ring`] ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL) THEN
  REWRITE_TAC[UNIT_GROUP; COMPLEX_RING_CLAUSES; o_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated G (H:B->bool)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN SET_TAC[]];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[]]);;

let CYCLOTOMIC_TWIST_INDUCED_DATA = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) (s:A->bool) (s':A->bool)
    (rF:(A->A)->complex^N^N) (m:num) (H:num->(A->A)->bool)
    (chi:num->(A->A)->complex) (a:num->int) (q:num) (dchi:num->complex)
    (rF':(A->A)->complex^N^N) (H':num->(A->A)->bool)
    (chi':num->(A->A)->complex).
      qbar_setting k /\
      group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) r /\
      s IN finite_galois_subfields(subfield_generated k {},k) I /\
      s' IN finite_galois_subfields(subfield_generated k {},k) I /\
      s SUBSET s' /\
      {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k} SUBSET s' /\
      (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
           ==> r g = rF (\x. if x IN s then g x else x)) /\
      (!i. i < m
           ==> H i subgroup_of
               galois_group(subfield_generated k {},
                            subfield_generated k s) I /\
               group_homomorphism
                (subgroup_generated
                  (galois_group(subfield_generated k {},
                                subfield_generated k s) I) (H i),
                 unit_group complex_ring) (chi i)) /\
      (!g. g IN group_carrier
                 (galois_group(subfield_generated k {},
                               subfield_generated k s) I)
           ==> ring_matrix_trace complex_ring (rF g) =
               vsum {i | i < m}
                (\i. Cx(real_of_int(a i)) *
                     inv(Cx(&(CARD(H i)))) *
                     vsum (group_carrier
                            (galois_group(subfield_generated k {},
                                          subfield_generated k s) I))
                      (\x. if group_mul
                               (galois_group(subfield_generated k {},
                                             subfield_generated k s) I)
                               (group_inv
                                 (galois_group(subfield_generated k {},
                                               subfield_generated k s) I) x)
                               (group_mul
                                 (galois_group(subfield_generated k {},
                                               subfield_generated k s) I) g x)
                              IN H i
                           then chi i
                                 (group_mul
                                   (galois_group
                                     (subfield_generated k {},
                                      subfield_generated k s) I)
                                   (group_inv
                                     (galois_group
                                       (subfield_generated k {},
                                        subfield_generated k s) I) x)
                                   (group_mul
                                     (galois_group
                                       (subfield_generated k {},
                                        subfield_generated k s) I) g x))
                           else Cx(&0)))) /\
      dirichlet_character q dchi /\ ~(q = 0) /\
      rF' = (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                  (rF (\x. if x IN s then g x else x))) /\
      H' = (\i. {g | g IN group_carrier
                           (galois_group(subfield_generated k {},
                                         subfield_generated k s') I) /\
                     (\x. if x IN s then g x else x) IN H i}) /\
      chi' = (\i g. chi i (\x. if x IN s then g x else x) *
                    dchi(num_of_int(cyclotomic_character k q g)))
      ==> group_homomorphism
           (galois_group(subfield_generated k {},
                         subfield_generated k s') I,
            general_linear_group complex_ring) rF' /\
          (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
               ==> ring_matrix_mul complex_ring
                    (ring_matrix_scalar complex_ring
                      (dchi(num_of_int(cyclotomic_character k q g))))
                    (r g) =
                   rF' (\x. if x IN s' then g x else x)) /\
          (!i. i < m
               ==> H' i subgroup_of
                   galois_group(subfield_generated k {},
                                subfield_generated k s') I /\
                   group_homomorphism
                    (subgroup_generated
                      (galois_group(subfield_generated k {},
                                    subfield_generated k s') I) (H' i),
                     unit_group complex_ring) (chi' i)) /\
          (!g. g IN group_carrier
                     (galois_group(subfield_generated k {},
                                   subfield_generated k s') I)
               ==> ring_matrix_trace complex_ring (rF' g) =
                   vsum {i | i < m}
                    (\i. Cx(real_of_int(a i)) *
                         inv(Cx(&(CARD(H' i)))) *
                         vsum (group_carrier
                                (galois_group(subfield_generated k {},
                                              subfield_generated k s') I))
                          (\x. if group_mul
                                   (galois_group
                                     (subfield_generated k {},
                                      subfield_generated k s') I)
                                   (group_inv
                                     (galois_group
                                       (subfield_generated k {},
                                        subfield_generated k s') I) x)
                                   (group_mul
                                     (galois_group
                                       (subfield_generated k {},
                                        subfield_generated k s') I) g x)
                                  IN H' i
                               then chi' i
                                     (group_mul
                                       (galois_group
                                         (subfield_generated k {},
                                          subfield_generated k s') I)
                                       (group_inv
                                         (galois_group
                                           (subfield_generated k {},
                                            subfield_generated k s') I) x)
                                       (group_mul
                                         (galois_group
                                           (subfield_generated k {},
                                            subfield_generated k s') I) g x))
                               else Cx(&0))))`,
  let g0 = `galois_group(subfield_generated k {},
                         subfield_generated k (s:A->bool)) (I:A->A)`
  and g1 = `galois_group(subfield_generated k {},
                         subfield_generated k (s':A->bool)) (I:A->A)`
  and res = `\(f:A->A) (x:A). if x IN s then f x else x`
  and ee = `\g:A->A. (dchi:num->complex)(num_of_int(cyclotomic_character
                                                    (k:A ring) q g))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_var(lhs(concl th)) then SUBST_ALL_TAC th else failwith "no")) THEN
  BETA_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[qbar_setting]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(galois_group(subfield_generated k {},
                                      subfield_generated k (s':A->bool)) I))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `s':A->bool`]
    QBAR_FINITE_RESTRICTION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[qbar_setting]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`; `q:num`; `dchi:num->complex`]
    QBAR_CYCLOTOMIC_TWIST_HOMOMORPHISM_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^N^N`; `s:A->bool`;
                 `rF:(A->A)->complex^N^N`; `s':A->bool`; `q:num`;
                 `dchi:num->complex`]
    QBAR_CYCLOTOMIC_TWIST_FACTORS_FINITE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fac")) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    USE_THEN "fac" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `(g:A->A) IN group_carrier
        (galois_group(subfield_generated k {},k) I)`)]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN s` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN s'` (fun th -> REWRITE_TAC[th]) THEN ASM SET_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [g1; g0; res; ee; `(H:num->(A->A)->bool) i`;
                   `(chi:num->(A->A)->complex) i`]
      INDUCED_TWIST_INFLATION_SUBGROUP) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[group_epimorphism]; DISCH_THEN(ACCEPT_TAC o BETA_RULE)];
    MP_TAC(ISPECL [g1; g0; res; ee; `rF:(A->A)->complex^N^N`; `m:num`;
                   `H:num->(A->A)->bool`; `chi:num->(A->A)->complex`;
                   `a:num->int`]
      INDUCED_TRACE_TWIST_INFLATION) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[]; DISCH_THEN(ACCEPT_TAC o BETA_RULE)]]);;

let ARTIN_NOT_UNRAMIFIED_OF_INERTIA_CHARACTER = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (psi:(B->B)->complex) (Q:B->bool)
    (t:B->B).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\
     group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
     prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
     t IN group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) /\
     ~(psi t = Cx(&1))
     ==> ?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~artin_unramified_at (k,l) h psi P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC `p = {x | x IN ring_carrier(ring_of_integers k) /\
                       (h:A->B) x IN Q}` THEN
  STRIP_TAC THEN EXISTS_TAC `p:A->bool` THEN
  ASM_REWRITE_TAC[artin_unramified_at; NOT_FORALL_THM; NOT_IMP] THEN
  ABBREV_TAC `Q' = @Q. prime_ideal (ring_of_integers l) Q /\
                       IMAGE (h:A->B) p SUBSET Q` THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers l) Q' /\ IMAGE (h:A->B) p SUBSET Q'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q'" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `Q:B->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`;
                 `Q:B->bool`; `Q':B->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `ring_of_integers l:B ring`; `f:B->B`; `Q:B->bool`]
    INERTIA_GROUP_CONJUGATE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
                  PRIME_IMP_RING_IDEAL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE] THEN EXISTS_TAC `t:B->B` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(t:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(t:B->B) IN group_carrier
                   (inertia_group(k,l) (h:A->B) (ring_of_integers l) Q)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(psi:(B->B)->complex)(f o t o inverse f) = psi t`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_CHARACTER_HOM_CLAUSES) THEN
  SUBGOAL_THEN
   `(f:B->B) o t o inverse f =
    group_mul (galois_group(k,l) h) f
     (group_mul (galois_group(k,l) (h:A->B)) t
       (group_inv (galois_group(k,l) h) f))`
  SUBST1_TAC THENL [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  SUBGOAL_THEN
   `(psi:(B->B)->complex) f *
    (psi t * psi(group_inv (galois_group(k,l) (h:A->B)) f)) =
    psi t * (psi(group_inv (galois_group(k,l) h) f) * psi f)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_AC]; ASM_SIMP_TAC[COMPLEX_MUL_RID]]);;

let CYCLOTOMIC_TWIST_INERTIA_ELEMENT = prove
 (`!(k:A ring) (s:A->bool) (s':A->bool) (q:num) (dchi:num->complex)
    (v:A->bool) (m:A->bool).
     qbar_setting k /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     s SUBSET s' /\
     {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k} SUBSET s' /\
     prime q /\ dirichlet_character q dchi /\ ~(dchi = chi_0 q) /\
     valuation_lies_over k (v,m) q /\
     (!g x. g IN group_carrier
                 (inertia_group(subfield_generated k {},k) I
                   (subring_generated k v) m) /\ x IN s
            ==> g x = x)
     ==> ?t. t IN group_carrier
                (inertia_group(subfield_generated k {},
                               subfield_generated k s') I
                  (ring_of_integers(subfield_generated k s'))
                  (m INTER
                   ring_carrier(ring_of_integers(subfield_generated k s'))))
             /\ (\x. if x IN s then t x else x) = I /\
             ~(dchi(num_of_int(cyclotomic_character k q t)) = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [QBAR_SETTING_ALGEBRAIC]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `dchi:num->complex`]
    DIRICHLET_CHARACTER_NONPRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`; `1`;
                 `&(n MOD q):int`] QBAR_INERTIA_ROOTS_OF_UNITY_PRIME_POWER)
    THEN
  ASM_SIMP_TAC[EXP_1; UNIT_GROUP_INTEGER_MOD_RING] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `n MOD q` THEN
    ASM_REWRITE_TAC[MOD_LT_EQ; COPRIME_LMOD];
    DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `\x. if x IN s' then (g:A->A) x else x` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`v:A->bool`; `m:A->bool`; `q:num`]
     (ISPEC `k:A ring` VALUATION_LIES_OVER_PRIME)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                   `s':A->bool`] QBAR_INERTIA_GROUP_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g:A->A` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_SMT_TAC[SUBSET];
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `g:A->A`;
                   `\x. if x IN s' then (g:A->A) x else x`]
      CYCLOTOMIC_CHARACTER_EQ_ON_ROOTS_OF_UNITY) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o
        GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
    MP_TAC(ISPECL [`q:num`; `dchi:num->complex`; `n DIV q`; `n MOD q`]
      DIRICHLET_CHARACTER_PERIODIC_GEN) THEN
    ASM_REWRITE_TAC[DIVISION_SIMP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

let SUBRING_EQ_SUBFIELD_GENERATED_SUBFIELD = prove
 (`!(l:B ring) (e:B->bool).
     e subfield_of l ==> subring_generated l e = subfield_generated l e`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RINGS_EQ] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  REWRITE_TAC[SUBRING_GENERATED; SUBFIELD_GENERATED]);;

let INERTIA_CARRIER_RING_OF_INTEGERS = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (Q:B->bool).
     ring_ideal (ring_of_integers l) Q
     ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
         {f | f IN group_carrier(galois_group(k,l) h) /\ IMAGE f Q = Q /\
              !x. x IN ring_carrier(ring_of_integers l)
                  ==> ring_sub l (f x) x IN Q}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1 INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS]);;

let FIXED_SUBRING_FACTS = prove
 (`!(l:B ring) (H:(B->B)->bool) (chi:(B->B)->complex).
     number_field l /\
     galois_extension(subfield_generated l {},l) I /\
     H subgroup_of galois_group(subfield_generated l {},l) I /\
     group_homomorphism
      (subgroup_generated (galois_group(subfield_generated l {},l) I)
         H,
       unit_group complex_ring) chi
     ==> number_field(subring_generated l (fixed_field l H)) /\
         ring_homomorphism(subring_generated l (fixed_field l H),l) I /\
         galois_extension(subring_generated l (fixed_field l H),l) I /\
         group_homomorphism
          (galois_group(subring_generated l (fixed_field l H),l) I,
           unit_group complex_ring) chi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                 `l:B ring`; `H:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subring_generated l (fixed_field l H) =
    subfield_generated l (fixed_field l (H:(B->B)->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_EQ_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED];
    REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:B->B`; `subfield_generated l {}:B ring`;
                   `l:B ring`; `fixed_field l (H:(B->B)->bool)`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `H:(B->B)->bool`]
      GALOIS_GROUP_FIXED_SUBRING) THEN
    ASM_SIMP_TAC[]]);;

let CYCLOTOMIC_TWIST_CHARACTER_RAMIFIED = prove
 (`!(k:A ring) (s:A->bool) (s':A->bool) (H:(A->A)->bool)
    (chi:(A->A)->complex) (q:num) (dchi:num->complex)
    (H':(A->A)->bool) (chi':(A->A)->complex).
     qbar_setting k /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     s SUBSET s' /\
     {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k} SUBSET s' /\
     H subgroup_of
     galois_group(subfield_generated k {},subfield_generated k s) I /\
     group_homomorphism
      (subgroup_generated
        (galois_group(subfield_generated k {},
                      subfield_generated k s) I) H,
       unit_group complex_ring) chi /\
     prime q /\ dirichlet_character q dchi /\ ~(dchi = chi_0 q) /\
     (!v m g x. valuation_lies_over k (v,m) q /\
                g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v) m) /\
                x IN s
                ==> g x = x) /\
     (!g. g IN H' <=>
          g IN group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s') I) /\
          (\x. if x IN s then g x else x) IN H) /\
     H' subgroup_of
     galois_group(subfield_generated k {},subfield_generated k s') I /\
     group_homomorphism
      (subgroup_generated
        (galois_group(subfield_generated k {},
                      subfield_generated k s') I) H',
       unit_group complex_ring) chi' /\
     (!g. g IN H'
          ==> chi' g = chi (\x. if x IN s then g x else x) *
                       dchi(num_of_int(cyclotomic_character k q g)))
     ==> ?P. prime_ideal
              (ring_of_integers
                (subring_generated (subfield_generated k s')
                  (fixed_field (subfield_generated k s') H'))) P /\
             ~(P = {ring_0(subring_generated (subfield_generated k s')
                            (fixed_field (subfield_generated k s') H'))}) /\
             ~artin_unramified_at
               (subring_generated (subfield_generated k s')
                  (fixed_field (subfield_generated k s') H'),
                subfield_generated k s') I chi' P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k s':A ring`; `H':(A->A)->bool`;
                 `chi':(A->A)->complex`] FIXED_SUBRING_FACTS) THEN
  ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `s':A->bool`; `q:num`;
                 `dchi:num->complex`; `v:A->bool`; `m:A->bool`]
    CYCLOTOMIC_TWIST_INERTIA_ELEMENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`;
                 `s':A->bool`] QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC ARTIN_NOT_UNRAMIFIED_OF_INERTIA_CHARACTER THEN
  MAP_EVERY EXISTS_TAC
   [`(m:A->bool) INTER
     ring_carrier(ring_of_integers(subfield_generated (k:A ring) s'))`;
    `t:A->A`] THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
  SUBGOAL_THEN `ring_0(subfield_generated k s') = ring_0(k:A ring)`
  SUBST1_TAC THENL [REWRITE_TAC[SUBFIELD_GENERATED]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers(subfield_generated (k:A ring) s'))
     (m INTER ring_carrier(ring_of_integers(subfield_generated k s')))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_PRIME_IDEAL; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(t:A->A) IN group_carrier
      (inertia_group(subfield_generated k {},
                     subfield_generated k s') I
        (ring_of_integers(subfield_generated k s'))
        (m INTER ring_carrier(ring_of_integers(subfield_generated k s'))))`
  THEN ASM_SIMP_TAC[INERTIA_CARRIER_RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL [`subfield_generated k s':A ring`; `H':(A->A)->bool`]
    GALOIS_GROUP_FIXED_SUBRING) THEN
  ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(I:A->A) IN H` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(H:(A->A)->bool) subgroup_of
      galois_group(subfield_generated k {},subfield_generated k s) I`
    THEN REWRITE_TAC[subgroup_of; GALOIS_GROUP] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->A) IN H'` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(chi:(A->A)->complex) I = Cx(&1)` SUBST1_TAC THENL
   [MP_TAC(ASSUME
     `group_homomorphism
       (subgroup_generated
         (galois_group(subfield_generated k {},
                       subfield_generated k s) I) H,
        unit_group complex_ring) (chi:(A->A)->complex)`) THEN
    REWRITE_TAC[group_homomorphism; SUBGROUP_GENERATED; GALOIS_GROUP;
                UNIT_GROUP; COMPLEX_RING_CLAUSES] THEN SMT_TAC[];
    ASM_REWRITE_TAC[COMPLEX_MUL_LID]]);;

let QBAR_FAITHFUL_FACTOR_INERTIA_TRIVIAL = prove
 (`!(k:A ring) (r:(A->A)->complex^N^N) (s:A->bool)
    (rF:(A->A)->complex^N^N) (q:num).
     qbar_setting k /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
          ==> r g = rF (\x. if x IN s then g x else x)) /\
     (!g g'. g IN group_carrier
                   (galois_group(subfield_generated k {},
                                 subfield_generated k s) I) /\
             g' IN group_carrier
                    (galois_group(subfield_generated k {},
                                  subfield_generated k s) I) /\
             rF g = rF g'
             ==> g = g') /\
     (!v m. valuation_lies_over k (v,m) q
            ==> CARD(IMAGE r
                 (group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m))) = 1)
     ==> !v m g x. valuation_lies_over k (v,m) q /\
                   g IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                           (subring_generated k v) m) /\
                   x IN s
                   ==> g x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> (\x. if x IN s then g x else x) IN
            group_carrier
             (galois_group(subfield_generated k {},
                           subfield_generated (k:A ring) s) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] QBAR_RESTRICTION) THEN
    ASM_REWRITE_TAC[group_epimorphism] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2 th))]) THEN
    REWRITE_TAC[IN_IMAGE] THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `g:A->A`; `x:A`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `J = group_carrier(inertia_group(subfield_generated k {},k) I
                       (subring_generated (k:A ring) v) m)` THEN
  SUBGOAL_THEN
   `J SUBSET group_carrier
              (galois_group(subfield_generated k {},k) (I:A->A))`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[inertia_group] THEN
    REWRITE_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(I:A->A) IN J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    MP_TAC(ISPEC
     `inertia_group(subfield_generated k {},k) I
        (subring_generated (k:A ring) v) m` GROUP_ID) THEN
    REWRITE_TAC[inertia_group; SUBGROUP_GENERATED; GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (r:(A->A)->complex^N^N) J)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (rF:(A->A)->complex^N^N)
       (group_carrier
         (galois_group(subfield_generated k {},
                       subfield_generated (k:A ring) s) I))` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_GALOIS_GROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:A->A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `\x. if x IN s then (y:A->A) x else x` THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (r:(A->A)->complex^N^N) J HAS_SIZE 1` MP_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE_1_EXISTS; EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`(r:(A->A)->complex^N^N) g`;
                             `(r:(A->A)->complex^N^N) I`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(I:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I) /\
    (g:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(r:(A->A)->complex^N^N) g = r I` THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. if x IN s then (g:A->A) x else x) = (\x. if x IN s then I x else x)`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FUN_EQ_THM; I_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[]]);;

let VSUM_TRIANGLE_SWAP_1 = prove
 (`!(g:num->num->num->complex) n.
     vsum (0..n) (\a. vsum (1..a) (\i. g i (a - i) (n - a))) =
     vsum (1..n) (\i. vsum (0..n - i) (\c. g i c ((n - i) - c)))`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..n) (\a. vsum (1..n)
      (\i. if i <= a then (g:num->num->num->complex) i (a - i) (n - a)
           else vec 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `1..n = (1..a) UNION (a+1..n)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG;
                  NOT_IN_EMPTY] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(VECTOR_ARITH `x:complex = y /\ z = vec 0 ==> x = y + z`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[];
      MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
        SIMP_TAC[ARITH_RULE
        `(a:num) + 1 <= i ==> ~(i <= a)`]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [VSUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `0..n = (0..i-1) UNION (i..n)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG;
                NOT_IN_EMPTY] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(VECTOR_ARITH `x = vec 0 /\ y:complex = z ==> x + y = z`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC
     `a:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`;
                 `\a. if i <= a then (g:num->num->num->complex) i (a - i) (n
                   - a)
                      else vec 0`; `0:num`; `(n:num) - i`] VSUM_OFFSET) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  SUBGOAL_THEN `(n:num) - i + i = n` SUBST1_TAC THENL [ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
  X_GEN_TAC `c:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `(i:num) <= c + i`; ADD_SUB] THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let ARTIN_NEWTON_SEQ_ADD = prove
 (`!(t:num->complex) (t':num->complex) (h:num->complex) (h':num->complex).
     (!n. Cx(&n) * h n = vsum (1..n) (\i. t i * h(n - i))) /\
     (!n. Cx(&n) * h' n = vsum (1..n) (\i. t' i * h'(n - i)))
     ==> !n. Cx(&n) * vsum (0..n) (\a. h a * h'(n - a)) =
             vsum (1..n) (\i. (t i + t' i) *
                              vsum (0..n - i) (\a. h a * h'((n - i) - a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..n) (\a. (Cx(&a) * (h:num->complex) a) * (h':num->complex)(n -
     a)) +
    vsum (0..n) (\a. h a * (Cx(&(n - a)) * h'(n - a)))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM VSUM_ADD_NUMSEG; GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `Cx(&n) = Cx(&a) + Cx(&(n - a))` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CX_ADD; REAL_OF_NUM_ADD; CX_INJ; REAL_OF_NUM_EQ] THEN
      ASM_ARITH_TAC;
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB; VSUM_ADD_NUMSEG] THEN
  BINOP_TAC THENL
   [MP_TAC(ISPECL
     [`\i c b. (t:num->complex) i * (h:num->complex) c * (h':num->complex) b`;
      `n:num`] VSUM_TRIANGLE_SWAP_1) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_COMPLEX_LMUL;
             FINITE_NUMSEG; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  (* second half: region a + i <= n, i >= 1; h' index (n - a) - i = (n - i)
    - a *)
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..n) (\a. vsum (1..n)
      (\i. if a + i <= n
           then (h:num->complex) a * ((t':num->complex) i *
             (h':num->complex)((n - i) - a))
           else vec 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `1..n = (1..n-a) UNION (n-a+1..n)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG;
                  NOT_IN_EMPTY] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(VECTOR_ARITH `x:complex = y /\ z = vec 0 ==> x = y + z`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `(i:num) <= n - a /\ a <= n ==> a + i <= n`]
        THEN
      REPEAT AP_TERM_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC
        `i:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `(n:num) - a + 1 <= i /\ a <= n ==> ~(a + i <=
        n)`]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [VSUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `0..n = (0..n-i) UNION (n-i+1..n)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG;
                NOT_IN_EMPTY] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(VECTOR_ARITH `x:complex = y /\ z = vec 0 ==> x + z = y`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `(a:num) <= n - i /\ i <= n ==> a + i <= n`] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC
      `a:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `(n:num) - i + 1 <= a /\ i <= n ==> ~(a + i <=
      n)`]]);;

let ARTIN_NEWTON_SEQ_UNIQUE = prove
 (`!(t:num->complex) (h:num->complex) (h':num->complex).
     h 0 = Cx(&1) /\ h' 0 = Cx(&1) /\
     (!n. Cx(&n) * h n = vsum (1..n) (\i. t i * h(n - i))) /\
     (!n. Cx(&n) * h' n = vsum (1..n) (\i. t i * h'(n - i)))
     ==> h = h'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(n:num) = 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `Cx(&n) * (h:num->complex) n = Cx(&n) * (h':num->complex) n`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; CX_INJ; REAL_OF_NUM_EQ]]);;

let POWSER1_COMPLEX_CARRIER = prove
 (`!h:num->complex.
     (\m:1->num. h(m one)) IN ring_carrier(powser_ring complex_ring (:1))`,
  REWRITE_TAC[RING_CARRIER_POWSER_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
              monomial; SUBSET_UNIV; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `p ==> (~p ==> q)`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(:1)` THEN
  REWRITE_TAC[FINITE_1; SUBSET_UNIV]);;

let POLY1_COMPLEX_CARRIER = prove
 (`!p:(1->num)->complex.
     ring_polynomial complex_ring p
     ==> p IN ring_carrier(poly_ring complex_ring (:1))`,
  SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; SUBSET_UNIV]);;

let POLY_GEOMETRIC_INVERSE_COMPLEX = prove
 (`!c:complex.
     poly_mul complex_ring
      (poly_sub complex_ring (poly_1 complex_ring)
        (poly_mul complex_ring (poly_var complex_ring one)
           (poly_const complex_ring c)))
      (\m:1->num. c pow (m one)) =
     poly_1 complex_ring`,
  GEN_TAC THEN REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `!a. coeff a (poly_sub complex_ring (poly_1 complex_ring)
          (poly_mul complex_ring (poly_var complex_ring one)
             (poly_const complex_ring c)):(1->num)->complex) =
        if a = 0 then Cx(&1) else if a = 1 then --c else Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SIMP_TAC[COEFF_POLY_SUB; COEFF_POLY_1; COEFF_POLY_VAR_MUL;
             RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_CONST;
             COEFF_POLY_CONST; COMPLEX_RING_CLAUSES; IN_UNIV;
             COMPLEX_RING_SUB] THEN
    ASM_CASES_TAC `a = 0` THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_CASES_TAC `a = 1` THEN ASM_REWRITE_TAC[ARITH] THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN `~(a - 1 = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COEFF_POLY_MUL; COEFF_POLY_1; COMPLEX_RING_CLAUSES] THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG] THEN
  REWRITE_TAC[coeff] THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[NUMSEG_SING; VSUM_SING; SUB_0; complex_pow] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o
    MATCH_MP (MESON[num_CASES] `!n. ~(n = 0) ==> ?j. n = SUC j`)) THEN
  REWRITE_TAC[ARITH_RULE `0 + 1 = 1`] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; ARITH_RULE `1 <= SUC j`] THEN
  SUBGOAL_THEN
   `vsum (1 + 1..SUC j)
      (\a. (if a = 0 then Cx(&1) else if a = 1 then --c else Cx(&0)) *
           c pow (SUC j - a)) = Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `a:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a = 0) /\ ~(a = 1)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
    REWRITE_TAC[NOT_SUC; ARITH_RULE `SUC j - 1 = j`; SUB_0; ARITH_EQ] THEN
    REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING]);;

let RING_MUL_FOUR_SWAP = prove
 (`!(r:A ring) a b c d.
     a IN ring_carrier r /\ b IN ring_carrier r /\
     c IN ring_carrier r /\ d IN ring_carrier r
     ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
         ring_mul r (ring_mul r a c) (ring_mul r b d)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]);;

let NEWTON_POWER_SUMS_POLY_INVERSE = prove
 (`!(d:num) (mu:num->complex).
     (!l. l < d ==> norm(mu l) = &1)
     ==> ?(P:(1->num)->complex) (h:num->complex).
           P IN ring_carrier(poly_ring complex_ring (:1)) /\
           h 0 = Cx(&1) /\
           (!n. Cx(&n) * h n =
                vsum (1..n)
                 (\i. vsum {l | l < d} (\l. mu l pow i) * h(n - i))) /\
           ring_mul (powser_ring complex_ring (:1)) P (\m:1->num. h(m one)) =
           ring_1(powser_ring complex_ring (:1)) /\
           (!z. poly_eval complex_ring P z = Cx(&0) ==> norm z = &1)`,
  INDUCT_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`poly_1 complex_ring:(1->num)->complex`;
      `\n:num. if n = 0 then Cx(&1) else Cx(&0)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC POLY1_COMPLEX_CARRIER THEN REWRITE_TAC[RING_POLYNOMIAL_1];
      REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN
      REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0;
                  COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
      SUBGOAL_THEN
       `poly_1 complex_ring:(1->num)->complex =
        ring_1(powser_ring complex_ring (:1))`
      SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
      MP_TAC(ISPEC `\n:num. if n = 0 then Cx(&1) else Cx(&0)`
        POWSER1_COMPLEX_CARRIER) THEN
      SIMP_TAC[RING_MUL_LID] THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; GSYM FUN_EQ_COEFF; COEFF_POLY_1] THEN
      REWRITE_TAC[coeff; COMPLEX_RING_CLAUSES];
      REWRITE_TAC[POLY_EVAL_1; COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `mu:num->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `mu:num->complex`) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `l < d ==> l < SUC d`]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(1->num)->complex`
   (X_CHOOSE_THEN `h:num->complex` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `c = (mu:num->complex) d` THEN
  SUBGOAL_THEN `norm(c:complex) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SMT_TAC[ARITH_RULE `d < SUC d`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. vsum {l | l < SUC d} (\l. (mu:num->complex) l pow i) =
        c pow i + vsum {l | l < d} (\l. mu l pow i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `{l | l < SUC d} = d INSERT {l:num | l < d}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
      SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial complex_ring (P:(1->num)->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(P:(1->num)->complex) IN
                 ring_carrier(poly_ring complex_ring (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial complex_ring (poly_sub complex_ring (poly_1
    complex_ring)
          (poly_mul complex_ring (poly_var complex_ring one)
            (poly_const complex_ring c)))` ASSUME_TAC THENL
   [SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_1; RING_POLYNOMIAL_MUL;
             RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; COMPLEX_RING_CLAUSES;
             IN_UNIV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`poly_mul complex_ring (poly_sub complex_ring (poly_1 complex_ring)
          (poly_mul complex_ring (poly_var complex_ring one)
            (poly_const complex_ring c))) (P:(1->num)->complex)`;
    `\n. vsum(0..n) (\a. (c:complex) pow a * (h:num->complex)(n - a))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC POLY1_COMPLEX_CARRIER THEN ASM_SIMP_TAC[RING_POLYNOMIAL_MUL];
    REWRITE_TAC[NUMSEG_SING; VSUM_SING; SUB_REFL; complex_pow;
                COMPLEX_MUL_LID] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`\i. (c:complex) pow i`;
                   `\i. vsum {l | l < d} (\l. (mu:num->complex) l pow i)`;
                   `\n. (c:complex) pow n`; `h:num->complex`]
      ARTIN_NEWTON_SEQ_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `vsum (1..n) (\i:num. (c:complex) pow n)` THEN CONJ_TAC THENL
       [REWRITE_TAC[VSUM_CONST_NUMSEG; ADD_SUB; COMPLEX_CMUL];
        MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN
        STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN
        AP_TERM_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPEC `n:num`) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `(\m:1->num. (\n. vsum(0..n) (\a. (c:complex) pow a *
                                       (h:num->complex)(n - a))) (m one)) =
      poly_mul complex_ring (\m:1->num. c pow (m one)) (\m. h(m one))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `n:num` THEN
      SIMP_TAC[COEFF_POLY_MUL; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM;
               FINITE_NUMSEG] THEN
      REWRITE_TAC[coeff];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul (powser_ring complex_ring (:1)) P
        (\m:1->num. (h:num->complex)(m one)) =
      ring_1(powser_ring complex_ring (:1))` THEN
    MP_TAC(ISPECL [`powser_ring complex_ring (:1)`; `(poly_sub complex_ring
      (poly_1 complex_ring)
          (poly_mul complex_ring (poly_var complex_ring one)
            (poly_const complex_ring c)))`;
                   `P:(1->num)->complex`; `\m:1->num. (c:complex) pow (m one)`;
                   `\m:1->num. (h:num->complex)(m one)`] RING_MUL_FOUR_SWAP)
                     THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[POLY_IN_POWSER_RING; POLY1_COMPLEX_CARRIER;
                   POWSER1_COMPLEX_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POLY_GEOMETRIC_INVERSE_COMPLEX] THEN
    MP_TAC(MATCH_MP RING_MUL_LID
      (ISPEC `powser_ring complex_ring (:1)` RING_1)) THEN
    REWRITE_TAC[POWSER_RING_CLAUSES];
    X_GEN_TAC `z:complex` THEN
    ASM_SIMP_TAC[POLY_EVAL_MUL; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_MUL; POLY_EVAL_1; POLY_EVAL_VAR;
             POLY_EVAL_CONST; RING_POLYNOMIAL_1; RING_POLYNOMIAL_MUL;
             RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; COMPLEX_RING_CLAUSES;
             IN_UNIV; COMPLEX_RING_SUB] THEN
    REWRITE_TAC[COMPLEX_ENTIRE] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP (COMPLEX_RING
       `Cx(&1) - z * c = Cx(&0) ==> z * c = Cx(&1)`)) THEN
      DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM;
                      REAL_MUL_RID];
      ASM_SMT_TAC[]]]);;

let MODULE_DIMENSION_ONE_ENDOMORPHISM_SCALAR = prove
 (`!(a:R ring) (G:B group) (e:R->B->B) (f:B->B).
        field a /\ module a (G,e) /\ finitely_generated_module a (G,e) /\
        module_dimension a (G,e) = 1 /\
        module_homomorphism a ((G,e),(G,e)) f
        ==> ?c. c IN ring_carrier a /\
                (!x. x IN group_carrier G ==> f x = e c x) /\
                module_trace a (G,e) f = c`,
  let lt_modth (th:thm) =
    MATCH_MP th (ASSUME `module (a:R ring) (G:B group,e:R->B->B)`) in
  let lt_mods () = map lt_modth [MODULE_SMUL; MODULE_SUB_SMUL; MODULE_1_SMUL] in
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
  EXISTS_TAC `c:R` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN module_span (a:R ring) (G:B group,e:R->B->B) {x0:B}`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SIMP_TAC[MODULE_SPAN_SING; ASSUME `module a (G:B group,e:R->B->B)`;
           ASSUME `(x0:B) IN group_carrier (G:B group)`; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:R` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`d:R`; `x0:B`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [module_homomorphism]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL
    (ASSUME `module (a:R ring) (G:B group,e:R->B->B)`))] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_MUL_SYM]);;

let DS_INVARIANTS_TRACE_DIM_ONE_POW = prove
 (`!(G:K group) (H:K group) (r:K->complex^2^2) (s:K).
     group_homomorphism (G,general_linear_group complex_ring) r /\
     group_homomorphism (H,general_linear_group complex_ring) r /\
     s IN group_carrier G /\
     ds_invariants_dim complex_ring H r = 1 /\
     (!i x. x IN ds_invariants complex_ring H r
            ==> matrix_action complex_ring r (group_pow G s i) x IN
                ds_invariants complex_ring H r)
     ==> ?c. !i. ds_invariants_trace complex_ring H r (group_pow G s i) =
                 c pow i`,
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
  SUBGOAL_THEN
   `!i. module_homomorphism complex_ring ((subgroup_generated (FST(free_module
     complex_ring {i | i < dimindex(:2)})) (ds_invariants complex_ring (H:K
     group) (r:K->complex^2^2)),SND(free_module complex_ring {i | i <
     dimindex(:2)})),(subgroup_generated (FST(free_module complex_ring {i | i
     < dimindex(:2)})) (ds_invariants complex_ring (H:K group)
     (r:K->complex^2^2)),SND(free_module complex_ring {i | i < dimindex(:2)})))
          (matrix_action complex_ring (r:K->complex^2^2) (group_pow G s i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`;
    `subgroup_generated (FST(free_module complex_ring {i | i < dimindex(:2)}))
      (ds_invariants complex_ring (H:K group) (r:K->complex^2^2))`;
      `SND(free_module complex_ring {i | i < dimindex(:2)})`;
    `matrix_action complex_ring (r:K->complex^2^2) (group_pow G s 1)`]
    MODULE_DIMENSION_ONE_ENDOMORPHISM_SCALAR) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:complex` THEN
  SUBGOAL_THEN `ds_invariants complex_ring (H:K group) (r:K->complex^2^2) SUBSET
                group_carrier(FST(free_module complex_ring {i | i <
                  dimindex(:2)}))` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; ds_invariants; group_invariants; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `G:K group`; `r:K->complex^2^2`]
    GROUP_MODULE_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[group_module; group_action] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN ds_invariants complex_ring (H:K group)
    (r:K->complex^2^2)
                    ==> matrix_action complex_ring r s y = SND(free_module
                      complex_ring {i | i < dimindex(:2)}) c y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:num->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_pow G (s:K) 1 = s` (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[GROUP_POW_1]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `FST(free_module complex_ring {i | i <
    dimindex(:2)})`; `SND(free_module complex_ring {i | i < dimindex(:2)})`]
    MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `FST(free_module complex_ring {i | i <
    dimindex(:2)})`; `SND(free_module complex_ring {i | i < dimindex(:2)})`]
    MODULE_1_SMUL) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!i x. x IN ds_invariants complex_ring (H:K group) (r:K->complex^2^2)
          ==> matrix_action complex_ring r (group_pow G s i) x =
              SND(free_module complex_ring {i | i < dimindex(:2)}) (c pow i) x`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:num->complex) IN group_carrier(FST(free_module
        complex_ring {i | i < dimindex(:2)}))` ASSUME_TAC
      THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_pow; complex_pow] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:num->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:num->complex) IN group_carrier(FST(free_module
        complex_ring {i | i < dimindex(:2)}))` ASSUME_TAC
      THENL [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `SND(free_module complex_ring {i | i < dimindex(:2)})
        ((c:complex) pow i) (x:num->complex) IN ds_invariants complex_ring
        (H:K group) (r:K->complex^2^2)`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_pow; complex_pow] THEN ASM_SIMP_TAC[GROUP_POW]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `module_trace complex_ring (subgroup_generated (FST(free_module
    complex_ring {i | i < dimindex(:2)})) (ds_invariants complex_ring (H:K
    group) (r:K->complex^2^2)),SND(free_module complex_ring {i | i <
    dimindex(:2)}))
                (\x. SND (subgroup_generated (FST(free_module complex_ring {i
                  | i < dimindex(:2)})) (ds_invariants complex_ring (H:K
                  group) (r:K->complex^2^2)),SND(free_module complex_ring {i |
                  i < dimindex(:2)})) ((c:complex) pow i) ((\x. x) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN ASM_SIMP_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_module complex_ring (subgroup_generated
    (FST(free_module complex_ring {i | i < dimindex(:2)})) (ds_invariants
    complex_ring (H:K group) (r:K->complex^2^2)),SND(free_module complex_ring
    {i | i < dimindex(:2)}))` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[FST; SND] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `subgroup_generated (FST(free_module
    complex_ring {i | i < dimindex(:2)})) (ds_invariants complex_ring (H:K
    group) (r:K->complex^2^2))`;
                 `SND(free_module complex_ring {i | i < dimindex(:2)})`]
                   FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->complex)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`complex_ring`; `(subgroup_generated (FST(free_module
    complex_ring {i | i < dimindex(:2)})) (ds_invariants complex_ring (H:K
    group) (r:K->complex^2^2)),
                 SND(free_module complex_ring {i | i < dimindex(:2)}))`;
                   `\x:num->complex. x`;
                 `(c:complex) pow i`; `b:(num->complex)->bool`]
    MODULE_TRACE_SMUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `(subgroup_generated (FST(free_module
    complex_ring {i | i < dimindex(:2)})) (ds_invariants complex_ring (H:K
    group) (r:K->complex^2^2)),
                 SND(free_module complex_ring {i | i < dimindex(:2)}))`;
                   `b:(num->complex)->bool`]
    MODULE_TRACE_ID) THEN
  MP_TAC(ISPECL [`complex_ring`; `subgroup_generated (FST(free_module
    complex_ring {i | i < dimindex(:2)})) (ds_invariants complex_ring (H:K
    group) (r:K->complex^2^2))`;
                 `SND(free_module complex_ring {i | i < dimindex(:2)})`;
                   `b:(num->complex)->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; MODULE_HOMOMORPHISM_ID;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_OF_NUM_1; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID]);;

let MAT2_COMPLEX_POW_TRACE_UNIT_ROOTS = prove
 (`!(m:complex^2^2) n.
     m IN group_carrier(general_linear_group complex_ring) /\ ~(n = 0) /\
     group_pow (general_linear_group complex_ring) m n =
     group_id(general_linear_group complex_ring)
     ==> ?mu1 mu2. norm mu1 = &1 /\ norm mu2 = &1 /\
                   !i. ring_matrix_trace complex_ring
                        (group_pow (general_linear_group complex_ring) m i) =
                       mu1 pow i + mu2 pow i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:complex^2^2. ring_matrix complex_ring x` ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace complex_ring (ring_matrix_1 complex_ring:complex^2^2) =
    Cx(&2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_1_COMPONENT; DIMINDEX_2;
                 ARITH; COMPLEX_RING_CLAUSES] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?mu1 mu2. ring_matrix_trace complex_ring (m:complex^2^2) = mu1 + mu2 /\
              ring_matrix_det complex_ring m = mu1 * mu2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY ABBREV_TAC
     [`t = ring_matrix_trace complex_ring (m:complex^2^2)`;
      `d = ring_matrix_det complex_ring (m:complex^2^2)`] THEN
    MAP_EVERY EXISTS_TAC
     [`(t + csqrt(t pow 2 - Cx(&4) * d)) / Cx(&2)`;
      `(t - csqrt(t pow 2 - Cx(&4) * d)) / Cx(&2)`] THEN
    MP_TAC(SPEC `t pow 2 - Cx(&4) * d` CSQRT) THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_matrix_trace complex_ring
         (group_pow (general_linear_group complex_ring) (m:complex^2^2) i) =
        mu1 pow i + mu2 pow i /\
        ring_matrix_trace complex_ring
         (group_pow (general_linear_group complex_ring) m (SUC i)) =
        mu1 pow (SUC i) + mu2 pow (SUC i)`
  (LABEL_TAC "tr") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[GSYM ONE] THEN ASM_SIMP_TAC[GROUP_POW_1] THEN
      REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; complex_pow;
                  COMPLEX_POW_1] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[group_pow; GENERAL_LINEAR_GROUP]) THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_CAYLEY_HAMILTON_2] THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB; complex_pow] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (general_linear_group complex_ring) (m:complex^2^2) (n * 2) =
    group_id(general_linear_group complex_ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(mu1:complex) pow n + mu2 pow n = Cx(&2) /\
    (mu1 pow n) pow 2 + (mu2 pow n) pow 2 = Cx(&2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_POW] THEN
    USE_THEN "tr" (fun th ->
      REWRITE_TAC[GSYM(CONJUNCT1(SPEC `n:num` th));
                  GSYM(CONJUNCT1(SPEC `n * 2` th))]) THEN
    UNDISCH_TAC
     `group_pow (general_linear_group complex_ring) (m:complex^2^2) n =
      group_id(general_linear_group complex_ring)` THEN
    UNDISCH_TAC
     `group_pow (general_linear_group complex_ring) (m:complex^2^2) (n * 2) =
      group_id(general_linear_group complex_ring)` THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    UNDISCH_TAC
     `ring_matrix_trace complex_ring (ring_matrix_1 complex_ring:complex^2^2) =
      Cx(&2)` THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`mu1:complex`; `mu2:complex`] THEN
  USE_THEN "tr" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(mu1:complex) pow n = Cx(&1) /\ (mu2:complex) pow n = Cx(&1)`
  MP_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o AP_TERM `norm:complex->real`)) THEN
  REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ASM_MESON_TAC[REAL_POW_EQ_1_IMP; REAL_ABS_NORM]);;

let DS_INVARIANTS_DIM_LE_2 = prove
 (`!(H:K group) (r:K->complex^2^2).
     group_homomorphism (H,general_linear_group complex_ring) r
     ==> ds_invariants_dim complex_ring H r <= 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ds_invariants_dim] THEN
  MP_TAC(ISPECL [`complex_ring`; `H:K group`; `r:K->complex^2^2`]
    DS_INVARIANTS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `free_module complex_ring {i | i <
    dimindex(:2)}`; `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`]
    FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_NUMSEG_LT; FIELD_COMPLEX_RING] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `free_module complex_ring {i | i <
    dimindex(:2)}`; `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`]
    SUBMODULE_GENERATED_OF_SUBMODULE) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (FST(free_module complex_ring
    {i | i < dimindex(:2)}))
      (ds_invariants complex_ring (H:K group) (r:K->complex^2^2))) =
        ds_invariants complex_ring (H:K group) (r:K->complex^2^2)` ASSUME_TAC
        THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`complex_ring`; `FST(free_module complex_ring {i | i <
      dimindex(:2)})`; `SND(free_module complex_ring {i | i < dimindex(:2)})`;
      `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `free_module complex_ring {i | i <
    dimindex(:2)}`; `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`]
    MODULE_SUBMODULE_GENERATED) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  MP_TAC(ISPECL [`complex_ring`; `free_module complex_ring {i | i <
    dimindex(:2)}`; `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`]
    SUBMODULE_GENERATED_OF_SUBMODULE) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `subgroup_generated (FST(free_module
    complex_ring {i | i < dimindex(:2)}))
      (ds_invariants complex_ring (H:K group) (r:K->complex^2^2))`;
        `SND(free_module complex_ring {i | i < dimindex(:2)})`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->complex)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`complex_ring`; `subgroup_generated (FST(free_module
    complex_ring {i | i < dimindex(:2)}))
      (ds_invariants complex_ring (H:K group) (r:K->complex^2^2))`;
        `SND(free_module complex_ring {i | i < dimindex(:2)})`;
        `b:(num->complex)->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(b:(num->complex)->bool) SUBSET ds_invariants complex_ring
    (H:K group) (r:K->complex^2^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_BASIS_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `FST(free_module complex_ring {i | i <
    dimindex(:2)})`; `SND(free_module complex_ring {i | i < dimindex(:2)})`;
    `b:(num->complex)->bool`]
    MODULE_INDEPENDENT_CARD_LE_DIMENSION) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE; FIELD_COMPLEX_RING] THEN
  SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT;
           MODULE_DIMENSION_FREE_MODULE; FIELD_COMPLEX_RING;
           CARD_NUMSEG_LT] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[DIMINDEX_2]] THEN
  MP_TAC(ISPECL [`complex_ring`; `FST(free_module complex_ring {i | i <
    dimindex(:2)})`; `SND(free_module complex_ring {i | i < dimindex(:2)})`;
    `ds_invariants complex_ring (H:K group) (r:K->complex^2^2)`;
                 `b:(num->complex)->bool`]
    MODULE_INDEPENDENT_SUBGROUP_GENERATED) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_MESON_TAC[module_basis]);;

let FINITE_IMAGE_GROUP_POW_ID = prove
 (`!(G:K group) (r:K->complex^2^2) (s:K).
     group_homomorphism (G,general_linear_group complex_ring) r /\
     FINITE(IMAGE r (group_carrier G)) /\ s IN group_carrier G
     ==> ?n. ~(n = 0) /\
             group_pow (general_linear_group complex_ring) (r s) n =
             group_id(general_linear_group complex_ring)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. group_pow G (s:K) n IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?i j. i < j /\ (r:K->complex^2^2)(group_pow G s i) = r(group_pow G s j)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\i. (r:K->complex^2^2)(group_pow G s i)`; `(:num)`]
      INFINITE_IMAGE) THEN
    REWRITE_TAC[num_INFINITE; IN_UNIV; NOT_IMP] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
      MATCH_MP_TAC(ARITH_RULE `~(x < y) /\ ~(y < x) ==> x:num = y`) THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[INFINITE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (r:K->complex^2^2) (group_carrier G)` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
      X_GEN_TAC `i:num` THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `j - i:num` THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`;
                 `general_linear_group complex_ring:(complex^2^2)group`;
                 `r:K->complex^2^2`] GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `group_pow G (s:K) j =
    group_mul G (group_pow G s i) (group_pow G s (j - i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_RID_UNIQUE THEN
  EXISTS_TAC `(r:K->complex^2^2)(group_pow G s i)` THEN
  REPEAT CONJ_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]; ASM_MESON_TAC[]]);;

let DS_INVARIANTS_TRACE_POW_UNIT_ROOTS = prove
 (`!(G:K group) (H:K group) (r:K->complex^2^2) (s:K).
     group_homomorphism (G,general_linear_group complex_ring) r /\
     group_homomorphism (H,general_linear_group complex_ring) r /\
     FINITE(IMAGE r (group_carrier G)) /\ s IN group_carrier G /\
     (!i x. x IN ds_invariants complex_ring H r
            ==> matrix_action complex_ring r (group_pow G s i) x IN
                ds_invariants complex_ring H r)
     ==> ?(d:num) mu. (!l. l < d ==> norm(mu l:complex) = &1) /\
                !i. ds_invariants_trace complex_ring H r (group_pow G s i) =
                    vsum {l | l < d} (\l. mu l pow i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `r:K->complex^2^2`; `s:K`]
    FINITE_IMAGE_GROUP_POW_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. (r:K->complex^2^2)(group_pow G s i) =
        group_pow (general_linear_group complex_ring) (r s) i`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`;
                   `general_linear_group complex_ring:(complex^2^2)group`;
                   `r:K->complex^2^2`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:K group`; `r:K->complex^2^2`] DS_INVARIANTS_DIM_LE_2) THEN
  ASM_REWRITE_TAC[ARITH_RULE `(d:num) <= 2 <=> d = 0 \/ d = 1 \/ d = 2`] THEN
  STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`0:num`; `\l:num. Cx(&0)`] THEN
    ASM_SIMP_TAC[DS_INVARIANTS_TRACE_DIM_ZERO; FIELD_COMPLEX_RING; LT;
                 EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_RING_CLAUSES;
                 COMPLEX_VEC_0];
    MP_TAC(ISPECL [`G:K group`; `H:K group`; `r:K->complex^2^2`; `s:K`]
      DS_INVARIANTS_TRACE_DIM_ONE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    MAP_EVERY EXISTS_TAC [`1:num`; `\l:num. (c:complex)`] THEN
    REWRITE_TAC[ARITH_RULE `(l:num) < 1 <=> l = 0`; SING_GSPEC; VSUM_SING] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:complex) pow n = Cx(&1)` MP_TAC THENL
     [SUBGOAL_THEN
       `matrix_action complex_ring (r:K->complex^2^2) (group_pow G s n) =
        matrix_action complex_ring r (group_pow G s 0)`
      ASSUME_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[group_pow];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(SPEC `n:num` th)] THEN
                              ASSUME_TAC th) THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ds_invariants_trace complex_ring H (r:K->complex^2^2)
                    (group_pow G s 0)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ds_invariants_trace] THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[complex_pow]];
      DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
      REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      ASM_MESON_TAC[REAL_POW_EQ_1_IMP; REAL_ABS_NORM]];
    SUBGOAL_THEN
     `!h. h IN group_carrier H
          ==> (r:K->complex^2^2) h =
              group_id(general_linear_group complex_ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC DS_INVARIANTS_DIM_FULL THEN EXISTS_TAC `H:K group` THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING; DIMINDEX_2];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(r:K->complex^2^2) s`; `n:num`]
      MAT2_COMPLEX_POW_TRACE_UNIT_ROOTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> free_in `G:K group` (concl th))) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu1:complex`
      (X_CHOOSE_THEN `mu2:complex` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`2:num`; `\l:num. if l = 0 then mu1 else mu2:complex`] THEN
    CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
                    ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN `{l:num | l < 2} = {0,1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[SET_RULE `{a:num,b} = b INSERT {a}`] THEN
    SIMP_TAC[VSUM_SING; VSUM_CLAUSES; FINITE_SING; IN_SING; ARITH_EQ] THEN
    MP_TAC(ISPECL [`complex_ring`; `G:K group`; `H:K group`;
                   `r:K->complex^2^2`; `group_pow G (s:K) i`]
      DS_INVARIANTS_TRACE_TRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ; REAL_OF_NUM_EQ;
                      ARITH_EQ] THEN
      ASM_MESON_TAC[GROUP_POW];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[COMPLEX_ADD_SYM]]]);;

let INERTIA_GROUP_NORMAL_IN_DECOMPOSITION_GROUP = prove
 (`!(l:B ring) v m.
        ring_char l = 0 /\
        algebraic_extension(subfield_generated l {},l) I /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m
        ==> group_carrier
             (inertia_group(subfield_generated l {},l) I
               (subring_generated l v) m) normal_subgroup_of
            decomposition_group(subfield_generated l {},l) I
              (m INTER ring_carrier(ring_of_integers l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC INERTIA_GROUP_NORMAL_SUBGROUP THEN
  REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS] THEN
  MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
  MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
  EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]);;

let FROBENIUS_POW_INERTIA_TRACE_UNIT_ROOTS =
  prove
   (`!(k:A ring) (r:(A->A)->complex^2^2) p v m s.
       qbar_setting k /\
       group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group complex_ring) r /\
       FINITE(IMAGE r (group_carrier
                        (galois_group(subfield_generated k {},k) I))) /\
       prime p /\ valuation_lies_over k (v,m) p /\
       is_frobenius_at (subfield_generated k {},k) I (v,m) p s
       ==> ?(d:num) mu. (!l. l < d ==> norm(mu l:complex) = &1) /\
                  !i. ds_invariants_trace complex_ring
                       (inertia_group (subfield_generated k {},k) I
                          (subring_generated k v) m) r
                       (group_pow
                         (galois_group(subfield_generated k {},k) I)
                         s i) =
                      vsum {l | l < d} (\l. mu l pow i)`,

    REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over])
        THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `s:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(s:A->A) IN group_carrier
          (decomposition_group(subfield_generated k {},k) I
             (m INTER ring_carrier(ring_of_integers k)))` THEN
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      INERTIA_GROUP_NORMAL_IN_DECOMPOSITION_GROUP) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_carrier(inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) subgroup_of
      galois_group(subfield_generated k {},k) (I:A->A)`
    ASSUME_TAC THENL
     [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `inertia_group (subfield_generated k {},k) I
        (subring_generated k v) m =
      subgroup_generated (galois_group(subfield_generated k {},k) I)
        (group_carrier(inertia_group (subfield_generated k {},k)
                        (I:A->A) (subring_generated k v) m))`
    SUBST1_TAC THENL
     [REWRITE_TAC[inertia_group; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC DS_INVARIANTS_TRACE_POW_UNIT_ROOTS THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
    X_GEN_TAC `i:num` THEN X_GEN_TAC `x:num->complex` THEN
    REWRITE_TAC[ds_invariants] THEN
    SUBGOAL_THEN
     `!H:(A->A) group.
        group_carrier
         (inertia_group (subfield_generated k {},k) I
            (subring_generated k v) m) subgroup_of H
        ==> group_invariants
              (subgroup_generated H
                (group_carrier(inertia_group (subfield_generated k {},k)
                    I (subring_generated k v) m)))
              (free_module complex_ring {i | i < dimindex(:2)})
              (matrix_action complex_ring (r:(A->A)->complex^2^2)) =
            group_invariants
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) m)
              (free_module complex_ring {i | i < dimindex(:2)})
              (matrix_action complex_ring r)`
    ASSUME_TAC THENL
     [SIMP_TAC[group_invariants; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `group_carrier(inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) subgroup_of
      galois_group(subfield_generated k {},k) (I:A->A)`)]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `decomposition_group(subfield_generated k {},k) (I:A->A)
        (m INTER ring_carrier(ring_of_integers k))`) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_INVARIANTS_NORMAL THEN EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_MATRIX_ACTION THEN
      REWRITE_TAC[decomposition_group] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `group_pow (galois_group(subfield_generated k {},k) (I:A->A))
          s i =
        group_pow (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k))) s i`
      SUBST1_TAC THENL
       [REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED];
        MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The Euler factor at p of a finite-image representation: a polynomial      *)
(* whose roots have absolute value 1, inverse to the power series of the     *)
(* coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let ARTIN_EULER_FACTOR_UNIT_ROOTS = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (p:num).
    qbar_setting k /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) r /\
    FINITE(IMAGE r (group_carrier
                     (galois_group(subfield_generated k {},k) I))) /\
    prime p
    ==> ?P. P IN ring_carrier(poly_ring complex_ring (:1)) /\
            ring_mul (powser_ring complex_ring (:1)) P
              (\m:1->num. artin_coeff k r (p EXP m one)) =
            ring_1(powser_ring complex_ring (:1)) /\
            (!z. poly_eval complex_ring P z = Cx(&0) ==> norm z = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`]
    ARTIN_COEFF_PRIME_POW_SUC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `vm0 = @(vm:(A->bool)#(A->bool)).
            ?s. valuation_lies_over k vm p /\
                is_frobenius_at (subfield_generated k {},k) I
                  vm p s` THEN
  ABBREV_TAC
   `s0 = @s. is_frobenius_at (subfield_generated k {},k) I
               (vm0:(A->bool)#(A->bool)) p s` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?s. valuation_lies_over k (vm0:(A->bool)#(A->bool)) p /\
        is_frobenius_at (subfield_generated k {},k) I vm0 p s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "vm0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated k {},k) I
     (vm0:(A->bool)#(A->bool)) p
      (s0:A->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`;
                 `FST (vm0:(A->bool)#(A->bool))`; `SND
                   (vm0:(A->bool)#(A->bool))`; `s0:A->A`]
    FROBENIUS_POW_INERTIA_TRACE_UNIT_ROOTS) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num`
    (X_CHOOSE_THEN `mu:num->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`d:num`; `mu:num->complex`]
    NEWTON_POWER_SUMS_POLY_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(1->num)->complex`
    (X_CHOOSE_THEN `h:num->complex` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `P:(1->num)->complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `artin_coeff_prime_pow k (r:(A->A)->complex^2^2) p = h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARTIN_NEWTON_SEQ_UNIQUE THEN
    EXISTS_TAC
     `\i. ds_invariants_trace complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k (FST (vm0:(A->bool)#(A->bool)))) (SND
                (vm0:(A->bool)#(A->bool))))
           (r:(A->A)->complex^2^2) (group_pow (galois_group(subfield_generated
             k {},k) I) s0 i)` THEN
    ASM_REWRITE_TAC[ARTIN_COEFF_PRIME_POW_0] THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_MUL_LZERO;
                  COMPLEX_VEC_0];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\m:1->num. artin_coeff k (r:(A->A)->complex^2^2) (p EXP m one)) =
    (\m. h(m one))`
  (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
  ASM_CASES_TAC `(m:1->num) one = 0` THEN
  ASM_REWRITE_TAC[EXP; ARTIN_COEFF_1] THEN
  ASM_SIMP_TAC[ARTIN_COEFF_PRIME_POW]);;

let RESIDUAL_GL2_F3_KERNEL_FIELD = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2).
        qbar_setting k /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3))
        ==> ?(s:A->bool) (e:(A->A)->int^2^2).
              s IN finite_galois_subfields
                     (subfield_generated k {},k) I /\
              group_isomorphism
                (galois_group(subfield_generated k {},
                              subfield_generated k s) I,
                 general_linear_group(integer_mod_ring 3)) e /\
              !g. g IN group_carrier
                         (galois_group(subfield_generated k {},k) I)
                  ==> rho g = e(\x. if x IN s then g x else x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LT_TOWER) THEN
  DISCH_THEN(X_CHOOSE_THEN `L:A ring`
   (X_CHOOSE_THEN `e:(A->A)->int^2^2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[qbar_setting; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `L:A ring`]
    IN_FINITE_GALOIS_SUBFIELDS_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `s = ring_carrier(L:A ring)` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PRIME_SUBFIELD_SUBFIELD_GENERATED]) THEN
  MAP_EVERY EXISTS_TAC [`s:A->bool`; `e:(A->A)->int^2^2`] THEN
  ASM_REWRITE_TAC[]);;

let GROUP_ISOMORPHISM_INDUCED_CLASS_FUNCTION = prove
 (`!(G:B group) (K:C group) (e:B->C) (Z:C->bool) (c:C->complex) (g:B).
        group_isomorphism(G,K) e /\ FINITE(group_carrier K) /\
        Z SUBSET group_carrier K /\ g IN group_carrier G
        ==> inv(Cx(&(CARD {x | x IN group_carrier G /\ e x IN Z}))) *
            vsum (group_carrier G)
             (\x. if group_mul G (group_inv G x) (group_mul G g x) IN
                     {x | x IN group_carrier G /\ e x IN Z}
                  then c(e(group_mul G (group_inv G x) (group_mul G g x)))
                  else Cx(&0)) =
            induced_class_function K Z c (e g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:B group))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`e:B->C`; `group_carrier(G:B group)`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {x | x IN group_carrier G /\ (e:B->C) x IN Z} = CARD(Z:C->bool)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `CARD(IMAGE (e:B->C) {x | x IN group_carrier G /\ e x IN Z})`
    THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN UNDISCH_TAC
       `!x y. x IN group_carrier G /\ y IN group_carrier G /\
              (e:B->C) x = e y ==> x = y` THEN
      MESON_TAC[];
      AP_TERM_TAC THEN MAP_EVERY UNDISCH_TAC
       [`IMAGE (e:B->C) (group_carrier G) = group_carrier K`;
        `(Z:C->bool) SUBSET group_carrier K`] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[induced_class_function; CX_INV] THEN AP_TERM_TAC THEN
  SUBST1_TAC(SYM(ASSUME
   `IMAGE (e:B->C) (group_carrier G) = group_carrier K`)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(e:B->C) x IN group_carrier K` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`IMAGE (e:B->C) (group_carrier G) SUBSET group_carrier K`;
      `(x:B) IN group_carrier G`] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_conjugation K (group_inv K ((e:B->C) x)) (e g) =
    e(group_mul G (group_inv G x) (group_mul G g x))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_conjugation; GROUP_MUL; GROUP_INV; GROUP_INV_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; GROUP_MUL; GROUP_INV]);;

let ZSQRTD_NEG_TWO_INVOLUTION_RED_ONE = prove
 (`!d:int#int.
        ring_mul (zsqrtd_ring(--(&2))) d d = ring_1 (zsqrtd_ring(--(&2))) /\
        lt_red d = &1
        ==> d = ring_1 (zsqrtd_ring(--(&2)))`,
  REWRITE_TAC[FORALL_PAIR_THM; ZSQRTD_RING; lt_red; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `b:int = &0` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `(a:int) * b = &0` MP_TAC THENL
     [ASM_INT_ARITH_TAC; REWRITE_TAC[INT_ENTIRE]] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `b:int` INT_LE_SQUARE) THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((a:int) - &1) * (a + &1) = &0` MP_TAC THENL
   [SUBGOAL_THEN `(a:int) * a = &1` MP_TAC THENL
     [ASM_INT_ARITH_TAC; CONV_TAC INT_RING];
    REWRITE_TAC[INT_ENTIRE; INT_ARITH `(a:int) - &1 = &0 <=> a = &1`;
                INT_ARITH `(a:int) + &1 = &0 <=> a = -- &1`]] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN REWRITE_TAC[] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let GL2_F3_CARD = prove
 (`CARD(group_carrier(general_linear_group(integer_mod_ring 3)):int^2^2->bool)
   = 48`,
  REWRITE_TAC[GL2_F3_CARRIER_EXPLICIT] THEN
  CONV_TAC(LAND_CONV(GL2_F3_INSERT_CLAUSES_CONV CARD_CLAUSES)) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let GROUP_ISOMORPHISM_PREIMAGE_CHARACTER = prove
 (`!(G:B group) (K:C group) (e:B->C) (Z:C->bool) (c:C->complex).
        group_isomorphism(G,K) e /\ Z subgroup_of K /\
        group_homomorphism(subgroup_generated K Z,unit_group complex_ring) c /\
        ~(!x. x IN Z ==> c x = Cx(&1))
        ==> {x | x IN group_carrier G /\ e x IN Z} subgroup_of G /\
            group_homomorphism
             (subgroup_generated G {x | x IN group_carrier G /\ e x IN Z},
              unit_group complex_ring) (\x. c(e x)) /\
            ~(!x. x IN {x | x IN group_carrier G /\ e x IN Z}
                  ==> c(e x) = Cx(&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN group_carrier G /\ (e:B->C) x IN Z} subgroup_of G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `K:C group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\x. (c:C->complex)((e:B->C) x)) = c o e` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subgroup_generated K (Z:C->bool)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    SET_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `~(!x. x IN Z ==> (c:C->complex) x = Cx(&1))` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN(LABEL_TAC "N") THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:C) IN IMAGE (e:B->C) (group_carrier G)` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`(y:C) IN Z`; `(Z:C->bool) subgroup_of K`] THEN
      REWRITE_TAC[subgroup_of] THEN SET_TAC[];
      REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    USE_THEN "N" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GL2_F3_LIFT_INVOLUTION_DET = prove
 (`!(psi:int^2^2->(int#int)^2^2) x.
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi g) = g) /\
        x IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
        group_mul (general_linear_group(integer_mod_ring 3)) x x =
        group_id (general_linear_group(integer_mod_ring 3)) /\
        ring_matrix_det (integer_mod_ring 3) x = &1
        ==> ring_matrix_det (zsqrtd_ring(--(&2))) (psi x) =
            ring_1 (zsqrtd_ring(--(&2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  MATCH_MP_TAC ZSQRTD_NEG_TWO_INVOLUTION_RED_ONE THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `group_mul (general_linear_group(zsqrtd_ring(--(&2))))
        ((psi:int^2^2->(int#int)^2^2) x) (psi x) =
      group_id (general_linear_group(zsqrtd_ring(--(&2))))`
    MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_DET_MUL; RING_MATRIX_ZSQRTD_RING;
                 RING_MATRIX_DET_1];
    REWRITE_TAC[GSYM LT_RED_DET] THEN ASM_SIMP_TAC[]]);;

let GL2_F3_DET_PLUS_MINUS_ONE = prove
 (`ring_matrix_det (integer_mod_ring 3)
     (ring_matrix_1 (integer_mod_ring 3):int^2^2) = &1 /\
   ring_matrix_det (integer_mod_ring 3) (ring_mat2 (&2) (&0) (&0) (&2)) = &1`,
  REWRITE_TAC[RING_MATRIX_DET_1] THEN
  MP_TAC(ISPECL [`integer_mod_ring 3`; `&2:int`; `&0:int`; `&0:int`; `&2:int`]
    RING_MATRIX_DET_MAT2) THEN
  ANTS_TAC THENL
   [SIMP_TAC[INTEGER_MOD_RING; ARITH; IN_ELIM_THM] THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[ring_sub; INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* (A1 data) for the residual GL2(F3) representation: the kernel field F, a  *)
(* faithful rF on Gal(F/Q), subgroups H 0, H 1 and characters with trace =   *)
(* Ind chi 0 - Ind chi 1.                                                    *)
(* ------------------------------------------------------------------------- *)

let DS_INVARIANTS_DIM_CONJUGATE = prove
 (`!(a:R ring) (G:K group) (H:K group) (H':K group) (r:K->R^N^N) (f:K).
     group_homomorphism (G,general_linear_group a) r /\
     group_homomorphism (H,general_linear_group a) r /\
     group_carrier H SUBSET group_carrier G /\
     f IN group_carrier G /\
     group_carrier H' =
     IMAGE (\g. group_mul G f (group_mul G g (group_inv G f)))
           (group_carrier H)
     ==> ds_invariants_dim a H' r = ds_invariants_dim a H r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `H:K group`; `r:K->R^N^N`]
    GROUP_MODULE_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM ds_invariants] o
             MATCH_MP SUBMODULE_GROUP_INVARIANTS) THEN
  MP_TAC(ISPECL [`a:R ring`; `G:K group`; `r:K->R^N^N`]
    GROUP_MODULE_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[group_module; group_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
     ASSUME_TAC)) THEN
  DISCH_THEN(fun law ->
    SUBGOAL_THEN
     `!y. y IN group_carrier(FST(free_module (a:R ring)
                                   {i | i < dimindex(:N)}))
          ==> matrix_action a (r:K->R^N^N) (group_inv G f)
                (matrix_action a r f y) = y /\
              matrix_action a r f
                (matrix_action a r (group_inv G f) y) = y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SMT_TAC[law; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g y. g IN group_carrier G /\
            y IN group_carrier(FST(free_module (a:R ring)
                                     {i | i < dimindex(:N)}))
            ==> matrix_action a (r:K->R^N^N)
                  (group_mul G f (group_mul G g (group_inv G f)))
                  (matrix_action a r f y) =
                matrix_action a r f (matrix_action a r g y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[law; GROUP_MUL; GROUP_INV];
      ALL_TAC]) THEN
  REWRITE_TAC[ds_invariants_dim] THEN
  SUBGOAL_THEN
   `ds_invariants (a:R ring) (H':K group) (r:K->R^N^N) =
    IMAGE (matrix_action a r f) (ds_invariants a H r)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ds_invariants; group_invariants; EXTENSION;
                    IN_ELIM_THM] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:num->R` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `matrix_action (a:R ring) (r:K->R^N^N) (group_inv G f) x` THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPECL
       [`g:K`; `matrix_action (a:R ring) (r:K->R^N^N) (group_inv G f) x`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `matrix_action (a:R ring) (r:K->R^N^N) f
                     (matrix_action a r (group_inv G f) x) = x`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MP_TAC o AP_TERM
       `matrix_action (a:R ring) (r:K->R^N^N) (group_inv G f)`) THEN
      SUBGOAL_THEN
       `matrix_action (a:R ring) (r:K->R^N^N) g
          (matrix_action a r (group_inv G f) x) IN
        group_carrier(FST(free_module a {i | i < dimindex(:N)}))`
      ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_DIMENSION_INJECTIVE_IMAGE THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
   `matrix_action (a:R ring) (r:K->R^N^N) (group_inv G f)`) THEN
  ASM_SIMP_TAC[]);;

let DS_INVARIANTS_DIM_INERTIA_LIES_OVER = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^N^N) p v m v' m'.
     ring_char k = 0 /\
     galois_extension(subfield_generated k {},k) I /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group a) r /\
     prime p /\
     valuation_lies_over k (v,m) p /\ valuation_lies_over k (v',m') p
     ==> ds_invariants_dim a
           (inertia_group(subfield_generated k {},k) I
              (subring_generated k v') m') r =
         ds_invariants_dim a
           (inertia_group(subfield_generated k {},k) I
              (subring_generated k v) m) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`; `f:A->A`]
    INERTIA_GROUP_VALUATION_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC DS_INVARIANTS_DIM_CONJUGATE THEN
  MAP_EVERY EXISTS_TAC
   [`galois_group(subfield_generated k {},k) (I:A->A)`;
    `f:A->A`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[GALOIS_GROUP]]);;

let POLY_DEG_ONE_SUB_VAR_CONST_COMPLEX = prove
 (`!c:complex.
     ~(c = Cx(&0))
     ==> poly_deg complex_ring
          (poly_sub complex_ring (poly_1 complex_ring)
            (poly_mul complex_ring (poly_var complex_ring one)
              (poly_const complex_ring c)):(1->num)->complex) = 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 complex_ring = ring_0 complex_ring)` ASSUME_TAC
  THENL [REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ] THEN REAL_ARITH_TAC;
         ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_var complex_ring one = poly_0 complex_ring:(1->num)->complex)`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM
     `poly_deg complex_ring:((1->num)->complex)->num`) THEN
    ASM_REWRITE_TAC[POLY_DEG_VAR; POLY_DEG_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_const complex_ring c = poly_0 complex_ring:(1->num)->complex)`
  ASSUME_TAC THENL
   [REWRITE_TAC[poly_0; poly_const; FUN_EQ_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `monomial_1:1->num`) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `poly_var complex_ring one:(1->num)->complex`;
                 `poly_const complex_ring c:(1->num)->complex`] POLY_DEG_MUL)
                   THEN
  ASM_REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING; RING_POLYNOMIAL_VAR;
                  RING_POLYNOMIAL_CONST; POLY_DEG_VAR; POLY_DEG_CONST;
                  COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `poly_1 complex_ring:(1->num)->complex`;
                 `poly_mul complex_ring (poly_var complex_ring one)
                   (poly_const complex_ring c):(1->num)->complex`]
    POLY_DEG_SUB) THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_1; RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_CONST; POLY_DEG_1; COMPLEX_RING_CLAUSES;
               IN_UNIV] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let DS_INVARIANTS_TRACE_POW_UNIT_ROOTS_DIM = prove
 (`!(G:K group) (H:K group) (r:K->complex^2^2) (s:K).
     group_homomorphism (G,general_linear_group complex_ring) r /\
     group_homomorphism (H,general_linear_group complex_ring) r /\
     FINITE(IMAGE r (group_carrier G)) /\ s IN group_carrier G /\
     (!i x. x IN ds_invariants complex_ring H r
            ==> matrix_action complex_ring r (group_pow G s i) x IN
                ds_invariants complex_ring H r)
     ==> ?(d:num) mu. (!l. l < d ==> norm(mu l:complex) = &1) /\
                (!i. ds_invariants_trace complex_ring H r (group_pow G s i) =
                     vsum {l | l < d} (\l. mu l pow i)) /\
                ds_invariants_dim complex_ring H r = d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`; `r:K->complex^2^2`; `s:K`]
    FINITE_IMAGE_GROUP_POW_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. (r:K->complex^2^2)(group_pow G s i) =
        group_pow (general_linear_group complex_ring) (r s) i`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`;
                   `general_linear_group complex_ring:(complex^2^2)group`;
                   `r:K->complex^2^2`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:K group`; `r:K->complex^2^2`] DS_INVARIANTS_DIM_LE_2) THEN
  ASM_REWRITE_TAC[ARITH_RULE `(d:num) <= 2 <=> d = 0 \/ d = 1 \/ d = 2`] THEN
  STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`0:num`; `\l:num. Cx(&0)`] THEN
    ASM_SIMP_TAC[DS_INVARIANTS_TRACE_DIM_ZERO; FIELD_COMPLEX_RING; LT;
                 EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_RING_CLAUSES;
                 COMPLEX_VEC_0];
    MP_TAC(ISPECL [`G:K group`; `H:K group`; `r:K->complex^2^2`; `s:K`]
      DS_INVARIANTS_TRACE_DIM_ONE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    MAP_EVERY EXISTS_TAC [`1:num`; `\l:num. (c:complex)`] THEN
    REWRITE_TAC[ARITH_RULE `(l:num) < 1 <=> l = 0`; SING_GSPEC; VSUM_SING] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:complex) pow n = Cx(&1)` MP_TAC THENL
     [SUBGOAL_THEN
       `matrix_action complex_ring (r:K->complex^2^2) (group_pow G s n) =
        matrix_action complex_ring r (group_pow G s 0)`
      ASSUME_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[group_pow];
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(SPEC `n:num` th)] THEN
                              ASSUME_TAC th) THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ds_invariants_trace complex_ring H (r:K->complex^2^2)
                    (group_pow G s 0)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ds_invariants_trace] THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[complex_pow]];
      DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
      REWRITE_TAC[COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
      ASM_MESON_TAC[REAL_POW_EQ_1_IMP; REAL_ABS_NORM]];
    SUBGOAL_THEN
     `!h. h IN group_carrier H
          ==> (r:K->complex^2^2) h =
              group_id(general_linear_group complex_ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC DS_INVARIANTS_DIM_FULL THEN EXISTS_TAC `H:K group` THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING; DIMINDEX_2];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(r:K->complex^2^2) s`; `n:num`]
      MAT2_COMPLEX_POW_TRACE_UNIT_ROOTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> free_in `G:K group` (concl th))) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mu1:complex`
      (X_CHOOSE_THEN `mu2:complex` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`2:num`; `\l:num. if l = 0 then mu1 else mu2:complex`] THEN
    CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
                    ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN `{l:num | l < 2} = {0,1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[SET_RULE `{a:num,b} = b INSERT {a}`] THEN
    SIMP_TAC[VSUM_SING; VSUM_CLAUSES; FINITE_SING; IN_SING; ARITH_EQ] THEN
    MP_TAC(ISPECL [`complex_ring`; `G:K group`; `H:K group`;
                   `r:K->complex^2^2`; `group_pow G (s:K) i`]
      DS_INVARIANTS_TRACE_TRIVIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ; REAL_OF_NUM_EQ;
                      ARITH_EQ] THEN
      ASM_MESON_TAC[GROUP_POW];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[COMPLEX_ADD_SYM]]]);;

let FROBENIUS_POW_INERTIA_TRACE_UNIT_ROOTS_DIM =
  prove
   (`!(k:A ring) (r:(A->A)->complex^2^2) p v m s.
       qbar_setting k /\
       group_homomorphism
        (galois_group(subfield_generated k {},k) I,
         general_linear_group complex_ring) r /\
       FINITE(IMAGE r (group_carrier
                        (galois_group(subfield_generated k {},k) I))) /\
       prime p /\ valuation_lies_over k (v,m) p /\
       is_frobenius_at (subfield_generated k {},k) I (v,m) p s
       ==> ?(d:num) mu. (!l. l < d ==> norm(mu l:complex) = &1) /\
                  (!i. ds_invariants_trace complex_ring
                       (inertia_group (subfield_generated k {},k) I
                          (subring_generated k v) m) r
                       (group_pow
                         (galois_group(subfield_generated k {},k) I)
                         s i) =
                      vsum {l | l < d} (\l. mu l pow i)) /\
                  ds_invariants_dim complex_ring
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m) r = d`,

    REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over])
        THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `s:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(s:A->A) IN group_carrier
          (decomposition_group(subfield_generated k {},k) I
             (m INTER ring_carrier(ring_of_integers k)))` THEN
      SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      INERTIA_GROUP_NORMAL_IN_DECOMPOSITION_GROUP) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_carrier(inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) subgroup_of
      galois_group(subfield_generated k {},k) (I:A->A)`
    ASSUME_TAC THENL
     [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `inertia_group (subfield_generated k {},k) I
        (subring_generated k v) m =
      subgroup_generated (galois_group(subfield_generated k {},k) I)
        (group_carrier(inertia_group (subfield_generated k {},k)
                        (I:A->A) (subring_generated k v) m))`
    SUBST1_TAC THENL
     [REWRITE_TAC[inertia_group; SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC DS_INVARIANTS_TRACE_POW_UNIT_ROOTS_DIM THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED] THEN
    X_GEN_TAC `i:num` THEN X_GEN_TAC `x:num->complex` THEN
    REWRITE_TAC[ds_invariants] THEN
    SUBGOAL_THEN
     `!H:(A->A) group.
        group_carrier
         (inertia_group (subfield_generated k {},k) I
            (subring_generated k v) m) subgroup_of H
        ==> group_invariants
              (subgroup_generated H
                (group_carrier(inertia_group (subfield_generated k {},k)
                    I (subring_generated k v) m)))
              (free_module complex_ring {i | i < dimindex(:2)})
              (matrix_action complex_ring (r:(A->A)->complex^2^2)) =
            group_invariants
              (inertia_group (subfield_generated k {},k) I
                 (subring_generated k v) m)
              (free_module complex_ring {i | i < dimindex(:2)})
              (matrix_action complex_ring r)`
    ASSUME_TAC THENL
     [SIMP_TAC[group_invariants; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `group_carrier(inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) subgroup_of
      galois_group(subfield_generated k {},k) (I:A->A)`)]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `decomposition_group(subfield_generated k {},k) (I:A->A)
        (m INTER ring_carrier(ring_of_integers k))`) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_INVARIANTS_NORMAL THEN EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_MATRIX_ACTION THEN
      REWRITE_TAC[decomposition_group] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `group_pow (galois_group(subfield_generated k {},k) (I:A->A))
          s i =
        group_pow (decomposition_group(subfield_generated k {},k) I
                     (m INTER ring_carrier(ring_of_integers k))) s i`
      SUBST1_TAC THENL
       [REWRITE_TAC[decomposition_group; GROUP_POW_SUBGROUP_GENERATED];
        MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]]]);;

let NEWTON_POWER_SUMS_POLY_INVERSE_DEGREE = prove
 (`!(d:num) (mu:num->complex).
     (!l. l < d ==> norm(mu l) = &1)
     ==> ?(P:(1->num)->complex) (h:num->complex).
           P IN ring_carrier(poly_ring complex_ring (:1)) /\
           h 0 = Cx(&1) /\
           (!n. Cx(&n) * h n =
                vsum (1..n)
                 (\i. vsum {l | l < d} (\l. mu l pow i) * h(n - i))) /\
           ring_mul (powser_ring complex_ring (:1)) P (\m:1->num. h(m one)) =
           ring_1(powser_ring complex_ring (:1)) /\
           (!z. poly_eval complex_ring P z = Cx(&0) ==> norm z = &1) /\
           poly_deg complex_ring P = d`,
  INDUCT_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`poly_1 complex_ring:(1->num)->complex`;
      `\n:num. if n = 0 then Cx(&1) else Cx(&0)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC POLY1_COMPLEX_CARRIER THEN REWRITE_TAC[RING_POLYNOMIAL_1];
      REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN
      REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0;
                  COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO];
      SUBGOAL_THEN
       `poly_1 complex_ring:(1->num)->complex =
        ring_1(powser_ring complex_ring (:1))`
      SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
      MP_TAC(ISPEC `\n:num. if n = 0 then Cx(&1) else Cx(&0)`
        POWSER1_COMPLEX_CARRIER) THEN
      SIMP_TAC[RING_MUL_LID] THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; GSYM FUN_EQ_COEFF; COEFF_POLY_1] THEN
      REWRITE_TAC[coeff; COMPLEX_RING_CLAUSES];
      REWRITE_TAC[POLY_EVAL_1; COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
      REWRITE_TAC[POLY_DEG_1]];
    ALL_TAC] THEN
  X_GEN_TAC `mu:num->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `mu:num->complex`) THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `l < d ==> l < SUC d`]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(1->num)->complex`
   (X_CHOOSE_THEN `h:num->complex` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `c = (mu:num->complex) d` THEN
  SUBGOAL_THEN `norm(c:complex) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SMT_TAC[ARITH_RULE `d < SUC d`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. vsum {l | l < SUC d} (\l. (mu:num->complex) l pow i) =
        c pow i + vsum {l | l < d} (\l. mu l pow i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `{l | l < SUC d} = d INSERT {l:num | l < d}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
      SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial complex_ring (P:(1->num)->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(P:(1->num)->complex) IN
                 ring_carrier(poly_ring complex_ring (:1))` THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_polynomial complex_ring (poly_sub complex_ring (poly_1
    complex_ring)
          (poly_mul complex_ring (poly_var complex_ring one)
            (poly_const complex_ring c)))` ASSUME_TAC THENL
   [SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_1; RING_POLYNOMIAL_MUL;
             RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; COMPLEX_RING_CLAUSES;
             IN_UNIV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`poly_mul complex_ring (poly_sub complex_ring (poly_1 complex_ring)
          (poly_mul complex_ring (poly_var complex_ring one)
            (poly_const complex_ring c))) (P:(1->num)->complex)`;
    `\n. vsum(0..n) (\a. (c:complex) pow a * (h:num->complex)(n - a))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC POLY1_COMPLEX_CARRIER THEN ASM_SIMP_TAC[RING_POLYNOMIAL_MUL];
    REWRITE_TAC[NUMSEG_SING; VSUM_SING; SUB_REFL; complex_pow;
                COMPLEX_MUL_LID] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`\i. (c:complex) pow i`;
                   `\i. vsum {l | l < d} (\l. (mu:num->complex) l pow i)`;
                   `\n. (c:complex) pow n`; `h:num->complex`]
      ARTIN_NEWTON_SEQ_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `vsum (1..n) (\i:num. (c:complex) pow n)` THEN CONJ_TAC THENL
       [REWRITE_TAC[VSUM_CONST_NUMSEG; ADD_SUB; COMPLEX_CMUL];
        MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN
        STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN
        AP_TERM_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPEC `n:num`) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `(\m:1->num. (\n. vsum(0..n) (\a. (c:complex) pow a *
                                       (h:num->complex)(n - a))) (m one)) =
      poly_mul complex_ring (\m:1->num. c pow (m one)) (\m. h(m one))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `n:num` THEN
      SIMP_TAC[COEFF_POLY_MUL; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUM;
               FINITE_NUMSEG] THEN
      REWRITE_TAC[coeff];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_mul (powser_ring complex_ring (:1)) P
        (\m:1->num. (h:num->complex)(m one)) =
      ring_1(powser_ring complex_ring (:1))` THEN
    MP_TAC(ISPECL [`powser_ring complex_ring (:1)`; `(poly_sub complex_ring
      (poly_1 complex_ring)
          (poly_mul complex_ring (poly_var complex_ring one)
            (poly_const complex_ring c)))`;
                   `P:(1->num)->complex`; `\m:1->num. (c:complex) pow (m one)`;
                   `\m:1->num. (h:num->complex)(m one)`] RING_MUL_FOUR_SWAP)
                     THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[POLY_IN_POWSER_RING; POLY1_COMPLEX_CARRIER;
                   POWSER1_COMPLEX_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[POLY_GEOMETRIC_INVERSE_COMPLEX] THEN
    MP_TAC(MATCH_MP RING_MUL_LID
      (ISPEC `powser_ring complex_ring (:1)` RING_1)) THEN
    REWRITE_TAC[POWSER_RING_CLAUSES];
    X_GEN_TAC `z:complex` THEN
    ASM_SIMP_TAC[POLY_EVAL_MUL; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_MUL; POLY_EVAL_1; POLY_EVAL_VAR;
             POLY_EVAL_CONST; RING_POLYNOMIAL_1; RING_POLYNOMIAL_MUL;
             RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST; COMPLEX_RING_CLAUSES;
             IN_UNIV; COMPLEX_RING_SUB] THEN
    REWRITE_TAC[COMPLEX_ENTIRE] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP (COMPLEX_RING
       `Cx(&1) - z * c = Cx(&0) ==> z * c = Cx(&1)`)) THEN
      DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM;
                      REAL_MUL_RID];
      ASM_SMT_TAC[]];
    SUBGOAL_THEN `~(c = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `norm(c:complex) = &1` THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`;
                   `poly_sub complex_ring (poly_1 complex_ring)
                   (poly_mul complex_ring (poly_var complex_ring one)
                     (poly_const complex_ring c)):(1->num)->complex`;
                   `P:(1->num)->complex`] POLY_DEG_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING] THEN
      MATCH_MP_TAC(TAUT `~p /\ ~q ==> (p <=> q)`) THEN CONJ_TAC THENL
       [DISCH_THEN(MP_TAC o AP_TERM
         `poly_deg complex_ring:((1->num)->complex)->num`) THEN
        ASM_SIMP_TAC[POLY_DEG_ONE_SUB_VAR_CONST_COMPLEX; POLY_DEG_0] THEN
        ARITH_TAC;
        DISCH_TAC THEN
        UNDISCH_TAC
         `ring_mul (powser_ring complex_ring (:1)) P
            (\m:1->num. (h:num->complex)(m one)) =
          ring_1(powser_ring complex_ring (:1))` THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `poly_0 complex_ring:(1->num)->complex =
          ring_0(powser_ring complex_ring (:1))`
        SUBST1_TAC THENL [REWRITE_TAC[POWSER_RING_CLAUSES]; ALL_TAC] THEN
        MP_TAC(ISPEC `h:num->complex` POWSER1_COMPLEX_CARRIER) THEN
        SIMP_TAC[RING_MUL_LZERO] THEN DISCH_THEN(K ALL_TAC) THEN
        REWRITE_TAC[POWSER_RING_CLAUSES; poly_1; poly_0; poly_const;
                    FUN_EQ_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `monomial_1:1->num`) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES; CX_INJ] THEN REAL_ARITH_TAC];
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[POLY_DEG_ONE_SUB_VAR_CONST_COMPLEX] THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The Euler factor at p has degree the dimension of the inertia             *)
(* invariants.                                                               *)
(* ------------------------------------------------------------------------- *)

let ARTIN_EULER_FACTOR_DEGREE = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (p:num) (P:(1->num)->complex)
   (v:A->bool) (m:A->bool).
    qbar_setting k /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) r /\
    FINITE(IMAGE r (group_carrier
                     (galois_group(subfield_generated k {},k) I))) /\
    prime p /\ valuation_lies_over k (v,m) p /\
    P IN ring_carrier(poly_ring complex_ring (:1)) /\
    ring_mul (powser_ring complex_ring (:1)) P
      (\j:1->num. artin_coeff k r (p EXP j one)) =
    ring_1(powser_ring complex_ring (:1))
    ==> poly_deg complex_ring P =
        ds_invariants_dim complex_ring
          (inertia_group (subfield_generated k {},k) I
             (subring_generated k v) m) r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`]
    ARTIN_COEFF_PRIME_POW_SUC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC
   `vm0 = @(vm:(A->bool)#(A->bool)).
            ?s. valuation_lies_over k vm p /\
                is_frobenius_at (subfield_generated k {},k) I
                  vm p s` THEN
  ABBREV_TAC
   `s0 = @s. is_frobenius_at (subfield_generated k {},k) I
               (vm0:(A->bool)#(A->bool)) p s` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?s. valuation_lies_over k (vm0:(A->bool)#(A->bool)) p /\
        is_frobenius_at (subfield_generated k {},k) I vm0 p s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "vm0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated k {},k) I
     (vm0:(A->bool)#(A->bool)) p
      (s0:A->A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `p:num`;
                 `FST (vm0:(A->bool)#(A->bool))`; `SND
                   (vm0:(A->bool)#(A->bool))`; `s0:A->A`]
    FROBENIUS_POW_INERTIA_TRACE_UNIT_ROOTS_DIM) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num`
    (X_CHOOSE_THEN `mu:num->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`d:num`; `mu:num->complex`]
    NEWTON_POWER_SUMS_POLY_INVERSE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:(1->num)->complex`
    (X_CHOOSE_THEN `h:num->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `artin_coeff_prime_pow k (r:(A->A)->complex^2^2) p = h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARTIN_NEWTON_SEQ_UNIQUE THEN
    EXISTS_TAC
     `\i. ds_invariants_trace complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k (FST (vm0:(A->bool)#(A->bool)))) (SND
                (vm0:(A->bool)#(A->bool))))
           (r:(A->A)->complex^2^2) (group_pow (galois_group(subfield_generated
             k {},k) I) s0 i)` THEN
    ASM_REWRITE_TAC[ARTIN_COEFF_PRIME_POW_0] THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_EQ; COMPLEX_MUL_LZERO;
                  COMPLEX_VEC_0];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\j:1->num. artin_coeff k (r:(A->A)->complex^2^2) (p EXP j one)) =
    (\m. h(m one))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:1->num` THEN
    ASM_CASES_TAC `(m:1->num) one = 0` THEN
    ASM_REWRITE_TAC[EXP; ARTIN_COEFF_1] THEN
    ASM_SIMP_TAC[ARTIN_COEFF_PRIME_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `P:(1->num)->complex = P0` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`powser_ring complex_ring (:1)`; `P:(1->num)->complex`;
                   `\m:1->num. (h:num->complex)(m one)`] RING_LINV_UNIQUE) THEN
    MP_TAC(ISPECL [`powser_ring complex_ring (:1)`; `P0:(1->num)->complex`;
                   `\m:1->num. (h:num->complex)(m one)`] RING_LINV_UNIQUE) THEN
    ASM_SIMP_TAC[POLY_IN_POWSER_RING; POWSER1_COMPLEX_CARRIER] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `r:(A->A)->complex^2^2`; `p:num`;
                 `FST(vm0:(A->bool)#(A->bool))`;
                 `SND(vm0:(A->bool)#(A->bool))`; `v:A->bool`; `m:A->bool`]
    DS_INVARIANTS_DIM_INERTIA_LIES_OVER) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

let QBAR_COMPOSITUM_ROOTS_OF_UNITY =
  let finite_galois_subfields_orbit_compositum = prove
   (`!(h:A->B) k l e x.
          galois_extension(k,l) h /\ e IN finite_galois_subfields(k,l) h /\
          x IN ring_carrier l
          ==> FINITE {f x | f IN group_carrier(galois_group(k,l) h)} /\
              ring_carrier(subfield_generated l
                (e UNION {f x | f IN group_carrier(galois_group(k,l) h)}))
              IN finite_galois_subfields(k,l) h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_NORMAL_EXTENSION) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_SEPARABLE_EXTENSION) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_ORBIT_FINITE; GALOIS_IMP_ALGEBRAIC_EXTENSION;
                    NORMAL_IMP_ALGEBRAIC_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
                  MINIMAL_POLYNOMIAL) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; algebraic_extension];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `poly_eval l ((h:A->B) o minimal_polynomial(k,l) h x) x = ring_0 l`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(x:B) IN {f x | f IN group_carrier(galois_group(k,l) (h:A->B))}`
      MP_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `I:B->B` THEN
        REWRITE_TAC[GALOIS_GROUP_I; I_THM];
        ASM_SIMP_TAC[GALOIS_GROUP_ORBIT] THEN SIMP_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_splits_over (k,l) (h:A->B) (minimal_polynomial(k,l) h x)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `normal_extension(k,l) (h:A->B)` THEN
      REWRITE_TAC[normal_extension] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)
        THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `t = IMAGE (h:A->B) (ring_carrier k) UNION
          {y | y IN ring_carrier l /\
               poly_eval l (h o minimal_polynomial(k,l) h x) y = ring_0 l}` THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `minimal_polynomial(k,l) (h:A->B) x`]
                  SPLITTING_EXTENSION_GENERATED_BY_ROOTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `finite_extension(k,subfield_generated l t) (h:A->B) /\
      galois_extension(k,subfield_generated l t) h`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GALOIS_EXTENSION_EQ_SEPARABLE_SPLITTING] THEN
      EXISTS_TAC `minimal_polynomial(k,l) (h:A->B) x` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `separable_extension(k,l) (h:A->B)` THEN
      REWRITE_TAC[separable_extension; separable_element] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
      [IN_FINITE_GALOIS_SUBFIELDS]) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`;
                   `ring_carrier(subfield_generated l (t:B->bool))`]
                  GALOIS_EXTENSION_COMPOSITUM) THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_UNION_RIGHT] THEN
    SUBGOAL_THEN
     `(e:B->bool) UNION t =
      e UNION {f x | f IN group_carrier(galois_group(k,l) (h:A->B))}`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GALOIS_GROUP_ORBIT] THEN EXPAND_TAC "t" THEN
      ASM SET_TAC[];
      STRIP_TAC] THEN
    ASM_SIMP_TAC[IN_FINITE_GALOIS_SUBFIELDS; SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `e:B->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET] THEN SET_TAC[]) in
  prove
 (`!(k:A ring) (s:A->bool) (q:num).
     qbar_setting k /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     ~(q = 0)
     ==> ring_carrier(subfield_generated k
           (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k}))
         IN finite_galois_subfields(subfield_generated k {},k) I`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `G = group_carrier(galois_group(subfield_generated k {},k)
                       (I:A->A))` THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET ring_carrier k
            ==> ring_carrier(subfield_generated k
                  (s UNION {(f:A->A) x | f IN G /\ x IN t}))
                IN finite_galois_subfields(subfield_generated k {},k)
                     (I:A->A)`
  MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; SET_RULE
        `{(f:A->A) x | f IN G /\ x IN {}} = {}`; UNION_EMPTY] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
        [IN_FINITE_GALOIS_SUBFIELDS]) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `t:A->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`;
                   `ring_carrier(subfield_generated k
                      (s UNION {(f:A->A) x | f IN G /\ x IN t}))`; `y:A`]
      finite_galois_subfields_orbit_compositum) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_UNION_LEFT] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `(s UNION {(f:A->A) x | f IN G /\ x IN t}) UNION {f y | f IN G} =
      s UNION {(f:A->A) x | f IN G /\ x IN y INSERT t}`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_INSERT; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{x:A | x IN ring_carrier k /\ ring_pow k x q = ring_1 k}`) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `q:num`] ROOTS_OF_UNITY_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; LE_1;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(a:A->bool) = b ==> (ring_carrier(subfield_generated k (s UNION a)) IN e
                         ==> ring_carrier(subfield_generated k (s UNION b)) IN
                           e)`) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `f:A->A` (X_CHOOSE_THEN `x:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_homomorphism(k,k) (f:A->A)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; ring_automorphism;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`I:A->A`; `z:A`] THEN
    EXPAND_TAC "G" THEN ASM_REWRITE_TAC[GALOIS_GROUP_I; I_THM]]);;

let GL2_F3_ZU_MUL_COMM = prove
 (`!x y. x IN gl2_f3_zu /\ y IN gl2_f3_zu
         ==> group_mul (general_linear_group(integer_mod_ring 3)) x y =
             group_mul (general_linear_group(integer_mod_ring 3)) y x`,
  REWRITE_TAC[GL2_F3_ZU_EXPLICIT; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV);;

let GL2_F3_C8_MUL_COMM = prove
 (`!x y. x IN gl2_f3_c8 /\ y IN gl2_f3_c8
         ==> group_mul (general_linear_group(integer_mod_ring 3)) x y =
             group_mul (general_linear_group(integer_mod_ring 3)) y x`,
  REWRITE_TAC[GL2_F3_C8_EXPLICIT; IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  CONV_TAC(DEPTH_CONV LT_Z3_MAT2_MUL_CONV) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN CONV_TAC INT_REDUCE_CONV);;

let GROUP_ISOMORPHISM_PREIMAGE_ABELIAN = prove
 (`!(Gl:(int^2^2)group) (G:(A->A)group) (e:(A->A)->int^2^2) Z.
      group_isomorphism(G,Gl) e /\
      (!x y. x IN Z /\ y IN Z ==> group_mul Gl x y = group_mul Gl y x)
      ==> abelian_group
           (subgroup_generated G {x | x IN group_carrier G /\ e x IN Z})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABELIAN_GROUP_SUBGROUP_GENERATED_GEN THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* (A1 data, v2) as RESIDUAL_GL2_F3_INDUCED_DATA with H 0 and H 1 abelian.   *)
(* ------------------------------------------------------------------------- *)

let RESIDUAL_GL2_F3_INDUCED_DATA_ABELIAN =
  let iota_map_inj = prove
   (`!(iota:int#int->complex) (A:(int#int)^2^2) B.
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        ring_matrix_map iota A = ring_matrix_map iota B
        ==> A = B`,
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CART_EQ] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ONCE_REWRITE_TAC[CART_EQ] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC LT_IOTA_INJECTIVE THEN
    EXISTS_TAC `iota:int#int->complex` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:complex^2^2. m$i$j`) THEN
    ASM_SIMP_TAC[ring_matrix_map; LAMBDA_BETA])
  and ZU_SUB = prove
   (`gl2_f3_zu subgroup_of general_linear_group(integer_mod_ring 3)`,
    GL2_F3_SUBGROUP_TAC GL2_F3_ZU_EXPLICIT)
  and C8_SUB = prove
   (`gl2_f3_c8 subgroup_of general_linear_group(integer_mod_ring 3)`,
    GL2_F3_SUBGROUP_TAC GL2_F3_C8_EXPLICIT)
  and ZU_CARD = prove
   (`CARD gl2_f3_zu = 6`,
    REWRITE_TAC[GL2_F3_ZU_EXPLICIT] THEN
    CONV_TAC(LAND_CONV(GL2_F3_INSERT_CLAUSES_CONV CARD_CLAUSES)) THEN
    CONV_TAC NUM_REDUCE_CONV)
  and C8_CARD = prove
   (`CARD gl2_f3_c8 = 8`,
    REWRITE_TAC[GL2_F3_C8_EXPLICIT] THEN
    CONV_TAC(LAND_CONV(GL2_F3_INSERT_CLAUSES_CONV CARD_CLAUSES)) THEN
    CONV_TAC NUM_REDUCE_CONV)
  and ZU_FIN = prove
   (`FINITE gl2_f3_zu`,
    REWRITE_TAC[GL2_F3_ZU_EXPLICIT; FINITE_INSERT; FINITE_EMPTY])
  and C8_FIN = prove
   (`FINITE gl2_f3_c8`,
    REWRITE_TAC[GL2_F3_C8_EXPLICIT; FINITE_INSERT; FINITE_EMPTY])
  and GL_FIN = prove
   (`FINITE(group_carrier(general_linear_group(integer_mod_ring 3)):
            int^2^2->bool)`,
    REWRITE_TAC[GL2_F3_CARRIER_EXPLICIT; FINITE_INSERT; FINITE_EMPTY])
  and PRE_CARD = prove
   (`!(e:(A->A)->int^2^2) s Z.
        (!x y. x IN s /\ y IN s /\ e x = e y ==> x = y) /\
        Z SUBSET IMAGE e s /\ FINITE Z
        ==> CARD {x | x IN s /\ e x IN Z} = CARD Z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (e:(A->A)->int^2^2) {x | x IN s /\ e x IN Z} = Z`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN {x | x IN s /\ (e:(A->A)->int^2^2) x IN Z} /\
            y IN {x | x IN s /\ e x IN Z} /\ e x = e y ==> x = y`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {x | x IN s /\ (e:(A->A)->int^2^2) x IN Z}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`e:(A->A)->int^2^2`;
                     `{x | x IN s /\ (e:(A->A)->int^2^2) x IN Z}`]
        FINITE_IMAGE_INJ_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `CARD(IMAGE (e:(A->A)->int^2^2) {x | x IN s /\ e x IN Z})` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]) in
  let zu_ss = MESON[ZU_SUB; subgroup_of]
   `gl2_f3_zu SUBSET group_carrier(general_linear_group(integer_mod_ring 3))`
  and C8_SS = MESON[C8_SUB; subgroup_of]
   `gl2_f3_c8 SUBSET group_carrier(general_linear_group(integer_mod_ring 3))`
  and MEM_TAC =
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `!(f:(A->A)->int^2^2) s t.
         IMAGE f s SUBSET t ==> !x. x IN s ==> f x IN t`))
    THEN ASM_REWRITE_TAC[] in
  prove
  (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
   (iota:int#int->complex) (r:(A->A)->complex^2^2).
    qbar_setting k /\
    residual_galois_rep (subfield_generated k {},k) I
      (integer_mod_ring 3) rho /\
    IMAGE rho (group_carrier
                (galois_group(subfield_generated k {},k) I)) =
    group_carrier(general_linear_group(integer_mod_ring 3)) /\
    (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
         ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
             cyclotomic_character k 3 g) /\
    group_homomorphism (general_linear_group(integer_mod_ring 3),
                        general_linear_group(zsqrtd_ring(--(&2)))) psi /\
    (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
         ==> ring_matrix_map lt_red (psi g) = g) /\
    ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
    r = (\s. ring_matrix_map iota (psi(rho s)))
    ==> ?(s:A->bool) (rF:(A->A)->complex^2^2) (H:num->(A->A)->bool)
         (chi:num->(A->A)->complex) (a:num->int).
          s IN finite_galois_subfields(subfield_generated k {},k) I /\
          group_homomorphism
           (galois_group(subfield_generated k {},
                         subfield_generated k s) I,
            general_linear_group complex_ring) rF /\
          (!g. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I)
               ==> r g = rF (\x. if x IN s then g x else x)) /\
          (!g g'. g IN group_carrier
                        (galois_group(subfield_generated k {},
                                      subfield_generated k s) I) /\
                  g' IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s) I) /\
                  rF g = rF g'
                  ==> g = g') /\
          CARD(group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s) I)) = 48 /\
          CARD(H 0) = 6 /\ CARD(H 1) = 8 /\
          a 0 = &1 /\ a 1 = --(&1) /\
          (!i. i < 2
               ==> H i subgroup_of
                   galois_group(subfield_generated k {},
                                subfield_generated k s) I /\
                   group_homomorphism
                    (subgroup_generated
                      (galois_group(subfield_generated k {},
                                    subfield_generated k s) I) (H i),
                     unit_group complex_ring) (chi i) /\
                   ~(!g. g IN H i ==> chi i g = Cx(&1))) /\
          (!i. i < 2
               ==> abelian_group
                    (subgroup_generated
                      (galois_group(subfield_generated k {},
                                    subfield_generated k s) I) (H i))) /\
          (!i g. i < 2 /\ g IN H i /\
                 group_mul
                  (galois_group(subfield_generated k {},
                                subfield_generated k s) I) g g =
                 group_id
                  (galois_group(subfield_generated k {},
                                subfield_generated k s) I)
                 ==> ring_matrix_det complex_ring (rF g) = Cx(&1)) /\
          (!g. g IN group_carrier
                     (galois_group(subfield_generated k {},
                                   subfield_generated k s) I)
               ==> ring_matrix_trace complex_ring (rF g) =
                   vsum {i | i < 2}
                    (\i. Cx(real_of_int(a i)) *
                   inv(Cx(&(CARD(H i)))) *
                   vsum (group_carrier
                          (galois_group(subfield_generated k {},
                                        subfield_generated k s) I))
                    (\x. if group_mul
                             (galois_group(subfield_generated k {},
                                           subfield_generated k s) I)
                             (group_inv
                               (galois_group(subfield_generated k {},
                                             subfield_generated k s) I) x)
                             (group_mul
                               (galois_group(subfield_generated k {},
                                             subfield_generated k s) I) g x)
                            IN H i
                         then chi i
                               (group_mul
                                 (galois_group
                                   (subfield_generated k {},
                                    subfield_generated k s) I)
                                 (group_inv
                                   (galois_group
                                     (subfield_generated k {},
                                      subfield_generated k s) I) x)
                                 (group_mul
                                   (galois_group
                                     (subfield_generated k {},
                                      subfield_generated k s) I) g x))
                         else Cx(&0))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `rho:(A->A)->int^2^2`]
    RESIDUAL_GL2_F3_KERNEL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool`
   (X_CHOOSE_THEN `e:(A->A)->int^2^2` ASSUME_TAC)) THEN
  EXISTS_TAC `s:A->bool` THEN POP_ASSUM MP_TAC THEN
  ABBREV_TAC `GG = galois_group(subfield_generated k {},
                                subfield_generated k s) (I:A->A)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] th) in
    ASSUME_TAC(el 0 c) THEN ASSUME_TAC(el 1 c) THEN
    LABEL_TAC "einj" (el 2 c)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> rand(concl th) = `e:(A->A)->int^2^2`)) THEN
  MP_TAC(ISPECL [`iota:int#int->complex`; `psi:int^2^2->(int#int)^2^2`]
    GL2_F3_TRACE_LIFT_INDUCED_SUB_INDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `theta:int^2^2->complex`
   (X_CHOOSE_THEN `psi1:int^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "TH") (CONJUNCTS_THEN2 (LABEL_TAC "PH")
     (CONJUNCTS_THEN2 (LABEL_TAC "TN") (CONJUNCTS_THEN2 (LABEL_TAC "PN")
     (CONJUNCTS_THEN2 (LABEL_TAC "INV") (LABEL_TAC "TR")))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_map (iota:int#int->complex) o
     (psi:int^2^2->(int#int)^2^2) o (e:(A->A)->int^2^2)`;
    `\i. {x | x IN group_carrier(GG:(A->A)group) /\
              (e:(A->A)->int^2^2) x IN
              (if i = 0 then gl2_f3_zu else gl2_f3_c8)}`;
    `\i (x:A->A). if i = 0 then (psi1:int^2^2->complex)(e x)
                  else (theta:int^2^2->complex)(e x)`;
    `\i:num. if i = 0 then (&1:int) else --(&1)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `general_linear_group(zsqrtd_ring(--(&2))):((int#int)^2^2)group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:A->A`; `g':A->A`] THEN REWRITE_TAC[o_THM] THEN
    REPEAT STRIP_TAC THEN USE_THEN "einj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(psi:int^2^2->(int#int)^2^2)(e(g:A->A)) = psi(e g')` MP_TAC THENL
     [MATCH_MP_TAC iota_map_inj THEN EXISTS_TAC `iota:int#int->complex` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM
      `ring_matrix_map lt_red:(int#int)^2^2->int^2^2`) THEN
    SUBGOAL_THEN
     `(e:(A->A)->int^2^2) g IN
        group_carrier(general_linear_group(integer_mod_ring 3)) /\
      e g' IN group_carrier(general_linear_group(integer_mod_ring 3))`
    STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MEM_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`e:(A->A)->int^2^2`; `group_carrier(GG:(A->A)group)`]
      CARD_IMAGE_INJ) THEN
    MP_TAC(ISPECL [`e:(A->A)->int^2^2`; `group_carrier(GG:(A->A)group)`]
      FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[GL_FIN; GL2_F3_CARD] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[ARITH_EQ] THEN
    GEN_REWRITE_TAC RAND_CONV [SYM ZU_CARD] THEN MATCH_MP_TAC PRE_CARD THEN
    ASM_REWRITE_TAC[ZU_FIN; zu_ss];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[ARITH_EQ] THEN
    GEN_REWRITE_TAC RAND_CONV [SYM C8_CARD] THEN MATCH_MP_TAC PRE_CARD THEN
    ASM_REWRITE_TAC[C8_FIN; C8_SS];
    ALL_TAC] THEN
  CONJ_TAC THENL [BETA_TAC THEN REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  CONJ_TAC THENL [BETA_TAC THEN REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN
    REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    BETA_TAC THEN REWRITE_TAC[ARITH_EQ] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_PREIMAGE_CHARACTER THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[ZU_SUB; C8_SUB];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN
    REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    BETA_TAC THEN REWRITE_TAC[ARITH_EQ] THEN
    MATCH_MP_TAC(ISPEC
      `general_linear_group(integer_mod_ring 3):(int^2^2)group`
      GROUP_ISOMORPHISM_PREIMAGE_ABELIAN) THEN
    ASM_REWRITE_TAC[GL2_F3_ZU_MUL_COMM; GL2_F3_C8_MUL_COMM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `g:A->A`] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    BETA_TAC THEN REWRITE_TAC[ARITH_EQ; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
   (SUBGOAL_THEN
     `(e:(A->A)->int^2^2) g IN
        group_carrier(general_linear_group(integer_mod_ring 3))`
    ASSUME_TAC THENL [MEM_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(integer_mod_ring 3))
        ((e:(A->A)->int^2^2) g) (e g) =
      group_id (general_linear_group(integer_mod_ring 3))`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(e:(A->A)->int^2^2)(group_mul GG g g)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:(A->A)->int^2^2) g = ring_matrix_1 (integer_mod_ring 3) \/
      e g = ring_mat2 (&2) (&0) (&0) (&2)`
    ASSUME_TAC THENL
     [USE_THEN "INV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `complex_ring`;
                   `iota:int#int->complex`;
                   `(psi:int^2^2->(int#int)^2^2)((e:(A->A)->int^2^2) g)`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[RING_MATRIX_ZSQRTD_RING] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `(e:(A->A)->int^2^2) g`]
      GL2_F3_LIFT_INVOLUTION_DET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
      REWRITE_TAC[GL2_F3_DET_PLUS_MINUS_ONE];
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES]]);
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(e:(A->A)->int^2^2) g IN
      group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL [MEM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `{i:num | i < 2} = 1 INSERT {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_SING; IN_SING; NOT_IN_EMPTY; ARITH_EQ;
           VSUM_SING] THEN
  BETA_TAC THEN REWRITE_TAC[ARITH_EQ] THEN
  MP_TAC(ISPECL [`GG:(A->A)group`;
                 `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
                 `e:(A->A)->int^2^2`; `gl2_f3_zu`; `psi1:int^2^2->complex`;
                 `g:A->A`] GROUP_ISOMORPHISM_INDUCED_CLASS_FUNCTION) THEN
  MP_TAC(ISPECL [`GG:(A->A)group`;
                 `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
                 `e:(A->A)->int^2^2`; `gl2_f3_c8`; `theta:int^2^2->complex`;
                 `g:A->A`] GROUP_ISOMORPHISM_INDUCED_CLASS_FUNCTION) THEN
  ASM_REWRITE_TAC[GL_FIN; zu_ss; C8_SS] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `complex_ring`;
                 `iota:int#int->complex`;
                 `(psi:int^2^2->(int#int)^2^2)((e:(A->A)->int^2^2) g)`]
    RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[RING_MATRIX_ZSQRTD_RING] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "TR" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let CPOW_CONDUCTOR_RESCALE = prove
 (`!(D0:real) (D1:real) (s:complex).
     &0 < D0 /\ &0 < D1
     ==> Cx D0 cpow (s / Cx(&2)) * Cx(&2 * pi) cpow (--s) =
         Cx D1 cpow (s / Cx(&2)) * Cx(sqrt(D0 / D1) / (&2 * pi)) cpow s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * pi /\ &0 < sqrt(D0 / D1) / (&2 * pi)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC PI_POS THEN
    SUBGOAL_THEN `&0 < sqrt(D0 / D1)` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
    REPEAT STRIP_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG] THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `log(sqrt(D0 / D1) / (&2 * pi)) =
    (log D0 - log D1) / &2 - log(&2 * pi)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `&0 < sqrt(D0 / D1)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_DIV; LOG_SQRT; REAL_LT_DIV];
    ALL_TAC] THEN
  REWRITE_TAC[CX_SUB; CX_DIV] THEN CONV_TAC COMPLEX_FIELD);;

let COMPLETED_LSERIES_QUOTIENT_FE_ALGEBRA = prove
 (`!(D0:real) (D1:real) (n1:num) (W0:complex) (W1:complex)
    (l0:complex->complex) (l0':complex->complex)
    (l1:complex->complex) (l1':complex->complex)
    (L0:complex->complex) (L0':complex->complex)
    (L1:complex->complex) (L1':complex->complex)
    (L:complex->complex) (L':complex->complex).
     &0 < D0 /\ &0 < D1 /\ ~(W0 = Cx(&0)) /\ ~(W1 = Cx(&0)) /\
     l0 holomorphic_on (:complex) /\ l0' holomorphic_on (:complex) /\
     l1 holomorphic_on (:complex) /\ l1' holomorphic_on (:complex) /\
     (!s. &1 < Re s
          ==> l0 s = Cx D0 cpow (s / Cx(&2)) *
                     (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s)
                     pow (n1 + 1) * L0 s /\
              l0' s = Cx D0 cpow (s / Cx(&2)) *
                      (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s)
                      pow (n1 + 1) * L0' s /\
              l1 s = Cx D1 cpow (s / Cx(&2)) *
                     (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s)
                     pow n1 * L1 s /\
              l1' s = Cx D1 cpow (s / Cx(&2)) *
                      (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s)
                      pow n1 * L1' s /\
              L s * L1 s = L0 s /\ L' s * L1' s = L0' s /\
              ~(L1 s = Cx(&0)) /\ ~(L1' s = Cx(&0))) /\
     (!s. l0(Cx(&1) - s) = W0 * l0' s) /\
     (!s. l1(Cx(&1) - s) = W1 * l1' s)
     ==> ?(W:complex) (lam1:complex->complex) (lam2:complex->complex)
          (lam1':complex->complex) (lam2':complex->complex).
          ~(W = Cx(&0)) /\
          lam1 holomorphic_on (:complex) /\
          lam2 holomorphic_on (:complex) /\
          lam1' holomorphic_on (:complex) /\
          lam2' holomorphic_on (:complex) /\
          (!s. &1 < Re s
               ==> ~(lam2 s = Cx(&0)) /\ ~(lam2' s = Cx(&0)) /\
                   lam1 s =
                   lam2 s *
                   (Cx(sqrt(D0 / D1) / (&2 * pi)) cpow s * cgamma s * L s) /\
                   lam1' s =
                   lam2' s *
                   (Cx(sqrt(D0 / D1) / (&2 * pi)) cpow s * cgamma s *
                    L' s)) /\
          (!s. lam1(Cx(&1) - s) = W * lam1' s) /\
          (!s. lam2(Cx(&1) - s) = lam2' s)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`W0 / W1:complex`; `l0:complex->complex`;
    `\s. Cx(&2) * (l1:complex->complex) s`;
    `\s. W1 * (l0':complex->complex) s`;
    `\s. Cx(&2) * W1 * (l1':complex->complex) s`] THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; ETA_AX] THEN
  REPEAT CONJ_TAC THEN
  TRY(REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN NO_TAC) THEN
  TRY(MAP_EVERY UNDISCH_TAC [`~(W0 = Cx(&0))`; `~(W1 = Cx(&0))`] THEN
      CONV_TAC COMPLEX_FIELD THEN NO_TAC) THEN
  TRY(GEN_TAC THEN UNDISCH_TAC `~(W1 = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD THEN NO_TAC) THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:complex` o check (is_forall o concl) o
    check (fun th -> can (find_term ((=) `L0:complex->complex`)) (concl th)))
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(cgamma s = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CGAMMA_EQ_0] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    POP_ASSUM(MP_TAC o AP_TERM `Re`) THEN UNDISCH_TAC `&1 < Re s` THEN
    REWRITE_TAC[RE_NEG; RE_CX; RE_ADD; RE_SUB] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&2 * pi = &0)` ASSUME_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`D0:real`; `D1:real`; `s:complex`] CPOW_CONDUCTOR_RESCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; CPOW_EQ_0; CX_INJ;
                  GSYM ADD1; complex_pow] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[ARITH_RULE `~(2 = 0)`; REAL_OF_NUM_EQ] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    can (find_term ((=) `L0:complex->complex`)) (concl th))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    can (find_term ((=) `L0':complex->complex`)) (concl th))) THEN
  CONJ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING);;

let GALOIS_GROUP_MUL_EQ_COMPOSE = prove
 (`!(h:A->B) k l. group_mul(galois_group(k,l) h) = (o)`,
  REWRITE_TAC[GALOIS_GROUP]);;

let QBAR_CYCLOTOMIC_COMPOSITUM_PREIMAGE_ABELIAN =
  prove
 (`!(k:A ring) (s:A->bool) (s':A->bool) (H:(A->A)->bool) (q:num).
        qbar_setting k /\
        s IN finite_galois_subfields(subfield_generated k {},k) I /\
        s' IN finite_galois_subfields(subfield_generated k {},k) I /\
        s SUBSET s' /\ ~(q = 0) /\
        ring_carrier
         (subfield_generated k
           (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k})) =
        s' /\
        H subgroup_of
        galois_group(subfield_generated k {},
                     subfield_generated k s) I /\
        abelian_group
         (subgroup_generated
           (galois_group(subfield_generated k {},
                         subfield_generated k s) I) H) /\
        {g | g IN group_carrier
                   (galois_group(subfield_generated k {},
                                 subfield_generated k s') I) /\
             (\x. if x IN s then g x else x) IN H} subgroup_of
        galois_group(subfield_generated k {},
                     subfield_generated k s') I
        ==> abelian_group
             (subgroup_generated
               (galois_group(subfield_generated k {},
                             subfield_generated k s') I)
               {g | g IN group_carrier
                          (galois_group(subfield_generated k {},
                                        subfield_generated k s') I) /\
                    (\x. if x IN s then g x else x) IN H})`,
  REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!a b. a IN H /\ b IN H ==> (a:A->A) o b = b o a`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(subfield_generated (k:A ring) {},
                    subfield_generated k s) (I:A->A)`;
      `H:(A->A)->bool`] GROUP_CENTRALIZER_SUBSET_EQ) THEN
    ASM_REWRITE_TAC[SUBSET; group_centralizer; IN_ELIM_THM;
      GALOIS_GROUP_MUL_EQ_COMPOSE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->A. (\x. if x IN s then if x IN s' then f x else x else x) =
             (\x. if x IN s then f x else x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN s` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN s'` (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[GROUP_CENTRALIZER_SUBSET_EQ]
   `!G (h:(A->A)->bool). h subgroup_of G /\ h SUBSET group_centralizer G h
         ==> abelian_group(subgroup_generated G h)`) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; group_centralizer; IN_ELIM_THM;
    GALOIS_GROUP_MUL_EQ_COMPOSE] THEN
  X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:A->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN IMAGE (\f x. if x IN s' then f x else x)
       (group_carrier(galois_group(subfield_generated k {},k) I)) /\
    (h:A->A) IN IMAGE (\f x. if x IN s' then f x else x)
       (group_carrier(galois_group(subfield_generated k {},k) I))`
  MP_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `G1:A->A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `H1:A->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(\x. if x IN s then (G1:A->A) x else x) IN H /\
    (\x. if x IN s then (H1:A->A) x else x) IN H`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(\x. if x IN s then (g:A->A) x else x) IN H` THEN
    UNDISCH_TAC `(\x. if x IN s then (h:A->A) x else x) IN H` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (G1:A->A) /\
                ring_homomorphism(k,k) (H1:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; o_THM] THEN BETA_TAC THEN
  X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN s'` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(H1:A->A) x IN s' /\ (G1:A->A) x IN s'`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(G1:A->A) o (H1:A->A)`; `(H1:A->A) o (G1:A->A)`; `k:A ring`;
    `k:A ring`;
    `(s:A->bool) UNION
     {x | x IN ring_carrier (k:A ring) /\ ring_pow k x q = ring_1 k}`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN
     `(\x. if x IN s then (G1:A->A) x else x) o
      (\x. if x IN s then (H1:A->A) x else x) =
      (\x. if x IN s then H1 x else x) o (\x. if x IN s then G1 x else x)`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `y:A`) THEN
    REWRITE_TAC[o_THM] THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(H1:A->A) y IN s /\ (G1:A->A) y IN s`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(G1:A->A) y =
    ring_pow k y (num_of_int(cyclotomic_character k q G1)) /\
    (H1:A->A) y =
    ring_pow k y (num_of_int(cyclotomic_character k q H1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    ASM_SMT_TAC[CYCLOTOMIC_CHARACTER; FIELD_IMP_INTEGRAL_DOMAIN;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  GALOIS_GROUP_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `G1:A->A`] RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `H1:A->A`] RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW] THEN REWRITE_TAC[MULT_SYM]);;

let FIXED_FIELD_NUMBER_FIELD_GALOIS = prove
 (`!(FF:A ring) (H:(A->A)->bool).
        number_field FF /\
        galois_extension(subfield_generated FF {},FF) I /\
        H subgroup_of galois_group(subfield_generated FF {},FF) I
        ==> number_field (subring_generated FF (fixed_field FF H)) /\
            ring_homomorphism(subring_generated FF (fixed_field FF H),FF) I /\
            galois_extension(subring_generated FF (fixed_field FF H),FF) I /\
            galois_group(subring_generated FF (fixed_field FF H),FF) I =
            subgroup_generated
              (galois_group(subfield_generated FF {},FF) I) H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (FF:A ring) {}`;
                 `FF:A ring`; `H:(A->A)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[number_field]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `subring_generated FF (fixed_field FF H) =
    subfield_generated FF (fixed_field FF (H:(A->A)->bool))`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_GENERATED_EQ_SUBRING_GENERATED]; ALL_TAC] THEN
  REWRITE_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED];
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (FF:A ring) {}`;
                   `FF:A ring`; `fixed_field FF (H:(A->A)->bool)`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated (FF:A ring) {}`;
                   `FF:A ring`; `fixed_field FF (H:(A->A)->bool)`]
      GALOIS_GROUP_INTERMEDIATE_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

let ARTIN_IDEAL_VALUE_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) J.
      number_field k /\ ring_ideal (ring_of_integers k) J /\
      ~(J = {ring_0 k})
      ==> artin_ideal_value (k,l) h (cnj o psi) J =
          cnj(artin_ideal_value (k,l) h psi J)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_ideal_value; ARTIN_LOCAL_VALUE_CNJ]
    THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `J:A->bool`]
    DEDEKIND_IDEAL_FACTORIZATION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th -> SIMP_TAC[CNJ_CPRODUCT; CONJUNCT1 th; CNJ_POW]));;

let ARTIN_ABELIAN_COEFF_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) n.
      number_field k
      ==> artin_abelian_coeff (k,l) h (cnj o psi) n =
          cnj(artin_abelian_coeff (k,l) h psi n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artin_abelian_coeff] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN
  SUBGOAL_THEN
   `FINITE {J | ring_ideal (ring_of_integers k) J /\ ~(J = {ring_0 k}) /\
                ideal_norm (ring_of_integers k) (J:A->bool) = n}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC
     `{j | ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
           ideal_norm (ring_of_integers k) (j:A->bool) <= n}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_FINITE_IDEALS_BOUNDED_NORM] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; LE_REFL];
    ASM_SIMP_TAC[CNJ_VSUM] THEN MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM; ARTIN_IDEAL_VALUE_CNJ]]);;

let INFSUM_DIRICHLET_SERIES_CNJ =
  let th0 = prove
   (`!t s. &0 < t ==> cnj(Cx t cpow s) = Cx t cpow (cnj s)`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; CNJ_CEXP; CNJ_MUL;
                 GSYM CX_LOG; CNJ_CX]) in
  prove
   (`!(a:num->complex) (s:complex).
        summable (from 1) (\n. a n / Cx(&n) cpow (cnj s))
        ==> infsum (from 1) (\n. cnj(a n) / Cx(&n) cpow s) =
            cnj(infsum (from 1) (\n. a n / Cx(&n) cpow (cnj s)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC `\n. cnj((a:num->complex) n / Cx(&n) cpow (cnj s))` THEN
    REWRITE_TAC[SUMS_CNJ] THEN ASM_REWRITE_TAC[SUMS_INFSUM] THEN
    REWRITE_TAC[IN_FROM; CNJ_DIV] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN SUBGOAL_THEN `&0 < (&n:real)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[th0; CNJ_CNJ]]);;

let ARTIN_ABELIAN_LSERIES_CNJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) (s:complex).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\
      group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
      &1 < Re s
      ==> artin_abelian_lseries (k,l) h (cnj o psi) s =
          cnj(artin_abelian_lseries (k,l) h psi (cnj s))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[artin_abelian_lseries; ARTIN_ABELIAN_COEFF_CNJ] THEN
  MATCH_MP_TAC INFSUM_DIRICHLET_SERIES_CNJ THEN MATCH_MP_TAC
    SERIES_NORMCONV_IMP_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `psi:(B->B)->complex`; `cnj s`]
    ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT) THEN
  ASM_SIMP_TAC[RE_CNJ]);;

let NUMBER_FIELD_TOTALLY_COMPLEX_TWO_INFINITE_PLACES = prove
 (`!kk:A ring.
        number_field kk /\ real_embeddings kk = {} /\
        2 < extension_degree (subfield_generated kk {},kk) I
        ==> 2 <= CARD(infinite_places kk)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `kk:A ring` CARD_INFINITE_PLACES) THEN
  MP_TAC(ISPEC `kk:A ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_SIMP_TAC[HAS_SIZE; CARD_CLAUSES] THEN ASM_ARITH_TAC);;

let FIXED_FIELD_EXTENSION_DEGREE = prove
 (`!(FF:A ring) (H:(A->A)->bool).
     number_field FF /\
     galois_extension(subfield_generated FF {},FF) I /\
     H subgroup_of galois_group(subfield_generated FF {},FF) I
     ==> extension_degree
          (subfield_generated (subring_generated FF (fixed_field FF H))
             {},
           subring_generated FF (fixed_field FF H)) I =
         CARD(group_carrier
               (galois_group(subfield_generated FF {},FF) I))
         DIV CARD H`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated FF {}:A ring`;
                 `FF:A ring`; `H:(A->A)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `subring_generated FF (fixed_field FF H) =
    subfield_generated FF (fixed_field FF (H:(A->A)->bool))`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_GENERATED_EQ_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(H:(A->A)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group(subfield_generated FF {},
                  FF) (I:A->A))` THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_GALOIS_GROUP]; ASM_SMT_TAC[subgroup_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(H:(A->A)->bool) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    ASM_SMT_TAC[subgroup_of; GROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated FF {}:A ring`;
                 `FF:A ring`; `fixed_field FF (H:(A->A)->bool)`]
    GALOIS_CORRESPONDENCE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  CONV_TAC SYM_CONV THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  MATCH_MP_TAC DIV_MULT THEN ASM_REWRITE_TAC[]);;

let GROUP_EPIMORPHISM_PREIMAGE_INDEX = prove
 (`!(G':A group) (G:B group) (f:A->B) (H:B->bool).
        group_epimorphism(G',G) f /\ FINITE(group_carrier G') /\
        H subgroup_of G
        ==> CARD(group_carrier G') DIV
            CARD {x | x IN group_carrier G' /\ f x IN H} =
            CARD(group_carrier G) DIV CARD H`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G':A group`; `G:B group`; `f:A->B`; `H:B->bool`]
    SUBGROUP_OF_EPIMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `H' = {x | x IN group_carrier G' /\ (f:A->B) x IN H}` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN `group_id G IN (H:B->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->B)(group_id G') = group_id G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_kernel(subgroup_generated G' H',G) (f:A->B) =
    group_kernel(G',G) f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_kernel; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    EXPAND_TAC "H'" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    UNDISCH_TAC `group_id G IN (H:B->bool)` THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(H':A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier G':A->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "H'" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_kernel(G',G) (f:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `group_carrier G':A->bool` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[group_kernel; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(H:B->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (f:A->B) H' = H` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(group_kernel(G',G) (f:A->B)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id G':A` THEN
    ASM_REWRITE_TAC[group_kernel; IN_ELIM_THM; GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':A group`; `G:B group`; `f:A->B`]
    CARD_GROUP_KERNEL_IMAGE) THEN
  MP_TAC(ISPECL [`subgroup_generated G' (H':A->bool)`; `G:B group`;
                 `f:A->B`] CARD_GROUP_KERNEL_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; group_image] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[DIV_MULT2]);;

let QBAR_REAL_EMBEDDING_CONJUGATION = prove
 (`!(k:A ring) (s':A->bool) (K:A ring) (sg:A->complex).
        qbar_setting k /\
        s' IN finite_galois_subfields(subfield_generated k {},k) I /\
        algebraic_extension(K,subfield_generated k s') I /\
        sg IN real_embeddings K
        ==> ?c. c IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
                group_mul (galois_group(subfield_generated k {},k) I)
                  c c =
                group_id(galois_group(subfield_generated k {},k) I) /\
                ~(c = group_id
                       (galois_group(subfield_generated k {},k) I)) /\
                (!x. x IN ring_carrier K ==> c x = x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension(subfield_generated k s',k) (I:A->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `I:A->A`;
                   `subfield_generated (k:A ring) {}`;
                   `subfield_generated k (s':A->bool)`; `k:A ring`]
      ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC FIELD_EXTENSION_SUBFIELD_GENERATED_SUBSET THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(s':A->bool) IN
        finite_galois_subfields(subfield_generated k {},k) I` THEN
      REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; IMAGE_I] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ASM_MESON_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension(K:A ring,k) I` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `I:A->A`; `K:A ring`;
                   `subfield_generated k (s':A->bool)`; `k:A ring`]
      ALGEBRAIC_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension(K:A ring,k) I` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  UNDISCH_TAC `(sg:A->complex) IN real_embeddings K` THEN
  REWRITE_TAC[REAL_EMBEDDINGS_CNJ; complex_embeddings; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (LABEL_TAC "re" o REWRITE_RULE[FUN_EQ_THM; RESTRICTION; o_THM])) THEN
  MP_TAC(ISPECL [`K:A ring`; `k:A ring`; `complex_ring`; `I:A->A`;
                 `sg:A->complex`] ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_monomorphism(k,complex_ring) (e:A->complex)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `e:A->complex`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    REWRITE_TAC[RING_1; COMPLEX_RING_CLAUSES; CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->complex`]
    GALOIS_GROUP_COMPLEX_CONJUGATION) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_NORMAL_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "iff"))))) THEN
  EXISTS_TAC `c:A->A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REMOVE_THEN "iff" SUBST1_TAC THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_neg k (ring_1 k):A`; `2`]
      ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_1; ARITH_EQ]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[REAL_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_TAC `r:real`) THEN
    UNDISCH_TAC `ring_pow k i 2 = ring_neg k (ring_1 (k:A ring))` THEN
    DISCH_THEN(MP_TAC o AP_TERM `e:A->complex`) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) o
      check (fun th -> concl th = `ring_homomorphism(k,complex_ring)
                                    (e:A->complex)`)) THEN
    REWRITE_TAC[COMPLEX_RING_POW; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_NEG; CX_INJ] THEN
    MP_TAC(SPEC `r:real` REAL_LE_SQUARE) THEN
    REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension(K:A ring,k) I` THEN
    REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                SUBSET; FORALL_IN_IMAGE; I_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->A) x IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_monomorphism(k,complex_ring) (e:A->complex)` THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "re" (MP_TAC o SPEC `x:A`) THEN ASM_SIMP_TAC[]);;

let ZSQRTD_NEG_TWO_IOTA_RED_ONE = prove
 (`!(iota:int#int->complex) (d:int#int).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        ring_mul (zsqrtd_ring(--(&2))) d d = ring_1 (zsqrtd_ring(--(&2))) /\
        iota d = Cx(&1)
        ==> lt_red d = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `d = ring_1 (zsqrtd_ring(--(&2))) \/
    d = ring_neg (zsqrtd_ring(--(&2))) (ring_1 (zsqrtd_ring(--(&2))))`
  MP_TAC THENL
   [UNDISCH_TAC `ring_mul (zsqrtd_ring(--(&2))) d d =
                 ring_1 (zsqrtd_ring(--(&2)))` THEN
    SPEC_TAC(`d:int#int`,`d:int#int`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; ZSQRTD_RING; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `b:int = &0` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN `(a:int) * b = &0` MP_TAC THENL
       [ASM_INT_ARITH_TAC; REWRITE_TAC[INT_ENTIRE]] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN REWRITE_TAC[] THEN
      MP_TAC(SPEC `b:int` INT_LE_SQUARE) THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `((a:int) - &1) * (a + &1) = &0` MP_TAC THENL
     [SUBGOAL_THEN `(a:int) * a = &1` MP_TAC THENL
       [ASM_INT_ARITH_TAC; CONV_TAC INT_RING];
      REWRITE_TAC[INT_ENTIRE; INT_ARITH `(a:int) - &1 = &0 <=> a = &1`;
                  INT_ARITH `(a:int) + &1 = &0 <=> a = -- &1`]] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [REWRITE_TAC[ZSQRTD_RING; lt_red] THEN CONV_TAC INT_REDUCE_CONV;
    UNDISCH_TAC
     `(iota:int#int->complex)
        (ring_neg (zsqrtd_ring(--(&2))) (ring_1 (zsqrtd_ring(--(&2))))) =
      Cx(&1)` THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; GSYM CX_NEG; CX_INJ] THEN
    REAL_ARITH_TAC]);;

let RESIDUAL_GL2_F3_TWIST_FIELD_NO_REAL_EMBEDDINGS = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) (s:A->bool) (rF:(A->A)->complex^2^2)
    (Hs:(A->A)->bool) (s':A->bool).
     qbar_setting k /\
     residual_galois_rep (subfield_generated k {},k) I
       (integer_mod_ring 3) rho /\
     (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
          ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
              cyclotomic_character k 3 g) /\
     group_homomorphism (general_linear_group(integer_mod_ring 3),
                         general_linear_group(zsqrtd_ring(--(&2)))) psi /\
     (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
          ==> ring_matrix_map lt_red (psi g) = g) /\
     ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     (!g. g IN group_carrier
               (galois_group(subfield_generated k {},k) I)
          ==> rF (\x. if x IN s then g x else x) =
              ring_matrix_map iota (psi(rho g))) /\
     (!g. g IN Hs /\
          group_mul (galois_group(subfield_generated k {},
                                  subfield_generated k s) I) g g =
          group_id (galois_group(subfield_generated k {},
                                 subfield_generated k s) I)
          ==> ring_matrix_det complex_ring (rF g) = Cx(&1)) /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     s SUBSET s' /\
     {g | g IN group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s') I) /\
          (\x. if x IN s then g x else x) IN Hs} subgroup_of
     galois_group(subfield_generated k {},subfield_generated k s') I
     ==> real_embeddings
          (subring_generated (subfield_generated k s')
            (fixed_field (subfield_generated k s')
              {g | g IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s') I) /\
                   (\x. if x IN s then g x else x) IN Hs})) = {}`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `Hp = {g | g IN group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s') I) /\
              (\x. if x IN s then g x else (x:A)) IN (Hs:(A->A)->bool)}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:A->A.
      g IN group_carrier(galois_group(subfield_generated k {},k) I)
      ==> (\x. if x IN s' then g x else x) IN
          group_carrier(galois_group(subfield_generated k {},
                                     subfield_generated k s') I) /\
          (\x. if x IN s then g x else x) IN
          group_carrier(galois_group(subfield_generated k {},
                                     subfield_generated k s) I)`
  (LABEL_TAC "res") THENL
   [REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_epimorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (s':A->bool)`; `Hp:(A->A)->bool`]
    FIXED_FIELD_NUMBER_FIELD_GALOIS) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(s':A->bool) IN
      finite_galois_subfields(subfield_generated k {},k) I` THEN
    REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; number_field;
                PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED];
    STRIP_TAC] THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
  X_GEN_TAC `sg:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s':A->bool`;
    `subring_generated (subfield_generated k s')
       (fixed_field (subfield_generated k s') (Hp:(A->A)->bool))`;
    `sg:A->complex`] QBAR_REAL_EMBEDDING_CONJUGATION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y:A. (c:A->A)(c y) = y` ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_mul (galois_group(subfield_generated k {},k) I) c c =
      group_id (galois_group(subfield_generated k {},k) (I:A->A))` THEN
    REWRITE_TAC[GALOIS_GROUP; FUN_EQ_THM; o_THM; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN s ==> (c:A->A) y IN s` ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `IMAGE (c:A->A) s = s` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. if x IN s' then (c:A->A) x else x) IN Hp`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x. if x IN s' then (c:A->A) x else x) IN
      group_carrier(galois_group(subring_generated (subfield_generated k s')
                 (fixed_field (subfield_generated k s') Hp),
               subfield_generated k s') I)`
    MP_TAC THENL
     [USE_THEN "res" (MP_TAC o SPEC `c:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. if x IN s then (c:A->A) x else x) IN Hs`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(\x. if x IN s' then (c:A->A) x else x) IN Hp` THEN
    EXPAND_TAC "Hp" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `y:A` THEN ASM_CASES_TAC `(y:A) IN s` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:A) IN s'` (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det complex_ring
      (
      (rF:(A->A)->complex^2^2) (\x. if x IN s then (c:A->A) x else x)) = Cx(&1)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GALOIS_GROUP] THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN X_GEN_TAC `y:A` THEN
    ASM_CASES_TAC `(y:A) IN s` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(A->A)->int^2^2) c IN
      group_carrier(general_linear_group(integer_mod_ring 3)) /\
    group_mul (general_linear_group(integer_mod_ring 3)) (rho c) (rho c) =
    group_id (general_linear_group(integer_mod_ring 3))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
                GEN_REWRITE_RULE I [residual_galois_rep]) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(fun th -> CONJ_TAC THENL [ASM_SMT_TAC[th]; MP_TAC th]) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:A->A`; `c:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (zsqrtd_ring(--(&2)))
      (ring_matrix_det (zsqrtd_ring(--(&2)))
         ((psi:int^2^2->(int#int)^2^2) (rho(c:A->A))))
      (ring_matrix_det (zsqrtd_ring(--(&2))) (psi(rho c))) =
    ring_1 (zsqrtd_ring(--(&2)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_mul (general_linear_group(zsqrtd_ring(--(&2))))
        ((psi:int^2^2->(int#int)^2^2) (rho(c:A->A))) (psi(rho c)) =
      group_id (general_linear_group(zsqrtd_ring(--(&2))))`
    MP_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2))))
                           (psi:int^2^2->(int#int)^2^2)` THEN
      REWRITE_TAC[group_homomorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`(rho:(A->A)->int^2^2) c`; `(rho:(A->A)->int^2^2) c`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MATRIX_DET_MUL; RING_MATRIX_ZSQRTD_RING;
                   RING_MATRIX_DET_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:int#int->complex)
      (ring_matrix_det (zsqrtd_ring(--(&2)))
         ((psi:int^2^2->(int#int)^2^2) (rho(c:A->A)))) = Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`zsqrtd_ring(--(&2))`; `complex_ring`;
                   `iota:int#int->complex`;
                   `(psi:int^2^2->(int#int)^2^2) (rho(c:A->A))`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[RING_MATRIX_ZSQRTD_RING] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_matrix_map (iota:int#int->complex)
        ((psi:int^2^2->(int#int)^2^2) (rho(c:A->A))) =
      (rF:(A->A)->complex^2^2) (\x. if x IN s then (c:A->A) x else x)`
    SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `3`; `c:A->A`]
    CYCLOTOMIC_CHARACTER_INVOLUTION) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`iota:int#int->complex`;
                 `ring_matrix_det (zsqrtd_ring(--(&2)))
                    ((psi:int^2^2->(int#int)^2^2) (rho(c:A->A)))`]
    ZSQRTD_NEG_TWO_IOTA_RED_ONE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM LT_RED_DET] THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

let GROUP_EPIMORPHISM_INDUCED_FACTOR = prove
 (`!(p:A->B) (q:A->C) (f:B->C) G H K.
     group_epimorphism(G,H) p /\ group_epimorphism(G,K) q /\
     (!x. x IN group_carrier G ==> f(p x) = q x)
     ==> group_epimorphism(H,K) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> group_mul H (p x) (p y) = (p:A->B)(group_mul G x y)) /\
    (!x. x IN group_carrier G ==> group_inv H (p x) = p(group_inv G x)) /\
    group_id H = p(group_id G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism(G,H) (p:A->B)` THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  UNDISCH_TAC `group_homomorphism(G,K) (q:A->C)` THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `IMAGE (p:A->B) (group_carrier G) = group_carrier H`
    then REWRITE_TAC[GSYM th] else NO_TAC) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_IMAGE_2] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_ID];
    REWRITE_TAC[GSYM IMAGE_o] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `IMAGE (q:A->C) (group_carrier G) = group_carrier K`
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN ASM_MESON_TAC[]]);;

let QBAR_FIXED_FIELD_TWO_INFINITE_PLACES = prove
 (`!(k:A ring) (s:A->bool) (s':A->bool) (Hs:(A->A)->bool).
     qbar_setting k /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     s SUBSET s' /\
     Hs subgroup_of galois_group(subfield_generated k {},
                                 subfield_generated k s) I /\
     2 < CARD(group_carrier(galois_group(subfield_generated k {},
                                         subfield_generated k s) I))
         DIV CARD Hs /\
     {g | g IN group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s') I) /\
          (\x. if x IN s then g x else x) IN Hs} subgroup_of
     galois_group(subfield_generated k {},subfield_generated k s') I /\
     real_embeddings
      (subring_generated (subfield_generated k s')
        (fixed_field (subfield_generated k s')
          {g | g IN group_carrier
                     (galois_group(subfield_generated k {},
                                   subfield_generated k s') I) /\
               (\x. if x IN s then g x else x) IN Hs})) = {}
     ==> 2 <= CARD(infinite_places
          (subring_generated (subfield_generated k s')
            (fixed_field (subfield_generated k s')
              {g | g IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s') I) /\
                   (\x. if x IN s then g x else x) IN Hs})))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `Hp = {g | g IN group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s') I) /\
              (\x. if x IN s then g x else (x:A)) IN (Hs:(A->A)->bool)}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `group_epimorphism
     (galois_group(subfield_generated k {},subfield_generated k s') I,
      galois_group(subfield_generated k {},subfield_generated k s) I)
     (\g x. if x IN s then g x else (x:A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:A->A`,`:A`] GROUP_EPIMORPHISM_INDUCED_FACTOR) THEN
    MAP_EVERY EXISTS_TAC
     [`\g x. if x IN s' then g x else (x:A)`;
      `\g x. if x IN s then g x else (x:A)`;
      `galois_group(subfield_generated k {},k) (I:A->A)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_RESTRICTION) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] QBAR_RESTRICTION) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `y:A` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `number_field(subfield_generated k (s':A->bool)) /\
    finite_extension(subfield_generated k {},
                     subfield_generated k s') I /\
    galois_extension(subfield_generated k {},
                     subfield_generated k s') I`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s':A->bool) IN
      finite_galois_subfields(subfield_generated k {},k) I` THEN
    REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; number_field;
                PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (s':A->bool)`; `Hp:(A->A)->bool`]
    FIXED_FIELD_EXTENSION_DEGREE) THEN
  MP_TAC(ISPECL [`subfield_generated k (s':A->bool)`; `Hp:(A->A)->bool`]
    FIXED_FIELD_NUMBER_FIELD_GALOIS) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_TOTALLY_COMPLEX_TWO_INFINITE_PLACES THEN
    ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated k {},
                  subfield_generated k (s':A->bool)) I`;
    `galois_group(subfield_generated k {},
                  subfield_generated k (s:A->bool)) I`;
    `\g x. if x IN s then g x else (x:A)`; `Hs:(A->A)->bool`]
    GROUP_EPIMORPHISM_PREIMAGE_INDEX) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXPAND_TAC "Hp" THEN REWRITE_TAC[]);;

let RESIDUAL_GL2_F3_TWIST_FIELD_HYPOTHESES = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) (s:A->bool) (rF:(A->A)->complex^2^2)
    (Hs:(A->A)->bool) (s':A->bool) (q:num).
     qbar_setting k /\
     residual_galois_rep (subfield_generated k {},k) I
       (integer_mod_ring 3) rho /\
     (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
          ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
              cyclotomic_character k 3 g) /\
     group_homomorphism (general_linear_group(integer_mod_ring 3),
                         general_linear_group(zsqrtd_ring(--(&2)))) psi /\
     (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
          ==> ring_matrix_map lt_red (psi g) = g) /\
     ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     (!g. g IN group_carrier
               (galois_group(subfield_generated k {},k) I)
          ==> rF (\x. if x IN s then g x else x) =
              ring_matrix_map iota (psi(rho g))) /\
     (!g. g IN Hs /\
          group_mul (galois_group(subfield_generated k {},
                                  subfield_generated k s) I) g g =
          group_id (galois_group(subfield_generated k {},
                                 subfield_generated k s) I)
          ==> ring_matrix_det complex_ring (rF g) = Cx(&1)) /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     s SUBSET s' /\ ~(q = 0) /\
     ring_carrier
      (subfield_generated k
        (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k})) =
     s' /\
     Hs subgroup_of galois_group(subfield_generated k {},
                                 subfield_generated k s) I /\
     abelian_group
      (subgroup_generated
        (galois_group(subfield_generated k {},
                      subfield_generated k s) I) Hs) /\
     2 < CARD(group_carrier(galois_group(subfield_generated k {},
                                         subfield_generated k s) I))
         DIV CARD Hs /\
     {g | g IN group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s') I) /\
          (\x. if x IN s then g x else x) IN Hs} subgroup_of
     galois_group(subfield_generated k {},subfield_generated k s') I
     ==> number_field
          (subring_generated (subfield_generated k s')
            (fixed_field (subfield_generated k s')
              {g | g IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s') I) /\
                   (\x. if x IN s then g x else x) IN Hs})) /\
         number_field (subfield_generated k s') /\
         ring_homomorphism
          (subring_generated (subfield_generated k s')
            (fixed_field (subfield_generated k s')
              {g | g IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s') I) /\
                   (\x. if x IN s then g x else x) IN Hs}),
           subfield_generated k s') I /\
         galois_extension
          (subring_generated (subfield_generated k s')
            (fixed_field (subfield_generated k s')
              {g | g IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s') I) /\
                   (\x. if x IN s then g x else x) IN Hs}),
           subfield_generated k s') I /\
         abelian_group
          (galois_group
            (subring_generated (subfield_generated k s')
              (fixed_field (subfield_generated k s')
                {g | g IN group_carrier
                           (galois_group(subfield_generated k {},
                                         subfield_generated k s') I) /\
                     (\x. if x IN s then g x else x) IN Hs}),
             subfield_generated k s') I) /\
         real_embeddings
          (subring_generated (subfield_generated k s')
            (fixed_field (subfield_generated k s')
              {g | g IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s') I) /\
                   (\x. if x IN s then g x else x) IN Hs})) = {} /\
         2 <= CARD(infinite_places
          (subring_generated (subfield_generated k s')
            (fixed_field (subfield_generated k s')
              {g | g IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s') I) /\
                   (\x. if x IN s then g x else x) IN Hs})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
                 `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
                 `s:A->bool`; `rF:(A->A)->complex^2^2`;
                 `Hs:(A->A)->bool`; `s':A->bool`]
                   RESIDUAL_GL2_F3_TWIST_FIELD_NO_REAL_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `s':A->bool`; `Hs:(A->A)->bool`]
    QBAR_FIXED_FIELD_TWO_INFINITE_PLACES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `s':A->bool`; `Hs:(A->A)->bool`;
                 `q:num`] QBAR_CYCLOTOMIC_COMPOSITUM_PREIMAGE_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `number_field(subfield_generated k (s':A->bool)) /\
    galois_extension(subfield_generated k {},
                     subfield_generated k s') I`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s':A->bool) IN
      finite_galois_subfields(subfield_generated k {},k) I` THEN
    REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; number_field;
                PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated k (s':A->bool)`;
    `{g | g IN group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s') I) /\
          (\x. if x IN s then g x else (x:A)) IN (Hs:(A->A)->bool)}`]
    FIXED_FIELD_NUMBER_FIELD_GALOIS) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let QBAR_FIXED_FIELD_INFINITE_PLACES_EQ = prove
 (`!(k:A ring) (s:A->bool) (s':A->bool) (Hs:(A->A)->bool).
     qbar_setting k /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     s SUBSET s' /\
     Hs subgroup_of galois_group(subfield_generated k {},
                                 subfield_generated k s) I /\
     {g | g IN group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s') I) /\
          (\x. if x IN s then g x else x) IN Hs} subgroup_of
     galois_group(subfield_generated k {},subfield_generated k s') I /\
     real_embeddings
      (subring_generated (subfield_generated k s')
        (fixed_field (subfield_generated k s')
          {g | g IN group_carrier
                     (galois_group(subfield_generated k {},
                                   subfield_generated k s') I) /\
               (\x. if x IN s then g x else x) IN Hs})) = {}
     ==> 2 * CARD(infinite_places
          (subring_generated (subfield_generated k s')
            (fixed_field (subfield_generated k s')
              {g | g IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s') I) /\
                   (\x. if x IN s then g x else x) IN Hs}))) =
         CARD(group_carrier(galois_group(subfield_generated k {},
                                         subfield_generated k s) I))
         DIV CARD Hs`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `Hp = {g | g IN group_carrier
                (galois_group(subfield_generated k {},
                              subfield_generated k s') I) /\
              (\x. if x IN s then g x else (x:A)) IN (Hs:(A->A)->bool)}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `group_epimorphism
     (galois_group(subfield_generated k {},subfield_generated k s') I,
      galois_group(subfield_generated k {},subfield_generated k s) I)
     (\g x. if x IN s then g x else (x:A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:A->A`,`:A`] GROUP_EPIMORPHISM_INDUCED_FACTOR) THEN
    MAP_EVERY EXISTS_TAC
     [`\g x. if x IN s' then g x else (x:A)`;
      `\g x. if x IN s then g x else (x:A)`;
      `galois_group(subfield_generated k {},k) (I:A->A)`] THEN
    MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_RESTRICTION) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] QBAR_RESTRICTION) THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `y:A` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `number_field(subfield_generated k (s':A->bool)) /\
    finite_extension(subfield_generated k {},
                     subfield_generated k s') I /\
    galois_extension(subfield_generated k {},
                     subfield_generated k s') I`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s':A->bool) IN
      finite_galois_subfields(subfield_generated k {},k) I` THEN
    REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; number_field;
                PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
    ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k (s':A->bool)`; `Hp:(A->A)->bool`]
    FIXED_FIELD_EXTENSION_DEGREE) THEN
  MP_TAC(ISPECL [`subfield_generated k (s':A->bool)`; `Hp:(A->A)->bool`]
    FIXED_FIELD_NUMBER_FIELD_GALOIS) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `subring_generated (subfield_generated k s')
     (fixed_field (subfield_generated k s') (Hp:(A->A)->bool))`
    CARD_INFINITE_PLACES) THEN
  MP_TAC(ISPEC `subring_generated (subfield_generated k s')
     (fixed_field (subfield_generated k s') (Hp:(A->A)->bool))`
    COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[HAS_SIZE; CARD_CLAUSES; ADD_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated k {},
                  subfield_generated k (s':A->bool)) I`;
    `galois_group(subfield_generated k {},
                  subfield_generated k (s:A->bool)) I`;
    `\g x. if x IN s then g x else (x:A)`; `Hs:(A->A)->bool`]
    GROUP_EPIMORPHISM_PREIMAGE_INDEX) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXPAND_TAC "Hp" THEN REWRITE_TAC[]);;

let CYCLOTOMIC_CHARACTER_INERTIA_TRIVIAL = prove
 (`!(k:A ring) n p v m s.
     qbar_setting k /\ prime p /\ ~(n = 0) /\ ~(p divides n) /\
     valuation_lies_over k (v,m) p /\
     s IN group_carrier
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k v) m)
     ==> cyclotomic_character k n s = ring_1(integer_mod_ring n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_extension(subfield_generated (k:A ring)
                  {},k) I` ASSUME_TAC THENL
   [ASM_MESON_TAC[QBAR_SETTING_ALGEBRAIC]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n:num`;
                 `s:A->A`] QBAR_CYCLOTOMIC_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_MESON_TAC[]);;

let GROUP_HOMOMORPHISM_SCALAR_TWIST = prove
 (`!(G:K group) (r:K->complex^N^N) (chi:K->complex).
     group_homomorphism(G,general_linear_group complex_ring) r /\
     (!g. g IN group_carrier G ==> ~(chi g = Cx(&0))) /\
     (!g h. g IN group_carrier G /\ h IN group_carrier G
            ==> chi(group_mul G g h) = chi g * chi h)
     ==> group_homomorphism(G,general_linear_group complex_ring)
          (\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring (chi g)) (r g))`,
  let assoc' = prove
   (`!(m1:complex^N^N) (m2:complex^N^N) (m3:complex^N^N).
       ring_matrix_mul complex_ring m1 (ring_matrix_mul complex_ring m2 m3) =
       ring_matrix_mul complex_ring (ring_matrix_mul complex_ring m1 m2) m3`,
    SIMP_TAC[RING_MATRIX_MUL_ASSOC; ring_matrix; COMPLEX_RING_CLAUSES;
             IN_UNIV]) in
  let central' = prove
   (`!c (m:complex^N^N).
       ring_matrix_mul complex_ring (ring_matrix_scalar complex_ring c) m =
       ring_matrix_mul complex_ring m (ring_matrix_scalar complex_ring c)`,
    SIMP_TAC[RING_MATRIX_SCALAR_CENTRAL; ring_matrix; COMPLEX_RING_CLAUSES;
             IN_UNIV]) in
  let smul' = prove
   (`!c d. ring_matrix_scalar complex_ring (c * d):complex^N^N =
           ring_matrix_mul complex_ring (ring_matrix_scalar complex_ring c)
             (ring_matrix_scalar complex_ring d)`,
    SIMP_TAC[RING_MATRIX_SCALAR_MUL; COMPLEX_RING_CLAUSES; IN_UNIV]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]
  THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix_scalar complex_ring ((chi:K->complex) g):complex^N^N
            IN group_carrier(general_linear_group complex_ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR; ring_unit;
                COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    EXISTS_TAC `inv((chi:K->complex) g)` THEN ASM_SIMP_TAC[COMPLEX_MUL_RINV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`general_linear_group complex_ring:(complex^N^N)group`;
      `ring_matrix_scalar complex_ring ((chi:K->complex) g):complex^N^N`;
      `(r:K->complex^N^N) g`] GROUP_MUL) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; smul'; assoc'] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM assoc'] THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC central');;

let DIRICHLET_CYCLOTOMIC_CHARACTER_MULTIPLICATIVE = prove
 (`!(k:A ring) (q:num) (dchi:num->complex).
     qbar_setting k /\ prime q /\ dirichlet_character q dchi
     ==> (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
              ==> ~(dchi(num_of_int(cyclotomic_character k q g)) = Cx(&0))) /\
         (!g h. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I) /\
                h IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> dchi(num_of_int(cyclotomic_character k q
                      (group_mul
                        (galois_group(subfield_generated k {},k) I)
                        g h))) =
                    dchi(num_of_int(cyclotomic_character k q g)) *
                    dchi(num_of_int(cyclotomic_character k q h)))`,
  REWRITE_TAC[qbar_setting] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ 0 < q` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. &0 <= x /\ &0 <= y
          ==> (dchi:num->complex)(num_of_int((x * y) rem &q)) =
              dchi(num_of_int x) * dchi(num_of_int y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    SUBGOAL_THEN `&0 <= (x * y) rem &q` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      ALL_TAC] THEN
    MP_TAC(SPEC `x:int` INT_OF_NUM_OF_INT) THEN
    MP_TAC(SPEC `y:int` INT_OF_NUM_OF_INT) THEN
    MP_TAC(SPEC `(x * y) rem &q` INT_OF_NUM_OF_INT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A
    ring`;
                 `q:num`; `z:A`] CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; IN_ELIM_THM] THEN STRIP_TAC THEN
  TRY(CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`g:A->A`; `h:A->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]) THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2
    (REWRITE_RULE[dirichlet_character] th))]) THEN
  ASM_SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT]);;

let QBAR_CYCLOTOMIC_TWIST_REP_HOMOMORPHISM = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex).
     qbar_setting k /\ prime q /\ dirichlet_character q dchi /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) r
     ==> group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group complex_ring)
          (\g. ring_matrix_mul complex_ring
                 (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                 (r g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `dchi:num->complex`]
    DIRICHLET_CYCLOTOMIC_CHARACTER_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`galois_group(subfield_generated (k:A ring) {},k) I`;
    `r:(A->A)->complex^2^2`;
    `\g. (dchi:num->complex)(num_of_int(cyclotomic_character (k:A ring) q g))`]
   GROUP_HOMOMORPHISM_SCALAR_TWIST)) THEN
  ASM_REWRITE_TAC[]);;

let CYCLOTOMIC_TWIST_INERTIA_EQ = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
    (p:num) (v:A->bool) (m:A->bool).
     qbar_setting k /\ prime p /\ prime q /\ ~(p = q) /\
     dirichlet_character q dchi /\ valuation_lies_over k (v,m) p
     ==> !s. s IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> ring_matrix_mul complex_ring
                   (ring_matrix_scalar complex_ring
                      (dchi(num_of_int(cyclotomic_character k q s))))
                   (r s) = r s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `s:A->A`] CYCLOTOMIC_CHARACTER_INERTIA_TRIVIAL) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `&1 rem &q = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th]) THEN
  SUBGOAL_THEN
   `ring_matrix_scalar complex_ring (Cx(&1)):complex^2^2 =
    ring_matrix_1 complex_ring`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_MATRIX_SCALAR_1; COMPLEX_RING_CLAUSES]; ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MUL_LID; ring_matrix; COMPLEX_RING_CLAUSES; IN_UNIV]);;

let DS_INVARIANTS_TRACE_ID = prove
 (`!(a:R ring) (H:K group) (r:K->R^N^N).
     field a /\ group_homomorphism (H,general_linear_group a) r
     ==> ds_invariants_trace a H r (group_id H) =
         ring_of_num a (ds_invariants_dim a H r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ds_invariants_dim; ds_invariants_trace] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `H:K group`; `r:K->R^N^N`]
    DS_INVARIANTS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_trace (a:R ring)
     (submodule_generated a (free_module a {i | i < dimindex(:N)})
        (ds_invariants a (H:K group) (r:K->R^N^N)))
     (matrix_action a r (group_id H)) =
    module_trace a
     (submodule_generated a (free_module a {i | i < dimindex(:N)})
        (ds_invariants a H r)) (\x. x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN
    SUBGOAL_THEN
     `module_span (a:R ring) (free_module a {i | i < dimindex(:N)})
        (ds_invariants a (H:K group) (r:K->R^N^N)) = ds_invariants a H r`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_SPAN_EQ_SELF; MODULE_FREE_MODULE]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBMODULE_GENERATED; MODULE_FREE_MODULE] THEN
    REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
    SIMP_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `free_module (a:R ring) {i | i < dimindex(:N)}`;
                 `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N)`]
    MODULE_SUBMODULE_GENERATED) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  MP_TAC(ISPECL [`a:R ring`; `free_module (a:R ring) {i | i < dimindex(:N)}`;
                 `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N)`]
    FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_NUMSEG_LT] THEN
  SPEC_TAC(`submodule_generated (a:R ring)
             (free_module a {i | i < dimindex(:N)})
             (ds_invariants a (H:K group) (r:K->R^N^N))`,
           `M:(num->R)group#(R->(num->R)->(num->R))`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`G0:(num->R)group`; `e0:R->(num->R)->num->R`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `G0:(num->R)group`; `e0:R->(num->R)->num->R`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->R)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`a:R ring`; `(G0,e0):(num->R)group#(R->(num->R)->num->R)`;
                 `b:(num->R)->bool`] MODULE_TRACE_ID) THEN
  MP_TAC(ISPECL [`a:R ring`; `G0:(num->R)group`; `e0:R->(num->R)->num->R`;
                 `b:(num->R)->bool`] MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN ACCEPT_TAC);;

let DS_INVARIANTS_DIM_AVERAGE = prove
 (`!(G:K group) (h:K->bool) (r:K->complex^N^N).
     h subgroup_of G /\ FINITE h /\
     group_homomorphism (G,general_linear_group complex_ring) r
     ==> Cx(&(ds_invariants_dim complex_ring (subgroup_generated G h) r)) =
         inv(Cx(&(CARD h))) *
         vsum h (\t. ring_matrix_trace complex_ring (r t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `subgroup_generated G (h:K->bool)`;
                 `r:K->complex^N^N`] DS_INVARIANTS_TRACE_ID) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_OF_NUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL [`complex_ring`; `G:K group`; `h:K->bool`;
                 `r:K->complex^N^N`; `group_id G:K`]
    TRACE_RESTRICT_INVARIANTS_EQ_INV_CARD_MUL_SUM_TRACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; GROUP_ID; COMPLEX_RING_OF_NUM;
                    COMPLEX_RING_CLAUSES; CX_INJ; REAL_OF_NUM_EQ] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `group_id G:K` THEN ASM_MESON_TAC[subgroup_of];
      X_GEN_TAC `v:num->complex` THEN
      REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `matrix_action complex_ring (r:K->complex^N^N)
                      (group_id G) v = v` (fun th -> ASM_REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `group_id(subgroup_generated G (h:K->bool))`)
      THEN REWRITE_TAC[GROUP_ID] THEN REWRITE_TAC[SUBGROUP_GENERATED]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_INV; COMPLEX_RING_OF_NUM;
               COMPLEX_RING_SUM] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `t:K` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GROUP_MUL_LID THEN ASM_MESON_TAC[subgroup_of; SUBSET]);;

let DS_INVARIANTS_DIM_IMAGE_EQ = prove
 (`!(a:R ring) (H:K group) (H':L group) (r:K->R^N^N) (r':L->R^N^N).
     IMAGE r (group_carrier H) = IMAGE r' (group_carrier H')
     ==> ds_invariants_dim a H r = ds_invariants_dim a H' r'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ds_invariants (a:R ring) (H:K group) (r:K->R^N^N) =
                ds_invariants a (H':L group) (r':L->R^N^N)`
   (fun th -> REWRITE_TAC[ds_invariants_dim; th]) THEN
  SUBGOAL_THEN
   `!P. (!y. y IN IMAGE (r:K->R^N^N) (group_carrier H) ==> P y) <=>
        (!y. y IN IMAGE (r':L->R^N^N) (group_carrier H') ==> P y)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ds_invariants; group_invariants; EXTENSION; IN_ELIM_THM;
              matrix_action] THEN
  X_GEN_TAC `x:num->R` THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[FORALL_IN_IMAGE] o BETA_RULE o SPEC
   `\A:R^N^N. unshift_vector(ring_matrix_vector_mul (a:R ring) A
                (shift_vector (x:num->R):R^N)) = x`) THEN
  REWRITE_TAC[]);;

let QBAR_INERTIA_RESTRICT_FINITE_GALOIS = prove
 (`!(k:A ring) (s':A->bool) (l:num) (v:A->bool) (m:A->bool).
     qbar_setting k /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     prime l /\ valuation_lies_over k (v,m) l
     ==> IMAGE (\g x. if x IN s' then g x else x)
          (group_carrier
            (inertia_group (subfield_generated k {},k) I
               (subring_generated k v) m)) =
         group_carrier
          (inertia_group (subfield_generated k {},
                          subfield_generated k s') I
             (ring_of_integers(subfield_generated k s'))
             (m INTER ring_carrier(ring_of_integers(subfield_generated k
               s'))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [QBAR_SETTING_ALGEBRAIC])
    THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC QBAR_INERTIA_GROUP_RESTRICTION THEN
  MAP_EVERY EXISTS_TAC [`l:num`; `v:A->bool`] THEN ASM_REWRITE_TAC[]);;

let INDUCED_CHARACTER_DEGREES_DIFF_2 = prove
 (`!(G:K group) (H:num->K->bool) (chi:num->K->complex) (a:num->int).
     FINITE(group_carrier G) /\
     (!i. i < 2
          ==> H i subgroup_of G /\
              group_homomorphism
               (subgroup_generated G (H i),unit_group complex_ring) (chi i)) /\
     a 0 = &1 /\ a 1 = --(&1) /\
     Cx(&2) =
     vsum {i | i < 2}
      (\i. Cx(real_of_int(a i)) * inv(Cx(&(CARD(H i)))) *
           vsum (group_carrier G)
            (\x. if group_mul G (group_inv G x) (group_mul G (group_id G) x)
                    IN H i
                 then chi i (group_mul G (group_inv G x)
                                (group_mul G (group_id G) x))
                 else Cx(&0)))
     ==> CARD(group_carrier G) DIV CARD(H 0) =
         2 + CARD(group_carrier G) DIV CARD(H 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < 2
        ==> inv(Cx(&(CARD((H:num->K->bool) i)))) *
            vsum (group_carrier G)
             (\x. if group_mul G (group_inv G x) (group_mul G (group_id G) x)
                     IN H i
                  then (chi:num->K->complex) i
                        (group_mul G (group_inv G x)
                          (group_mul G (group_id G) x))
                  else Cx(&0)) =
            Cx(&(CARD(group_carrier G) DIV CARD(H i)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(chi:num->K->complex) i (group_id G) = Cx(&1)` ASSUME_TAC
    THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBGROUP_GENERATED; UNIT_GROUP; COMPLEX_RING_CLAUSES] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_id G IN (H:num->K->bool) i` ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum (group_carrier G)
       (\x. if group_mul G (group_inv G x) (group_mul G (group_id G) x)
               IN (H:num->K->bool) i
            then (chi:num->K->complex) i
                   (group_mul G (group_inv G x) (group_mul G (group_id G) x))
            else Cx(&0)) =
      vsum (group_carrier G) (\x:K. Cx(&1))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_LINV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL; COMPLEX_MUL_RID] THEN
    MP_TAC(ISPECL [`G:K group`; `(H:num->K->bool) i`] LAGRANGE_THEOREM) THEN
    ASM_REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
    SUBGOAL_THEN `~(CARD((H:num->K->bool) i) = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[CARD_EQ_0; MEMBER_NOT_EMPTY; FINITE_SUBSET; subgroup_of];
      ALL_TAC] THEN
    ASM_SIMP_TAC[DIV_MULT; GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; CX_INJ; REAL_OF_NUM_EQ;
                 COMPLEX_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`; SET_RULE
   `{i:num | i = 0 \/ i = 1} = {0,1}`] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY; ARITH_EQ] THEN
  REWRITE_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`] THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`] THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; VECTOR_ADD_RID; GSYM CX_MUL;
              GSYM CX_ADD; CX_INJ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD] THEN
  REAL_ARITH_TAC);;

let GROUP_HOMOMORPHISM_FACTOR_EPI = prove
 (`!(G:A group) (G':B group) (H:C group) (e:A->B) (rt:A->C) (rF':B->C).
     group_homomorphism(G,G') e /\
     IMAGE e (group_carrier G) = group_carrier G' /\
     group_homomorphism(G,H) rt /\
     (!g. g IN group_carrier G ==> rt g = rF'(e g))
     ==> group_homomorphism(G',H) rF'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[SYM th]) THEN
  REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_IMAGE_2] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[GROUP_ID];
    ASM_MESON_TAC[GROUP_INV];
    ASM_SMT_TAC[GROUP_MUL]]);;

let QBAR_HOM_FACTOR_RESTRICT = prove
 (`!(k:A ring) (H:B group) (rt:(A->A)->B) (s':A->bool) (rF':(A->A)->B).
     qbar_setting k /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,H) rt /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     (!g. g IN group_carrier
               (galois_group(subfield_generated k {},k) I)
          ==> rt g = rF' (\x. if x IN s' then g x else x))
     ==> group_homomorphism
          (galois_group(subfield_generated k {},
                        subfield_generated k s') I,H) rF'`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated k {},(k:A ring)) I`;
    `galois_group(subfield_generated k {},
                  subfield_generated k (s':A->bool)) I`;
    `H:B group`;
    `\(f:A->A) x. if x IN s' then f x else x`; `rt:(A->A)->B`;
    `rF':(A->A)->B`] GROUP_HOMOMORPHISM_FACTOR_EPI) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[]);;

let INERTIA_TWIST_IMAGE_DIM = prove
 (`!(k:A ring) (rt:(A->A)->complex^2^2) (rF':(A->A)->complex^2^2)
    (s':A->bool) l v m.
     qbar_setting k /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     prime l /\ valuation_lies_over k (v,m) l /\
     (!g. g IN group_carrier
               (galois_group(subfield_generated k {},k) I)
          ==> rt g = rF' (\x. if x IN s' then g x else x))
     ==> IMAGE rt (group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m)) =
         IMAGE rF' (group_carrier
           (inertia_group
             (subfield_generated k {},subfield_generated k s') I
             (ring_of_integers (subfield_generated k s'))
             (m INTER ring_carrier
                       (ring_of_integers (subfield_generated k s'))))) /\
         ds_invariants_dim complex_ring
           (inertia_group (subfield_generated k {},k) I
              (subring_generated k v) m) rt =
         ds_invariants_dim complex_ring
           (subgroup_generated
             (galois_group(subfield_generated k {},
                           subfield_generated k s') I)
             (group_carrier
               (inertia_group
                 (subfield_generated k {},subfield_generated k s') I
                 (ring_of_integers (subfield_generated k s'))
                 (m INTER ring_carrier
                       (ring_of_integers (subfield_generated k s'))))))
           rF'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `s':A->bool`; `l:num`; `v:A->bool`;
                   `m:A->bool`] QBAR_INERTIA_RESTRICT_FINITE_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `!t. s SUBSET t /\
          (!x:A->A. x IN t ==> (f:(A->A)->complex^2^2) x = g x)
          ==> IMAGE f s = IMAGE g s`) THEN
    EXISTS_TAC
     `group_carrier(galois_group(subfield_generated k {},(k:A ring))
                    I)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[inertia_group] THEN
      SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of];
      BETA_TAC THEN ASM_SIMP_TAC[]];
    DISCH_TAC THEN MATCH_MP_TAC DS_INVARIANTS_DIM_IMAGE_EQ THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]]);;

let INERTIA_FIXES_ROOTS_OF_UNITY = prove
 (`!(k:A ring) q l v m (g:A->A) (x:A).
     qbar_setting k /\ prime q /\ prime l /\ ~(l = q) /\
     valuation_lies_over k (v,m) l /\
     g IN group_carrier(inertia_group (subfield_generated k {},k) I
                         (subring_generated k v) m) /\
     x IN ring_carrier k /\ ring_pow k x q = ring_1 k
     ==> g x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `l:num`; `v:A->bool`; `m:A->bool`;
                 `g:A->A`] CYCLOTOMIC_CHARACTER_INERTIA_TRIVIAL) THEN
  ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_IMP_NZ] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
      (galois_group(subfield_generated k {},k) I)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:A->A) IN group_carrier(inertia_group
        (subfield_generated k {},k) I (subring_generated k v) m)` THEN
    MATCH_MP_TAC(SET_RULE
     `(s:(A->A)->bool) SUBSET t ==> (x:A->A) IN s ==> x IN t`) THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `z:A`]
    CYCLOTOMIC_CHARACTER_KERNEL_Q) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
  REWRITE_TAC[group_kernel; UNIT_GROUP; EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC(SET_RULE `!s. (x:A) IN s /\ s SUBSET t ==> x IN t`) THEN
  EXISTS_TAC `ring_carrier(subring_generated k {z:A})` THEN CONJ_TAC THENL
   [MATCH_MP_TAC ROOT_OF_UNITY_IN_SUBRING_GENERATED THEN
    EXISTS_TAC `q:num` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ];
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBRING_SUBFIELD_GENERATED; SING_SUBSET; EMPTY_SUBSET] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_SING; NOT_IN_EMPTY]]);;

let INERTIA_RESTRICT_INJ = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (s:A->bool)
    (rF:(A->A)->complex^2^2) q (s':A->bool) l v m.
     qbar_setting k /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     (!g. g IN group_carrier
               (galois_group(subfield_generated k {},k) I)
          ==> r g = rF (\x. if x IN s then g x else x)) /\
     (!g g'. g IN group_carrier
                   (galois_group(subfield_generated k {},
                                 subfield_generated k s) I) /\
             g' IN group_carrier
                    (galois_group(subfield_generated k {},
                                  subfield_generated k s) I) /\
             rF g = rF g'
             ==> g = g') /\
     prime q /\
     ring_carrier
      (subfield_generated k
        (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k})) =
     s' /\
     prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l
     ==> !g1 g2.
           g1 IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) /\
           g2 IN group_carrier
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) /\
           r g1 = r g2
           ==> (\x. if x IN s' then g1 x else x) =
               (\x. if x IN s' then g2 x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g1:A->A`; `g2:A->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:A->A. g IN group_carrier(inertia_group
        (subfield_generated k {},k) I (subring_generated k v) m)
       ==> g IN group_carrier
              (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(SET_RULE
     `(s:(A->A)->bool) SUBSET t ==> (x:A->A) IN s ==> x IN t`) THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
  BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. if x IN s then (g1:A->A) x else x) =
    (\x. if x IN s then g2 x else x)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      let c = snd(strip_forall(concl th)) in
      is_imp c && let t = rand(rand c) in
      is_var t && fst(dest_var t) = "g'")) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:A` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`g1:A->A`; `g2:A->A`; `k:A ring`; `k:A ring`;
     `(s:A->bool) UNION
      {x | x IN ring_carrier k /\ ring_pow (k:A ring) x q = ring_1 k}`]
     RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_GALOIS_GROUP; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SMT_TAC[IN_GALOIS_GROUP; ring_automorphism;
                  RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `x:A` THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A`) THEN BETA_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[INERTIA_FIXES_ROOTS_OF_UNITY]]]);;

let INERTIA_TWIST_CARD = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (s:A->bool)
    (rF:(A->A)->complex^2^2) q (s':A->bool)
    (rt:(A->A)->complex^2^2) (rF':(A->A)->complex^2^2) l v m.
     qbar_setting k /\
     s IN finite_galois_subfields(subfield_generated k {},k) I /\
     (!g. g IN group_carrier
               (galois_group(subfield_generated k {},k) I)
          ==> r g = rF (\x. if x IN s then g x else x)) /\
     (!g g'. g IN group_carrier
                   (galois_group(subfield_generated k {},
                                 subfield_generated k s) I) /\
             g' IN group_carrier
                    (galois_group(subfield_generated k {},
                                  subfield_generated k s) I) /\
             rF g = rF g'
             ==> g = g') /\
     prime q /\
     ring_carrier
      (subfield_generated k
        (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k})) =
     s' /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     (!g. g IN group_carrier
               (galois_group(subfield_generated k {},k) I)
          ==> rt g = rF' (\x. if x IN s' then g x else x)) /\
     (!g. g IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                  (subring_generated k v) m)
          ==> rt g = r g) /\
     prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l
     ==> FINITE(group_carrier
           (inertia_group
             (subfield_generated k {},subfield_generated k s') I
             (ring_of_integers (subfield_generated k s'))
             (m INTER ring_carrier
                       (ring_of_integers (subfield_generated k s'))))) /\
         CARD(group_carrier
           (inertia_group
             (subfield_generated k {},subfield_generated k s') I
             (ring_of_integers (subfield_generated k s'))
             (m INTER ring_carrier
                       (ring_of_integers (subfield_generated k s'))))) =
         CARD(IMAGE rt (group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group(subfield_generated k {},
                  subfield_generated k (s':A->bool)) I)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      UNDISCH_TAC `(s':A->bool) IN
        finite_galois_subfields(subfield_generated k {},k) I` THEN
      REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[inertia_group] THEN
      SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rt:(A->A)->complex^2^2`;
    `rF':(A->A)->complex^2^2`; `s':A->bool`; `l:num`; `v:A->bool`;
    `m:A->bool`] INERTIA_TWIST_IMAGE_DIM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`; `l:num`; `v:A->bool`;
                 `m:A->bool`] QBAR_INERTIA_RESTRICT_FINITE_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  BETA_TAC THEN
  X_GEN_TAC `g1:A->A` THEN DISCH_TAC THEN
  X_GEN_TAC `g2:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g:A->A. g IN group_carrier(inertia_group
        (subfield_generated k {},k) I (subring_generated k v) m)
       ==> (rF':(A->A)->complex^2^2) (\x. if x IN s' then g x else x) =
           (r:(A->A)->complex^2^2) g`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:A->A) IN group_carrier
        (galois_group(subfield_generated k {},k) I)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(g:A->A) IN group_carrier(inertia_group
          (subfield_generated k {},k) I (subring_generated k v) m)` THEN
      MATCH_MP_TAC(SET_RULE
       `(s:(A->A)->bool) SUBSET t ==> (x:A->A) IN s ==> x IN t`) THEN
      REWRITE_TAC[inertia_group] THEN
      SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of];
      ASM_SMT_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `s:A->bool`;
    `rF:(A->A)->complex^2^2`; `q:num`; `s':A->bool`; `l:num`; `v:A->bool`;
    `m:A->bool`] INERTIA_RESTRICT_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NUMBER_FIELD_PRIMES_OVER_CONJUGATE = prove
 (`!(L:A ring) l P P'.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     prime l /\
     prime_ideal (ring_of_integers L) P /\ ring_of_num L l IN P /\
     prime_ideal (ring_of_integers L) P' /\ ring_of_num L l IN P'
     ==> ?f. f IN group_carrier
                 (galois_group(subfield_generated L {},L) I) /\
             IMAGE f P = P'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE THEN
  EXISTS_TAC `ideal_generated
    (ring_of_integers (subfield_generated L {}))
    {ring_of_num (L:A ring) l}` THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)]);;

let NUMBER_FIELD_INERTIA_CARD_OVER_PRIME = prove
 (`!(L:A ring) l P P'.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     prime l /\
     prime_ideal (ring_of_integers L) P /\ ring_of_num L l IN P /\
     prime_ideal (ring_of_integers L) P' /\ ring_of_num L l IN P'
     ==> CARD(group_carrier
               (inertia_group(subfield_generated L {},L) I
                  (ring_of_integers L) P')) =
         CARD(group_carrier
               (inertia_group(subfield_generated L {},L) I
                  (ring_of_integers L) P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `l:num`; `P:A->bool`; `P':A->bool`]
    NUMBER_FIELD_PRIMES_OVER_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  SUBGOAL_THEN
   `subring_generated L (ring_carrier(ring_of_integers L)) =
    ring_of_integers (L:A ring)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED_BY_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (L:A ring) {}`;
    `L:A ring`;
    `ring_of_integers(L:A ring)`; `f:A->A`; `P:A->bool`]
    INERTIA_GROUP_CONJUGATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    MAP_EVERY X_GEN_TAC [`x:A->A`; `y:A->A`] THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN STRIP_TAC THEN
    X_GEN_TAC `z:A` THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `inverse (f:A->A)` o SPEC `(f:A->A) z`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group(subfield_generated L {},
                  (L:A ring)) I)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      ASM_MESON_TAC[number_field];
      REWRITE_TAC[inertia_group] THEN
      SMT_TAC[SUBGROUP_SUBGROUP_GENERATED; subgroup_of]]]);;

let FINITE_GALOIS_SUBFIELD_NUMBER_FIELD = prove
 (`!(k:A ring) (s':A->bool).
     qbar_setting k /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I
     ==> number_field (subfield_generated k s') /\
         galois_extension
          (subfield_generated (subfield_generated k s')
             {},
           subfield_generated k s') I /\
         FINITE(group_carrier(galois_group(subfield_generated k {},
                                subfield_generated k s') I))`,
  REWRITE_TAC[qbar_setting; finite_galois_subfields; IN_ELIM_THM;
              PRIME_SUBFIELD_SUBFIELD_GENERATED; number_field] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FINITE_GALOIS_GROUP] THEN
  ASM_REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED]);;

let INERTIA_TWIST_DIM_AVERAGE = prove
 (`!(k:A ring) (rt:(A->A)->complex^2^2) (rF':(A->A)->complex^2^2)
    (s':A->bool) (l:num) (v:A->bool) (m:A->bool).
     qbar_setting k /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     prime l /\ valuation_lies_over k (v,m) l /\
     group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group complex_ring) rt /\
     (!g. g IN group_carrier
               (galois_group(subfield_generated k {},k) I)
          ==> rt g = rF' (\x. if x IN s' then g x else x))
     ==> Cx(&(ds_invariants_dim complex_ring
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m) rt)) =
         inv(Cx(&(CARD(group_carrier
           (inertia_group
             (subfield_generated k {},subfield_generated k s') I
             (ring_of_integers (subfield_generated k s'))
             (m INTER ring_carrier
                (ring_of_integers (subfield_generated k s')))))))) *
         vsum (group_carrier
           (inertia_group
             (subfield_generated k {},subfield_generated k s') I
             (ring_of_integers (subfield_generated k s'))
             (m INTER ring_carrier
                (ring_of_integers (subfield_generated k s')))))
          (\t. ring_matrix_trace complex_ring (rF' t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `rt:(A->A)->complex^2^2`;
    `rF':(A->A)->complex^2^2`; `s':A->bool`; `l:num`; `v:A->bool`;
    `m:A->bool`] INERTIA_TWIST_IMAGE_DIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  MATCH_MP_TAC DS_INVARIANTS_DIM_AVERAGE THEN
  REPEAT CONJ_TAC THENL
  [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
   MATCH_MP_TAC FINITE_SUBSET THEN
   EXISTS_TAC `group_carrier (galois_group (subfield_generated k
     {},subfield_generated (k:A ring) s') I)` THEN
   CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_SUBFIELD_NUMBER_FIELD];
    REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
   MATCH_MP_TAC QBAR_HOM_FACTOR_RESTRICT THEN
   EXISTS_TAC `rt:(A->A)->complex^2^2` THEN ASM_REWRITE_TAC[]]);;

let INERTIA_CONJ_CHAR_INVARIANT = prove
 (`!(h:A->B) k l b (chi:(B->B)->complex) Q g.
     group_homomorphism(galois_group(k,l) h,unit_group complex_ring) chi /\
     FINITE(group_carrier(galois_group(k,l) h)) /\
     subring_generated l (ring_carrier b) = b /\
     (!f. f IN group_carrier(galois_group(k,l) h)
          ==> IMAGE f (ring_carrier b) SUBSET ring_carrier b) /\
     ring_ideal b Q /\ g IN group_carrier(galois_group(k,l) h)
     ==> CARD(group_carrier(inertia_group(k,l) h b (IMAGE g Q))) =
         CARD(group_carrier(inertia_group(k,l) h b Q)) /\
         ((!s. s IN group_carrier(inertia_group(k,l) h b (IMAGE g Q))
               ==> chi s = Cx(&1)) <=>
          (!s. s IN group_carrier(inertia_group(k,l) h b Q)
               ==> chi s = Cx(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B ring`; `g:B->B`;
                 `Q:B->bool`] INERTIA_GROUP_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(galois_group(k,l) (h:A->B))
         ==> inverse x IN group_carrier(galois_group(k,l) h)) /\
    (!x y. x IN group_carrier(galois_group(k,l) h) /\
           y IN group_carrier(galois_group(k,l) h)
           ==> x o y IN group_carrier(galois_group(k,l) h)) /\
    (!x. x IN group_carrier(galois_group(k,l) h)
         ==> x permutes ring_carrier l) /\
    group_carrier(inertia_group(k,l) h b Q) SUBSET
    group_carrier(galois_group(k,l) h)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP_INVERSE; inertia_group;
                GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
    CONJ_TAC THENL
     [MESON_TAC[GROUP_MUL; CONJUNCT2 GALOIS_GROUP];
      SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:B->B) o inverse g = I /\ inverse g o g = I`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[PERMUTES_INVERSES_o]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[FINITE_SUBSET]] THEN
    MAP_EVERY X_GEN_TAC [`s:B->B`; `t:B->B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
      `\u:B->B. inverse(g:B->B) o u o g`) THEN
    BETA_TAC THEN REWRITE_TAC[o_ASSOC] THEN ASM_REWRITE_TAC[I_O_ID] THEN
    REWRITE_TAC[GSYM o_ASSOC] THEN ASM_REWRITE_TAC[I_O_ID];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN BETA_TAC THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(k,l) (h:A->B))
        ==> (chi:(B->B)->complex)(g o s o inverse g) = chi s`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `group_homomorphism(galois_group(k,l) (h:A->B),unit_group complex_ring)
        (chi:(B->B)->complex)` THEN
    REWRITE_TAC[group_homomorphism; UNIT_GROUP; COMPLEX_RING_CLAUSES;
                CONJUNCT2 GALOIS_GROUP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(chi:(B->B)->complex) g * chi(inverse g) = Cx(&1)`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS `(chi:(B->B)->complex)((g:B->B) o inverse g)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(!s:B->B. p0 s ==> (a0 s <=> b0 s))
    ==> ((!s. p0 s ==> a0 s) <=> (!s. p0 s ==> b0 s))`) THEN
  X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `s IN group_carrier(galois_group(k,l) (h:A->B))`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM SET_TAC[]);;

let SUBFIELD_PRIME_BELOW_EXISTS = prove
 (`!(l:B ring) (e:B->bool) (v:B->bool).
     e subfield_of l /\
     prime_ideal (ring_of_integers (subring_generated l e)) v
     ==> ?Q. prime_ideal (ring_of_integers l) Q /\
             {x | x IN ring_carrier(ring_of_integers(subring_generated l e))
                 /\
                  x IN Q} = v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated l e,l) (I:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REWRITE_RULE[GSYM I_DEF] RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers(subring_generated l e),l) (I:B->B)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o LAND_CONV) [ring_of_integers]
       THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(subring_generated l e):B ring`;
                 `ring_of_integers l:B ring`; `I:B->B`; `v:B->bool`]
         INTEGRAL_EXTENSION_LYING_OVER) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(subring_generated l e):B ring`;
                   `l:B ring`; `I:B->B`;
                   `ring_carrier(ring_of_integers l):B->bool`; `y:B`]
           INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_INTEGRAL_ELEMENT] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[ring_homomorphism; RING_HOMOMORPHISM_RING_OF_INTEGERS];
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN
     `ring_0(ring_of_integers l) =
      ring_0(ring_of_integers(subring_generated l e)):B`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED];
      ASM_MESON_TAC[PRIME_IMP_RING_IDEAL; ring_ideal]]]);;

let FIXED_FIELD_SUBRING_GALOIS = prove
 (`!(L:A ring) (H:(A->A)->bool).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     H subgroup_of galois_group(subfield_generated L {},L) I
     ==> fixed_field L H subfield_of L /\
         subring_generated L (fixed_field L H) =
         subfield_generated L (fixed_field L H) /\
         galois_extension(subring_generated L (fixed_field L H),L) I /\
         group_carrier(galois_group
           (subring_generated L (fixed_field L H),L) I) = H /\
         ring_carrier(subfield_generated L {}) SUBSET
         ring_carrier(subring_generated L (fixed_field L H))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (L:A ring) {}`;
    `L:A ring`] GALOIS_CORRESPONDENCE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `H:(A->A)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN STRIP_TAC THEN
  SUBGOAL_THEN `subring_generated L (fixed_field L H) =
    subfield_generated (L:A ring) (fixed_field L H)` ASSUME_TAC THENL
  [ASM_MESON_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
     CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
   MAP_EVERY EXISTS_TAC [`I:A->A`;
     `subfield_generated (L:A ring) {}`] THEN
   ASM_REWRITE_TAC[IMAGE_I];
   ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]]);;

let INERTIA_GROUP_BASE_SUBSET = prove
 (`!(k:A ring) (K:A ring) b m.
        ring_carrier(subfield_generated k {}) SUBSET ring_carrier K
        ==> group_carrier(inertia_group(K,k) I b m) SUBSET
            group_carrier
             (inertia_group(subfield_generated k {},k) I b m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(K,k) (I:A->A)) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; SUBSET; IN_ELIM_THM; I_THM] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[inertia_group] THEN
  ABBREV_TAC
   `GQ = galois_group(subfield_generated k {},k) (I:A->A)` THEN
  ABBREV_TAC `GF = galois_group(K,k) (I:A->A)` THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `group_carrier
     (subgroup_generated GQ
       {g:A->A | g IN group_carrier GQ /\ IMAGE g m = m /\
                 !x. x IN ring_carrier b ==> ring_sub k (g x) x IN m}) INTER
    group_carrier GF` THEN
  REWRITE_TAC[INTER_SUBSET] THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `group_carrier GQ INTER
        {g:A->A | g IN group_carrier GQ /\ IMAGE g m = m /\
                  !x. x IN ring_carrier b ==> ring_sub k (g x) x IN m}` THEN
      REWRITE_TAC[SUBGROUP_GENERATED_SUBSET_CARRIER] THEN ASM SET_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; INTER_SUBSET] THEN
  MAP_EVERY EXPAND_TAC ["GQ"; "GF"] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2 GALOIS_GROUP;
              IN_INTER] THEN
  MAP_EVERY (fun gr -> MP_TAC(ISPEC gr GROUP_ID) THEN
                       MP_TAC(ISPEC gr GROUP_INV) THEN
                       MP_TAC(ISPEC gr GROUP_MUL))
   [`subgroup_generated (galois_group(subfield_generated k {},k) I)
      {g:A->A | g IN
           group_carrier (galois_group (subfield_generated k {},k) I) /\
           IMAGE g m = m /\
           (!x. x IN ring_carrier b ==> ring_sub k (g x) x IN m)}`;
    `galois_group(K,k) (I:A->A)`] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2 GALOIS_GROUP] THEN
  SIMP_TAC[]);;

let ARTIN_RAMIFICATION_ALL_PRIMES = prove
 (`!(L:A ring) (H:(A->A)->bool) (chi:(A->A)->complex) (K:A ring)
    (f:A->bool).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     H subgroup_of galois_group(subfield_generated L {},L) I /\
     group_homomorphism
      (subgroup_generated
         (galois_group(subfield_generated L {},L) I) H,
       unit_group complex_ring) chi /\
     K = subring_generated L (fixed_field L H) /\
     (!P. prime_ideal (ring_of_integers K) P /\ ~(P = {ring_0 K})
          ==> (f SUBSET P <=>
               ~(!s. s IN group_carrier
                       (inertia_group(K,L) I (ring_of_integers L)
                         (@Q. prime_ideal (ring_of_integers L) Q /\
                              IMAGE I P SUBSET Q))
                     ==> chi s = Cx(&1))))
     ==> !v. prime_ideal (ring_of_integers K) v /\ ~(v = {ring_0 K})
             ==> (f SUBSET v <=>
                  ~(!Q. prime_ideal (ring_of_integers L) Q /\ v SUBSET Q
                        ==> (!g. g IN group_carrier
                                   (inertia_group(K,L) I
                                      (ring_of_integers L) Q)
                                 ==> chi g = Cx(&1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  MP_TAC(ISPECL [`L:A ring`; `H:(A->A)->bool`]
    FIXED_FIELD_SUBRING_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C el (CONJUNCTS th))
    [0; 2; 3]) THEN
  SUBGOAL_THEN `group_homomorphism(galois_group(subring_generated L
    (fixed_field L H),L) I,unit_group complex_ring)
    (chi:(A->A)->complex)` ASSUME_TAC THENL
  [UNDISCH_TAC `group_homomorphism(subgroup_generated
     (galois_group(subfield_generated L {},L) I) H,
     unit_group complex_ring) (chi:(A->A)->complex)` THEN
   ASM_SIMP_TAC[group_homomorphism; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
     CONJUNCT2 SUBGROUP_GENERATED; CONJUNCT2 GALOIS_GROUP];
   ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (H:(A->A)->bool)` ASSUME_TAC THENL
  [MATCH_MP_TAC FINITE_SUBSET THEN
   EXISTS_TAC `group_carrier(galois_group(subfield_generated L {},
     (L:A ring)) I)` THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_MESON_TAC[number_field];
    ASM_SMT_TAC[subgroup_of]];
   ALL_TAC] THEN
  X_GEN_TAC `v:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A->bool`) THEN ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `fixed_field L (H:(A->A)->bool)`; `v:A->bool`]
    SUBFIELD_PRIME_BELOW_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q1:A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Qs = @Q. prime_ideal (ring_of_integers L) Q /\
    v SUBSET (Q:A->bool)` THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers L) Qs /\ v SUBSET (Qs:A->bool)`
  STRIP_ASSUME_TAC THENL
  [EXPAND_TAC "Qs" THEN CONV_TAC SELECT_CONV THEN
   EXISTS_TAC `Q1:A->bool` THEN ASM_REWRITE_TAC[] THEN
   FIRST_X_ASSUM(MP_TAC o check ((=) `v:A->bool` o rhs o concl)) THEN
   SET_TAC[];
   ALL_TAC] THEN
  EQ_TAC THENL
  [DISCH_TAC THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
   MP_TAC(ISPECL [`I:A->A`; `subring_generated L (fixed_field L
     (H:(A->A)->bool))`; `L:A ring`; `v:A->bool`; `Qs:A->bool`;
     `Q:A->bool`] NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
   ASM_REWRITE_TAC[IMAGE_I] THEN
   DISCH_THEN(X_CHOOSE_THEN `sg:A->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
   MP_TAC(ISPECL [`I:A->A`; `subring_generated L (fixed_field L
     (H:(A->A)->bool))`; `L:A ring`; `ring_of_integers (L:A ring)`;
     `chi:(A->A)->complex`; `Qs:A->bool`; `sg:A->A`]
     INERTIA_CONJ_CHAR_INVARIANT) THEN
   ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
    TRY(REWRITE_TAC[ring_of_integers; SUBRING_GENERATED_BY_SUBRING_GENERATED]
        THEN NO_TAC) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o
      check ((=) `H:(A->A)->bool` o rhs o concl)) THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[CONJUNCT2 th])];
   DISCH_THEN(MP_TAC o SPEC `Qs:A->bool`) THEN ASM_REWRITE_TAC[]]);;

let SUBGROUP_OF_SUBSET_CARD_DIVIDES = prove
 (`!G h1 h2:A->bool.
     h1 subgroup_of G /\ h2 subgroup_of G /\ h1 SUBSET h2 /\ FINITE h2
     ==> CARD h1 divides CARD h2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (h2:A->bool)`; `h1:A->bool`]
    LAGRANGE_THEOREM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED]);;

let GALOIS_GROUP_SUBGROUP_OF_BASE = prove
 (`!(L:A ring) (K:A ring) (k0:A ring) h.
     h subgroup_of galois_group(K,L) I /\
     h SUBSET group_carrier(galois_group(k0,L) I)
     ==> h subgroup_of galois_group(k0,L) I`,
  REWRITE_TAC[subgroup_of; CONJUNCT2 GALOIS_GROUP] THEN MESON_TAC[]);;

let TAME_CLAUSE_ALL_PRIMES = prove
 (`!(L:A ring) (H:(A->A)->bool) (K:A ring) (f:A->bool) (l:num)
    (P0:A->bool).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     H subgroup_of galois_group(subfield_generated L {},L) I /\
     K = subring_generated L (fixed_field L H) /\
     prime l /\ prime_ideal (ring_of_integers L) P0 /\
     ring_of_num L l IN P0 /\
     coprime(CARD(group_carrier(inertia_group
       (subfield_generated L {},L) I (ring_of_integers L) P0)),l) /\
     (!P p. prime p /\ prime_ideal (ring_of_integers K) P /\
            ~(P = {ring_0 K}) /\
            ring_of_num (ring_of_integers K) p IN P /\
            coprime(CARD(group_carrier
              (inertia_group(K,L) I (ring_of_integers L)
                 (@Q. prime_ideal (ring_of_integers L) Q /\
                      IMAGE I P SUBSET Q))),p)
            ==> ~(f SUBSET ideal_pow (ring_of_integers K) P 2))
     ==> !v. prime_ideal (ring_of_integers K) v /\ ring_of_num K l IN v
             ==> ~(f SUBSET ideal_pow (ring_of_integers K) v 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  MP_TAC(ISPECL [`L:A ring`; `H:(A->A)->bool`]
    FIXED_FIELD_SUBRING_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY (ASSUME_TAC o C el (CONJUNCTS th))
    [0; 4]) THEN
  X_GEN_TAC `v:A->bool` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_SUBRING_GENERATED]) THEN
  SUBGOAL_THEN `ring_of_num (ring_of_integers (subring_generated L
      (fixed_field L H))) = ring_of_num (L:A ring)` ASSUME_TAC THENL
  [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED];
   ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN CONJ_TAC THENL
  [DISCH_THEN SUBST_ALL_TAC THEN
   RULE_ASSUM_TAC(REWRITE_RULE[IN_SING; NOT_IN_EMPTY;
                               CONJUNCT2 SUBRING_GENERATED]) THEN
   ASM_MESON_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; PRIME_0];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `fixed_field L (H:(A->A)->bool)`; `v:A->bool`]
    SUBFIELD_PRIME_BELOW_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q1:A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Qs = @Q. prime_ideal (ring_of_integers L) Q /\
    v SUBSET (Q:A->bool)` THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers L) Qs /\ v SUBSET (Qs:A->bool)`
  STRIP_ASSUME_TAC THENL
  [EXPAND_TAC "Qs" THEN CONV_TAC SELECT_CONV THEN
   EXISTS_TAC `Q1:A->bool` THEN ASM_REWRITE_TAC[] THEN
   FIRST_X_ASSUM(MP_TAC o check ((=) `v:A->bool` o rhs o concl)) THEN
   SET_TAC[];
   ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `l:num`; `P0:A->bool`; `Qs:A->bool`]
    NUMBER_FIELD_INERTIA_CARD_OVER_PRIME) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC COPRIME_DIVISORS THEN
  MAP_EVERY EXISTS_TAC [`CARD(group_carrier(inertia_group
    (subfield_generated L {},L) I (ring_of_integers L)
    (P0:A->bool)))`; `l:num`] THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC
    SUBGROUP_OF_SUBSET_CARD_DIVIDES THEN
  EXISTS_TAC `galois_group(subfield_generated L {},L) (I:A->A)` THEN
  REPEAT CONJ_TAC THENL
  [MATCH_MP_TAC GALOIS_GROUP_SUBGROUP_OF_BASE THEN
   EXISTS_TAC `subring_generated L (fixed_field L (H:(A->A)->bool))` THEN
   CONJ_TAC THENL
   [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `group_carrier(inertia_group(subfield_generated L
      {},L) I (ring_of_integers L) (Qs:A->bool))` THEN
    ASM_SIMP_TAC[INERTIA_GROUP_BASE_SUBSET] THEN
    REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
   REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED];
   ASM_SIMP_TAC[INERTIA_GROUP_BASE_SUBSET];
   MATCH_MP_TAC FINITE_SUBSET THEN
   EXISTS_TAC `group_carrier(galois_group(subfield_generated L {},
     (L:A ring)) I)` THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_SMT_TAC[number_field];
    REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]]]);;

let QBAR_VALUATION_PRIME_RESTRICT = prove
 (`!(k:A ring) (s':A->bool) (l:num) (v:A->bool) (m:A->bool).
     qbar_setting k /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     prime l /\ valuation_lies_over k (v,m) l
     ==> prime_ideal (ring_of_integers (subfield_generated k s'))
           (m INTER ring_carrier(ring_of_integers(subfield_generated k s')))
         /\
         ring_of_num (subfield_generated k s') l IN
           (m INTER ring_carrier(ring_of_integers(subfield_generated k s')))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [QBAR_SETTING_ALGEBRAIC]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`;
    `s':A->bool`] QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; IN_INTER;
    RING_OF_NUM_SUBFIELD_GENERATED] THEN
  CONJ_TAC THENL
  [FIRST_X_ASSUM(MP_TAC o SPEC `&l:int` o check (is_forall o concl)) THEN
   REWRITE_TAC[RING_OF_INT_OF_NUM; INT_DIVIDES_REFL];
   MP_TAC(ISPECL [`ring_of_integers(subfield_generated k (s':A->bool))`;
     `l:num`] RING_OF_NUM) THEN
   REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED;
     RING_OF_NUM_SUBFIELD_GENERATED]]);;

let TWIST_TAME_RELATION_INERTIA_STEP = prove
 (`!(k:A ring) (s':A->bool) (G':(A->A)group) (H:(A->A)->bool)
    (chi:(A->A)->complex) (K:A ring) (f:A->bool) (l:num) (v:A->bool)
    (m:A->bool).
     qbar_setting k /\
     s' IN finite_galois_subfields(subfield_generated k {},k) I /\
     G' = galois_group(subfield_generated k {},
                       subfield_generated k s') I /\
     H subgroup_of G' /\
     group_homomorphism(subgroup_generated G' H,unit_group complex_ring)
       chi /\
     K = subring_generated (subfield_generated k s')
           (fixed_field (subfield_generated k s') H) /\
     ring_ideal (ring_of_integers K) f /\ ~(f = {ring_0 K}) /\
     (!P. prime_ideal (ring_of_integers K) P /\ ~(P = {ring_0 K})
          ==> (f SUBSET P <=>
               ~(!s. s IN group_carrier
                       (inertia_group(K,subfield_generated k s') I
                          (ring_of_integers (subfield_generated k s'))
                          (@Q. prime_ideal
                                 (ring_of_integers (subfield_generated k s'))
                                 Q /\
                               IMAGE I P SUBSET Q))
                     ==> chi s = Cx(&1)))) /\
     (!P p. prime p /\ prime_ideal (ring_of_integers K) P /\
            ~(P = {ring_0 K}) /\
            ring_of_num (ring_of_integers K) p IN P /\
            coprime(CARD(group_carrier
              (inertia_group(K,subfield_generated k s') I
                 (ring_of_integers (subfield_generated k s'))
                 (@Q. prime_ideal (ring_of_integers (subfield_generated k s'))
                        Q /\
                      IMAGE I P SUBSET Q))),p)
            ==> ~(f SUBSET ideal_pow (ring_of_integers K) P 2)) /\
     prime l /\ valuation_lies_over k (v,m) l /\
     coprime(CARD(group_carrier(inertia_group
       (subfield_generated k {},subfield_generated k s') I
       (ring_of_integers (subfield_generated k s'))
       (m INTER ring_carrier (ring_of_integers (subfield_generated k s'))))),
       l)
     ==> Cx(&(CARD(group_carrier G') DIV CARD H)) -
         inv(Cx(&(CARD(group_carrier(inertia_group
           (subfield_generated k {},subfield_generated k s') I
           (ring_of_integers (subfield_generated k s'))
           (m INTER ring_carrier
              (ring_of_integers (subfield_generated k s')))))))) *
         vsum (group_carrier(inertia_group
           (subfield_generated k {},subfield_generated k s') I
           (ring_of_integers (subfield_generated k s'))
           (m INTER ring_carrier
              (ring_of_integers (subfield_generated k s')))))
          (\tu. inv(Cx(&(CARD H))) *
                vsum (group_carrier G')
                 (\x. if group_mul G' (group_inv G' x) (group_mul G' tu x)
                         IN H
                      then chi(group_mul G' (group_inv G' x)
                                 (group_mul G' tu x))
                      else Cx(&0))) =
         Cx(&(index l (num_of_int(abs(number_field_discriminant K)) *
                       ideal_norm (ring_of_integers K) f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`]
    FINITE_GALOIS_SUBFIELD_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`; `l:num`; `v:A->bool`;
    `m:A->bool`] QBAR_VALUATION_PRIME_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k (s':A->bool)`; `H:(A->A)->bool`;
    `chi:(A->A)->complex`;
    `subring_generated (subfield_generated k s')
       (fixed_field (subfield_generated k s') (H:(A->A)->bool))`;
    `f:A->bool`] ARTIN_RAMIFICATION_ALL_PRIMES) THEN
  ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k (s':A->bool)`; `H:(A->A)->bool`;
    `subring_generated (subfield_generated k s')
       (fixed_field (subfield_generated k s') (H:(A->A)->bool))`;
    `f:A->bool`; `l:num`;
    `m INTER ring_carrier(ring_of_integers(subfield_generated k
       (s':A->bool)))`] TAME_CLAUSE_ALL_PRIMES) THEN
  ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k (s':A->bool)`;
    `subring_generated (subfield_generated k s')
       (fixed_field (subfield_generated k s') (H:(A->A)->bool))`;
    `galois_group(subfield_generated k {},
       subfield_generated k (s':A->bool)) I`;
    `H:(A->A)->bool`; `chi:(A->A)->complex`; `f:A->bool`; `l:num`;
    `m INTER ring_carrier(ring_of_integers(subfield_generated k
       (s':A->bool)))`]
    CODIM_INDUCED_EQ_FACTORIZATION_DISCR_MUL_ABS_NORM_OF_TAME) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let TWIST_TAME_RELATION_ALGEBRA = prove
 (`!(IF:(A->A)->bool) (tr:(A->A)->complex) (av:num->(A->A)->complex)
    (a:num->int) (dd:num) (d0:num) (d1:num) (i0:num) (i1:num).
     FINITE IF /\ a 0 = &1 /\ a 1 = --(&1) /\
     (!tu. tu IN IF
           ==> tr tu = vsum {i | i < 2} (\i. Cx(real_of_int(a i)) * av i tu)) /\
     Cx(&dd) = inv(Cx(&(CARD IF))) * vsum IF tr /\
     Cx(&d0) - inv(Cx(&(CARD IF))) * vsum IF (av 0) = Cx(&i0) /\
     Cx(&d1) - inv(Cx(&(CARD IF))) * vsum IF (av 1) = Cx(&i1) /\
     d0 = 2 + d1
     ==> i0 + dd = 2 + i1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vsum IF (tr:(A->A)->complex) =
    vsum IF (av 0) - vsum IF ((av:num->(A->A)->complex) 1)` ASSUME_TAC THENL
  [ASM_SIMP_TAC[GSYM VSUM_SUB] THEN MATCH_MP_TAC VSUM_EQ THEN
   X_GEN_TAC `tu:A->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
   SUBGOAL_THEN `{i:num | i < 2} = {0,1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
   SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
     NOT_IN_EMPTY; ARITH_EQ] THEN
   ASM_REWRITE_TAC[VECTOR_ADD_RID; int_neg_th; int_of_num_th; CX_NEG] THEN
   CONV_TAC COMPLEX_RING;
   ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&(i0 + dd)) = Cx(&(2 + i1))` MP_TAC THENL
  [ALL_TAC; REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]] THEN
  MAP_EVERY UNDISCH_TAC
   [`Cx(&dd) = inv(Cx(&(CARD(IF:(A->A)->bool)))) * vsum IF tr`;
    `Cx(&d0) - inv(Cx(&(CARD(IF:(A->A)->bool)))) *
       vsum IF ((av:num->(A->A)->complex) 0) = Cx(&i0)`;
    `Cx(&d1) - inv(Cx(&(CARD(IF:(A->A)->bool)))) *
       vsum IF ((av:num->(A->A)->complex) 1) = Cx(&i1)`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; CX_ADD] THEN CONV_TAC COMPLEX_RING);;

let RESIDUAL_GL2_F3_TWIST_TAME_RELATION_UNFOLDED =
  let subv v = FIRST_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = v)) in
  let IFt = `group_carrier(inertia_group
     (subfield_generated k {},subfield_generated (k:A ring) s') I
     (ring_of_integers (subfield_generated k s'))
     (m INTER ring_carrier (ring_of_integers (subfield_generated k s'))))` in
  let inst01 n = ASSUM_LIST(fun ths -> MAP_EVERY STRIP_ASSUME_TAC
     (mapfilter (fun th -> MATCH_MP th (ARITH_RULE n)) ths)) in
  let tr12 = prove
   (`ring_matrix_trace complex_ring (ring_matrix_1 complex_ring:complex^2^2) =
     Cx(&2)`,
    REWRITE_TAC[ring_matrix_trace; ring_matrix_1; DIMINDEX_2] THEN
    SUBGOAL_THEN `1..2 = {1,2}` SUBST1_TAC THENL
    [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_INSERT; NOT_IN_EMPTY] THEN ARITH_TAC;
     ALL_TAC] THEN
    SIMP_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
      NOT_IN_EMPTY; ARITH_EQ] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; LE_REFL; ARITH_RULE `1 <= 2`] THEN
    REWRITE_TAC[GSYM CX_ADD; CX_INJ] THEN REAL_ARITH_TAC) in
  prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (s:A->bool)
   (rF:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
   (rt:(A->A)->complex^2^2) (s':A->bool) (G':(A->A)group)
   (rF':(A->A)->complex^2^2) (H':num->(A->A)->bool)
   (chi':num->(A->A)->complex) (a:num->int) (K:num->A ring)
   (f:num->A->bool).
    qbar_setting k /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) r /\
    s IN finite_galois_subfields(subfield_generated k {},k) I /\
    (!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
         ==> r g = rF (\x. if x IN s then g x else x)) /\
    (!g g'. g IN group_carrier
                  (galois_group(subfield_generated k {},
                                subfield_generated k s) I) /\
            g' IN group_carrier
                   (galois_group(subfield_generated k {},
                                 subfield_generated k s) I) /\
            rF g = rF g'
            ==> g = g') /\
    prime q /\ dirichlet_character q dchi /\
    rt = (\g. ring_matrix_mul complex_ring
                (ring_matrix_scalar complex_ring
                   (dchi(num_of_int(cyclotomic_character k q g))))
                (r g)) /\
    s' IN finite_galois_subfields(subfield_generated k {},k) I /\
    ring_carrier
     (subfield_generated k
       (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k})) =
    s' /\
    G' = galois_group(subfield_generated k {},
                      subfield_generated k s') I /\
    rF' = (\g. ring_matrix_mul complex_ring
                (ring_matrix_scalar complex_ring
                  (dchi(num_of_int(cyclotomic_character k q g))))
                (rF (\x. if x IN s then g x else x))) /\
    (!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
         ==> rt g = rF' (\x. if x IN s' then g x else x)) /\
    (!i. i < 2
         ==> H' i subgroup_of G' /\
             group_homomorphism
              (subgroup_generated G' (H' i),unit_group complex_ring)
              (chi' i)) /\
    a 0 = &1 /\ a 1 = --(&1) /\
    (!g. g IN group_carrier G'
         ==> ring_matrix_trace complex_ring (rF' g) =
             vsum {i | i < 2}
              (\i. Cx(real_of_int(a i)) *
                   inv(Cx(&(CARD(H' i)))) *
                   vsum (group_carrier G')
                    (\x. if group_mul G' (group_inv G' x) (group_mul G' g x)
                            IN H' i
                         then chi' i (group_mul G' (group_inv G' x)
                                        (group_mul G' g x))
                         else Cx(&0)))) /\
    (!i. K i = subring_generated (subfield_generated k s')
                 (fixed_field (subfield_generated k s') (H' i))) /\
    (!i. i < 2
         ==> ring_ideal (ring_of_integers (K i)) (f i) /\
             ~(f i = {ring_0 (K i)}) /\
             (!P. prime_ideal (ring_of_integers (K i)) P /\
                  ~(P = {ring_0 (K i)})
                  ==> (f i SUBSET P <=>
                       ~(!s. s IN group_carrier
                         (inertia_group(K i,subfield_generated k s') I
                           (ring_of_integers (subfield_generated k s'))
                           (@Q. prime_ideal (ring_of_integers
                                  (subfield_generated k s')) Q /\
                                IMAGE I P SUBSET Q))
                         ==> chi' i s = Cx(&1)))) /\
             (!P p. prime p /\ prime_ideal (ring_of_integers (K i)) P /\
                    ~(P = {ring_0 (K i)}) /\
                    ring_of_num (ring_of_integers (K i)) p IN P /\
                    coprime(CARD(group_carrier
                      (inertia_group(K i,subfield_generated k s') I
                         (ring_of_integers (subfield_generated k s'))
                         (@Q. prime_ideal
                                (ring_of_integers (subfield_generated k s'))
                                Q /\
                              IMAGE I P SUBSET Q))),p)
                    ==> ~(f i SUBSET ideal_pow (ring_of_integers (K i)) P 2)))
    ==> !l v m.
          prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
          coprime(CARD(IMAGE rt
                   (group_carrier
                     (inertia_group
                        (subfield_generated k {},k) I
                        (subring_generated k v) m))),l)
          ==> index l (num_of_int(abs(number_field_discriminant (K 0))) *
                       ideal_norm (ring_of_integers (K 0)) (f 0)) +
              ds_invariants_dim complex_ring
                (inertia_group (subfield_generated k {},k) I
                   (subring_generated k v) m) rt =
              2 + index l (num_of_int(abs(number_field_discriminant (K 1))) *
                           ideal_norm (ring_of_integers (K 1)) (f 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group complex_ring) (rt:(A->A)->complex^2^2)`
  ASSUME_TAC THENL
  [subv `rt:(A->A)->complex^2^2` THEN MATCH_MP_TAC
    QBAR_CYCLOTOMIC_TWIST_REP_HOMOMORPHISM THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (G',general_linear_group complex_ring)
     (rF':(A->A)->complex^2^2)` ASSUME_TAC THENL
  [subv `G':(A->A)group` THEN MATCH_MP_TAC QBAR_HOM_FACTOR_RESTRICT THEN
   EXISTS_TAC `rt:(A->A)->complex^2^2` THEN
   REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
   ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `s:A->bool`;
    `rF:(A->A)->complex^2^2`; `q:num`; `s':A->bool`;
    `rt:(A->A)->complex^2^2`; `rF':(A->A)->complex^2^2`; `l:num`;
    `v:A->bool`; `m:A->bool`] INERTIA_TWIST_CARD) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
   subv `rt:(A->A)->complex^2^2` THEN REWRITE_TAC[] THEN
   MP_TAC(ISPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `q:num`;
     `dchi:num->complex`; `l:num`; `v:A->bool`; `m:A->bool`]
     CYCLOTOMIC_TWIST_INERTIA_EQ) THEN
   ASM_SIMP_TAC[];
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
     RULE_ASSUM_TAC(REWRITE_RULE[GSYM th]) THEN ASSUME_TAC th))] THEN
  MP_TAC(ISPECL [`k:A ring`; `rt:(A->A)->complex^2^2`;
    `rF':(A->A)->complex^2^2`; `s':A->bool`; `l:num`; `v:A->bool`;
    `m:A->bool`] INERTIA_TWIST_DIM_AVERAGE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`]
    FINITE_GALOIS_SUBFIELD_NUMBER_FIELD) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(G':(A->A)group))` ASSUME_TAC THENL
  [subv `G':(A->A)group` THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  inst01 `0 < 2` THEN inst01 `1 < 2` THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`; `G':(A->A)group`;
    `(H':num->(A->A)->bool) 0`; `(chi':num->(A->A)->complex) 0`;
    `(K:num->A ring) 0`; `(f:num->A->bool) 0`; `l:num`; `v:A->bool`;
    `m:A->bool`] TWIST_TAME_RELATION_INERTIA_STEP) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   FIRST_ASSUM MATCH_ACCEPT_TAC;
   DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s':A->bool`; `G':(A->A)group`;
    `(H':num->(A->A)->bool) 1`; `(chi':num->(A->A)->complex) 1`;
    `(K:num->A ring) 1`; `(f:num->A->bool) 1`; `l:num`; `v:A->bool`;
    `m:A->bool`] TWIST_TAME_RELATION_INERTIA_STEP) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   FIRST_ASSUM MATCH_ACCEPT_TAC;
   DISCH_TAC] THEN
  MP_TAC(ISPECL [`G':(A->A)group`; `H':num->(A->A)->bool`;
    `chi':num->(A->A)->complex`; `a:num->int`]
    INDUCED_CHARACTER_DEGREES_DIFF_2) THEN
  ANTS_TAC THENL
  [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   FIRST_ASSUM(MP_TAC o C MATCH_MP (ISPEC `G':(A->A)group` GROUP_ID)) THEN
   DISCH_THEN(SUBST1_TAC o SYM) THEN
   UNDISCH_TAC `group_homomorphism (G',general_linear_group complex_ring)
     (rF':(A->A)->complex^2^2)` THEN
   REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN
   DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
   REWRITE_TAC[tr12];
   DISCH_TAC] THEN
  MATCH_MP_TAC TWIST_TAME_RELATION_ALGEBRA THEN
  MAP_EVERY EXISTS_TAC
   [IFt; `\t. ring_matrix_trace complex_ring ((rF':(A->A)->complex^2^2) t)`;
    `\i tu. inv(Cx(&(CARD((H':num->(A->A)->bool) i)))) *
            vsum (group_carrier(G':(A->A)group))
             (\x. if group_mul G' (group_inv G' x) (group_mul G' tu x) IN H' i
                  then (chi':num->(A->A)->complex) i
                         (group_mul G' (group_inv G' x) (group_mul G' tu x))
                  else Cx(&0))`;
    `a:num->int`;
    `CARD(group_carrier(G':(A->A)group)) DIV
     CARD((H':num->(A->A)->bool) 0)`;
    `CARD(group_carrier(G':(A->A)group)) DIV
     CARD((H':num->(A->A)->bool) 1)`] THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `tu:A->A` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
  subv `G':(A->A)group` THEN
  MATCH_MP_TAC(SET_RULE `!s t x:A->A. s SUBSET t /\ x IN s ==> x IN t`) THEN
  EXISTS_TAC IFt THEN CONJ_TAC THENL
  [REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
   FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The tame relation at every prime l <> q for the twisted residual GL2(F3)  *)
(* lift and the induced data (with artin_unramified_at folded).              *)
(* ------------------------------------------------------------------------- *)

let RESIDUAL_GL2_F3_TWIST_TAME_RELATION = prove
 (`!(k:A ring) (r:(A->A)->complex^2^2) (s:A->bool)
     (rF:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
     (rt:(A->A)->complex^2^2) (s':A->bool) (G':(A->A)group)
     (rF':(A->A)->complex^2^2) (H':num->(A->A)->bool)
     (chi':num->(A->A)->complex) (a:num->int) (K:num->A ring)
     (f:num->A->bool).
      qbar_setting k /\
      group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) r /\
      s IN finite_galois_subfields(subfield_generated k {},k) I /\
      (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
           ==> r g = rF (\x. if x IN s then g x else x)) /\
      (!g g'. g IN group_carrier
                    (galois_group(subfield_generated k {},
                                  subfield_generated k s) I) /\
              g' IN group_carrier
                     (galois_group(subfield_generated k {},
                                   subfield_generated k s) I) /\
              rF g = rF g'
              ==> g = g') /\
      prime q /\ dirichlet_character q dchi /\
      rt = (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                     (dchi(num_of_int(cyclotomic_character k q g))))
                  (r g)) /\
      s' IN finite_galois_subfields(subfield_generated k {},k) I /\
      ring_carrier
       (subfield_generated k
         (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k})) =
      s' /\
      G' = galois_group(subfield_generated k {},
                        subfield_generated k s') I /\
      rF' = (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                  (rF (\x. if x IN s then g x else x))) /\
      (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
           ==> rt g = rF' (\x. if x IN s' then g x else x)) /\
      (!i. i < 2
           ==> H' i subgroup_of G' /\
               group_homomorphism
                (subgroup_generated G' (H' i),unit_group complex_ring)
                (chi' i)) /\
      a 0 = &1 /\ a 1 = --(&1) /\
      (!g. g IN group_carrier G'
           ==> ring_matrix_trace complex_ring (rF' g) =
               vsum {i | i < 2}
                (\i. Cx(real_of_int(a i)) *
                     inv(Cx(&(CARD(H' i)))) *
                     vsum (group_carrier G')
                      (\x. if group_mul G' (group_inv G' x) (group_mul G' g x)
                              IN H' i
                           then chi' i (group_mul G' (group_inv G' x)
                                          (group_mul G' g x))
                           else Cx(&0)))) /\
      (!i. K i = subring_generated (subfield_generated k s')
                   (fixed_field (subfield_generated k s') (H' i))) /\
      (!i. i < 2
           ==> ring_ideal (ring_of_integers (K i)) (f i) /\
               ~(f i = {ring_0 (K i)}) /\
               (!P. prime_ideal (ring_of_integers (K i)) P /\
                    ~(P = {ring_0 (K i)})
                    ==> (f i SUBSET P <=>
                         ~artin_unramified_at (K i,subfield_generated k s') I
                            (chi' i) P)) /\
               (!P p. prime p /\ prime_ideal (ring_of_integers (K i)) P /\
                      ~(P = {ring_0 (K i)}) /\
                      ring_of_num (ring_of_integers (K i)) p IN P /\
                      coprime(CARD(group_carrier
                        (inertia_group(K i,subfield_generated k s') I
                           (ring_of_integers (subfield_generated k s'))
                           (@Q. prime_ideal
                                  (ring_of_integers (subfield_generated k s'))
                                  Q /\
                                IMAGE I P SUBSET Q))),p)
                      ==> ~(f i SUBSET ideal_pow (ring_of_integers (K i)) P 2)))
      ==> !l v m.
            prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
            coprime(CARD(IMAGE rt
                     (group_carrier
                       (inertia_group
                          (subfield_generated k {},k) I
                          (subring_generated k v) m))),l)
            ==> index l (num_of_int(abs(number_field_discriminant (K 0))) *
                         ideal_norm (ring_of_integers (K 0)) (f 0)) +
                ds_invariants_dim complex_ring
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) rt =
                2 + index l (num_of_int(abs(number_field_discriminant (K 1))) *
                             ideal_norm (ring_of_integers (K 1)) (f 1))`,
  MP_TAC RESIDUAL_GL2_F3_TWIST_TAME_RELATION_UNFOLDED THEN
    REWRITE_TAC[artin_unramified_at]);;

(* ------------------------------------------------------------------------- *)
(* (B2T) the twisted Artin L-series of the residual GL2(F3) lift as a        *)
(* quotient of entire functions with a functional equation, conductor data   *)
(* A1, A2 and the tame relation at every prime l <> q.                       *)
(* ------------------------------------------------------------------------- *)

let RESIDUAL_GL2_F3_TWISTED_ARTIN_LSERIES_FE =
  let b1p_tm =
    `!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
      group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
      ~(!s. s IN group_carrier(galois_group(k,l) h) ==> psi s = Cx(&1)) /\
      (?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~artin_unramified_at (k,l) h psi P) /\
      real_embeddings k = {} /\ 2 <= CARD(infinite_places k)
      ==> ?(f:A->bool) (W:complex) (lam:complex->complex)
           (lam':complex->complex).
            ring_ideal (ring_of_integers k) f /\ ~(f = {ring_0 k}) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> (f SUBSET P <=> ~artin_unramified_at (k,l) h psi P)) /\
            (!P p. prime p /\ prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\
                   ring_of_num (ring_of_integers k) p IN P /\
                   coprime(CARD(group_carrier(inertia_group(k,l) h
                                  (ring_of_integers l)
                                  (@Q. prime_ideal (ring_of_integers l) Q /\
                                       IMAGE h P SUBSET Q))),p)
                   ==> ~(f SUBSET ideal_pow (ring_of_integers k) P 2)) /\
            ~(W = Cx(&0)) /\
            lam holomorphic_on (:complex) /\
            lam' holomorphic_on (:complex) /\
            (!s. &1 < Re s
                 ==> lam s =
                     Cx(abs(real_of_int(number_field_discriminant k)) *
                        &(ideal_norm (ring_of_integers k) f)) cpow
                       (s / Cx(&2)) *
                     (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow
                       (CARD(infinite_places k) - CARD(real_embeddings k)) *
                     artin_abelian_lseries (k,l) h psi s /\
                     lam' s =
                     Cx(abs(real_of_int(number_field_discriminant k)) *
                        &(ideal_norm (ring_of_integers k) f)) cpow
                       (s / Cx(&2)) *
                     (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow
                       (CARD(infinite_places k) - CARD(real_embeddings k)) *
                     artin_abelian_lseries (k,l) h (cnj o psi) s) /\
            (!s. lam(Cx(&1) - s) = W * lam' s)` in
  let g6_tm =
    `!(k:A ring) (r:(A->A)->complex^2^2) (s:A->bool)
     (rF:(A->A)->complex^2^2) (q:num) (dchi:num->complex)
     (rt:(A->A)->complex^2^2) (s':A->bool) (G':(A->A)group)
     (rF':(A->A)->complex^2^2) (H':num->(A->A)->bool)
     (chi':num->(A->A)->complex) (a:num->int) (K:num->A ring)
     (f:num->A->bool).
      qbar_setting k /\
      group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) r /\
      s IN finite_galois_subfields(subfield_generated k {},k) I /\
      (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
           ==> r g = rF (\x. if x IN s then g x else x)) /\
      (!g g'. g IN group_carrier
                    (galois_group(subfield_generated k {},
                                  subfield_generated k s) I) /\
              g' IN group_carrier
                     (galois_group(subfield_generated k {},
                                   subfield_generated k s) I) /\
              rF g = rF g'
              ==> g = g') /\
      prime q /\ dirichlet_character q dchi /\
      rt = (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                     (dchi(num_of_int(cyclotomic_character k q g))))
                  (r g)) /\
      s' IN finite_galois_subfields(subfield_generated k {},k) I /\
      ring_carrier
       (subfield_generated k
         (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k})) =
      s' /\
      G' = galois_group(subfield_generated k {},
                        subfield_generated k s') I /\
      rF' = (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                  (rF (\x. if x IN s then g x else x))) /\
      (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
           ==> rt g = rF' (\x. if x IN s' then g x else x)) /\
      (!i. i < 2
           ==> H' i subgroup_of G' /\
               group_homomorphism
                (subgroup_generated G' (H' i),unit_group complex_ring)
                (chi' i)) /\
      a 0 = &1 /\ a 1 = --(&1) /\
      (!g. g IN group_carrier G'
           ==> ring_matrix_trace complex_ring (rF' g) =
               vsum {i | i < 2}
                (\i. Cx(real_of_int(a i)) *
                     inv(Cx(&(CARD(H' i)))) *
                     vsum (group_carrier G')
                      (\x. if group_mul G' (group_inv G' x) (group_mul G' g x)
                              IN H' i
                           then chi' i (group_mul G' (group_inv G' x)
                                          (group_mul G' g x))
                           else Cx(&0)))) /\
      (!i. K i = subring_generated (subfield_generated k s')
                   (fixed_field (subfield_generated k s') (H' i))) /\
      (!i. i < 2
           ==> ring_ideal (ring_of_integers (K i)) (f i) /\
               ~(f i = {ring_0 (K i)}) /\
               (!P. prime_ideal (ring_of_integers (K i)) P /\
                    ~(P = {ring_0 (K i)})
                    ==> (f i SUBSET P <=>
                         ~artin_unramified_at (K i,subfield_generated k s') I
                            (chi' i) P)) /\
               (!P p. prime p /\ prime_ideal (ring_of_integers (K i)) P /\
                      ~(P = {ring_0 (K i)}) /\
                      ring_of_num (ring_of_integers (K i)) p IN P /\
                      coprime(CARD(group_carrier
                        (inertia_group(K i,subfield_generated k s') I
                           (ring_of_integers (subfield_generated k s'))
                           (@Q. prime_ideal
                                  (ring_of_integers (subfield_generated k s'))
                                  Q /\
                                IMAGE I P SUBSET Q))),p)
                      ==> ~(f i SUBSET ideal_pow (ring_of_integers (K i)) P 2)))
      ==> !l v m.
            prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
            coprime(CARD(IMAGE rt
                     (group_carrier
                       (inertia_group
                          (subfield_generated k {},k) I
                          (subring_generated k v) m))),l)
            ==> index l (num_of_int(abs(number_field_discriminant (K 0))) *
                         ideal_norm (ring_of_integers (K 0)) (f 0)) +
                ds_invariants_dim complex_ring
                  (inertia_group (subfield_generated k {},k) I
                     (subring_generated k v) m) rt =
                2 + index l (num_of_int(abs(number_field_discriminant (K 1))) *
                             ideal_norm (ring_of_integers (K 1)) (f 1))` in
  let b2t_v2_tm =
    `!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
     (iota:int#int->complex) (r:(A->A)->complex^2^2) (q:num)
     (dchi:num->complex) (rt:(A->A)->complex^2^2).
      qbar_setting k /\
      residual_galois_rep (subfield_generated k {},k) I
        (integer_mod_ring 3) rho /\
      IMAGE rho (group_carrier
                  (galois_group(subfield_generated k {},k) I)) =
      group_carrier(general_linear_group(integer_mod_ring 3)) /\
      (!g. g IN group_carrier
                  (galois_group(subfield_generated k {},k) I)
           ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
               cyclotomic_character k 3 g) /\
      group_homomorphism (general_linear_group(integer_mod_ring 3),
                          general_linear_group(zsqrtd_ring(--(&2)))) psi /\
      (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
           ==> ring_matrix_map lt_red (psi g) = g) /\
      ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
      r = (\s. ring_matrix_map iota (psi(rho s))) /\
      prime q /\ 5 <= q /\
      (!v m. valuation_lies_over k (v,m) q
             ==> CARD(IMAGE r
                  (group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m))) = 1) /\
      dirichlet_character q dchi /\ ~(dchi = chi_0 q) /\
      rt = (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                     (dchi(num_of_int(cyclotomic_character k q g))))
                  (r g))
      ==> ?(A1:num) (A2:num) (W:complex) (lam1:complex->complex)
           (lam2:complex->complex) (lam1':complex->complex)
           (lam2':complex->complex).
            ~(A1 = 0) /\ ~(A2 = 0) /\
            (!l v m.
               prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
               coprime(CARD(IMAGE rt
                        (group_carrier
                          (inertia_group
                             (subfield_generated k {},k) I
                             (subring_generated k v) m))),l)
               ==> index l A1 +
                   ds_invariants_dim complex_ring
                     (inertia_group (subfield_generated k {},k) I
                        (subring_generated k v) m) rt =
                   2 + index l A2) /\
            ~(W = Cx(&0)) /\
            lam1 holomorphic_on (:complex) /\
            lam2 holomorphic_on (:complex) /\
            lam1' holomorphic_on (:complex) /\
            lam2' holomorphic_on (:complex) /\
            (!s. &1 < Re s
                 ==> summable (from 1)
                       (\n. artin_coeff k rt n / Cx(&n) cpow s) /\
                     ~(lam2 s = Cx(&0)) /\ ~(lam2' s = Cx(&0)) /\
                     lam1 s =
                     lam2 s *
                     (Cx(sqrt(&A1 / &A2) / (&2 * pi)) cpow s * cgamma s *
                      infsum (from 1)
                        (\n. artin_coeff k rt n / Cx(&n) cpow s)) /\
                     lam1' s =
                     lam2' s *
                     (Cx(sqrt(&A1 / &A2) / (&2 * pi)) cpow s * cgamma s *
                      infsum (from 1)
                        (\n. cnj(artin_coeff k rt n) / Cx(&n) cpow s))) /\
            (!s. lam1(Cx(&1) - s) = W * lam1' s) /\
            (!s. lam2(Cx(&1) - s) = lam2' s)` in
  let g7a_tm =
    mk_imp(inst [`:A`,`:B`] b1p_tm,
    `!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
     (iota:int#int->complex) (r:(A->A)->complex^2^2) (q:num)
     (dchi:num->complex) (rt:(A->A)->complex^2^2).
      qbar_setting k /\
      residual_galois_rep (subfield_generated k {},k) I
        (integer_mod_ring 3) rho /\
      IMAGE rho (group_carrier
                  (galois_group(subfield_generated k {},k) I)) =
      group_carrier(general_linear_group(integer_mod_ring 3)) /\
      (!g. g IN group_carrier
                  (galois_group(subfield_generated k {},k) I)
           ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
               cyclotomic_character k 3 g) /\
      group_homomorphism (general_linear_group(integer_mod_ring 3),
                          general_linear_group(zsqrtd_ring(--(&2)))) psi /\
      (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
           ==> ring_matrix_map lt_red (psi g) = g) /\
      ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
      r = (\s. ring_matrix_map iota (psi(rho s))) /\
      prime q /\ 5 <= q /\
      (!v m. valuation_lies_over k (v,m) q
             ==> CARD(IMAGE r
                  (group_carrier
                    (inertia_group (subfield_generated k {},k) I
                       (subring_generated k v) m))) = 1) /\
      dirichlet_character q dchi /\ ~(dchi = chi_0 q) /\
      rt = (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                     (dchi(num_of_int(cyclotomic_character k q g))))
                  (r g))
      ==> ?(s:A->bool) (rF:(A->A)->complex^2^2) (s':A->bool)
           (G':(A->A)group) (rF':(A->A)->complex^2^2)
           (H':num->(A->A)->bool) (chi':num->(A->A)->complex) (a:num->int)
           (K:num->A ring) (f:num->A->bool) (W:num->complex)
           (lam:num->complex->complex) (lam':num->complex->complex).
      qbar_setting k /\
      group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) r /\
      s IN finite_galois_subfields(subfield_generated k {},k) I /\
      (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
           ==> r g = rF (\x. if x IN s then g x else x)) /\
      (!g g'. g IN group_carrier
                    (galois_group(subfield_generated k {},
                                  subfield_generated k s) I) /\
              g' IN group_carrier
                     (galois_group(subfield_generated k {},
                                   subfield_generated k s) I) /\
              rF g = rF g'
              ==> g = g') /\
      prime q /\ dirichlet_character q dchi /\
      rt = (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                     (dchi(num_of_int(cyclotomic_character k q g))))
                  (r g)) /\
      s' IN finite_galois_subfields(subfield_generated k {},k) I /\
      ring_carrier
       (subfield_generated k
         (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k})) =
      s' /\
      G' = galois_group(subfield_generated k {},
                        subfield_generated k s') I /\
      rF' = (\g. ring_matrix_mul complex_ring
                  (ring_matrix_scalar complex_ring
                    (dchi(num_of_int(cyclotomic_character k q g))))
                  (rF (\x. if x IN s then g x else x))) /\
      (!g. g IN group_carrier
                (galois_group(subfield_generated k {},k) I)
           ==> rt g = rF' (\x. if x IN s' then g x else x)) /\
      (!i. i < 2
           ==> H' i subgroup_of G' /\
               group_homomorphism
                (subgroup_generated G' (H' i),unit_group complex_ring)
                (chi' i)) /\
      a 0 = &1 /\ a 1 = --(&1) /\
      (!g. g IN group_carrier G'
           ==> ring_matrix_trace complex_ring (rF' g) =
               vsum {i | i < 2}
                (\i. Cx(real_of_int(a i)) *
                     inv(Cx(&(CARD(H' i)))) *
                     vsum (group_carrier G')
                      (\x. if group_mul G' (group_inv G' x) (group_mul G' g x)
                              IN H' i
                           then chi' i (group_mul G' (group_inv G' x)
                                          (group_mul G' g x))
                           else Cx(&0)))) /\
      (!i. K i = subring_generated (subfield_generated k s')
                   (fixed_field (subfield_generated k s') (H' i))) /\
      (!i. i < 2
           ==> ring_ideal (ring_of_integers (K i)) (f i) /\
               ~(f i = {ring_0 (K i)}) /\
               (!P. prime_ideal (ring_of_integers (K i)) P /\
                    ~(P = {ring_0 (K i)})
                    ==> (f i SUBSET P <=>
                         ~artin_unramified_at (K i,subfield_generated k s') I
                            (chi' i) P)) /\
               (!P p. prime p /\ prime_ideal (ring_of_integers (K i)) P /\
                      ~(P = {ring_0 (K i)}) /\
                      ring_of_num (ring_of_integers (K i)) p IN P /\
                      coprime(CARD(group_carrier
                        (inertia_group(K i,subfield_generated k s') I
                           (ring_of_integers (subfield_generated k s'))
                           (@Q. prime_ideal
                                  (ring_of_integers (subfield_generated k s'))
                                  Q /\
                                IMAGE I P SUBSET Q))),p)
                      ==> ~(f i SUBSET ideal_pow (ring_of_integers (K i)) P
                        2))) /\
      group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) rt /\
      group_homomorphism(G',general_linear_group complex_ring) rF' /\
      number_field(subfield_generated k s') /\
      CARD(infinite_places (K 0)) = 4 /\ CARD(infinite_places (K 1)) = 3 /\
      (!i. i < 2
           ==> number_field (K i) /\
               ring_homomorphism(K i,subfield_generated k s') I /\
               galois_extension(K i,subfield_generated k s') I /\
               group_homomorphism
                (galois_group(K i,subfield_generated k s') I,
                 unit_group complex_ring)
                (chi' i) /\
               ~(W i = Cx(&0)) /\
               lam i holomorphic_on (:complex) /\
               lam' i holomorphic_on (:complex) /\
               (!z. &1 < Re z
                    ==>
                  lam i z =
                  Cx(abs(real_of_int(number_field_discriminant (K i))) *
                     &(ideal_norm (ring_of_integers (K i)) (f i))) cpow
                    (z / Cx(&2)) *
                  (Cx(&2) * Cx(&2 * pi) cpow (--z) * cgamma z) pow
                    CARD(infinite_places (K i)) *
                  artin_abelian_lseries (K i,subfield_generated k s') I
                    (chi' i) z /\
                  lam' i z =
                  Cx(abs(real_of_int(number_field_discriminant (K i))) *
                     &(ideal_norm (ring_of_integers (K i)) (f i))) cpow
                    (z / Cx(&2)) *
                  (Cx(&2) * Cx(&2 * pi) cpow (--z) * cgamma z) pow
                    CARD(infinite_places (K i)) *
                  artin_abelian_lseries (K i,subfield_generated k s') I
                    (cnj o chi' i) z) /\
               (!z. lam i (Cx(&1) - z) = W i * lam' i z))`) in
  let g7b_tm =
    mk_imp(inst [`:A`,`:B`] b1p_tm,mk_imp(g6_tm,b2t_v2_tm)) in
  let b2t_b1_apply = prove
   (mk_imp(inst [`:A`,`:B`] b1p_tm,
    (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
      (iota:int#int->complex) (s:A->bool) (rF:(A->A)->complex^2^2)
      (Hs:(A->A)->bool) (s':A->bool) (q:num) (chi:(A->A)->complex)
      (dchi:num->complex) (chi':(A->A)->complex) (K:A ring).
       qbar_setting k /\
       residual_galois_rep (subfield_generated k {},k) I
         (integer_mod_ring 3) rho /\
       (!g. g IN group_carrier
                  (galois_group(subfield_generated k {},k) I)
            ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                cyclotomic_character k 3 g) /\
       group_homomorphism (general_linear_group(integer_mod_ring 3),
                           general_linear_group(zsqrtd_ring(--(&2)))) psi /\
       (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
            ==> ring_matrix_map lt_red (psi g) = g) /\
       ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
       s IN finite_galois_subfields(subfield_generated k {},k) I /\
       (!g. g IN group_carrier
                 (galois_group(subfield_generated k {},k) I)
            ==> rF (\x. if x IN s then g x else x) =
                ring_matrix_map iota (psi(rho g))) /\
       (!g. g IN Hs /\
            group_mul (galois_group(subfield_generated k {},
                                    subfield_generated k s) I) g g =
            group_id (galois_group(subfield_generated k {},
                                   subfield_generated k s) I)
            ==> ring_matrix_det complex_ring (rF g) = Cx(&1)) /\
       s' IN finite_galois_subfields(subfield_generated k {},k) I /\
       s SUBSET s' /\ ~(q = 0) /\
       ring_carrier
        (subfield_generated k
          (s UNION {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k})) =
       s' /\
       Hs subgroup_of galois_group(subfield_generated k {},
                                   subfield_generated k s) I /\
       abelian_group
        (subgroup_generated
          (galois_group(subfield_generated k {},
                        subfield_generated k s) I) Hs) /\
       2 < CARD(group_carrier(galois_group(subfield_generated k {},
                                           subfield_generated k s) I))
           DIV CARD Hs /\
       {g | g IN group_carrier
                  (galois_group(subfield_generated k {},
                                subfield_generated k s') I) /\
            (\x. if x IN s then g x else x) IN Hs} subgroup_of
       galois_group(subfield_generated k {},subfield_generated k s') I
         /\
       group_homomorphism
        (subgroup_generated
          (galois_group(subfield_generated k {},
                        subfield_generated k s) I) Hs,
         unit_group complex_ring) chi /\
       prime q /\ dirichlet_character q dchi /\ ~(dchi = chi_0 q) /\
       (!v m g x. valuation_lies_over k (v,m) q /\
                  g IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                          (subring_generated k v) m) /\
                  x IN s
                  ==> g x = x) /\
       {x | x IN ring_carrier k /\ ring_pow k x q = ring_1 k} SUBSET s' /\
       group_homomorphism
        (subgroup_generated
          (galois_group(subfield_generated k {},
                        subfield_generated k s') I)
          {g | g IN group_carrier
                          (galois_group(subfield_generated k {},
                                        subfield_generated k s') I) /\
                    (\x. if x IN s then g x else x) IN Hs},
         unit_group complex_ring) chi' /\
       (!g. g IN {g | g IN group_carrier
                            (galois_group(subfield_generated k {},
                                          subfield_generated k s') I) /\
                      (\x. if x IN s then g x else x) IN Hs}
            ==> chi' g = chi (\x. if x IN s then g x else x) *
                         dchi(num_of_int(cyclotomic_character k q g))) /\
       K = subring_generated (subfield_generated k s')
            (fixed_field (subfield_generated k s')
              {g | g IN group_carrier
                         (galois_group(subfield_generated k {},
                                       subfield_generated k s') I) /\
                   (\x. if x IN s then g x else x) IN Hs})
       ==> ?(f:A->bool) (W:complex) (lam:complex->complex)
            (lam':complex->complex).
            ring_ideal (ring_of_integers K) f /\ ~(f = {ring_0 K}) /\
            (!P. prime_ideal (ring_of_integers K) P /\ ~(P = {ring_0 K})
                 ==> (f SUBSET P <=>
                      ~artin_unramified_at (K,subfield_generated k s') I
                         chi' P)) /\
            (!P p. prime p /\ prime_ideal (ring_of_integers K) P /\
                   ~(P = {ring_0 K}) /\
                   ring_of_num (ring_of_integers K) p IN P /\
                   coprime(CARD(group_carrier
                     (inertia_group(K,subfield_generated k s') I
                        (ring_of_integers (subfield_generated k s'))
                        (@Q. prime_ideal
                               (ring_of_integers (subfield_generated k s')) Q /\
                             IMAGE I P SUBSET Q))),p)
                   ==> ~(f SUBSET ideal_pow (ring_of_integers K) P 2)) /\
            ~(W = Cx(&0)) /\
            lam holomorphic_on (:complex) /\
            lam' holomorphic_on (:complex) /\
            (!s. &1 < Re s
                 ==> lam s =
                     Cx(abs(real_of_int(number_field_discriminant K)) *
                        &(ideal_norm (ring_of_integers K) f)) cpow
                       (s / Cx(&2)) *
                     (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow
                       CARD(infinite_places K) *
                     artin_abelian_lseries (K,subfield_generated k s') I chi'
                       s /\
                     lam' s =
                     Cx(abs(real_of_int(number_field_discriminant K)) *
                        &(ideal_norm (ring_of_integers K) f)) cpow
                       (s / Cx(&2)) *
                     (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow
                       CARD(infinite_places K) *
                     artin_abelian_lseries (K,subfield_generated k s') I
                       (cnj o chi') s) /\
            (!s. lam(Cx(&1) - s) = W * lam' s)`)),
    DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
                   `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
                   `s:A->bool`; `rF:(A->A)->complex^2^2`;
                   `Hs:(A->A)->bool`; `s':A->bool`; `q:num`]
                     RESIDUAL_GL2_F3_TWIST_FIELD_HYPOTHESES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `s':A->bool`; `Hs:(A->A)->bool`;
                   `chi:(A->A)->complex`; `q:num`; `dchi:num->complex`;
                   `{g | g IN group_carrier
                                   (galois_group(subfield_generated k {},
                                                 subfield_generated k s') I) /\
                             (\x. if x IN s then g x else (x:A)) IN
                               (Hs:(A->A)->bool)}`; `chi':(A->A)->complex`]
      CYCLOTOMIC_TWIST_CHARACTER_RAMIFIED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`subfield_generated k (s':A->bool)`; `{g | g IN group_carrier
                                   (galois_group(subfield_generated k {},
                                                 subfield_generated k s') I) /\
                             (\x. if x IN s then g x else (x:A)) IN
                               (Hs:(A->A)->bool)}`]
      FIXED_FIELD_NUMBER_FIELD_GALOIS) THEN
    REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(s':A->bool) IN
        finite_galois_subfields(subfield_generated k {},k) I` THEN
      SIMP_TAC[finite_galois_subfields; IN_ELIM_THM];
      STRIP_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "K")) THEN
    SUBGOAL_THEN
     `~(!g. g IN group_carrier(galois_group(K,subfield_generated k s') I)
            ==> (chi':(A->A)->complex) g = Cx(&1))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `~artin_unramified_at (K,subfield_generated k s') I
                     (chi':(A->A)->complex) P0` THEN
      REWRITE_TAC[artin_unramified_at; inertia_group; CONTRAPOS_THM] THEN
      SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o ISPECL
     [`K:A ring`; `subfield_generated k (s':A->bool)`; `I:A->A`;
      `chi':(A->A)->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `P0:A->bool` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[CARD_CLAUSES; SUB_0]]) in
  let b2t_g7_data =
    let b1i =
      let kfld_tm = `subring_generated (subfield_generated k (s':A->bool))
                (fixed_field (subfield_generated k s')
                  {g | g IN group_carrier
                             (galois_group(subfield_generated k {},
                                           subfield_generated k s') I) /\
                       (\x. if x IN s then g x else (x:A)) IN
                       (H:num->(A->A)->bool) i})` in
      SPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
             `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
             `s:A->bool`; `rF:(A->A)->complex^2^2`;
             `(H:num->(A->A)->bool) i`; `s':A->bool`; `q:num`;
             `(chi:num->(A->A)->complex) i`; `dchi:num->complex`;
             `\g. (chi:num->(A->A)->complex) i (\x. if x IN s then g x else x) *
                  (dchi:num->complex)(num_of_int(cyclotomic_character k q
                    g))`; kfld_tm]
       (MATCH_MP b2t_b1_apply (ASSUME (inst [`:A`,`:B`] b1p_tm))) in
    let b1h =
      SPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
             `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
             `s:A->bool`; `rF:(A->A)->complex^2^2`;
             `(H:num->(A->A)->bool) i`; `s':A->bool`; `q:num`]
               RESIDUAL_GL2_F3_TWIST_FIELD_HYPOTHESES in
    let pl =
      SPECL [`k:A ring`; `s:A->bool`; `s':A->bool`;
             `(H:num->(A->A)->bool) i`] QBAR_FIXED_FIELD_INFINITE_PLACES_EQ in
    let ants_tac =
      REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             ASM_SIMP_TAC[PRIME_IMP_NZ] THEN NO_TAC;
             UNDISCH_TAC
              `!g. g IN group_carrier
                         (galois_group(subfield_generated k {},k) I)
                   ==> (r:(A->A)->complex^2^2) g =
                       rF (\x. if x IN s then g x else x)`
             THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
             SUBGOAL_THEN `i = 0 \/ i = 1` (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
              [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
             ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
             ASM_MESON_TAC[]] in
    let peri th =
      SUBGOAL_THEN (mk_forall(`i:num`,mk_imp(`i < 2`,rand(concl th))))
      ASSUME_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MP_TAC th THEN ANTS_TAC THENL
         [ants_tac; DISCH_THEN ACCEPT_TAC];
        ALL_TAC] in
    let rt_tac =
      FIRST_ASSUM(fun th -> if is_eq(concl th) &&
         lhs(concl th) = `rt:(A->A)->complex^2^2` then SUBST1_TAC th
         else NO_TAC) THEN
      REWRITE_TAC[o_THM] THEN FIRST_ASSUM ACCEPT_TAC in
    let nf_tac =
      UNDISCH_TAC `(s':A->bool) IN
          finite_galois_subfields(subfield_generated k {},k) I` THEN
      REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; number_field;
                  PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED] in
    let card_tac n =
      MP_TAC(SPEC n (ASSUME
        (mk_forall(`i:num`,mk_imp(`i < 2`,rand(concl pl)))))) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
      REWRITE_TAC[ASSUME `CARD(group_carrier(galois_group
         (subfield_generated k {},subfield_generated k s) (I:A->A))) =
         48`;
        ASSUME `CARD((H:num->(A->A)->bool) 0) = 6`;
        ASSUME `CARD((H:num->(A->A)->bool) 1) = 8`] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC in
    let sk_tac =
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th ->
        if free_in `lam:num->complex->complex` (concl th) &&
           is_forall(concl th)
        then MP_TAC(SPEC `i:num` th) else NO_TAC) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
    let rthom_tac =
      MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
      EXISTS_TAC
       `(\g. ring_matrix_mul complex_ring
              (ring_matrix_scalar complex_ring
                (dchi(num_of_int(cyclotomic_character k q g))))
              ((rF:(A->A)->complex^2^2) (\x. if x IN s then g x else x))) o
        (\g x. if x IN s' then g x else (x:A))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `galois_group(subfield_generated k {},
                                 subfield_generated k s') (I:A->A)` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_RESTRICTION) THEN
        ASM_SIMP_TAC[group_epimorphism];
        rt_tac] in
    let gal_tac =
      UNDISCH_TAC `(s':A->bool) IN
          finite_galois_subfields(subfield_generated k {},k) I` THEN
      REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; number_field;
                  PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED] in
    let last_tac =
      sk_tac THEN
      MP_TAC(SPEC `i:num` (ASSUME
        (mk_forall(`i:num`,mk_imp(`i < 2`,rand(concl b1h)))))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      MP_TAC(ISPECL
       [`subfield_generated k (s':A->bool)`;
        `{g | g IN group_carrier
                    (galois_group(subfield_generated k {},
                                  subfield_generated k s') I) /\
              (\x. if x IN s then g x else (x:A)) IN
              (H:num->(A->A)->bool) i}`] FIXED_FIELD_NUMBER_FIELD_GALOIS) THEN
      REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [gal_tac; ASM_SIMP_TAC[]];
        STRIP_TAC] THEN
      ASM_SIMP_TAC[] in
    prove(g7a_tm,
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(SPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
                   `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
                   `r:(A->A)->complex^2^2`]
       RESIDUAL_GL2_F3_INDUCED_DATA_ABELIAN) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
     FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
     ABBREV_TAC
      `s' = ring_carrier(subfield_generated (k:A ring)
             ((s:A->bool) UNION
              {x | x IN ring_carrier k /\ ring_pow k x (q:num) = ring_1 k}))`
     THEN
     SUBGOAL_THEN
      `(s':A->bool) IN
       finite_galois_subfields(subfield_generated k {},k) I`
     ASSUME_TAC THENL
      [EXPAND_TAC "s'" THEN MATCH_MP_TAC QBAR_COMPOSITUM_ROOTS_OF_UNITY THEN
       ASM_SIMP_TAC[PRIME_IMP_NZ];
       ALL_TAC] THEN
     SUBGOAL_THEN
      `(s:A->bool) SUBSET s' /\
       {x | x IN ring_carrier (k:A ring) /\ ring_pow k x (q:num) = ring_1 k}
       SUBSET s'`
     STRIP_ASSUME_TAC THENL
      [SUBGOAL_THEN `(s:A->bool) SUBSET ring_carrier (k:A ring)` MP_TAC THENL
        [MATCH_MP_TAC SUBFIELD_OF_IMP_SUBSET THEN
         UNDISCH_TAC `(s:A->bool) IN
           finite_galois_subfields(subfield_generated k {},k) I` THEN
         SIMP_TAC[finite_galois_subfields; IN_ELIM_THM];
         ALL_TAC] THEN
       MP_TAC(ISPECL [`k:A ring`;
         `(s:A->bool) UNION
          {x | x IN ring_carrier (k:A ring) /\ ring_pow k x (q:num) = ring_1
            k}`]
         SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
       ASM_REWRITE_TAC[] THEN SET_TAC[];
       ALL_TAC] THEN
  SUBGOAL_THEN
     `group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group complex_ring) (r:(A->A)->complex^2^2)`
     ASSUME_TAC THENL
      [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
       EXISTS_TAC `(rF:(A->A)->complex^2^2) o
                   (\g x. if x IN s then g x else (x:A))` THEN
       CONJ_TAC THENL
        [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
         EXISTS_TAC `galois_group(subfield_generated k {},
                                  subfield_generated k s) (I:A->A)` THEN
         ASM_REWRITE_TAC[] THEN
         MP_TAC(ISPECL [`k:A ring`; `s:A->bool`] QBAR_RESTRICTION) THEN
         ASM_SIMP_TAC[group_epimorphism];
         ASM_SIMP_TAC[o_THM]];
       ALL_TAC] THEN
     MP_TAC(ISPECL
      [`k:A ring`; `r:(A->A)->complex^2^2`; `s:A->bool`; `s':A->bool`;
       `rF:(A->A)->complex^2^2`; `2`; `H:num->(A->A)->bool`;
       `chi:num->(A->A)->complex`; `a:num->int`; `q:num`;
       `dchi:num->complex`;
       `\g. ring_matrix_mul complex_ring
             (ring_matrix_scalar complex_ring
               (dchi(num_of_int(cyclotomic_character k q g))))
             ((rF:(A->A)->complex^2^2) (\x. if x IN s then g x else x))`;
       `\i. {g | g IN group_carrier
                       (galois_group(subfield_generated k {},
                                     subfield_generated k s') I) /\
                 (\x. if x IN s then g x else (x:A)) IN
                 (H:num->(A->A)->bool) i}`;
       `\i g. (chi:num->(A->A)->complex) i (\x. if x IN s then g x else x) *
              (dchi:num->complex)(num_of_int(cyclotomic_character k q g))`]
      CYCLOTOMIC_TWIST_INDUCED_DATA) THEN
     ANTS_TAC THENL
      [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN ASM_MESON_TAC[];
       STRIP_TAC] THEN
  RULE_ASSUM_TAC BETA_RULE THEN
     SUBGOAL_THEN
      `!v m g x. valuation_lies_over k (v,m) q /\
                 g IN group_carrier
                       (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                 x IN s
                 ==> g x = (x:A)`
     ASSUME_TAC THENL
      [MATCH_MP_TAC(INST_TYPE [`:2`,`:N`] QBAR_FAITHFUL_FACTOR_INERTIA_TRIVIAL)
       THEN MAP_EVERY EXISTS_TAC
        [`r:(A->A)->complex^2^2`; `rF:(A->A)->complex^2^2`] THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     SUBGOAL_THEN (mk_forall(`i:num`,mk_imp(`i < 2`,rand(concl b1i))))
     MP_TAC THENL
      [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       MP_TAC b1i THEN ANTS_TAC THENL
        [ants_tac; DISCH_THEN ACCEPT_TAC];
       ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
     THEN DISCH_THEN(X_CHOOSE_THEN `f:num->A->bool`
       (X_CHOOSE_THEN `W:num->complex`
         (X_CHOOSE_THEN `lam:num->complex->complex`
           (X_CHOOSE_THEN `lam':num->complex->complex` ASSUME_TAC)))) THEN
     peri b1h THEN peri pl THEN
  MAP_EVERY EXISTS_TAC
    [`s:A->bool`; `rF:(A->A)->complex^2^2`; `s':A->bool`;
     `galois_group(subfield_generated k {},
                   subfield_generated k s') (I:A->A)`;
     `\g. ring_matrix_mul complex_ring
           (ring_matrix_scalar complex_ring
             (dchi(num_of_int(cyclotomic_character k q g))))
           ((rF:(A->A)->complex^2^2) (\x. if x IN s then g x else x))`;
     `\i. {g | g IN group_carrier
                     (galois_group(subfield_generated k {},
                                   subfield_generated k s') I) /\
               (\x. if x IN s then g x else (x:A)) IN
               (H:num->(A->A)->bool) i}`;
     `\i g. (chi:num->(A->A)->complex) i (\x. if x IN s then g x else x) *
            (dchi:num->complex)(num_of_int(cyclotomic_character k q g))`;
     `a:num->int`;
     `\i. subring_generated (subfield_generated k (s':A->bool))
           (fixed_field (subfield_generated k s')
             {g | g IN group_carrier
                        (galois_group(subfield_generated k {},
                                      subfield_generated k s') I) /\
                  (\x. if x IN s then g x else (x:A)) IN
                  (H:num->(A->A)->bool) i})`;
     `f:num->A->bool`; `W:num->complex`; `lam:num->complex->complex`;
     `lam':num->complex->complex`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
    [rt_tac;
     sk_tac THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     rthom_tac; nf_tac; card_tac `0`; card_tac `1`; last_tac]) in
  let b2t_g7_assembly =
    let g7_gal_tac =
      UNDISCH_TAC `(s':A->bool) IN
          finite_galois_subfields(subfield_generated k {},k) I` THEN
      REWRITE_TAC[finite_galois_subfields; IN_ELIM_THM; number_field;
                  PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[RING_CHAR_SUBFIELD_GENERATED] in
    let g7_two = prove
     (`{i:num | i < 2} = {0,1}`,
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
        ARITH_TAC) in
    let g7_kback_tac =
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
        (let b = snd(dest_forall(concl th)) in
         is_eq b && is_comb(lhs b) && rator(lhs b) = `K:num->A ring`)
        then REWRITE_TAC[GSYM th] else NO_TAC) in
    let g7_cprod_tac =
      g7_kback_tac THEN REWRITE_TAC[g7_two] THEN
      SIMP_TAC[CPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; ARITH_EQ] THEN
      REWRITE_TAC[ASSUME `(a:num->int) 0 = &1`;
                  ASSUME `(a:num->int) 1 = --(&1)`; INT_NEG_NEG;
                  INT_ARITH `int_max (--(&1)) (&0) = &0 /\
                             int_max (&1) (&0) = &1`] THEN
      REWRITE_TAC[NUM_OF_INT_OF_NUM; complex_pow; COMPLEX_POW_1;
                  COMPLEX_MUL_RID; COMPLEX_MUL_LID] THEN
      DISCH_THEN ACCEPT_TAC in
    let g7_ext_tac n =
      FIRST_ASSUM(fun th -> if is_forall(concl th) &&
         free_in `W:num->complex` (concl th) then MP_TAC(SPEC n th)
         else NO_TAC) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN STRIP_TAC in
    let g7_cd_tac n =
      MP_TAC(ISPECL [mk_comb(`K:num->A ring`,n);
                     `subfield_generated k (s':A->bool)`; `I:A->A`;
                     mk_comb(`chi':num->(A->A)->complex`,n); `z:complex`]
        ARTIN_ABELIAN_LSERIES_CNJ) THEN
      ANTS_TAC THENL
       [g7_ext_tac n THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] in
    let g7_drop p = FIRST_X_ASSUM(fun th -> if p(concl th) then ALL_TAC
      else NO_TAC) in
    let g7_lhs v c = is_eq c && lhs c = v in
    let g7_kq c = is_forall c &&
      (let b = snd(dest_forall c) in
       is_eq b && is_comb(lhs b) && rator(lhs b) = `K:num->A ring`) in
    let g7_spec p n =
      FIRST_ASSUM(fun th -> if is_forall(concl th) && p(concl th)
        then MP_TAC(SPEC n th) else NO_TAC) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC ORELSE (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC);
        STRIP_TAC] in
    let g7_hasW c = free_in `W:num->complex` c in
    let g7_hasf c = is_forall c &&
      fst(dest_var(fst(dest_forall c))) = "i" &&
      free_in `f:num->A->bool` c && not(free_in `W:num->complex` c) in
    let g7_absnz = prove
     (`!d:int. ~(d = &0) ==> &0 < abs(real_of_int d)`,
      GEN_TAC THEN REWRITE_TAC[GSYM int_abs_th; GSYM int_of_num_th; GSYM int_lt]
      THEN INT_ARITH_TAC) in
    let g7_numabs = prove
     (`!d:int. &(num_of_int(abs d)) = abs(real_of_int d)`,
      GEN_TAC THEN REWRITE_TAC[GSYM int_of_num_th; GSYM int_abs_th] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      REWRITE_TAC[INT_ABS_POS]) in
    let g7_numabs_nz = prove
     (`!d:int. ~(d = &0) ==> ~(num_of_int(abs d) = 0)`,
      REPEAT STRIP_TAC THEN MP_TAC(SPEC `abs(d:int)` INT_OF_NUM_OF_INT) THEN
      ASM_REWRITE_TAC[INT_ABS_POS] THEN UNDISCH_TAC `~(d:int = &0)` THEN
      INT_ARITH_TAC) in
    let g7_hasnz c = is_forall c &&
      fst(dest_var(fst(dest_forall c))) = "i" &&
      can (find_term (fun t -> try fst(dest_const t) =
            "number_field_discriminant" with Failure _ -> false)) c &&
      not(free_in `W:num->complex` c) in
    let g7_D n = subst [n,`n:num`]
      `abs(real_of_int(number_field_discriminant ((K:num->A ring) n))) *
       &(ideal_norm (ring_of_integers (K n)) ((f:num->A->bool) n))` in
    let g7_LL n c = subst [n,`n:num`; c,`c:(A->A)->complex`]
      `artin_abelian_lseries ((K:num->A ring) n,subfield_generated k
        (s':A->bool))
         I c` in
    let g7_pos_tac =
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC g7_absnz THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ] THEN FIRST_ASSUM ACCEPT_TAC] in
    let g7_A n = subst [n,`n:num`]
      `num_of_int(abs(number_field_discriminant ((K:num->A ring) n))) *
       ideal_norm (ring_of_integers (K n)) ((f:num->A->bool) n)` in
    let g7_nz_tac = MATCH_MP_TAC g7_numabs_nz THEN FIRST_ASSUM ACCEPT_TAC in
    let g7_fin_tac =
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC ARTIN_COEFF_LSERIES_SUMMABLE THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[GSYM REAL_OF_NUM_MUL; g7_numabs] THEN ASM_SIMP_TAC[]] in
    prove(g7b_tm,
  DISCH_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
     MP_TAC(SPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
                   `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
                   `r:(A->A)->complex^2^2`; `q:num`; `dchi:num->complex`;
                   `rt:(A->A)->complex^2^2`]
       (MATCH_MP b2t_g7_data (ASSUME (inst [`:A`,`:B`] b1p_tm)))) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
     MP_TAC(SPECL [`k:A ring`; `r:(A->A)->complex^2^2`; `s:A->bool`;
                   `rF:(A->A)->complex^2^2`; `q:num`; `dchi:num->complex`;
                   `rt:(A->A)->complex^2^2`; `s':A->bool`; `G':(A->A)group`;
                   `rF':(A->A)->complex^2^2`; `H':num->(A->A)->bool`;
                   `chi':num->(A->A)->complex`; `a:num->int`;
                   `K:num->A ring`; `f:num->A->bool`]
       (ASSUME g6_tm)) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        lhs(concl th) = `G':(A->A)group` then SUBST_ALL_TAC th else NO_TAC) THEN
     SUBGOAL_THEN
      `!z. &1 < Re z
           ==> infsum (from 1)
                (\n. artin_coeff (k:A ring) (rt:(A->A)->complex^2^2) n /
                     Cx(&n) cpow z) *
               artin_abelian_lseries ((K:num->A ring) 1,
                                      subfield_generated k s') I
                 ((chi':num->(A->A)->complex) 1) z =
               artin_abelian_lseries (K 0,subfield_generated k s') I
                 (chi' 0) z`
     ASSUME_TAC THENL
      [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
       MP_TAC(ISPECL
        [`k:A ring`; `rt:(A->A)->complex^2^2`; `s':A->bool`;
         `subfield_generated k (s':A->bool)`;
         `galois_group(subfield_generated (subfield_generated k s')
                         {},
                       subfield_generated k (s':A->bool)) I`;
         `rF':(A->A)->complex^2^2`; `2`; `H':num->(A->A)->bool`;
         `chi':num->(A->A)->complex`; `a:num->int`; `z:complex`]
        ARTIN_LSERIES_MUL_PROD_POW_EQ_PROD_POW_OF_TRACE_EQ_SUM) THEN
       REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
       ANTS_TAC THENL
        [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
          [UNDISCH_TAC `(s':A->bool) IN
             finite_galois_subfields(subfield_generated k {},k) I` THEN
           SIMP_TAC[finite_galois_subfields; IN_ELIM_THM];
           FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting])
           THEN g7_gal_tac];
         g7_cprod_tac];
       ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting])
     THEN SUBGOAL_THEN
      `FINITE(IMAGE (rt:(A->A)->complex^2^2)
         (group_carrier(galois_group(subfield_generated k {},k) I)))`
     ASSUME_TAC THENL
      [MATCH_MP_TAC FINITE_SUBSET THEN
       EXISTS_TAC `IMAGE (rF':(A->A)->complex^2^2)
         (group_carrier(galois_group(subfield_generated k {},
                                     subfield_generated k s') I))` THEN
       CONJ_TAC THENL
        [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
         UNDISCH_TAC `(s':A->bool) IN
           finite_galois_subfields(subfield_generated k {},k) I` THEN
         SIMP_TAC[finite_galois_subfields; IN_ELIM_THM];
         REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `g:A->A` THEN
         DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
         EXISTS_TAC `\x. if x IN s' then (g:A->A) x else x` THEN
         CONJ_TAC THENL
          [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         MP_TAC(ISPECL [`k:A ring`; `s':A->bool`] QBAR_RESTRICTION) THEN
         ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
         REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                     FORALL_IN_IMAGE] THEN
         UNDISCH_TAC `(g:A->A) IN
           group_carrier(galois_group(subfield_generated k {},k) I)`
         THEN SMT_TAC[]];
       ALL_TAC] THEN
  SUBGOAL_THEN
      `!z. &1 < Re z
           ==> infsum (from 1)
                (\n. cnj(artin_coeff (k:A ring) (rt:(A->A)->complex^2^2) n) /
                     Cx(&n) cpow z) *
               artin_abelian_lseries ((K:num->A ring) 1,
                                      subfield_generated k s') I
                 (cnj o (chi':num->(A->A)->complex) 1) z =
               artin_abelian_lseries (K 0,subfield_generated k s') I
                 (cnj o chi' 0) z`
     ASSUME_TAC THENL
      [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
       FIRST_ASSUM(MP_TAC o SPEC `cnj z`) THEN
       REWRITE_TAC[RE_CNJ; ASSUME `&1 < Re z`] THEN
       DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN REWRITE_TAC[CNJ_MUL] THEN
       MP_TAC(ISPECL [`artin_coeff (k:A ring) (rt:(A->A)->complex^2^2)`;
                      `z:complex`] INFSUM_DIRICHLET_SERIES_CNJ) THEN
       ANTS_TAC THENL
        [MATCH_MP_TAC ARTIN_COEFF_LSERIES_SUMMABLE THEN
         REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
         ASM_REWRITE_TAC[RE_CNJ];
         DISCH_THEN SUBST1_TAC] THEN
       g7_cd_tac `0` THEN g7_cd_tac `1` THEN
       DISCH_THEN ACCEPT_TAC;
       ALL_TAC] THEN
  g7_drop g7_kq THEN
     g7_drop (g7_lhs `rt:(A->A)->complex^2^2`) THEN
     g7_drop (g7_lhs `r:(A->A)->complex^2^2`) THEN
     g7_drop (g7_lhs `rF':(A->A)->complex^2^2`) THEN
     SUBGOAL_THEN
      `!z. &1 < Re z
           ==> ~(artin_abelian_lseries ((K:num->A ring) 1,
                                        subfield_generated k (s':A->bool)) I
                   ((chi':num->(A->A)->complex) 1) z = Cx(&0)) /\
               ~(artin_abelian_lseries (K 1,subfield_generated k s') I
                   (cnj o chi' 1) z = Cx(&0))`
     ASSUME_TAC THENL
      [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
       g7_spec g7_hasW `1` THEN
       MP_TAC(ISPECL [`(K:num->A ring) 1`; `subfield_generated k (s':A->bool)`;
                      `I:A->A`; `(chi':num->(A->A)->complex) 1`; `z:complex`]
         ARTIN_ABELIAN_LSERIES_CNJ) THEN
       ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       REWRITE_TAC[CNJ_EQ_0] THEN
       MP_TAC(ISPECL [`(K:num->A ring) 1`; `subfield_generated k (s':A->bool)`;
                      `I:A->A`; `(chi':num->(A->A)->complex) 1`; `z:complex`]
         ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT) THEN
       MP_TAC(ISPECL [`(K:num->A ring) 1`; `subfield_generated k (s':A->bool)`;
                      `I:A->A`; `(chi':num->(A->A)->complex) 1`; `cnj z`]
         ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT) THEN
       ASM_REWRITE_TAC[RE_CNJ] THEN SIMP_TAC[];
       ALL_TAC] THEN
  SUBGOAL_THEN
      `!i. i < 2
           ==> ~(number_field_discriminant ((K:num->A ring) i) = &0) /\
               ~(ideal_norm (ring_of_integers (K i)) ((f:num->A->bool) i) = 0)`
     ASSUME_TAC THENL
      [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       g7_spec g7_hasW `i:num` THEN g7_spec g7_hasf `i:num` THEN
       CONJ_TAC THENL
        [MATCH_MP_TAC NUMBER_FIELD_DISCRIMINANT_NONZERO THEN
         FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
         MATCH_MP_TAC IDEAL_NORM_POS THEN
         MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
         ASM_REWRITE_TAC[]];
       ALL_TAC] THEN
  MP_TAC(ISPECL
     [g7_D `0`; g7_D `1`; `3`; `(W:num->complex) 0`; `(W:num->complex) 1`;
      `(lam:num->complex->complex) 0`; `(lam':num->complex->complex) 0`;
      `(lam:num->complex->complex) 1`; `(lam':num->complex->complex) 1`;
      g7_LL `0` `(chi':num->(A->A)->complex) 0`;
      g7_LL `0` `cnj o (chi':num->(A->A)->complex) 0`;
      g7_LL `1` `(chi':num->(A->A)->complex) 1`;
      g7_LL `1` `cnj o (chi':num->(A->A)->complex) 1`;
      `\z. infsum (from 1)
            (\n. artin_coeff (k:A ring) (rt:(A->A)->complex^2^2) n /
                 Cx(&n) cpow z)`;
      `\z. infsum (from 1)
            (\n. cnj(artin_coeff (k:A ring) (rt:(A->A)->complex^2^2) n) /
                 Cx(&n) cpow z)`] COMPLETED_LSERIES_QUOTIENT_FE_ALGEBRA) THEN
    ANTS_TAC THENL
     [g7_spec g7_hasW `0` THEN g7_spec g7_hasW `1` THEN
      g7_spec g7_hasnz `0` THEN g7_spec g7_hasnz `1` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [g7_pos_tac; g7_pos_tac;
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[ARITH]];
      ALL_TAC] THEN
  DISCH_THEN(MP_TAC o BETA_RULE) THEN
    DISCH_THEN(X_CHOOSE_THEN `W0:complex`
     (X_CHOOSE_THEN `l1:complex->complex`
      (X_CHOOSE_THEN `l2:complex->complex`
       (X_CHOOSE_THEN `l1':complex->complex`
        (X_CHOOSE_THEN `l2':complex->complex` STRIP_ASSUME_TAC))))) THEN
    g7_spec g7_hasnz `0` THEN g7_spec g7_hasnz `1` THEN
    MAP_EVERY EXISTS_TAC
     [g7_A `0`; g7_A `1`; `W0:complex`; `l1:complex->complex`;
      `l2:complex->complex`; `l1':complex->complex`; `l2':complex->complex`]
    THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
    [g7_nz_tac; g7_nz_tac; g7_fin_tac]) in
  prove
   (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
      (iota:int#int->complex) (r:(A->A)->complex^2^2) (q:num)
      (dchi:num->complex) (rt:(A->A)->complex^2^2).
       qbar_setting k /\
       residual_galois_rep (subfield_generated k {},k) I
         (integer_mod_ring 3) rho /\
       IMAGE rho (group_carrier
                   (galois_group(subfield_generated k {},k) I)) =
       group_carrier(general_linear_group(integer_mod_ring 3)) /\
       (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I)
            ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                cyclotomic_character k 3 g) /\
       group_homomorphism (general_linear_group(integer_mod_ring 3),
                           general_linear_group(zsqrtd_ring(--(&2)))) psi /\
       (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
            ==> ring_matrix_map lt_red (psi g) = g) /\
       ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
       r = (\s. ring_matrix_map iota (psi(rho s))) /\
       prime q /\ 5 <= q /\
       (!v m. valuation_lies_over k (v,m) q
              ==> CARD(IMAGE r
                   (group_carrier
                     (inertia_group (subfield_generated k {},k) I
                        (subring_generated k v) m))) = 1) /\
       dirichlet_character q dchi /\ ~(dchi = chi_0 q) /\
       rt = (\g. ring_matrix_mul complex_ring
                   (ring_matrix_scalar complex_ring
                      (dchi(num_of_int(cyclotomic_character k q g))))
                   (r g))
       ==> ?(A1:num) (A2:num) (W:complex) (lam1:complex->complex)
            (lam2:complex->complex) (lam1':complex->complex)
            (lam2':complex->complex).
             ~(A1 = 0) /\ ~(A2 = 0) /\
             (!l v m.
                prime l /\ ~(l = q) /\ valuation_lies_over k (v,m) l /\
                coprime(CARD(IMAGE rt
                         (group_carrier
                           (inertia_group
                              (subfield_generated k {},k) I
                              (subring_generated k v) m))),l)
                ==> index l A1 +
                    ds_invariants_dim complex_ring
                      (inertia_group (subfield_generated k {},k) I
                         (subring_generated k v) m) rt =
                    2 + index l A2) /\
             ~(W = Cx(&0)) /\
             lam1 holomorphic_on (:complex) /\
             lam2 holomorphic_on (:complex) /\
             lam1' holomorphic_on (:complex) /\
             lam2' holomorphic_on (:complex) /\
             (!s. &1 < Re s
                  ==> summable (from 1)
                        (\n. artin_coeff k rt n / Cx(&n) cpow s) /\
                      ~(lam2 s = Cx(&0)) /\ ~(lam2' s = Cx(&0)) /\
                      lam1 s =
                      lam2 s *
                      (Cx(sqrt(&A1 / &A2) / (&2 * pi)) cpow s * cgamma s *
                       infsum (from 1)
                         (\n. artin_coeff k rt n / Cx(&n) cpow s)) /\
                      lam1' s =
                      lam2' s *
                      (Cx(sqrt(&A1 / &A2) / (&2 * pi)) cpow s * cgamma s *
                       infsum (from 1)
                         (\n. cnj(artin_coeff k rt n) / Cx(&n) cpow s))) /\
             (!s. lam1(Cx(&1) - s) = W * lam1' s) /\
             (!s. lam2(Cx(&1) - s) = lam2' s)`,
    ACCEPT_TAC(MATCH_MP
     (MATCH_MP b2t_g7_assembly
       (INST_TYPE [`:A`,`:B`] ARTIN_ABELIAN_COMPLETED_LSERIES_FE_RAMIFIED))
     RESIDUAL_GL2_F3_TWIST_TAME_RELATION));;

the_interface := artinltwist_saved_interface;;
