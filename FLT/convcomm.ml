(* ========================================================================= *)
(* Commutation of right convolutions by level spherical and archimedean      *)
(* bi-finite test functions on adelic GL2: convolution kernels and           *)
(* translations, the row isometry subgroups at the infinite places, the      *)
(* symmetry of the slab kernel on type spans and on slices, and the          *)
(* commutation at a compact level and at the level-one and principal level   *)
(* families.                                                                 *)
(* General lemmas are top-level theorems.                                    *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority         *)
(* is pinned, and the saved interface is restored at the end.                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 23 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "Library/representations.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "FLT/funspanbasis.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/archsplitk3.ml";;
needs "FLT/adelicprincipalunit.ml";;
needs "FLT/spectralcarrier.ml";;
needs "FLT/spectralcusp.ml";;
needs "FLT/spectralcuspintegral.ml";;
needs "FLT/spectralcuspadj.ml";;
needs "FLT/cuspcyclic.ml";;
needs "FLT/adele_haargl2.ml";;
needs "FLT/spectralcuspliftconv.ml";;
needs "FLT/convbiisotypic.ml";;
needs "FLT/convlevelcore.ml";;

let convcomm_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* For a left and right invariant measure on a group, the integral of        *)
(* f(c * y * inv c) is the integral of f.                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONJ_INVARIANT_MEASURE_INTEGRAL = prove
 (`!(G:A group) (m:A measure_space) c (f:A->real^N).
        left_invariant_measure G m /\ right_invariant_measure G m /\
        c IN group_carrier G
        ==> measure_integral m
              (\y. f(group_mul G (group_mul G c y) (group_inv G c))) =
            measure_integral m f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `left_invariant_measure (opposite_group G) (m:A measure_space)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `right_invariant_measure G (m:A measure_space)` THEN
    REWRITE_TAC[left_invariant_measure; right_invariant_measure;
                OPPOSITE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC
  THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`opposite_group G:A group`; `m:A measure_space`;
                 `group_inv G c:A`;
                 `\z:A. (f:A->real^N)(group_mul G c z)`] GRP_LINV_INTEGRAL) THEN
  ASM_SIMP_TAC[OPPOSITE_GROUP; GROUP_INV] THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `c:A`; `f:A->real^N`]
         GRP_LINV_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->real^N) g.
      (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The convolution kernel commutes with a left translation of its first      *)
(* argument.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONV_KER_LEFT_TRANSLATE = prove
 (`!(G:X group) (m:X measure_space) (H:P->K group) (e:P->K->X) (W:P->bool)
    (L:P->K->(X->complex)->(X->complex))
    (kk:(X->complex)->(X->complex)->(X->complex)).
        left_invariant_measure G m /\
        (!w g. w IN W /\ g IN group_carrier (H w)
               ==> e w g IN group_carrier G) /\
        (!w g f. L w g f =
                 (\y. if y IN group_carrier G
                      then f (group_mul G (group_inv G (e w g)) y)
                      else Cx(&0))) /\
        (!f1 f2. kk f1 f2 =
                 (\x. if x IN group_carrier G
                      then measure_integral m
                             (\y. f1 y * f2 (group_mul G (group_inv G y) x))
                      else Cx(&0)))
        ==> !w g f1 f2. w IN W /\ g IN group_carrier (H w)
                        ==> kk (L w g f1) f2 = L w g (kk f1 f2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:P->K->X) w g IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:X group)` ASSUME_TAC
  THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
  ASM_CASES_TAC `(x:X) IN group_carrier G` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m
     (\y. (f1:X->complex) (group_mul G (group_inv G ((e:P->K->X) w g)) y) *
          (f2:X->complex) (group_mul G (group_inv G y) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:X measure_space) (f:X->complex) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC CONV_KER_LEFT_FUN THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For fa invariant under conjugation by the embedded elements, the          *)
(* kernel with fa commutes with a left translation of its second             *)
(* argument.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONV_KER_LEFT_TRANSLATE_ARG = prove
 (`!(G:X group) (m:X measure_space) (H:P->K group) (e:P->K->X) (W:P->bool)
    (L:P->K->(X->complex)->(X->complex))
    (kk:(X->complex)->(X->complex)->(X->complex)) (fa:X->complex).
        left_invariant_measure G m /\ right_invariant_measure G m /\
        (!w g. w IN W /\ g IN group_carrier (H w)
               ==> e w g IN group_carrier G) /\
        (!w g f. L w g f =
                 (\y. if y IN group_carrier G
                      then f (group_mul G (group_inv G (e w g)) y)
                      else Cx(&0))) /\
        (!f1 f2. kk f1 f2 =
                 (\x. if x IN group_carrier G
                      then measure_integral m
                             (\y. f1 y * f2 (group_mul G (group_inv G y) x))
                      else Cx(&0))) /\
        (!w g y. w IN W /\ g IN group_carrier (H w) /\ y IN group_carrier G
                 ==> fa (group_mul G (group_mul G (e w g) y)
                                     (group_inv G (e w g))) = fa y)
        ==> !w g f. w IN W /\ g IN group_carrier (H w)
                    ==> kk fa (L w g f) = L w g (kk fa f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `c = (e:P->K->X) w g` THEN
  SUBGOAL_THEN `(c:X) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:X group)` ASSUME_TAC
  THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
  ASM_CASES_TAC `(x:X) IN group_carrier G` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m
     (\y. (fa:X->complex) y *
          (f:X->complex) (group_mul G (group_inv G c)
                           (group_mul G (group_inv G y) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:X measure_space) (f:X->complex) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m
     (\y. (\y. (fa:X->complex) y *
               (f:X->complex) (group_mul G (group_inv G c)
                                (group_mul G (group_inv G y) x)))
          (group_mul G (group_mul G c y) (group_inv G c)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_CONJ_INVARIANT_MEASURE_INTEGRAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:X measure_space) (f:X->complex) g.
      (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(fa:X->complex) (group_mul G (group_mul G c y) (group_inv G c)) = fa y`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_MUL; GROUP_INV] THEN
  SUBGOAL_THEN
   `!a z. a IN group_carrier G /\ z IN group_carrier G
          ==> group_mul G (group_inv G a) (group_mul G a z) = (z:X)`
  ASSUME_TAC THENL
   [SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* The kernel against a continuous compactly supported fa is linear on       *)
(* continuous functions, on both sides.                                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONV_KER_LINEAR = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space)
    (kk:(A->complex)->(A->complex)->(A->complex)) (fa:A->complex)
    (kf:A->bool) (C:(A->complex)->bool).
        topological_group G top /\
        (!h kh. continuous_map (top,euclidean) h /\ compact_in top kh /\
                (!a. a IN group_carrier G /\ ~(a IN kh) ==> h a = Cx(&0))
                ==> measure_integrable nu h) /\
        continuous_map (top,euclidean) fa /\ compact_in top kf /\
        (!a. a IN group_carrier G /\ ~(a IN kf) ==> fa a = Cx(&0)) /\
        (!f. f IN C ==> continuous_map (top,euclidean) f) /\
        (!f1 f2. kk f1 f2 =
                 (\x. if x IN group_carrier G
                      then measure_integral nu
                             (\y. f1 y * f2 (group_mul G (group_inv G y) x))
                      else Cx(&0)))
        ==> (!f1 f2 c1 c2. f1 IN C /\ f2 IN C
                           ==> kk (\x. c1 * f1 x + c2 * f2 x) fa =
                               (\x. c1 * kk f1 fa x + c2 * kk f2 fa x)) /\
            (!f1 f2 c1 c2. f1 IN C /\ f2 IN C
                           ==> kk fa (\x. c1 * f1 x + c2 * f2 x) =
                               (\x. c1 * kk fa f1 x + c2 * kk fa f2 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c (f:A->complex). continuous_map (top,euclidean) f
                       ==> continuous_map (top,euclidean) (\x. c * f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`top:A topology`; `\x:A. (c:complex)`; `f:A->complex`]
           CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                   `fa:A->complex`; `\x:A. c1 * (f1:A->complex) x`;
                   `\x:A. c2 * (f2:A->complex) x`; `kf:A->bool`; `x:A`]
           CONV_KER_ADD_OF_COMPACT_SUPPORT) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[CONV_KER_CMUL];
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                   `fa:A->complex`; `\x:A. c1 * (f1:A->complex) x`;
                   `\x:A. c2 * (f2:A->complex) x`; `kf:A->bool`; `x:A`]
           CONV_KER_ADD_OF_COMPACT_SUPPORT) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    REWRITE_TAC[CONV_KER_CMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Continuous functions vanishing off the group are closed under zero,       *)
(* linear combinations and left and right translations.                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSLATION_CONTINUOUS_CLOSED = prove
 (`!(G:A group) (top:A topology) (H:P->K group) (e:P->K->A) (W:P->bool)
    (L:P->K->(A->complex)->(A->complex))
    (R:P->K->(A->complex)->(A->complex)) (C:(A->complex)->bool).
        topological_group G top /\
        (!w g. w IN W /\ g IN group_carrier (H w)
               ==> e w g IN group_carrier G) /\
        (!w g f. L w g f =
                 (\y. if y IN group_carrier G
                      then f (group_mul G (group_inv G (e w g)) y)
                      else Cx(&0))) /\
        (!w g f. R w g f =
                 (\y. if y IN group_carrier G
                      then f (group_mul G y (e w g))
                      else Cx(&0))) /\
        C = {f | continuous_map (top,euclidean) f /\
                 (!y. ~(y IN group_carrier G) ==> f y = Cx(&0))}
        ==> (\x. Cx(&0)) IN C /\
            (!f1 f2 c1 c2. f1 IN C /\ f2 IN C
                           ==> (\x. c1 * f1 x + c2 * f2 x) IN C) /\
            (!w g f. w IN W /\ g IN group_carrier (H w) /\ f IN C
                     ==> L w g f IN C) /\
            (!w g f. w IN W /\ g IN group_carrier (H w) /\ f IN C
                     ==> R w g f IN C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[topological_group]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c (f:A->complex). continuous_map (top,euclidean) f
                       ==> continuous_map (top,euclidean) (\x. c * f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`top:A topology`; `\x:A. (c:complex)`; `f:A->complex`]
           CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_ADD THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\y. (f:A->complex)
                     (group_mul G (group_inv G ((e:P->K->A) w g)) y)` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `euclidean:complex topology`;
                   `f:A->complex`; `group_inv G ((e:P->K->A) w g)`]
           CONTINUOUS_MAP_GROUP_TRANSLATES_COMPOSE) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\y. (f:A->complex) (group_mul G y ((e:P->K->A) w g))` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `euclidean:complex topology`;
                   `f:A->complex`; `(e:P->K->A) w g`]
           CONTINUOUS_MAP_GROUP_TRANSLATES_COMPOSE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* On GL2 of the infinite adeles: the kernel with a conjugation              *)
(* invariant fa is symmetric on functions fixed by L g o R g at every        *)
(* infinite place.                                                           *)
(* ------------------------------------------------------------------------- *)

let ARCH_CONV_KER_COMM_OF_PLACE_INVARIANT = prove
 (`!(k:A ring) (m:(((A->complex)->complex)^2^2)measure_space)
    (H:(A->real)->(complex^2^2)group)
    (L:(A->real)->complex^2^2->
       (((A->complex)->complex)^2^2->complex)->
       (((A->complex)->complex)^2^2->complex))
    (R:(A->real)->complex^2^2->
       (((A->complex)->complex)^2^2->complex)->
       (((A->complex)->complex)^2^2->complex))
    (kk:(((A->complex)->complex)^2^2->complex)->
        (((A->complex)->complex)^2^2->complex)->
        (((A->complex)->complex)^2^2->complex))
    (fa:((A->complex)->complex)^2^2->complex)
    (n:((A->complex)->complex)^2^2->complex).
        number_field k /\
        left_invariant_measure
          (general_linear_group(infinite_adele_ring k)) m /\
        right_invariant_measure
          (general_linear_group(infinite_adele_ring k)) m /\
        pushforward_measure (arch_theta k)
          (group_carrier(general_linear_group(infinite_adele_ring k))) m = m /\
        pushforward_measure
          (group_inv(general_linear_group(infinite_adele_ring k)))
          (group_carrier(general_linear_group(infinite_adele_ring k))) m = m /\
        (!w. w IN infinite_places k
             ==> group_carrier (H w) = arch_row_isometry0 k w) /\
        (!w g f. L w g f =
                 (\y. if y IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                      then f (group_mul
                               (general_linear_group(infinite_adele_ring k))
                               (group_inv
                                 (general_linear_group(infinite_adele_ring k))
                                 (arch_inf_gl_incl_at k w g)) y)
                      else Cx(&0))) /\
        (!w g f. R w g f =
                 (\y. if y IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                      then f (group_mul
                               (general_linear_group(infinite_adele_ring k))
                               y (arch_inf_gl_incl_at k w g))
                      else Cx(&0))) /\
        (!f1 f2. kk f1 f2 =
                 (\x. if x IN group_carrier
                               (general_linear_group(infinite_adele_ring k))
                      then measure_integral m
                             (\y. f1 y *
                                  f2 (group_mul
                                       (general_linear_group
                                         (infinite_adele_ring k))
                                       (group_inv
                                         (general_linear_group
                                           (infinite_adele_ring k)) y) x))
                      else Cx(&0))) /\
        (!w g y. w IN infinite_places k /\ g IN arch_row_isometry0 k w /\
                 y IN group_carrier
                        (general_linear_group(infinite_adele_ring k))
                 ==> fa(group_mul (general_linear_group(infinite_adele_ring k))
                         (group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (arch_inf_gl_incl_at k w g) y)
                         (group_inv
                           (general_linear_group(infinite_adele_ring k))
                           (arch_inf_gl_incl_at k w g))) = fa y) /\
        (!w g. w IN infinite_places k /\ g IN group_carrier (H w)
               ==> L w g (R w g n) = n)
        ==> kk fa n = kk n fa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring k):
     (((A->complex)->complex)^2^2)group`;
    `H:(A->real)->(complex^2^2)group`; `arch_inf_gl_incl_at (k:A ring)`;
    `infinite_places (k:A ring)`;
    `L:(A->real)->complex^2^2->
       (((A->complex)->complex)^2^2->complex)->
       (((A->complex)->complex)^2^2->complex)`;
    `R:(A->real)->complex^2^2->
       (((A->complex)->complex)^2^2->complex)->
       (((A->complex)->complex)^2^2->complex)`;
    `n:((A->complex)->complex)^2^2->complex`]
   GROUP_TRANSLATION_CONJ_INVARIANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ARCH_INF_GL_INCL_AT_IN_GL THEN
    ASM_SMT_TAC[];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC ARCH_PLACE_INVARIANT_CONV_KER_COMM_PUSHFORWARD THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Distinct infinite places have distinct embeddings, also up to             *)
(* complex conjugation.                                                      *)
(* ------------------------------------------------------------------------- *)

let ARCH_PLACE_EMBEDDINGS_DISTINCT = prove
 (`!(k:A ring) (w:A->real) (w':A->real).
        w IN infinite_places k /\ w' IN infinite_places k /\ ~(w = w')
        ==> ~(infinite_place_embedding k w = infinite_place_embedding k w') /\
            ~(infinite_place_embedding k w =
              RESTRICTION (ring_carrier k)
                          (cnj o infinite_place_embedding k w')) /\
            ~(RESTRICTION (ring_carrier k)
                          (cnj o infinite_place_embedding k w) =
              infinite_place_embedding k w') /\
            ~(RESTRICTION (ring_carrier k)
                          (cnj o infinite_place_embedding k w) =
              RESTRICTION (ring_carrier k)
                          (cnj o infinite_place_embedding k w'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  MP_TAC(SPECL [`k:A ring`; `w':A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = infinite_place_embedding (k:A ring) (w:A->real)` THEN
  ABBREV_TAC `e' = infinite_place_embedding (k:A ring) (w':A->real)` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] INFINITE_PLACE_EMBEDDINGS) THEN
  MP_TAC(ISPECL [`k:A ring`; `e':A->complex`] INFINITE_PLACE_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* The archimedean inclusions of row isometries at two distinct places       *)
(* commute in GL2 of the infinite adeles.                                    *)
(* ------------------------------------------------------------------------- *)

let ARCH_INF_GL_INCL_AT_COMMUTE = prove
 (`!(k:A ring) (w:A->real) (w':A->real) (g:complex^2^2) (h:complex^2^2).
        w IN infinite_places k /\ w' IN infinite_places k /\ ~(w = w') /\
        g IN arch_row_isometry0 k w /\ h IN arch_row_isometry0 k w'
        ==> group_mul (general_linear_group(infinite_adele_ring k))
              (arch_inf_gl_incl_at k w g) (arch_inf_gl_incl_at k w' h) =
            group_mul (general_linear_group(infinite_adele_ring k))
              (arch_inf_gl_incl_at k w' h) (arch_inf_gl_incl_at k w g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`; `w':A->real`]
         ARCH_PLACE_EMBEDDINGS_DISTINCT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k (w:A->real) g) /\
    ring_matrix (infinite_adele_ring k) (arch_inf_gl_incl_at k (w':A->real) h)`
  STRIP_ASSUME_TAC THENL
  [MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `g:complex^2^2`]
      ARCH_INF_GL_INCL_AT_IN_GL) THEN
   MP_TAC(ISPECL [`k:A ring`; `w':A->real`; `h:complex^2^2`]
       ARCH_INF_GL_INCL_AT_IN_GL) THEN
   ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
   ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MATRIX_MUL_2] THEN
  SIMP_TAC[arch_inf_gl_incl_at; arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2;
           ARITH; FST] THEN
  REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `z:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; ARITH_EQ; RING_MATRIX_MUL_2;
               COMPLEX_RING_CLAUSES] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A 2x2 complex row isometry of determinant 1 is [a, --cnj c; c, cnj a]     *)
(* with norm a pow 2 + norm c pow 2 = 1.                                     *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_ROW_ISOMETRY_DET_1 = prove
 (`!a b c d:complex.
        complex_row_isometry (ring_mat2 a b c d) /\
        ring_matrix_det complex_ring (ring_mat2 a b c d) = Cx(&1) <=>
        b = --cnj c /\ d = cnj a /\ norm a pow 2 + norm c pow 2 = &1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC)
                               ASSUME_TAC) THEN
    DISCH_THEN(fun th -> MAP_EVERY (MP_TAC o C ISPECL th)
      [[`Cx(&1)`;`Cx(&0)`]; [`Cx(&0)`;`Cx(&1)`]; [`Cx(&1)`;`Cx(&1)`];
       [`Cx(&1)`;`ii`]]) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC th THEN MP_TAC(AP_TERM `cnj` th)) THEN
    MP_TAC COMPLEX_POW_II_2 THEN
    REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_POW; COMPLEX_NORM_POW_2;
                CNJ_ADD; CNJ_MUL; CNJ_SUB; CNJ_NEG; CNJ_CX; CNJ_II] THEN
    REWRITE_TAC[IMP_IMP] THEN
    MATCH_MP_TAC(TAUT `(p ==> q) /\ (p ==> r) /\ (p ==> s)
                       ==> (p ==> q /\ r /\ s)`) THEN
    REPEAT CONJ_TAC THEN CONV_TAC COMPLEX_RING;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `a * cnj a - --cnj c * c = Cx(&1)`
     (fun th -> REWRITE_TAC[th; COMPLEX_NORM_CX; REAL_ABS_NUM]) THENL
     [UNDISCH_TAC `norm(a:complex) pow 2 + norm(c:complex) pow 2 = &1` THEN
      REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_POW; COMPLEX_NORM_POW_2] THEN
      CONV_TAC COMPLEX_RING;
      REPEAT GEN_TAC THEN
      UNDISCH_TAC `norm(a:complex) pow 2 + norm(c:complex) pow 2 = &1` THEN
      REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_POW; COMPLEX_NORM_POW_2;
                  CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CNJ] THEN
      CONV_TAC COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* All entries of ring_mat2 a b c d are real iff a, b, c and d are.          *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_REAL_COMPONENTS = prove
 (`!a b c d:complex.
        (!i j. real((ring_mat2 a b c d:complex^2^2)$i$j)) <=>
        real a /\ real b /\ real c /\ real d`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th -> MP_TAC(SPECL [`1`;`1`] th) THEN
      MP_TAC(SPECL [`1`;`2`] th) THEN MP_TAC(SPECL [`2`;`1`] th) THEN
      MP_TAC(SPECL [`2`;`2`] th)) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN SIMP_TAC[];
    STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    SUBGOAL_THEN
     `?k l. (k = 1 \/ k = 2) /\ (l = 1 \/ l = 2) /\
            (ring_mat2 a b c d:complex^2^2)$i$j =
            (ring_mat2 a b c d:complex^2^2)$k$l`
    MP_TAC THENL
     [MP_TAC(ISPEC `i:num` (INST_TYPE [`:complex^2`,`:A`; `:2`,`:N`]
                           FINITE_INDEX_INRANGE)) THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPEC `j:num` (INST_TYPE [`:complex`,`:A`; `:2`,`:N`]
                           FINITE_INDEX_INRANGE)) THEN
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `l:num`] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT]]]);;

(* ------------------------------------------------------------------------- *)
(* Membership in arch_row_isometry0 by the two parameters a and c.           *)
(* ------------------------------------------------------------------------- *)

let ARCH_ROW_ISOMETRY0_MEM = prove
 (`!(k:A ring) (w:A->real) (m:complex^2^2).
        m IN arch_row_isometry0 k w <=>
        ?a c. m = ring_mat2 a (--cnj c) c (cnj a) /\
              norm a pow 2 + norm c pow 2 = &1 /\
              (w IN real_infinite_places k ==> real a /\ real c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
  MP_TAC(ISPEC `m:complex^2^2` RING_MAT2_EXPAND) THEN
  SPEC_TAC(`(m:complex^2^2)$1$1`,`a:complex`) THEN
  SPEC_TAC(`(m:complex^2^2)$1$2`,`b:complex`) THEN
  SPEC_TAC(`(m:complex^2^2)$2$1`,`c:complex`) THEN
  SPEC_TAC(`(m:complex^2^2)$2$2`,`d:complex`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RING_MAT2_ROW_ISOMETRY_DET_1; RING_MAT2_REAL_COMPONENTS;
              RING_MAT2_EQ] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`a:complex`; `c:complex`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `w IN real_infinite_places (k:A ring)
                 ==> real a /\ real b /\ real c /\ real d` THEN
    CONV_TAC TAUT;
    DISCH_THEN(X_CHOOSE_THEN `a':complex` (X_CHOOSE_THEN `c':complex`
      STRIP_ASSUME_TAC)) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `!z. (real(cnj z) <=> real z) /\ (real(--z) <=> real z)`
     (fun th -> ASM_REWRITE_TAC[th]) THENL
     [REWRITE_TAC[real; IM_CNJ; IM_NEG] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `w IN real_infinite_places (k:A ring)
                 ==> real a' /\ real c'` THEN
    CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* arch_row_isometry0 k w is a subgroup of GL2 of the complex numbers.       *)
(* ------------------------------------------------------------------------- *)

let ARCH_ROW_ISOMETRY0_SUBGROUP_OF = prove
 (`!(k:A ring) (w:A->real).
        arch_row_isometry0 k w subgroup_of general_linear_group complex_ring`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!z. (real(cnj z) <=> real z) /\ (real(--z) <=> real z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[real; IM_CNJ; IM_NEG] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!a c. norm a pow 2 + norm c pow 2 = &1
                      ==> a * cnj a - --cnj c * c = Cx(&1)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_POW; COMPLEX_NORM_POW_2] THEN
    CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP; SUBSET; IN_ELIM_THM;
              RING_MATRIX_1_MAT2] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM; ring_matrix;
                COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    SIMP_TAC[REWRITE_RULE[COMPLEX_RING_CLAUSES]
              (ISPEC `complex_ring` RING_UNIT_1)];
    REWRITE_TAC[ARCH_ROW_ISOMETRY0_MEM; COMPLEX_RING_CLAUSES] THEN
    MAP_EVERY EXISTS_TAC [`Cx(&1)`; `Cx(&0)`] THEN
    REWRITE_TAC[CNJ_CX; COMPLEX_NEG_0; COMPLEX_NORM_CX; REAL_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[ARCH_ROW_ISOMETRY0_MEM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:complex^2^2`; `a:complex`; `c:complex`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`complex_ring`; `a:complex`; `--cnj c`; `c:complex`;
                   `cnj a`] RING_MATRIX_INV_MAT2_DET_1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN ANTS_TAC THENL
     [REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`a:complex`; `c:complex`]) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      DISCH_THEN SUBST1_TAC] THEN
    MAP_EVERY EXISTS_TAC [`cnj a`; `--c:complex`] THEN
    ASM_REWRITE_TAC[CNJ_CNJ; CNJ_NEG; COMPLEX_NEG_NEG; COMPLEX_NORM_CNJ;
                    NORM_NEG] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:complex^2^2`; `y:complex^2^2`] THEN
    REWRITE_TAC[ARCH_ROW_ISOMETRY0_MEM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a1:complex` (X_CHOOSE_THEN `c1:complex`
        STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `a2:complex` (X_CHOOSE_THEN `c2:complex`
        STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REWRITE_RULE[COMPLEX_RING_CLAUSES; IN_UNIV]
                 (ISPEC `complex_ring` RING_MATRIX_MUL_MAT2)] THEN
    MAP_EVERY EXISTS_TAC [`a1 * a2 + --cnj c1 * c2`;
                          `c1 * a2 + cnj a1 * c2`] THEN
    REWRITE_TAC[RING_MAT2_EQ; CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CNJ] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC COMPLEX_RING) THENL
     [MAP_EVERY UNDISCH_TAC
       [`norm(a1:complex) pow 2 + norm(c1:complex) pow 2 = &1`;
        `norm(a2:complex) pow 2 + norm(c2:complex) pow 2 = &1`] THEN
      REWRITE_TAC[GSYM CX_INJ; CX_ADD; CX_POW; COMPLEX_NORM_POW_2;
                  CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CNJ] THEN
      CONV_TAC COMPLEX_RING;
      DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_ADD; REAL_MUL]]]);;

(* ------------------------------------------------------------------------- *)
(* The subgroup it generates has it as carrier and the adjugate as           *)
(* inverse.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ARCH_ROW_ISOMETRY0_GROUP_FACTS = prove
 (`!(k:A ring) (w:A->real).
        group_carrier
          (subgroup_generated (general_linear_group complex_ring)
                              (arch_row_isometry0 k w)) =
        arch_row_isometry0 k w /\
        (!g. g IN arch_row_isometry0 k w
             ==> group_inv
                   (subgroup_generated (general_linear_group complex_ring)
                                       (arch_row_isometry0 k w)) g =
                 ring_mat2 (g$2$2) (--(g$1$2)) (--(g$2$1)) (g$1$1))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           ARCH_ROW_ISOMETRY0_SUBGROUP_OF] THEN
  REWRITE_TAC[SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[ARCH_ROW_ISOMETRY0_MEM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:complex^2^2`; `a:complex`; `c:complex`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  MP_TAC(ISPECL [`complex_ring`; `a:complex`; `--cnj c`; `c:complex`;
                 `cnj a`] RING_MATRIX_INV_MAT2_DET_1) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN ANTS_TAC THENL
   [UNDISCH_TAC `norm(a:complex) pow 2 + norm(c:complex) pow 2 = &1` THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; GSYM CX_INJ; CX_ADD; CX_POW;
                COMPLEX_NORM_POW_2] THEN
    CONV_TAC COMPLEX_RING;
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* For an open compact subgroup u of finite adelic GL2, the slab             *)
(* kernel with a conjugation invariant continuous compactly supported        *)
(* fa is symmetric on continuous functions in all left and right type        *)
(* spans of irreducible types.                                               *)
(* ------------------------------------------------------------------------- *)

let CONV_KER_COMM_OF_TYPES = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
    (u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool)
    (tp:(A->real)->num#(complex^2^2->num->num->complex))
    (fa:((A->complex)->complex)^2^2->complex)
    (kf:((A->complex)->complex)^2^2->bool)
    (psi:((A->complex)->complex)^2^2->complex) z.
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        right_invariant_measure (general_linear_group(adele_ring k)) m /\
        u subgroup_of
        general_linear_group(finite_adele_ring(ring_of_integers k)) /\
        open_in (general_linear_topology
                  (finite_adele_ring(ring_of_integers k))
                  (finite_adele_topology(ring_of_integers k))) u /\
        closed_in (general_linear_topology
                    (finite_adele_ring(ring_of_integers k))
                    (finite_adele_topology(ring_of_integers k))) u /\
        compact_in (general_linear_topology
                     (finite_adele_ring(ring_of_integers k))
                     (finite_adele_topology(ring_of_integers k))) u /\
        (!w. w IN infinite_places k
             ==> irreducible_group_module complex_ring
                   (subgroup_generated (general_linear_group complex_ring)
                                       (arch_row_isometry0 k w))
                   (product_module (1..FST(tp w))
                                   (\i. ring_module complex_ring))
                   (\g v. RESTRICTION (1..FST(tp w))
                            (\i. vsum (1..FST(tp w))
                                      (\j. SND(tp w) g i j * v j)))) /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) fa /\
        compact_in (general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k)) kf /\
        (!a. a IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
             ~(a IN kf) ==> fa a = Cx(&0)) /\
        (!w c y. w IN infinite_places k /\ c IN arch_row_isometry0 k w /\
                 y IN group_carrier(general_linear_group(infinite_adele_ring k))
                 ==> fa(group_mul (general_linear_group(infinite_adele_ring k))
                         (group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (arch_inf_gl_incl_at k w c) y)
                         (group_inv
                           (general_linear_group(infinite_adele_ring k))
                           (arch_inf_gl_incl_at k w c))) = fa y) /\
        continuous_map
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k),euclidean) psi /\
        (!y. ~(y IN group_carrier(general_linear_group(infinite_adele_ring k)))
             ==> psi y = Cx(&0)) /\
        (!w. w IN infinite_places k
             ==> psi IN complex_function_span
                  {f | ?t j. (!j' g. j' IN 1..FST(tp w) /\
                                     g IN arch_row_isometry0 k w
                              ==> (\y. if y IN group_carrier
                                               (general_linear_group
                                                 (infinite_adele_ring k))
                                       then t j'
                                             (group_mul
                                               (general_linear_group
                                                 (infinite_adele_ring k))
                                               (group_inv
                                                 (general_linear_group
                                                   (infinite_adele_ring k))
                                                 (arch_inf_gl_incl_at k w g))
                                               y)
                                       else Cx(&0)) =
                                  (\x. vsum (1..FST(tp w))
                                         (\i. SND(tp w) g i j' * t i x))) /\
                             j IN 1..FST(tp w) /\ f = t j} /\
                 psi IN complex_function_span
                  {f | ?t j. (!j' g. j' IN 1..FST(tp w) /\
                                     g IN arch_row_isometry0 k w
                              ==> (\y. if y IN group_carrier
                                               (general_linear_group
                                                 (infinite_adele_ring k))
                                       then t j'
                                             (group_mul
                                               (general_linear_group
                                                 (infinite_adele_ring k)) y
                                               (arch_inf_gl_incl_at k w
                                                 (ring_mat2 (g$2$2)
                                                   (--(g$1$2)) (--(g$2$1))
                                                   (g$1$1))))
                                       else Cx(&0)) =
                                  (\x. vsum (1..FST(tp w))
                                         (\i. SND(tp w) g j' i * t i x))) /\
                             j IN 1..FST(tp w) /\ f = t j}) /\
        z IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> measure_integral
              (pushforward_measure (ring_matrix_map FST)
                (group_carrier(general_linear_group(infinite_adele_ring k)))
                (restrict_measure m
                  {y | y IN group_carrier(general_linear_group(adele_ring k)) /\
                       ring_matrix_map SND y IN u}))
              (\y. fa y *
                   psi(group_mul (general_linear_group(infinite_adele_ring k))
                        (group_inv (general_linear_group(infinite_adele_ring k))
                          y) z)) =
            measure_integral
              (pushforward_measure (ring_matrix_map FST)
                (group_carrier(general_linear_group(infinite_adele_ring k)))
                (restrict_measure m
                  {y | y IN group_carrier(general_linear_group(adele_ring k)) /\
                       ring_matrix_map SND y IN u}))
              (\y. psi y *
                   fa(group_mul (general_linear_group(infinite_adele_ring k))
                       (group_inv (general_linear_group(infinite_adele_ring k))
                         y) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `nu = pushforward_measure (ring_matrix_map FST)
          (group_carrier(general_linear_group(infinite_adele_ring k)))
          (restrict_measure
            (m:((((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               measure_space)
            {y | y IN group_carrier(general_linear_group(adele_ring k)) /\
                 ring_matrix_map SND y IN u})` THEN
  SUBGOAL_THEN
   `!h kh. continuous_map
            (general_linear_topology (infinite_adele_ring k)
               (infinite_adele_topology k),euclidean) h /\
           compact_in (general_linear_topology (infinite_adele_ring k)
                        (infinite_adele_topology k)) kh /\
           (!a. a IN group_carrier
                       (general_linear_group(infinite_adele_ring k)) /\
                ~(a IN kh) ==> h a = Cx(&0))
           ==> measure_integrable
                 (nu:(((A->complex)->complex)^2^2)measure_space) h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "nu" THEN REWRITE_TAC[adele_ring] THEN
    MATCH_MP_TAC GENERAL_LINEAR_PROD_RING_SLAB_NU_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC
     [`infinite_adele_topology k:((A->complex)->complex)topology`;
      `finite_adele_topology(ring_of_integers k)
         :((A->bool)->(num->A->bool)#(num->A->bool)->bool)topology`;
      `kh:((A->complex)->complex)^2^2->bool`] THEN
    REWRITE_TAC[GSYM adele_ring; GSYM adele_topology] THEN
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
                 TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group(infinite_adele_ring k))
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    MP_TAC(SPEC `k:A ring` TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
    REWRITE_TAC[topological_ring] THEN SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`]
    ADELE_GL2_SLAB_NU_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `nu:(((A->complex)->complex)^2^2)measure_space`) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [
    `general_linear_group(infinite_adele_ring (k:A ring))
      :(((A->complex)->complex)^2^2)group`;
    `\w:A->real. subgroup_generated (general_linear_group complex_ring)
                   (arch_row_isometry0 (k:A ring) w)`;
    `arch_inf_gl_incl_at (k:A ring)`;
    `infinite_places (k:A ring)`;
    `\(w:A->real) (g:complex^2^2)
      (f:((A->complex)->complex)^2^2->complex).
      (\y. if y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then f(group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv
                     (general_linear_group(infinite_adele_ring k))
                     (arch_inf_gl_incl_at (k:A ring) w g)) y)
           else Cx(&0))`;
    `\(w:A->real) (g:complex^2^2)
      (f:((A->complex)->complex)^2^2->complex).
      (\y. if y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then f(group_mul (general_linear_group(infinite_adele_ring k))
                   y (arch_inf_gl_incl_at (k:A ring) w g))
           else Cx(&0))`] GROUP_TRANSLATION_FAMILY_HYPS) THEN
  REWRITE_TAC[ARCH_ROW_ISOMETRY0_GROUP_FACTS] THEN ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC ARCH_ROW_ISOMETRY0_INCL_IN_GL;
      MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMMUTE] THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [
    `general_linear_group(infinite_adele_ring (k:A ring))
      :(((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
    `\w:A->real. subgroup_generated (general_linear_group complex_ring)
                   (arch_row_isometry0 (k:A ring) w)`;
    `arch_inf_gl_incl_at (k:A ring)`;
    `infinite_places (k:A ring)`;
    `\(w:A->real) (g:complex^2^2)
      (f:((A->complex)->complex)^2^2->complex).
      (\y. if y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then f(group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv
                     (general_linear_group(infinite_adele_ring k))
                     (arch_inf_gl_incl_at (k:A ring) w g)) y)
           else Cx(&0))`;
    `\(w:A->real) (g:complex^2^2)
      (f:((A->complex)->complex)^2^2->complex).
      (\y. if y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then f(group_mul (general_linear_group(infinite_adele_ring k))
                   y (arch_inf_gl_incl_at (k:A ring) w g))
           else Cx(&0))`;
    `{f:((A->complex)->complex)^2^2->complex |
       continuous_map
        (general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k),euclidean) f /\
       (!y. ~(y IN group_carrier
                     (general_linear_group(infinite_adele_ring k)))
            ==> f y = Cx(&0))}`]
    GROUP_TRANSLATION_CONTINUOUS_CLOSED) THEN
  ASM_REWRITE_TAC[ARCH_ROW_ISOMETRY0_GROUP_FACTS] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ARCH_ROW_ISOMETRY0_INCL_IN_GL THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [
    `general_linear_group(infinite_adele_ring (k:A ring))
      :(((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
    `nu:(((A->complex)->complex)^2^2)measure_space`;
    `\(f1:((A->complex)->complex)^2^2->complex)
      (f2:((A->complex)->complex)^2^2->complex).
      (\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then measure_integral
                  (nu:(((A->complex)->complex)^2^2)measure_space)
                  (\y. f1 y *
                       f2(group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (group_inv
                             (general_linear_group
                               (infinite_adele_ring (k:A ring))) y) x))
           else Cx(&0))`;
    `fa:((A->complex)->complex)^2^2->complex`;
                   `kf:((A->complex)->complex)^2^2->bool`;
                   `{f:((A->complex)->complex)^2^2->complex |
                      continuous_map
                       (general_linear_topology (infinite_adele_ring (k:A ring))
                          (infinite_adele_topology k),euclidean) f /\
                      (!y. ~(y IN group_carrier
                                  (general_linear_group(infinite_adele_ring k)))
                           ==> f y = Cx(&0))}`]
    GROUP_CONV_KER_LINEAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
  MP_TAC(ISPECL [
    `general_linear_group(infinite_adele_ring (k:A ring))
      :(((A->complex)->complex)^2^2)group`;
    `nu:(((A->complex)->complex)^2^2)measure_space`;
    `\w:A->real. subgroup_generated (general_linear_group complex_ring)
                   (arch_row_isometry0 (k:A ring) w)`;
    `arch_inf_gl_incl_at (k:A ring)`;
    `infinite_places (k:A ring)`;
    `\(w:A->real) (g:complex^2^2)
      (f:((A->complex)->complex)^2^2->complex).
      (\y. if y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then f(group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv
                     (general_linear_group(infinite_adele_ring k))
                     (arch_inf_gl_incl_at (k:A ring) w g)) y)
           else Cx(&0))`;
    `\(f1:((A->complex)->complex)^2^2->complex)
      (f2:((A->complex)->complex)^2^2->complex).
      (\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then measure_integral
                  (nu:(((A->complex)->complex)^2^2)measure_space)
                  (\y. f1 y *
                       f2(group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (group_inv
                             (general_linear_group
                               (infinite_adele_ring (k:A ring))) y) x))
           else Cx(&0))`] GROUP_CONV_KER_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[ARCH_ROW_ISOMETRY0_GROUP_FACTS] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ARCH_ROW_ISOMETRY0_INCL_IN_GL THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [
    `general_linear_group(infinite_adele_ring (k:A ring))
      :(((A->complex)->complex)^2^2)group`;
    `nu:(((A->complex)->complex)^2^2)measure_space`;
    `\w:A->real. subgroup_generated (general_linear_group complex_ring)
                   (arch_row_isometry0 (k:A ring) w)`;
    `arch_inf_gl_incl_at (k:A ring)`;
    `infinite_places (k:A ring)`;
    `\(w:A->real) (g:complex^2^2)
      (f:((A->complex)->complex)^2^2->complex).
      (\y. if y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then f(group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv
                     (general_linear_group(infinite_adele_ring k))
                     (arch_inf_gl_incl_at (k:A ring) w g)) y)
           else Cx(&0))`;
    `\(f1:((A->complex)->complex)^2^2->complex)
      (f2:((A->complex)->complex)^2^2->complex).
      (\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then measure_integral
                  (nu:(((A->complex)->complex)^2^2)measure_space)
                  (\y. f1 y *
                       f2(group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (group_inv
                             (general_linear_group
                               (infinite_adele_ring (k:A ring))) y) x))
           else Cx(&0))`;
                 `fa:((A->complex)->complex)^2^2->complex`]
    GROUP_CONV_KER_LEFT_TRANSLATE_ARG) THEN
  ASM_REWRITE_TAC[ARCH_ROW_ISOMETRY0_GROUP_FACTS] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ARCH_ROW_ISOMETRY0_INCL_IN_GL THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [
    `infinite_places (k:A ring)`;
    `\w:A->real. subgroup_generated (general_linear_group complex_ring)
                   (arch_row_isometry0 (k:A ring) w)`;
    `\w:A->real.
      FST((tp:(A->real)->num#(complex^2^2->num->num->complex)) w)`;
    `\w:A->real.
      SND((tp:(A->real)->num#(complex^2^2->num->num->complex)) w)`;
    `\(w:A->real) (g:complex^2^2)
      (f:((A->complex)->complex)^2^2->complex).
      (\y. if y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then f(group_mul (general_linear_group(infinite_adele_ring k))
                   (group_inv
                     (general_linear_group(infinite_adele_ring k))
                     (arch_inf_gl_incl_at (k:A ring) w g)) y)
           else Cx(&0))`;
    `\(w:A->real) (g:complex^2^2)
      (f:((A->complex)->complex)^2^2->complex).
      (\y. if y IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then f(group_mul (general_linear_group(infinite_adele_ring k))
                   y (arch_inf_gl_incl_at (k:A ring) w g))
           else Cx(&0))`;
    `{f:((A->complex)->complex)^2^2->complex |
       continuous_map
        (general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k),euclidean) f /\
       (!y. ~(y IN group_carrier
                     (general_linear_group(infinite_adele_ring k)))
            ==> f y = Cx(&0))}`;
    `\(f1:((A->complex)->complex)^2^2->complex)
      (f2:((A->complex)->complex)^2^2->complex).
      (\x. if x IN group_carrier
                     (general_linear_group(infinite_adele_ring k))
           then measure_integral
                  (nu:(((A->complex)->complex)^2^2)measure_space)
                  (\y. f1 y *
                       f2(group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (group_inv
                             (general_linear_group
                               (infinite_adele_ring (k:A ring))) y) x))
           else Cx(&0))`;
                 `fa:((A->complex)->complex)^2^2->complex`;
                 `psi:((A->complex)->complex)^2^2->complex`]
    BI_ISOTYPIC_PAIRING_SYMMETRIC) THEN
  REWRITE_TAC[ARCH_ROW_ISOMETRY0_GROUP_FACTS] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(X_GEN_TAC `n:((A->complex)->complex)^2^2->complex` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [
          `k:A ring`;
          `nu:(((A->complex)->complex)^2^2)measure_space`;
          `\w:A->real. subgroup_generated (general_linear_group complex_ring)
                         (arch_row_isometry0 (k:A ring) w)`;
          `\(w:A->real) (g:complex^2^2)
            (f:((A->complex)->complex)^2^2->complex).
            (\y. if y IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                 then f(group_mul (general_linear_group(infinite_adele_ring k))
                         (group_inv
                           (general_linear_group(infinite_adele_ring k))
                           (arch_inf_gl_incl_at (k:A ring) w g)) y)
                 else Cx(&0))`;
          `\(w:A->real) (g:complex^2^2)
            (f:((A->complex)->complex)^2^2->complex).
            (\y. if y IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                 then f(group_mul (general_linear_group(infinite_adele_ring k))
                         y (arch_inf_gl_incl_at (k:A ring) w g))
                 else Cx(&0))`;
          `\(f1:((A->complex)->complex)^2^2->complex)
            (f2:((A->complex)->complex)^2^2->complex).
            (\x. if x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                 then measure_integral
                        (nu:(((A->complex)->complex)^2^2)measure_space)
                        (\y. f1 y *
                             f2(group_mul
                                 (general_linear_group(infinite_adele_ring k))
                                 (group_inv
                                   (general_linear_group
                                     (infinite_adele_ring (k:A ring))) y) x))
                 else Cx(&0))`;
                       `fa:((A->complex)->complex)^2^2->complex`;
                       `n:((A->complex)->complex)^2^2->complex`]
          ARCH_CONV_KER_COMM_OF_PLACE_INVARIANT) THEN
        ASM_REWRITE_TAC[ARCH_ROW_ISOMETRY0_GROUP_FACTS] THEN NO_TAC) THEN
    ASM_SIMP_TAC[FINITE_INFINITE_PLACES; IN_ELIM_THM;
                 ARCH_ROW_ISOMETRY0_GROUP_FACTS];
    DISCH_THEN(MP_TAC o C AP_THM `z:((A->complex)->complex)^2^2`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The slab measure on GL2 of the infinite adeles has the group as           *)
(* carrier.                                                                  *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_SLAB_NU_CARRIER = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
    (u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool).
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        open_in (general_linear_topology
                  (finite_adele_ring(ring_of_integers k))
                  (finite_adele_topology(ring_of_integers k))) u
        ==> measure_carrier
              (pushforward_measure (ring_matrix_map FST)
                (group_carrier(general_linear_group(infinite_adele_ring k)))
                (restrict_measure m
                  {y | y IN group_carrier(general_linear_group(adele_ring k)) /\
                       ring_matrix_map SND y IN u})) =
            group_carrier(general_linear_group(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `ring_matrix_map FST:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
       ((A->complex)->complex)^2^2`;
    `group_carrier(general_linear_group(infinite_adele_ring k))
       :(((A->complex)->complex)^2^2)->bool`;
    `{y | y IN group_carrier(general_linear_group(adele_ring k)) /\
          ring_matrix_map SND y IN u}:((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool`]
   PUSHFORWARD_RESTRICT_MEASURE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`infinite_adele_ring k:((A->complex)->complex)ring`;
      `finite_adele_ring(ring_of_integers k)
         :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`;
      `infinite_adele_topology k:((A->complex)->complex)topology`;
      `finite_adele_topology(ring_of_integers k)
         :((A->bool)->(num->A->bool)#(num->A->bool)->bool)topology`;
      `m:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
         measure_space`;
      `u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`]
     GENERAL_LINEAR_PROD_RING_SLAB_IN_MEASURE_SETS) THEN
    REWRITE_TAC[GSYM adele_ring; GSYM adele_topology] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
                 TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
    REWRITE_TAC[IN_ELIM_THM; adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The slab kernel with an archimedean test factor commutes with             *)
(* slices at finite elements of an archimedean bi-finite function of         *)
(* one type per place.                                                       *)
(* ------------------------------------------------------------------------- *)

let CONV_KER_COMM_SLICE = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
    (u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool)
    (tp:(A->real)->num#(complex^2^2->num->num->complex))
    (fa:((A->complex)->complex)^2^2->complex)
    (h:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
    (x:((A->complex)->complex)^2^2).
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        right_invariant_measure (general_linear_group(adele_ring k)) m /\
        u subgroup_of
        general_linear_group(finite_adele_ring(ring_of_integers k)) /\
        open_in (general_linear_topology
                  (finite_adele_ring(ring_of_integers k))
                  (finite_adele_topology(ring_of_integers k))) u /\
        closed_in (general_linear_topology
                    (finite_adele_ring(ring_of_integers k))
                    (finite_adele_topology(ring_of_integers k))) u /\
        compact_in (general_linear_topology
                     (finite_adele_ring(ring_of_integers k))
                     (finite_adele_topology(ring_of_integers k))) u /\
        (!w. w IN infinite_places k
             ==> irreducible_group_module complex_ring
                   (subgroup_generated (general_linear_group complex_ring)
                                       (arch_row_isometry0 k w))
                   (product_module (1..FST(tp w))
                                   (\i. ring_module complex_ring))
                   (\g v. RESTRICTION (1..FST(tp w))
                            (\i. vsum (1..FST(tp w))
                                      (\j. SND(tp w) g i j * v j)))) /\
        is_arch_test_factor k fa /\
        (!w c y. w IN infinite_places k /\ c IN arch_row_isometry0 k w /\
                 y IN group_carrier(general_linear_group(infinite_adele_ring k))
                 ==> fa(group_mul (general_linear_group(infinite_adele_ring k))
                         (group_mul
                           (general_linear_group(infinite_adele_ring k))
                           (arch_inf_gl_incl_at k w c) y)
                         (group_inv
                           (general_linear_group(infinite_adele_ring k))
                           (arch_inf_gl_incl_at k w c))) = fa y) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         h /\
        arch_bi_finite_test_fn k ((\w:A->real. 1),(\w:A->real i:num. tp w)) h /\
        b IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers k))) /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> measure_integral
              (pushforward_measure (ring_matrix_map FST)
                (group_carrier(general_linear_group(infinite_adele_ring k)))
                (restrict_measure m
                  {y | y IN group_carrier(general_linear_group(adele_ring k)) /\
                       ring_matrix_map SND y IN u}))
              (\a. fa a *
                   h((lambda i j.
                       ((group_mul
                          (general_linear_group(infinite_adele_ring k))
                          (group_inv
                            (general_linear_group(infinite_adele_ring k)) a)
                          x)$i$j,b$i$j)):
                     (((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
            measure_integral
              (pushforward_measure (ring_matrix_map FST)
                (group_carrier(general_linear_group(infinite_adele_ring k)))
                (restrict_measure m
                  {y | y IN group_carrier(general_linear_group(adele_ring k)) /\
                       ring_matrix_map SND y IN u}))
              (\a. h((lambda i j. (a$i$j,b$i$j)):
                     (((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) *
                   fa(group_mul (general_linear_group(infinite_adele_ring k))
                       (group_inv (general_linear_group(infinite_adele_ring k))
                         a) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:((A->complex)->complex)^2^2->bool` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `psi = \a:((A->complex)->complex)^2^2.
            if a IN group_carrier(general_linear_group(infinite_adele_ring k))
            then (h:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                    ->complex)
                   ((lambda i j. (a$i$j,
     (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j)):
                    (((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            else Cx(&0)` THEN
  MP_TAC(ISPECL [`k:A ring`; `((\w:A->real. 1),(\w:A->real i:num.
                   (tp:(A->real)->num#(complex^2^2->num->num->complex)) w))`;
                 `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
                 `h:(((A->complex)->complex)#
                     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                    ->complex`]
    IS_ARCH_FACTOR_BI_FINITE_SLICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. ~(y IN group_carrier(general_linear_group(infinite_adele_ring k)))
        ==> (psi:((A->complex)->complex)^2^2->complex) y = Cx(&0)`
  ASSUME_TAC THENL [EXPAND_TAC "psi" THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `u:(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)->bool`;
    `tp:(A->real)->num#(complex^2^2->num->num->complex)`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `c:((A->complex)->complex)^2^2->bool`;
    `psi:((A->complex)->complex)^2^2->complex`;
    `x:((A->complex)->complex)^2^2`] CONV_KER_COMM_OF_TYPES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "psi" THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `\a:((A->complex)->complex)^2^2.
          (h:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
          ((lambda i j. (a$i$j,
     (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j)):
           (((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)` THEN
      SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      MP_TAC(ISPECL
       [`infinite_adele_ring k:((A->complex)->complex)ring`;
        `finite_adele_ring(ring_of_integers k)
           :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`;
        `infinite_adele_topology k:((A->complex)->complex)topology`;
        `finite_adele_topology(ring_of_integers k)
           :((A->bool)->(num->A->bool)#(num->A->bool)->bool)topology`;
        `h:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
        `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`]
       GENERAL_LINEAR_PROD_RING_SLICE_CONTINUOUS) THEN
      REWRITE_TAC[GSYM adele_ring; GSYM adele_topology] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
                   TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS];
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
          `FST((tp:(A->real)->num#(complex^2^2->num->num->complex)) w)`;
          `SND((tp:(A->real)->num#(complex^2^2->num->num->complex)) w)`;
          `psi:((A->complex)->complex)^2^2->complex`]
          ARCH_FACTOR_TYPE_SUBMODULE_AT_INV_LTYPE) THEN
        REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC ARCH_FACTOR_BI_FINITE_TYPE_ONE_INV THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
          `FST((tp:(A->real)->num#(complex^2^2->num->num->complex)) w)`;
          `SND((tp:(A->real)->num#(complex^2^2->num->num->complex)) w)`]
          ARCH_FACTOR_TYPE_SUBMODULE_AT_DUAL_RTYPE) THEN
        REWRITE_TAC[PAIR; SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC ARCH_FACTOR_BI_FINITE_TYPE_ONE_DUAL THEN
        ASM_REWRITE_TAC[]]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring))
       :(((A->complex)->complex)^2^2)group`;
    `pushforward_measure (ring_matrix_map FST)
      (group_carrier(general_linear_group(infinite_adele_ring k)))
      (restrict_measure
        (m:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
           measure_space)
        {y | y IN group_carrier(general_linear_group(adele_ring k)) /\
             ring_matrix_map SND y IN u})`;
    `psi:((A->complex)->complex)^2^2->complex`;
    `\a:((A->complex)->complex)^2^2.
       (h:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
       ((lambda i j. (a$i$j,
     (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j)):
        (((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `x:((A->complex)->complex)^2^2`] CONV_KER_EQ_ON_CARRIER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ADELE_GL2_SLAB_NU_CARRIER] THEN EXPAND_TAC "psi" THEN
    SIMP_TAC[];
    REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* On adelic GL2, for U = O meet the finite adelic subgroup (O open, U       *)
(* compact), f level spherical of one irreducible type per infinite          *)
(* place, and h factorizable, archimedean bi-finite of that type and         *)
(* invariant under U: the right convolutions by f and h commute.             *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_RIGHT_CONV_RIGHT_CONV_COMM_OF_LEVEL_SPHERICAL_COMPACT = prove
 (`!(k:A ring)
    (m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space)
    (tp:(A->real)->num#(complex^2^2->num->num->complex))
    (O:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
    (U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (psi:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) g.
        number_field k /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          U /\
        O subgroup_of general_linear_group(adele_ring k) /\
        open_in (general_linear_topology (adele_ring k) (adele_topology k)) O /\
        U = O INTER finite_adelic_gl_subgroup k /\
        (!w. w IN infinite_places k
             ==> irreducible_group_module complex_ring
                   (subgroup_generated (general_linear_group complex_ring)
                                       (arch_row_isometry0 k w))
                   (product_module (1..FST(tp w))
                                   (\i. ring_module complex_ring))
                   (\g v. RESTRICTION (1..FST(tp w))
                            (\i. vsum (1..FST(tp w))
                                      (\j. SND(tp w) g i j * v j)))) /\
        is_level_spherical_of_type k ((\w:A->real. 1),(\w:A->real i:num. tp w))
          U f /\
        is_factorizable_test_fn k h /\
        arch_bi_finite_test_fn k ((\w:A->real. 1),(\w:A->real i:num. tp w)) h /\
        (!x v. x IN group_carrier(general_linear_group(adele_ring k)) /\
               v IN U
               ==> h(group_mul (general_linear_group(adele_ring k)) v x) =
                   h x /\
                   h(group_mul (general_linear_group(adele_ring k)) x v) =
                   h x) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         psi /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> right_convolution (general_linear_group(adele_ring k)) m
              (right_convolution (general_linear_group(adele_ring k)) m psi f)
              h g =
            right_convolution (general_linear_group(adele_ring k)) m
              (right_convolution (general_linear_group(adele_ring k)) m psi h)
              f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ADELE_GL2_RIGHT_CONV_RIGHT_CONV_COMM_OF_LEVEL_SLICES THEN
  MAP_EVERY EXISTS_TAC
   [`((\w:A->real. 1),(\w:A->real i:num.
       (tp:(A->real)->num#(complex^2^2->num->num->complex)) w))`;
    `O:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `O:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
    `U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`]
    ADELE_GL2_LEVEL_IMAGE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `fa:((A->complex)->complex)^2^2->complex` THEN STRIP_TAC THEN
  X_GEN_TAC `z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `m:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
    `IMAGE (ring_matrix_map SND)
      (U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)`;
    `tp:(A->real)->num#(complex^2^2->num->num->complex)`;
    `fa:((A->complex)->complex)^2^2->complex`;
    `h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `ring_matrix_map SND (z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `ring_matrix_map FST (z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
    CONV_KER_COMM_SLICE) THEN
  ASM_SIMP_TAC[ADELE_GL2_HAAR_RIGHT_INVARIANT;
               IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC
   `(z:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
  REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The swap matrix squares to 1 and is invertible.                           *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_SWAP_SQ = prove
 (`!(r:A ring).
        ring_matrix_mul r
         ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2)
         (lambda i j. if i = j then ring_0 r else ring_1 r) =
        ring_matrix_1 r /\
        ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) IN
        group_carrier(general_linear_group r)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) =
    ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_1_MAT2;
           IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_LZERO;
           RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO;
           RING_ADD_RZERO; RING_SUB_LZERO; RING_UNIT_NEG; RING_UNIT_1]);;

(* ------------------------------------------------------------------------- *)
(* The adelic principal level group is a subgroup of adelic GL2.             *)
(* ------------------------------------------------------------------------- *)

let ADELIC_PRINCIPAL_LEVEL_SUBGROUP = prove
 (`!(k:A ring) (n:A->bool).
     adelic_principal_level k n subgroup_of general_linear_group(adele_ring
       k)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:A->bool`] ADELIC_LEVEL_ONE_SUBGROUP) THEN
  MP_TAC(ISPEC `adele_ring(k:A ring)` RING_MATRIX_SWAP_SQ) THEN
  REWRITE_TAC[subgroup_of; adelic_principal_level; SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
              GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ABBREV_TAC `w = (lambda i j. if i = j then ring_0 (adele_ring k)
                               else ring_1 (adele_ring k)):
     (((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ABBREV_TAC `l = adelic_level_one (k:A ring) n:
     ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->bool` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group(adele_ring(k:A ring))) (w:(((A->complex)->
     complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) = w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_RINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(general_linear_group(adele_ring(k:A ring)))
        ==> group_mul (general_linear_group(adele_ring k)) (w:(((A->complex)->
          complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
             (group_mul (general_linear_group(adele_ring k)) w z) = z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LID]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ID];
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ID];
    X_GEN_TAC `x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) IN group_carrier(general_linear_group(adele_ring(k:A
       ring)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(adele_ring(k:A ring)))
       (group_mul (general_linear_group(adele_ring k)) (w:(((A->complex)->
         complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
         (group_inv (general_linear_group(adele_ring k)) x)) w =
      group_inv (general_linear_group(adele_ring k))
       (group_mul (general_linear_group(adele_ring k))
         (group_mul (general_linear_group(adele_ring k)) w x) w)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV; GROUP_MUL;
                   GROUP_MUL_ASSOC];
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`x:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `y:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) IN group_carrier(general_linear_group(adele_ring(k:A
       ring))) /\
      (y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2) IN group_carrier(general_linear_group(adele_ring(k:A
        ring)))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group(adele_ring(k:A ring)))
       (group_mul (general_linear_group(adele_ring k)) (w:(((A->complex)->
         complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
         (group_mul (general_linear_group(adele_ring k)) x y)) w =
      group_mul (general_linear_group(adele_ring k))
       (group_mul (general_linear_group(adele_ring k))
         (group_mul (general_linear_group(adele_ring k)) w x) w)
       (group_mul (general_linear_group(adele_ring k))
         (group_mul (general_linear_group(adele_ring k)) w y) w)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* On adelic GL2, conv_op by h after conv_op by f is the right               *)
(* convolution of the function with the right convolution of f and h.        *)
(* ------------------------------------------------------------------------- *)

let CONV_OP_CONV_OP_EQ_RIGHT_CONVOLUTION = prove
 (`!(k:A ring)
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (ph:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) g.
        number_field k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> conv_op k h (conv_op k f ph) g =
            right_convolution (general_linear_group(adele_ring k))
              (@m. haar_measure (general_linear_group(adele_ring k))
                     (general_linear_topology (adele_ring k) (adele_topology k))
                     m)
              (right_convolution (general_linear_group(adele_ring k))
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                         (adele_topology k)) m) ph f) h g`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[conv_op] THEN
  REWRITE_TAC[right_convolution] THEN
  MP_TAC(ISPEC `k:A ring` EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `m0 = @m:((((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            measure_space.
          haar_measure (general_linear_group(adele_ring k))
            (general_linear_topology (adele_ring k) (adele_topology k)) m` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN
   `measure_carrier m0 =
    group_carrier(general_linear_group(adele_ring (k:A ring))
      :((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `radon_measure (general_linear_topology (adele_ring (k:A ring))
        (adele_topology k):((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology) m0`
           THEN
    SIMP_TAC[radon_measure; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:B->complex) g.
      (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The same commutation for conv_op: for f level spherical of one            *)
(* irreducible type per infinite place and h factorizable, bi-finite         *)
(* of that type and invariant under U, conv_op by f and h commute on         *)
(* continuous functions.                                                     *)
(* ------------------------------------------------------------------------- *)

let CONV_OP_CONV_OP_COMM_OF_LEVEL_SPHERICAL_COMPACT = prove
 (`!(k:A ring)
    (tp:(A->real)->num#(complex^2^2->num->num->complex))
    (O:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
    (U:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
    (f:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (h:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (ph:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) g.
        number_field k /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
          U /\
        O subgroup_of general_linear_group(adele_ring k) /\
        open_in (general_linear_topology (adele_ring k) (adele_topology k)) O /\
        U = O INTER finite_adelic_gl_subgroup k /\
        (!w. w IN infinite_places k
             ==> irreducible_group_module complex_ring
                   (subgroup_generated (general_linear_group complex_ring)
                                       (arch_row_isometry0 k w))
                   (product_module (1..FST(tp w))
                                   (\i. ring_module complex_ring))
                   (\g v. RESTRICTION (1..FST(tp w))
                            (\i. vsum (1..FST(tp w))
                                      (\j. SND(tp w) g i j * v j)))) /\
        is_level_spherical_of_type k ((\w:A->real. 1),(\w:A->real i:num. tp w))
          U f /\
        is_factorizable_test_fn k h /\
        arch_bi_finite_test_fn k ((\w:A->real. 1),(\w:A->real i:num. tp w)) h /\
        (!x v. x IN group_carrier(general_linear_group(adele_ring k)) /\
               v IN U
               ==> h(group_mul (general_linear_group(adele_ring k)) v x) =
                   h x /\
                   h(group_mul (general_linear_group(adele_ring k)) x v) =
                   h x) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
         ph
        ==> conv_op k h (conv_op k f ph) g = conv_op k f (conv_op k h ph) g`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `(g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THENL
   [ASM_SIMP_TAC[CONV_OP_CONV_OP_EQ_RIGHT_CONVOLUTION] THEN
    MATCH_MP_TAC
     ADELE_GL2_RIGHT_CONV_RIGHT_CONV_COMM_OF_LEVEL_SPHERICAL_COMPACT THEN
    MAP_EVERY EXISTS_TAC
     [`tp:(A->real)->num#(complex^2^2->num->num->complex)`;
      `O:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
      `U:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
    ASM_REWRITE_TAC[conv_op]]);;

the_interface := convcomm_saved_interface;;
