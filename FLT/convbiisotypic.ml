(* ========================================================================= *)
(* Bi-isotypic functions and type spans for adelic GL2: slices of            *)
(* arch-factor bi-finite functions in the type submodules, Burnside          *)
(* matrix units on type spans, the single and multi place bi-isotypic        *)
(* resolution, symmetry of an equivariant pairing on bi-typed                *)
(* functions, and left and right translations with the type-span links       *)
(* for the archimedean inclusions. General lemmas are top-level              *)
(* theorems.                                                                 *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority         *)
(* is pinned, and the saved interface is restored at the end.                *)
(* ========================================================================= *)
(* Pruned for this repository: 49 of the 50 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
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
needs "Library/representations.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "FLT/funspanbasis.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/archsplitk3.ml";;
needs "FLT/convslabassembly.ml";;

let convbiisotypic_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A cut pullback f |-> (\x. if P x then f(xi x) else 0) maps the span       *)
(* of s into the span of s2 when it maps s into s2.                          *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_PULLBACK = prove
 (`!(s:(B->complex)->bool) (s':(C->complex)->bool) (P:C->bool) (xi:C->B).
        (!g. g IN s ==> (\x. if P x then g(xi x) else Cx(&0)) IN s')
        ==> !f. f IN complex_function_span s
                ==> (\x. if P x then f(xi x) else Cx(&0)) IN
                    complex_function_span s'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `c:num->complex`;
    `\i. (\x. if (P:C->bool) x then (g:num->B->complex) i (xi x)
              else Cx(&0))`] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:C` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]);;

(* ------------------------------------------------------------------------- *)
(* A cut pullback along a map equivariant for the archimedean inclusions     *)
(* at w maps the type submodule at w into the arch-factor one.               *)
(* ------------------------------------------------------------------------- *)

let TYPE_SUBMODULE_AT_PULLBACK = prove
 (`!(k:A ring) w n rho
    (xi:((A->complex)->complex)^2^2->
        (((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> xi x IN group_carrier(general_linear_group(adele_ring k))) /\
        (!x m. x IN group_carrier
                     (general_linear_group(infinite_adele_ring k)) /\
               m IN arch_row_isometry0 k w
               ==> ring_matrix_mul (infinite_adele_ring k) x
                     (arch_inf_gl_incl_at k w m) IN
                   group_carrier(general_linear_group(infinite_adele_ring k)) /\
                   xi(ring_matrix_mul (infinite_adele_ring k) x
                        (arch_inf_gl_incl_at k w m)) =
                   ring_matrix_mul (adele_ring k) (xi x)
                     (arch_gl_incl_at k w m))
        ==> !f. f IN type_submodule_at k w (n,rho)
                ==> (\x. if x IN group_carrier
                                  (general_linear_group(infinite_adele_ring k))
                         then f(xi x) else Cx(&0)) IN
                    arch_factor_type_submodule_at k w (n,rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[type_submodule_at; arch_factor_type_submodule_at] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_PULLBACK THEN
  X_GEN_TAC
   `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `t:num->(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`\j (x:((A->complex)->complex)^2^2).
           if x IN group_carrier
                     (general_linear_group(infinite_adele_ring(k:A ring)))
           then (t:num->(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                  ->complex) j
                 ((xi:((A->complex)->complex)^2^2->
                      (((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                  x)
           else Cx(&0)`;
    `c:num->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

(* ------------------------------------------------------------------------- *)
(* The same for the archimedean cut submodule of a type family.              *)
(* ------------------------------------------------------------------------- *)

let ARCH_CUT_SUBMODULE_PULLBACK = prove
 (`!(k:A ring) card rep
    (xi:((A->complex)->complex)^2^2->
        (((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
             ==> xi x IN group_carrier(general_linear_group(adele_ring k))) /\
        (!w x m. w IN infinite_places k /\
                 x IN group_carrier
                        (general_linear_group(infinite_adele_ring k)) /\
                 m IN arch_row_isometry0 k w
                 ==> ring_matrix_mul (infinite_adele_ring k) x
                       (arch_inf_gl_incl_at k w m) IN
                     group_carrier
                       (general_linear_group(infinite_adele_ring k)) /\
                     xi(ring_matrix_mul (infinite_adele_ring k) x
                          (arch_inf_gl_incl_at k w m)) =
                     ring_matrix_mul (adele_ring k) (xi x)
                       (arch_gl_incl_at k w m))
        ==> !f. f IN arch_cut_submodule k (card,rep)
                ==> (\x. if x IN group_carrier
                                  (general_linear_group(infinite_adele_ring k))
                         then f(xi x) else Cx(&0)) IN
                    arch_factor_cut_submodule k (card,rep)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC
   `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
  REWRITE_TAC[arch_cut_submodule; arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:A->real`) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`,
           `f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_PULLBACK THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC
   `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
                 `FST((rep:(A->real)->num->
                        num#(complex^2^2->num->num->complex)) w i)`;
                 `SND((rep:(A->real)->num->
                        num#(complex^2^2->num->num->complex)) w i)`;
                 `xi:((A->complex)->complex)^2^2->
                     (((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
    TYPE_SUBMODULE_AT_PULLBACK) THEN
  ASM_SIMP_TAC[PAIR]);;

(* ------------------------------------------------------------------------- *)
(* Slices of adelic GL2 at a finite element are equivariant for the          *)
(* archimedean inclusions.                                                   *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_SLICE_EQUIVARIANT = prove
 (`!(k:A ring) (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
        number_field k /\
        b IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers k)))
        ==> (!x:((A->complex)->complex)^2^2.
                 x IN group_carrier(general_linear_group(infinite_adele_ring k))
                 ==> ((lambda i j. (x$i$j,b$i$j)):
                      (((A->complex)->complex)#
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
                     group_carrier(general_linear_group(adele_ring k))) /\
            (!w x m. w IN infinite_places k /\
                     x IN group_carrier
                            (general_linear_group(infinite_adele_ring k)) /\
                     m IN arch_row_isometry0 k w
                     ==> ring_matrix_mul (infinite_adele_ring k) x
                           (arch_inf_gl_incl_at k w m) IN
                         group_carrier
                           (general_linear_group(infinite_adele_ring k)) /\
                         (lambda i j.
                           ((ring_matrix_mul (infinite_adele_ring k) x
                              (arch_inf_gl_incl_at k w m))$i$j,b$i$j)) =
                         ring_matrix_mul (adele_ring k)
                           ((lambda i j. (x$i$j,b$i$j)):
                            (((A->complex)->complex)#
                             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                            ^2^2)
                           (arch_gl_incl_at k w m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` GROUP_FRAME_GENERAL_LINEAR_ADELE) THEN
  ABBREV_TAC
   `i0 = \a:((A->complex)->complex)^2^2.
          (lambda i j. (a$i$j,
             (ring_matrix_1 (finite_adele_ring(ring_of_integers k))
               :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j))
          :(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ABBREV_TAC
   `j0 = \b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2.
          (lambda i j.
             ((ring_matrix_1 (infinite_adele_ring k)
               :((A->complex)->complex)^2^2)$i$j, b$i$j))
          :(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:((A->complex)->complex)^2^2.
        x IN group_carrier(general_linear_group(infinite_adele_ring(k:A ring)))
        ==> (lambda i j. (x$i$j,b$i$j)) =
            group_mul (general_linear_group(adele_ring k))
             ((i0:((A->complex)->complex)^2^2->
                  (((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x)
             ((j0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                  (((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`infinite_adele_ring k:((A->complex)->complex)ring`;
                   `finite_adele_ring(ring_of_integers k)
                      :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`;
                   `i0:((A->complex)->complex)^2^2->
                       (((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                   `j0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                       (((A->complex)->complex)#
                        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                   `x:((A->complex)->complex)^2^2`;
                   `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`]
      (INST_TYPE [`:2`,`:N`] GROUP_FRAME_GENERAL_LINEAR_PROD_RING_MUL_I_J)) THEN
    ASM_REWRITE_TAC[GSYM adele_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w m. w IN infinite_places (k:A ring) /\ m IN arch_row_isometry0 k w
          ==> arch_gl_incl_at k w m =
              (i0:((A->complex)->complex)^2^2->
                  (((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
              (arch_inf_gl_incl_at k w m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "i0" THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; arch_inf_gl_incl_at; arch_gl_incl_at;
             ring_matrix_1] THEN
    REWRITE_TAC[PAIR_EQ];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_frame]) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
    CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_VALUE_IN_CARRIER THENL
     [EXISTS_TAC `general_linear_group(infinite_adele_ring k)
                   :(((A->complex)->complex)^2^2)group`;
      EXISTS_TAC `general_linear_group(finite_adele_ring(ring_of_integers k))
                  :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`]
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `arch_inf_gl_incl_at (k:A ring) w m IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ARCH_ROW_ISOMETRY0_INCL_IN_GL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(infinite_adele_ring(k:A ring))) x
      (arch_inf_gl_incl_at k w m) IN
    group_carrier(general_linear_group(infinite_adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC GROUP_FRAME_COMM THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(infinite_adele_ring k)
      :(((A->complex)->complex)^2^2)group`;
    `general_linear_group(finite_adele_ring(ring_of_integers k))
      :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)group`;
    `ring_matrix_map FST
      :(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
       ((A->complex)->complex)^2^2`;
    `ring_matrix_map SND
      :(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In a group frame: the inverse of i a * j b is i(inv a) * j(inv b).        *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_INV_I_J = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j a b.
        group_frame G A B p q i j /\
        a IN group_carrier A /\ b IN group_carrier B
        ==> group_inv G (group_mul G (i a) (j b)) =
            group_mul G (i(group_inv A a)) (j(group_inv B b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:C group`; `A:A group`; `B:B group`; `p:C->A`; `q:C->B`;
                 `i:A->C`; `j:B->C`; `group_inv A (a:A)`;
                 `group_inv B (b:B)`] GROUP_FRAME_COMM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  ASM_SIMP_TAC[GROUP_INV_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of a pair matrix over a product ring is the pair of the       *)
(* inverses.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GENERAL_LINEAR_PROD_RING_INV_PAIR = prove
 (`!(R1:A ring) (R2:B ring) (a:A^N^N) (b:B^N^N).
        a IN group_carrier(general_linear_group R1) /\
        b IN group_carrier(general_linear_group R2)
        ==> group_inv (general_linear_group(prod_ring R1 R2))
              ((lambda i j. (a$i$j,b$i$j)):(A#B)^N^N) =
            lambda i j. ((group_inv (general_linear_group R1) a)$i$j,
                         (group_inv (general_linear_group R2) b)$i$j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?(i0:A^N^N->(A#B)^N^N) (j0:B^N^N->(A#B)^N^N).
        group_frame
          (general_linear_group(prod_ring R1 R2):((A#B)^N^N)group)
          (general_linear_group (R1:A ring))
          (general_linear_group (R2:B ring))
          (ring_matrix_map FST) (ring_matrix_map SND) i0 j0`
  STRIP_ASSUME_TAC THENL
   [SMT_TAC[GROUP_FRAME_GENERAL_LINEAR_PROD_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `i0:A^N^N->(A#B)^N^N`;
                 `j0:B^N^N->(A#B)^N^N`;
                 `group_inv (general_linear_group R1) (a:A^N^N)`;
                 `group_inv (general_linear_group R2) (b:B^N^N)`]
     GROUP_FRAME_GENERAL_LINEAR_PROD_RING_MUL_I_J) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`R1:A ring`; `R2:B ring`; `i0:A^N^N->(A#B)^N^N`;
                 `j0:B^N^N->(A#B)^N^N`; `a:A^N^N`; `b:B^N^N`]
     GROUP_FRAME_GENERAL_LINEAR_PROD_RING_MUL_I_J) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC GROUP_FRAME_INV_I_J THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_map FST:(A#B)^N^N->A^N^N`;
    `ring_matrix_map SND:(A#B)^N^N->B^N^N`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A slice of an archimedean bi-finite function at a finite element is       *)
(* an arch-factor bi-finite function of the same type family.                *)
(* ------------------------------------------------------------------------- *)

let IS_ARCH_FACTOR_BI_FINITE_SLICE = prove
 (`!(k:A ring) tys
    (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
        number_field k /\
        b IN group_carrier
               (general_linear_group(finite_adele_ring(ring_of_integers k))) /\
        arch_bi_finite_test_fn k tys f
        ==> is_arch_factor_bi_finite k tys
              (\x. if x IN group_carrier
                             (general_linear_group(infinite_adele_ring k))
                   then f((lambda i j. (x$i$j,b$i$j)):
                          (((A->complex)->complex)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                          ^2^2)
                   else Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`card:(A->real)->num`;
    `rep:(A->real)->num->num#(complex^2^2->num->num->complex)`;
    `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`] THEN
  REWRITE_TAC[arch_bi_finite_test_fn; arch_dual_cut_submodule;
              is_arch_factor_bi_finite; arch_factor_dual_cut_submodule] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `group_inv (general_linear_group(finite_adele_ring(ring_of_integers k)))
         (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)`]
     ADELE_GL2_SLICE_EQUIVARIANT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `card:(A->real)->num`;
      `rep:(A->real)->num->num#(complex^2^2->num->num->complex)`;
      `\a:((A->complex)->complex)^2^2.
         (lambda i j.
           (a$i$j,
            (group_inv
              (general_linear_group(finite_adele_ring(ring_of_integers k)))
              (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2))$i$j)):
         (((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     ARCH_CUT_SUBMODULE_PULLBACK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV;
      REWRITE_RULE[GSYM adele_ring]
       (ISPECL [`infinite_adele_ring k:((A->complex)->complex)ring`;
                `finite_adele_ring(ring_of_integers k)
                   :((A->bool)->(num->A->bool)#(num->A->bool)->bool)ring`]
         GENERAL_LINEAR_PROD_RING_INV_PAIR)];
    MP_TAC(ISPECL
     [`k:A ring`; `card:(A->real)->num`;
      `\w i. arch_rep_dual
              ((rep:(A->real)->num->num#(complex^2^2->num->num->complex))
               w i)`;
      `\a:((A->complex)->complex)^2^2.
         (lambda i j.
           (a$i$j,
            (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j)):
         (((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     ARCH_CUT_SUBMODULE_PULLBACK) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN MATCH_MP_TAC ADELE_GL2_SLICE_EQUIVARIANT THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The span of a span is the span.                                           *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_SPAN = prove
 (`!s:(X->complex)->bool.
        complex_function_span(complex_function_span s) =
        complex_function_span s`,
  GEN_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[COMPLEX_FUNCTION_SPAN_SUPERSET] THEN
  REWRITE_TAC[GSYM COMPLEX_FUNCTION_SPAN_SUBSET_SPAN; SUBSET_REFL;
              COMPLEX_FUNCTION_SPAN_SUPERSET]);;

(* ------------------------------------------------------------------------- *)
(* The arch-factor type submodule at w is its own span.                      *)
(* ------------------------------------------------------------------------- *)

let ARCH_FACTOR_TYPE_SUBMODULE_AT_SPAN = prove
 (`!(k:A ring) (w:A->real) (r:num#(complex^2^2->num->num->complex)).
        complex_function_span(arch_factor_type_submodule_at k w r) =
        arch_factor_type_submodule_at k w r`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[arch_factor_type_submodule_at] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[COMPLEX_FUNCTION_SPAN_SPAN]);;

(* ------------------------------------------------------------------------- *)
(* An arch-factor bi-finite function with one type per place lies in         *)
(* the arch-factor type submodule of the dual type.                          *)
(* ------------------------------------------------------------------------- *)

let ARCH_FACTOR_BI_FINITE_TYPE_ONE_DUAL = prove
 (`!(k:A ring) (tp:(A->real)->num#(complex^2^2->num->num->complex))
    (fa:((A->complex)->complex)^2^2->complex) w.
        is_arch_factor_bi_finite k ((\w:A->real. 1),(\w:A->real i:num. tp w))
          fa /\
        w IN infinite_places k
        ==> fa IN arch_factor_type_submodule_at k w (arch_rep_dual(tp w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_factor_bi_finite] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2) ASSUME_TAC) THEN
  REWRITE_TAC[arch_factor_dual_cut_submodule; arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `w:A->real` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{i:num | i < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    REWRITE_TAC[IMAGE_CLAUSES; UNIONS_1; ARCH_FACTOR_TYPE_SUBMODULE_AT_SPAN]]);;

(* ------------------------------------------------------------------------- *)
(* Its composite with the inverse lies in the arch-factor type               *)
(* submodule of the type.                                                    *)
(* ------------------------------------------------------------------------- *)

let ARCH_FACTOR_BI_FINITE_TYPE_ONE_INV = prove
 (`!(k:A ring) (tp:(A->real)->num#(complex^2^2->num->num->complex))
    (fa:((A->complex)->complex)^2^2->complex) w.
        is_arch_factor_bi_finite k ((\w:A->real. 1),(\w:A->real i:num. tp w))
          fa /\
        w IN infinite_places k
        ==> (\x. if x IN group_carrier
                             (general_linear_group(infinite_adele_ring k))
                   then fa(group_inv
                             (general_linear_group(infinite_adele_ring k)) x)
                   else Cx(&0)) IN
            arch_factor_type_submodule_at k w (tp w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_factor_bi_finite] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) ASSUME_TAC) THEN
  REWRITE_TAC[arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `w:A->real` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{i:num | i < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    REWRITE_TAC[IMAGE_CLAUSES; UNIONS_1; ARCH_FACTOR_TYPE_SUBMODULE_AT_SPAN]]);;

(* ------------------------------------------------------------------------- *)
(* A finite sum against a unit vector picks one coefficient.                 *)
(* ------------------------------------------------------------------------- *)

let VSUM_RESTRICTION_DELTA = prove
 (`!d m (B:num->complex).
        m IN 1..d
        ==> vsum (1..d)
              (\j. B j * RESTRICTION (1..d)
                           (\l. if l = m then Cx(&1) else Cx(&0)) j) = B m`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (1..d) (\j:num. if j = m then (B:num->complex) m else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[RESTRICTION] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* A binary-linear map on a set closed under combinations commutes           *)
(* with finite sums over 1..n.                                               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_LINEAR_VSUM = prove
 (`!(h:(X->complex)->(Y->complex)) (S:(X->complex)->bool).
        (!f1 f2 c1 c2.
            f1 IN S /\ f2 IN S
            ==> (\x. c1 * f1 x + c2 * f2 x) IN S /\
                h(\x. c1 * f1 x + c2 * f2 x) =
                (\y. c1 * h f1 y + c2 * h f2 y)) /\
        (\x. Cx(&0)) IN S
        ==> !s (c:I->complex) (g:I->X->complex).
                FINITE s /\ (!i. i IN s ==> g i IN S)
                ==> (\x. vsum s (\i. c i * g i x)) IN S /\
                    h(\x. vsum s (\i. c i * g i x)) =
                    (\y. vsum s (\i. c i * h (g i) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN MAP_EVERY X_GEN_TAC [`c:I->complex`; `g:I->X->complex`] THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; COMPLEX_VEC_0] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL
     [`\x:X. Cx(&0)`; `\x:X. Cx(&0)`; `Cx(&0)`; `Cx(&0)`]) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN STRIP_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(MP th (ASSUME `!i. i IN s ==> (g:I->X->complex) i IN S`))) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(g:I->X->complex) a`; `\x:X. vsum s (\i. (c:I->complex) i * g i x)`;
      `(c:I->complex) a`; `Cx(&1)`]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Components of finite sums in a product group.                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_PRODUCT_GROUP_APPLY = prove
 (`!k (G:K->A group) s (f:I->K->A) i.
        (!i. i IN k ==> abelian_group(G i)) /\ FINITE s /\
        (!x. x IN s ==> f x IN group_carrier(product_group k G)) /\ i IN k
        ==> group_sum (product_group k G) s f i =
            group_sum (G i) s (\x. f x i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`product_group k (G:K->A group)`; `(G:K->A group) i`;
                 `\x:K->A. x i`; `s:I->bool`; `f:I->K->A`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_PRODUCT_PROJECTION; ABELIAN_PRODUCT_GROUP;
               FINITE_RESTRICT; o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* A matrix gives a module homomorphism of the standard product              *)
(* module over 1..d.                                                         *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_MODULE_MATRIX_HOMOMORPHISM = prove
 (`!d (A:num->num->complex).
        module_homomorphism complex_ring
          (product_module (1..d) (\i. ring_module complex_ring),
           product_module (1..d) (\i. ring_module complex_ring))
          (\v. RESTRICTION (1..d) (\l. vsum (1..d) (\m. A l m * v m)))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!l f. vsum (1..d) (\m. (A:num->num->complex) l m *
                           (if m IN 1..d then f m else ARB)) =
          vsum (1..d) (\m. A l m * f m)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[product_module; ring_module; FST; SND; module_homomorphism;
              group_homomorphism; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE;
              IN_CARTESIAN_PRODUCT; IN_UNIV; RESTRICTION_IN_EXTENSIONAL;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `l:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_MUL_RZERO; COMPLEX_MUL_RNEG] THEN
  SIMP_TAC[VSUM_ADD; VSUM_NEG; FINITE_NUMSEG; GSYM COMPLEX_VEC_0; VSUM_0] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Burnside: for an irreducible matrix representation every matrix is        *)
(* a finite combination of the representation matrices.                      *)
(* ------------------------------------------------------------------------- *)

let IRREDUCIBLE_MATRIX_REP_SPAN = prove
 (`!(K:K group) d (rho:K->num->num->complex) (A:num->num->complex).
        irreducible_group_module complex_ring K
          (product_module (1..d) (\i. ring_module complex_ring))
          (\g v. RESTRICTION (1..d) (\i. vsum (1..d) (\j. rho g i j * v j)))
        ==> ?s c. FINITE s /\ s SUBSET group_carrier K /\
                  !l m. l IN 1..d /\ m IN 1..d
                        ==> vsum s (\g. c g * rho g l m) = A l m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`d:num`; `A:num->num->complex`]
    PRODUCT_MODULE_MATRIX_HOMOMORPHISM) THEN
  UNDISCH_TAC
   `irreducible_group_module complex_ring (K:K group)
      (product_module (1..d) (\i. ring_module complex_ring))
      (\g v. RESTRICTION (1..d)
               (\i. vsum (1..d) (\j. (rho:K->num->num->complex) g i j * v j)))`
  THEN REWRITE_TAC[product_module; ring_module; FST; SND] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `K:K group`;
    `product_group (1..d) (\i:num. ring_additive_group complex_ring)`;
    `\a (x:num->complex).
       RESTRICTION (1..d) (\i. ring_mul complex_ring a (x i))`;
    `\(g:K) (v:num->complex).
       RESTRICTION (1..d) (\i. vsum (1..d) (\j. rho g i j * v j))`;
    `\v:num->complex.
       RESTRICTION (1..d) (\l. vsum (1..d) (\m. (A:num->num->complex) l m *
                                                 v m))`]
   BURNSIDE_THEOREM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    MP_TAC(ISPECL [`complex_ring`; `1..d`;
                   `\i:num. ring_module complex_ring`]
      MODULE_DIMENSION_PRODUCT_MODULE) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; FINITE_NUMSEG; MODULE_RING_MODULE;
                FINITELY_GENERATED_RING_MODULE] THEN
    REWRITE_TAC[product_module; ring_module] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MAP_EVERY (fun t -> MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC t)
   [`s:K->bool`; `c:K->complex`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `m:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION (1..d) (\l:num. if l = m then Cx(&1) else Cx(&0))`) THEN
  REWRITE_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
              IN_CARTESIAN_PRODUCT; IN_UNIV; RESTRICTION_IN_EXTENSIONAL;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  DISCH_THEN(MP_TAC o C AP_THM `l:num`) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_PRODUCT_GROUP_APPLY o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; PRODUCT_GROUP;
                    RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                    IN_CARTESIAN_PRODUCT; IN_UNIV; RESTRICTION_IN_EXTENSIONAL;
                    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; COMPLEX_RING_SUM; RESTRICTION;
               COMPLEX_RING_CLAUSES; VSUM_RESTRICTION_DELTA] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The matrices of g and of its inverse multiply to the identity.            *)
(* ------------------------------------------------------------------------- *)

let MATRIX_REP_GROUP_MODULE_INV = prove
 (`!(K:K group) d (rho:K->num->num->complex) g l m.
        group_module complex_ring K
          (product_module (1..d) (\i. ring_module complex_ring))
          (\g v. RESTRICTION (1..d) (\i. vsum (1..d) (\j. rho g i j * v j))) /\
        g IN group_carrier K /\ l IN 1..d /\ m IN 1..d
        ==> vsum (1..d) (\i. rho g l i * rho (group_inv K g) i m) =
            if l = m then Cx(&1) else Cx(&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_module; group_action; product_module; ring_module;
              FST; SND] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`g:K`; `group_inv K (g:K)`;
    `RESTRICTION (1..d) (\l:num. if l = m then Cx(&1) else Cx(&0))`]) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
               COMPLEX_RING_CLAUSES; IN_CARTESIAN_PRODUCT; IN_UNIV;
               RESTRICTION_IN_EXTENSIONAL;
               REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  DISCH_THEN(MP_TAC o C AP_THM `l:num`) THEN
  ASM_SIMP_TAC[RESTRICTION; VSUM_RESTRICTION_DELTA] THEN
  MATCH_MP_TAC(MESON[]
   `(v0:complex) = v1 /\ r1 = dd ==> r1 = v1 ==> v0 = dd`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC
      `RESTRICTION (1..d) (\l:num. if l = m then Cx(&1) else Cx(&0))` o
      check (is_imp o snd o dest_forall o concl)) THEN
    ASM_SIMP_TAC[PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                 IN_CARTESIAN_PRODUCT; IN_UNIV; RESTRICTION_IN_EXTENSIONAL;
                 REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    DISCH_THEN(MP_TAC o C AP_THM `l:num`) THEN
    ASM_SIMP_TAC[RESTRICTION; VSUM_RESTRICTION_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* A span is closed under combinations c1 f1 + c2 f2.                        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_LINEAR_COMB = prove
 (`!(s:(X->complex)->bool) f1 f2 c1 c2.
        f1 IN complex_function_span s /\ f2 IN complex_function_span s
        ==> (\x. c1 * f1 x + c2 * f2 x) IN complex_function_span s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_FUNCTION_SPAN_MODULE_SPAN] THEN
  MP_TAC(ISPECL [`complex_ring`;
                 `product_module (:X) (\i:X. ring_module complex_ring)`;
                 `s:(X->complex)->bool`] SUBMODULE_MODULE_SPAN) THEN
  SIMP_TAC[MODULE_PRODUCT_MODULE; MODULE_RING_MODULE] THEN
  REWRITE_TAC[product_module; ring_module; FST; SND; submodule; subgroup_of;
              PRODUCT_GROUP; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
              RESTRICTION_UNIV; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* On an equivariant tuple the Burnside combination of the matrix unit       *)
(* E_ab acts as the matrix unit.                                             *)
(* ------------------------------------------------------------------------- *)

let MATRIX_UNIT_ACTION_GEN = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) (t:num->X->complex) s c a b j.
        (!j' g. j' IN 1..d /\ g IN group_carrier K
                ==> L g (t j') = (\x. vsum (1..d) (\i. rho g i j' * t i x))) /\
        FINITE s /\ s SUBSET group_carrier K /\
        (!l m. l IN 1..d /\ m IN 1..d
               ==> vsum s (\g. c g * rho g l m) =
                   if l = a /\ m = b then Cx(&1) else Cx(&0)) /\
        a IN 1..d /\ j IN 1..d
        ==> (\x. vsum s (\g. c g * L g (t j) x)) =
            (\x. if j = b then t a x else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
  TRANS_TAC EQ_TRANS
   `vsum s (\g. (c:K->complex) g *
                vsum (1..d) (\i. (rho:K->num->num->complex) g i (j:num) *
                                 (t:num->X->complex) i x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:K) IN group_carrier K` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN
  TRANS_TAC EQ_TRANS
   `vsum (1..d) (\i:num. if i = (a:num)
                         then (if (j:num) = (b:num) then (t:num->X->complex) a x
                               else Cx(&0)) else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_CASES_TAC `i:num = a` THEN
    ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* Two binary-linear maps equal on s are equal on the span of s.             *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_LINEAR_EQ = prove
 (`!(p1:(X->complex)->(Y->complex)) p2 s.
        (!f1 f2 c1 c2. p1(\x. c1 * f1 x + c2 * f2 x) =
                       (\y. c1 * p1 f1 y + c2 * p1 f2 y)) /\
        (!f1 f2 c1 c2. p2(\x. c1 * f1 x + c2 * f2 x) =
                       (\y. c1 * p2 f1 y + c2 * p2 f2 y)) /\
        (!f. f IN s ==> p1 f = p2 f)
        ==> !f. f IN complex_function_span s ==> p1 f = p2 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p1:(X->complex)->(Y->complex)`; `(:X->complex)`]
    (INST_TYPE [`:num`,`:I`] COMPLEX_FUNCTION_LINEAR_VSUM)) THEN
  MP_TAC(ISPECL [`p2:(X->complex)->(Y->complex)`; `(:X->complex)`]
    (INST_TYPE [`:num`,`:I`] COMPLEX_FUNCTION_LINEAR_VSUM)) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[FINITE_NUMSEG] THEN
  ABS_TAC THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A linear map sending s into the span of t sends the span of s there.      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_LINEAR_IMAGE = prove
 (`!(p1:(X->complex)->(Y->complex)) s t.
        (!f1 f2 c1 c2. p1(\x. c1 * f1 x + c2 * f2 x) =
                       (\y. c1 * p1 f1 y + c2 * p1 f2 y)) /\
        (!f. f IN s ==> p1 f IN complex_function_span t)
        ==> !f. f IN complex_function_span s
                ==> p1 f IN complex_function_span t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `f:X->complex` THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[complex_function_span; IN_ELIM_THM]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p1:(X->complex)->(Y->complex)`; `(:X->complex)`]
    (INST_TYPE [`:num`,`:I`] COMPLEX_FUNCTION_LINEAR_VSUM)) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The matrix-unit operators are binary-linear when L is.                    *)
(* ------------------------------------------------------------------------- *)

let MATRIX_UNIT_OP_LINEAR = prove
 (`!(L:K->(X->complex)->(X->complex)) s (c:K->complex) f1 f2 c1 c2.
        (!g f1 f2 c1 c2. L g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L g f1 x + c2 * L g f2 x)) /\
        FINITE s
        ==> (\x. vsum s (\g. c g * L g (\x. c1 * f1 x + c2 * f2 x) x)) =
            (\x. c1 * vsum s (\g. c g * L g f1 x) +
                 c2 * vsum s (\g. c g * L g f2 x))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* On the L-type span the diagonal matrix-unit operators sum to the          *)
(* identity.                                                                 *)
(* ------------------------------------------------------------------------- *)

let LTYPE_MATRIX_UNIT_SUM = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) (s:num->num->K->bool)
    (c:num->num->K->complex) z.
        (!g f1 f2 c1 c2. L g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L g f1 x + c2 * L g f2 x)) /\
        (!a b. FINITE(s a b) /\ s a b SUBSET group_carrier K) /\
        (!a b l m. a IN 1..d /\ b IN 1..d /\ l IN 1..d /\ m IN 1..d
                   ==> vsum (s a b) (\g. c a b g * rho g l m) =
                       if l = a /\ m = b then Cx(&1) else Cx(&0)) /\
        z IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}
        ==> (\x. vsum (1..d) (\a. vsum (s a a) (\g. c a a g * L g z x))) = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`z:X->complex`,`z:X->complex`) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_LINEAR_EQ THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:X` THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
    TRANS_TAC EQ_TRANS
     `vsum (1..d) (\a:num. if a = (j:num) then (t:num->X->complex) j x
                           else vec 0)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[VSUM_DELTA]] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:K group`; `d:num`; `rho:K->num->num->complex`;
                   `L:K->(X->complex)->(X->complex)`; `t:num->X->complex`;
                   `(s:num->num->K->bool) a a`; `(c:num->num->K->complex) a a`;
                   `a:num`; `a:num`; `j:num`] MATRIX_UNIT_ACTION_GEN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `x:X`) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `a:num = j` THEN ASM_REWRITE_TAC[COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* On the L-type span the matrix-unit operators multiply as matrix           *)
(* units.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LTYPE_MATRIX_UNIT_MUL = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) (s:num->num->K->bool)
    (c:num->num->K->complex) a b i a' z.
        (!g f1 f2 c1 c2. L g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L g f1 x + c2 * L g f2 x)) /\
        (!a b. FINITE(s a b) /\ s a b SUBSET group_carrier K) /\
        (!a b l m. a IN 1..d /\ b IN 1..d /\ l IN 1..d /\ m IN 1..d
                   ==> vsum (s a b) (\g. c a b g * rho g l m) =
                       if l = a /\ m = b then Cx(&1) else Cx(&0)) /\
        a IN 1..d /\ b IN 1..d /\ i IN 1..d /\ a' IN 1..d /\
        z IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}
        ==> (\x. vsum (s a b)
                   (\g. c a b g *
                        L g (\y. vsum (s i a') (\h. c i a' h * L h z y)) x)) =
            (if b = i then (\x. vsum (s a a') (\g. c a a' g * L g z x))
             else (\x. Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`z:X->complex`,`z:X->complex`) THEN
  SUBGOAL_THEN `!g:K. (L:K->(X->complex)->(X->complex)) g (\x. Cx(&0)) =
                      (\x. Cx(&0))` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPECL
     [`g:K`; `\x:X. Cx(&0)`; `\x:X. Cx(&0)`; `Cx(&0)`; `Cx(&0)`]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(u:K->bool) (e:K->complex) (f1:X->complex) f2 c1 c2.
        FINITE u
        ==> (\x. vsum u (\g. e g *
                    (L:K->(X->complex)->(X->complex)) g
                      (\x. c1 * f1 x + c2 * f2 x) x)) =
            (\x. c1 * vsum u (\g. e g * L g f1 x) +
                 c2 * vsum u (\g. e g * L g f2 x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MATRIX_UNIT_OP_LINEAR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!g (f1:X->complex) f2 c1 c2.
        (L:K->(X->complex)->(X->complex)) g (\x. c1 * f1 x + c2 * f2 x) =
        (\x. c1 * L g f1 x + c2 * L g f2 x)` (K ALL_TAC) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_LINEAR_EQ THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY (fun (u,v,w) ->
      MP_TAC(ISPECL [`K:K group`; `d:num`; `rho:K->num->num->complex`;
                     `L:K->(X->complex)->(X->complex)`; `t:num->X->complex`;
                     mk_comb(mk_comb(`s:num->num->K->bool`,u),v);
                     mk_comb(mk_comb(`c:num->num->K->complex`,u),v);
                     u; v; w] MATRIX_UNIT_ACTION_GEN))
     [`i:num`,`a':num`,`j:num`; `a:num`,`a':num`,`j:num`;
      `a:num`,`b:num`,`i:num`] THEN
    ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `j:num = a'` THEN ASM_REWRITE_TAC[ETA_AX] THENL
     [ASM_CASES_TAC `b:num = i` THEN ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[COND_ID; COMPLEX_MUL_RZERO; GSYM COMPLEX_VEC_0; VSUM_0]]]);;

(* ------------------------------------------------------------------------- *)
(* A finite combination of span elements is in the span.                     *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_VSUM_FINITE = prove
 (`!(t:(X->complex)->bool) (u:K->bool) (c:K->complex) (g:K->X->complex).
        FINITE u /\ (!k. k IN u ==> g k IN complex_function_span t)
        ==> (\x. vsum u (\k. c k * g k x)) IN complex_function_span t`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN
   `!(f1:X->complex) f2 c1.
        f1 IN complex_function_span t /\ f2 IN complex_function_span t
        ==> (\x. c1 * f1 x + f2 x) IN complex_function_span t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`t:(X->complex)->bool`; `f1:X->complex`;
                   `f2:X->complex`; `c1:complex`; `Cx(&1)`]
                  COMPLEX_FUNCTION_SPAN_LINEAR_COMB) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`u:K->bool`,`u:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; complex_function_span; IN_ELIM_THM] THEN
    DISCH_TAC THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ; VSUM_CLAUSES; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    REWRITE_TAC[IN_INSERT] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[VSUM_CLAUSES] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THEN REWRITE_TAC[ETA_AX] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* L g of a matrix-unit operator image transforms by the                     *)
(* representation matrices.                                                  *)
(* ------------------------------------------------------------------------- *)

let LTYPE_MATRIX_UNIT_EQUIV = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) (s:num->num->K->bool)
    (c:num->num->K->complex) g i a z.
        (!g f1 f2 c1 c2. L g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L g f1 x + c2 * L g f2 x)) /\
        (!a b. FINITE(s a b) /\ s a b SUBSET group_carrier K) /\
        (!a b l m. a IN 1..d /\ b IN 1..d /\ l IN 1..d /\ m IN 1..d
                   ==> vsum (s a b) (\g. c a b g * rho g l m) =
                       if l = a /\ m = b then Cx(&1) else Cx(&0)) /\
        g IN group_carrier K /\ i IN 1..d /\ a IN 1..d /\
        z IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}
        ==> L g (\x. vsum (s i a) (\h. c i a h * L h z x)) =
            (\x. vsum (1..d)
                   (\k. rho g k i * vsum (s k a) (\h. c k a h * L h z x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`z:X->complex`,`z:X->complex`) THEN
  SUBGOAL_THEN `!g:K. (L:K->(X->complex)->(X->complex)) g (\x. Cx(&0)) =
                      (\x. Cx(&0))` ASSUME_TAC THENL
   [X_GEN_TAC `h:K` THEN FIRST_ASSUM(MP_TAC o SPECL
     [`h:K`; `\x:X. Cx(&0)`; `\x:X. Cx(&0)`; `Cx(&0)`; `Cx(&0)`]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(u:K->bool) (e:K->complex) (f1:X->complex) f2 c1 c2 (x:X).
        FINITE u
        ==> vsum u (\g. e g * (L:K->(X->complex)->(X->complex)) g
                                (\x. c1 * f1 x + c2 * f2 x) x) =
            c1 * vsum u (\g. e g * L g f1 x) +
            c2 * vsum u (\g. e g * L g f2 x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:K) (u:K->bool) (e:K->complex) (f1:X->complex) f2 c1 c2.
        FINITE u
        ==> (L:K->(X->complex)->(X->complex)) g
              (\x. vsum u (\h. e h * L h (\x. c1 * f1 x + c2 * f2 x) x)) =
            (\x. c1 * L g (\x. vsum u (\h. e h * L h f1 x)) x +
                 c2 * L g (\x. vsum u (\h. e h * L h f2 x)) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `FINITE(u:K->bool)`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!g (f1:X->complex) f2 c1 c2.
        (L:K->(X->complex)->(X->complex)) g (\x. c1 * f1 x + c2 * f2 x) =
        (\x. c1 * L g f1 x + c2 * L g f2 x)` (K ALL_TAC) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_LINEAR_EQ THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `y:X` THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    CONV_TAC COMPLEX_RING;
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!k (x:X). k IN 1..d
            ==> vsum ((s:num->num->K->bool) k a)
                     (\h. (c:num->num->K->complex) k a h *
                          (L:K->(X->complex)->(X->complex)) h
                            ((t:num->X->complex) j) x) =
                if j = a then t k x else Cx(&0)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`K:K group`; `d:num`; `rho:K->num->num->complex`;
                     `L:K->(X->complex)->(X->complex)`; `t:num->X->complex`;
                     `(s:num->num->K->bool) k a`;
                     `(c:num->num->K->complex) k a`;
                     `k:num`; `a:num`; `j:num`] MATRIX_UNIT_ACTION_GEN) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(MP_TAC o SPEC `x:X`) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
    TRANS_TAC EQ_TRANS
     `vsum (1..d) (\k. (rho:K->num->num->complex) g k i *
                       (if (j:num) = a then (t:num->X->complex) k x
                        else Cx(&0)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN ASM_CASES_TAC `j:num = a` THEN
      ASM_SIMP_TAC[ETA_AX; COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_EQ THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A linear map commutes with finite sums.                                   *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_LINEAR_VSUM_UNIV = prove
 (`!(h:(X->complex)->(Y->complex)) (u:I->bool) (c:I->complex)
    (f:I->X->complex).
        (!f1 f2 c1 c2. h(\x. c1 * f1 x + c2 * f2 x) =
                       (\y. c1 * h f1 y + c2 * h f2 y)) /\
        FINITE u
        ==> h(\x. vsum u (\i. c i * f i x)) =
            (\y. vsum u (\i. c i * h (f i) y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:(X->complex)->(Y->complex)`; `(:X->complex)`]
    COMPLEX_FUNCTION_LINEAR_VSUM) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_THEN(MP_TAC o ISPECL
   [`u:I->bool`; `c:I->complex`; `f:I->X->complex`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A trace of matrix units transforming by A and B with AB = 1 is            *)
(* fixed.                                                                    *)
(* ------------------------------------------------------------------------- *)

let MATRIX_TRACE_BI_INVARIANT = prove
 (`!(L:(X->complex)->(X->complex)) (R:(X->complex)->(X->complex)) d
    (A:num->num->complex) (B:num->num->complex) (e:num->num->X->complex).
        (!f1 f2 c1 c2. L(\x. c1 * f1 x + c2 * f2 x) =
                       (\x. c1 * L f1 x + c2 * L f2 x)) /\
        (!f1 f2 c1 c2. R(\x. c1 * f1 x + c2 * f2 x) =
                       (\x. c1 * R f1 x + c2 * R f2 x)) /\
        (!i k. i IN 1..d /\ k IN 1..d
               ==> L(e i k) = (\x. vsum (1..d) (\l. A l i * e l k x))) /\
        (!i k. i IN 1..d /\ k IN 1..d
               ==> R(e i k) = (\x. vsum (1..d) (\m. B k m * e i m x))) /\
        (!l m. l IN 1..d /\ m IN 1..d
               ==> vsum (1..d) (\i. A l i * B i m) =
                   if l = m then Cx(&1) else Cx(&0))
        ==> L(R(\x. vsum (1..d) (\i. e i i x))) =
            (\x. vsum (1..d) (\i. e i i x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:(X->complex)->(X->complex)`; `1..d`; `\i:num. Cx(&1)`;
                 `\i:num. (e:num->num->X->complex) i i`]
    COMPLEX_FUNCTION_LINEAR_VSUM_UNIV) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; COMPLEX_MUL_LID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `(L:(X->complex)->(X->complex))
      (\y. vsum (1..d) (\i. vsum (1..d)
             (\m. (B:num->num->complex) i m *
                  (e:num->num->X->complex) i m y)))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:(X->complex)->(X->complex)`; `1..d`; `\i:num. Cx(&1)`;
                 `\(i:num) (y:X). vsum (1..d)
                    (\m. (B:num->num->complex) i m *
                         (e:num->num->X->complex) i m y)`]
    COMPLEX_FUNCTION_LINEAR_VSUM_UNIV) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; COMPLEX_MUL_LID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
  TRANS_TAC EQ_TRANS
   `vsum (1..d) (\i. vsum (1..d) (\m. (B:num->num->complex) i m *
       vsum (1..d) (\l. (A:num->num->complex) l i *
                        (e:num->num->X->complex) l m x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    ASM_SIMP_TAC[COMPLEX_FUNCTION_LINEAR_VSUM_UNIV; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  BETA_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (1..d) (\l. if l = m then (e:num->num->X->complex) m m x
                     else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `b * (a * z):complex = (a * b) * z`] THEN
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG] THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_SIMP_TAC[VSUM_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* A linear map commuting with all L g commutes with the operators.          *)
(* ------------------------------------------------------------------------- *)

let MATRIX_UNIT_OP_COMMUTE = prove
 (`!(L:K->(X->complex)->(X->complex)) (M:(X->complex)->(X->complex))
    (u:K->bool) (e:K->complex) (f:X->complex).
        (!f1 f2 c1 c2. M(\x. c1 * f1 x + c2 * f2 x) =
                       (\x. c1 * M f1 x + c2 * M f2 x)) /\
        FINITE u /\ (!g f. g IN u ==> M(L g f) = L g (M f))
        ==> M(\x. vsum u (\g. e g * L g f x)) =
            (\x. vsum u (\g. e g * L g (M f) x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`M:(X->complex)->(X->complex)`; `u:K->bool`; `e:K->complex`;
                 `\g:K. (L:K->(X->complex)->(X->complex)) g f`]
    COMPLEX_FUNCTION_LINEAR_VSUM_UNIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ABS_TAC THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The L-type span is invariant under linear maps commuting with L.          *)
(* ------------------------------------------------------------------------- *)

let LTYPE_COMMUTING_INVARIANT = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) (M:(X->complex)->(X->complex)) z.
        (!f1 f2 c1 c2. M(\x. c1 * f1 x + c2 * f2 x) =
                       (\x. c1 * M f1 x + c2 * M f2 x)) /\
        (!g f. g IN group_carrier K ==> L g (M f) = M(L g f)) /\
        z IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}
        ==> M z IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`z:X->complex`,`z:X->complex`) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_LINEAR_IMAGE THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `\i:num. (M:(X->complex)->(X->complex)) (t i)` THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_FUNCTION_LINEAR_VSUM_UNIV; FINITE_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* The R-side operators keep the L-type span.                                *)
(* ------------------------------------------------------------------------- *)

let BI_TYPE_QY_LTYPE = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) (R:K->(X->complex)->(X->complex))
    (s:num->num->K->bool) (c:num->num->K->complex) y i b.
        (!g f1 f2 c1 c2. R g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * R g f1 x + c2 * R g f2 x)) /\
        (!g h f. g IN group_carrier K /\ h IN group_carrier K
                 ==> L g (R h f) = R h (L g f)) /\
        (!a b. FINITE(s a b) /\ s a b SUBSET group_carrier K) /\
        y IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}
        ==> (\x. vsum (s b i) (\h. c b i h * R (group_inv K h) y x)) IN
            complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM_FINITE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_inv K (h:K) IN group_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC LTYPE_COMMUTING_INVARIANT THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A bi-typed y is the sum of the operator images of its components.         *)
(* ------------------------------------------------------------------------- *)

let LTYPE_MATRIX_UNIT_RESOLUTION = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) (s:num->num->K->bool)
    (c:num->num->K->complex) (y:X->complex) (qy:num->num->X->complex)
    (n0:num->num->X->complex).
        (!g f1 f2 c1 c2. L g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L g f1 x + c2 * L g f2 x)) /\
        (!a b. FINITE(s a b) /\ s a b SUBSET group_carrier K) /\
        (!a b l m. a IN 1..d /\ b IN 1..d /\ l IN 1..d /\ m IN 1..d
                   ==> vsum (s a b) (\g. c a b g * rho g l m) =
                       if l = a /\ m = b then Cx(&1) else Cx(&0)) /\
        y IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j} /\
        (!i b. qy i b IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}) /\
        y = (\x. vsum (1..d) (\b. qy b b x)) /\
        (!a b. n0 a b =
               (\x. vsum (1..d)
                      (\i. vsum (s i a) (\g. c i a g * L g (qy i b) x))))
        ==> y = (\x. vsum (1..d) (\a. vsum (1..d) (\b.
                       vsum (s a b) (\g. c a b g * L g (n0 a b) x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!a b (u:num->bool) (w:num->X->complex) (x:X).
        FINITE u
        ==> vsum ((s:num->num->K->bool) a b)
              (\g. (c:num->num->K->complex) a b g *
                   (L:K->(X->complex)->(X->complex)) g
                     (\x. vsum u (\i. w i x)) x) =
            vsum u (\i. vsum (s a b) (\g. c a b g * L g (w i) x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\(f:X->complex) (x:X). vsum ((s:num->num->K->bool) a b)
         (\g. (c:num->num->K->complex) a b g *
              (L:K->(X->complex)->(X->complex)) g f x)`;
      `u:num->bool`; `\i:num. Cx(&1)`; `w:num->X->complex`]
     COMPLEX_FUNCTION_LINEAR_VSUM_UNIV) THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN REPEAT GEN_TAC THEN
      MATCH_MP_TAC MATRIX_UNIT_OP_LINEAR THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o C AP_THM `x:X`) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:X. vsum (1..d) (\b. (qy:num->num->X->complex) b b x) =
          vsum (1..d) (\a. vsum (1..d) (\b.
            vsum ((s:num->num->K->bool) a a)
              (\g. (c:num->num->K->complex) a a g *
                   (L:K->(X->complex)->(X->complex)) g (qy b b) x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:K group`; `d:num`; `rho:K->num->num->complex`;
                   `L:K->(X->complex)->(X->complex)`; `s:num->num->K->bool`;
                   `c:num->num->K->complex`;
                   `\x:X. vsum (1..d) (\b. (qy:num->num->X->complex) b b x)`]
       LTYPE_MATRIX_UNIT_SUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; FUN_EQ_THM; ETA_AX] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  BETA_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:num` THEN
  DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[FINITE_NUMSEG] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `vsum (1..d) (\i. if i = b
                     then vsum ((s:num->num->K->bool) a a)
                            (\g. (c:num->num->K->complex) a a g *
                                 (L:K->(X->complex)->(X->complex)) g
                                   ((qy:num->num->X->complex) b b) x)
                     else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    MP_TAC(ISPECL [`K:K group`; `d:num`; `rho:K->num->num->complex`;
                   `L:K->(X->complex)->(X->complex)`; `s:num->num->K->bool`;
                   `c:num->num->K->complex`; `a:num`; `b:num`; `i:num`;
                   `a:num`; `(qy:num->num->X->complex) i b`]
       LTYPE_MATRIX_UNIT_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:X`) THEN
    ASM_CASES_TAC `i:num = b` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[];
      SUBGOAL_THEN `~(b:num = i)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[COMPLEX_VEC_0]]];
    ASM_SIMP_TAC[VSUM_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* The components of a bi-typed function are diagonally invariant.           *)
(* ------------------------------------------------------------------------- *)

let LTYPE_MATRIX_UNIT_DIAG_INVARIANT = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) (R:K->(X->complex)->(X->complex))
    (s:num->num->K->bool) (c:num->num->K->complex)
    (qy:num->num->X->complex) (n0:num->num->X->complex) a b g.
        group_module complex_ring K
          (product_module (1..d) (\i. ring_module complex_ring))
          (\g v. RESTRICTION (1..d) (\i. vsum (1..d) (\j. rho g i j * v j))) /\
        (!g f1 f2 c1 c2. L g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L g f1 x + c2 * L g f2 x)) /\
        (!g f1 f2 c1 c2. R g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * R g f1 x + c2 * R g f2 x)) /\
        (!g h f. g IN group_carrier K /\ h IN group_carrier K
                 ==> L g (R h f) = R h (L g f)) /\
        (!a b. FINITE(s a b) /\ s a b SUBSET group_carrier K) /\
        (!a b l m. a IN 1..d /\ b IN 1..d /\ l IN 1..d /\ m IN 1..d
                   ==> vsum (s a b) (\g. c a b g * rho g l m) =
                       if l = a /\ m = b then Cx(&1) else Cx(&0)) /\
        (!i b. qy i b IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}) /\
        (!g k b. g IN group_carrier K /\ k IN 1..d /\ b IN 1..d
                 ==> R g (qy k b) =
                     (\x. vsum (1..d)
                            (\m. rho (group_inv K g) k m * qy m b x))) /\
        a IN 1..d /\ b IN 1..d /\ g IN group_carrier K /\
        (!a b. n0 a b =
               (\x. vsum (1..d)
                      (\i. vsum (s i a) (\g. c i a g * L g (qy i b) x))))
        ==> L g (R g (n0 a b)) = n0 a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`(L:K->(X->complex)->(X->complex)) g`;
    `(R:K->(X->complex)->(X->complex)) g`; `d:num`;
    `\l i. (rho:K->num->num->complex) g l i`;
    `\k m. (rho:K->num->num->complex) (group_inv K g) k m`;
    `\i k (x:X). vsum ((s:num->num->K->bool) i a)
        (\h. (c:num->num->K->complex) i a h *
             L h ((qy:num->num->X->complex) k b) x)`]
   MATRIX_TRACE_BI_INVARIANT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LTYPE_MATRIX_UNIT_EQUIV THEN
    EXISTS_TAC `K:K group` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`L:K->(X->complex)->(X->complex)`;
                   `(R:K->(X->complex)->(X->complex)) g`;
                   `(s:num->num->K->bool) i a`;
                   `(c:num->num->K->complex) i a`;
                   `(qy:num->num->X->complex) k b`]
      MATRIX_UNIT_OP_COMMUTE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
     (CONJ (ASSUME `(g:K) IN group_carrier K`)
           (CONJ (ASSUME `k IN 1..d`) (ASSUME `b IN 1..d`)))]) THEN
    MP_TAC(ISPECL
     [`\(f:X->complex) (x:X). vsum ((s:num->num->K->bool) i a)
         (\h. (c:num->num->K->complex) i a h *
              (L:K->(X->complex)->(X->complex)) h f x)`;
      `1..d`; `\m. (rho:K->num->num->complex) (group_inv K g) k m`;
      `\m. (qy:num->num->X->complex) m b`]
     COMPLEX_FUNCTION_LINEAR_VSUM_UNIV) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[FINITE_NUMSEG]] THEN
      REPEAT GEN_TAC THEN MATCH_MP_TAC MATRIX_UNIT_OP_LINEAR THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MATRIX_REP_GROUP_MODULE_INV THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The components lie in the span of the two-sided translates.               *)
(* ------------------------------------------------------------------------- *)

let LTYPE_MATRIX_UNIT_ORBIT_SPAN = prove
 (`!(K:K group) (L:K->(X->complex)->(X->complex))
    (R:K->(X->complex)->(X->complex)) (s:num->num->K->bool)
    (c:num->num->K->complex) d (y:X->complex) (qy:num->num->X->complex)
    (n0:num->num->X->complex) a b.
        (!g f1 f2 c1 c2. L g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L g f1 x + c2 * L g f2 x)) /\
        (!a b. FINITE(s a b) /\ s a b SUBSET group_carrier K) /\
        (!i b. qy i b =
               (\x. vsum (s b i) (\h. c b i h * R (group_inv K h) y x))) /\
        (!a b. n0 a b =
               (\x. vsum (1..d)
                      (\i. vsum (s i a) (\g. c i a g * L g (qy i b) x))))
        ==> n0 a b IN
            complex_function_span
             {f | ?g h. g IN group_carrier K /\ h IN group_carrier K /\
                        f = L g (R h y)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o ABS_CONV o RAND_CONV o ABS_CONV)
   [GSYM COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM_FINITE THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM_FINITE THEN
  ASM_REWRITE_TAC[ETA_AX] THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[COMPLEX_FUNCTION_LINEAR_VSUM_UNIV] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM_FINITE THEN
  ASM_REWRITE_TAC[ETA_AX] THEN X_GEN_TAC `h:K` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`g:K`; `group_inv K (h:K)`] THEN
  ASM_SMT_TAC[GROUP_INV; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Single place: a bi-typed function is in the span of translates of         *)
(* diagonally invariant functions of its orbit span.                         *)
(* ------------------------------------------------------------------------- *)

let BI_ISOTYPIC_SINGLE_PLACE = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) (R:K->(X->complex)->(X->complex)) y.
        irreducible_group_module complex_ring K
          (product_module (1..d) (\i. ring_module complex_ring))
          (\g v. RESTRICTION (1..d) (\i. vsum (1..d) (\j. rho g i j * v j))) /\
        (!g f1 f2 c1 c2. L g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L g f1 x + c2 * L g f2 x)) /\
        (!g f1 f2 c1 c2. R g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * R g f1 x + c2 * R g f2 x)) /\
        (!g h f. g IN group_carrier K /\ h IN group_carrier K
                 ==> L g (R h f) = R h (L g f)) /\
        y IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j} /\
        y IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> R (group_inv K g) (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g j' i * t i x))) /\
                         j IN 1..d /\ f = t j}
        ==> y IN complex_function_span
                  {f | ?a n0. a IN group_carrier K /\
                              n0 IN complex_function_span
                                     {f | ?g h. g IN group_carrier K /\
                                                h IN group_carrier K /\
                                                f = L g (R h y)} /\
                              (!g. g IN group_carrier K
                                   ==> L g (R g n0) = n0) /\
                              f = L a n0}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  SUBGOAL_THEN
   `?(s:num->num->K->bool) (c:num->num->K->complex).
      (!a b. FINITE(s a b) /\ s a b SUBSET group_carrier K) /\
      (!a b l m. a IN 1..d /\ b IN 1..d /\ l IN 1..d /\ m IN 1..d
                 ==> vsum (s a b) (\g. c a b g * rho g l m) =
                     if l = a /\ m = b then Cx(&1) else Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!a b. ?(u:K->bool) (e:K->complex).
        FINITE u /\ u SUBSET group_carrier K /\
        !l m. l IN 1..d /\ m IN 1..d
              ==> vsum u (\g. e g * rho g l m) =
                  if l = a /\ m = b then Cx(&1) else Cx(&0)`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC IRREDUCIBLE_MATRIX_REP_SPAN THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`u:num->num->K->bool`; `e:num->num->K->complex`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `qy = \i b (x:X). vsum ((s:num->num->K->bool) b i)
           (\h. (c:num->num->K->complex) b i h *
                (R:K->(X->complex)->(X->complex)) (group_inv K h) y x)` THEN
  SUBGOAL_THEN
   `!i b. (qy:num->num->X->complex) i b =
          (\x. vsum ((s:num->num->K->bool) b i)
                 (\h. (c:num->num->K->complex) b i h *
                      (R:K->(X->complex)->(X->complex)) (group_inv K h) y x))`
  ASSUME_TAC THENL [EXPAND_TAC "qy" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `n0 = \a b (x:X). vsum (1..d)
           (\i. vsum ((s:num->num->K->bool) i a)
                  (\g. (c:num->num->K->complex) i a g *
                       (L:K->(X->complex)->(X->complex)) g
                         ((qy:num->num->X->complex) i b) x))` THEN
  SUBGOAL_THEN
   `!a b. (n0:num->num->X->complex) a b =
          (\x. vsum (1..d)
                 (\i. vsum ((s:num->num->K->bool) i a)
                        (\g. (c:num->num->K->complex) i a g *
                             (L:K->(X->complex)->(X->complex)) g
                               ((qy:num->num->X->complex) i b) x)))`
  ASSUME_TAC THENL [EXPAND_TAC "n0" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b l m. a IN 1..d /\ b IN 1..d /\ l IN 1..d /\ m IN 1..d
              ==> vsum ((s:num->num->K->bool) b a)
                    (\g. (c:num->num->K->complex) b a g * rho g m l) =
                  if l = a /\ m = b then Cx(&1) else Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[CONJ_ACI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g k b. g IN group_carrier K /\ k IN 1..d /\ b IN 1..d
            ==> (R:K->(X->complex)->(X->complex)) g
                  ((qy:num->num->X->complex) k b) =
                (\x. vsum (1..d) (\m. rho (group_inv K g) k m * qy m b x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`K:K group`; `d:num`;
                   `\g i j. (rho:K->num->num->complex) g j i`;
                   `\g. (R:K->(X->complex)->(X->complex)) (group_inv K g)`;
                   `\a b. (s:num->num->K->bool) b a`;
                   `\a b. (c:num->num->K->complex) b a`;
                   `group_inv K (g:K)`; `k:num`; `b:num`; `y:X->complex`]
       LTYPE_MATRIX_UNIT_EQUIV) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_SIMP_TAC[GROUP_INV];
      ASM_SIMP_TAC[GROUP_INV_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:X. vsum (1..d) (\b. (qy:num->num->X->complex) b b x)) = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:K group`; `d:num`;
                   `\g i j. (rho:K->num->num->complex) g j i`;
                   `\g. (R:K->(X->complex)->(X->complex)) (group_inv K g)`;
                   `\a b. (s:num->num->K->bool) b a`;
                   `\a b. (c:num->num->K->complex) b a`; `y:X->complex`]
       LTYPE_MATRIX_UNIT_SUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i b. (qy:num->num->X->complex) i b IN
               complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier (K:K group)
                                 ==> (L:K->(X->complex)->(X->complex)) g
                                       (t j') =
                                     (\x. vsum (1..d)
                                            (\i. (rho:K->num->num->complex)
                                                   g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC BI_TYPE_QY_LTYPE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:K group`; `d:num`; `rho:K->num->num->complex`;
                 `L:K->(X->complex)->(X->complex)`; `s:num->num->K->bool`;
                 `c:num->num->K->complex`; `y:X->complex`;
                 `qy:num->num->X->complex`; `n0:num->num->X->complex`]
     LTYPE_MATRIX_UNIT_RESOLUTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_ASSUM(ACCEPT_TAC o SYM);
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [th])] THEN
  GEN_REWRITE_TAC (LAND_CONV o ABS_CONV o RAND_CONV o ABS_CONV)
   [GSYM COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM_FINITE THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ABS_CONV o RAND_CONV o ABS_CONV)
   [GSYM COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM_FINITE THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM_FINITE THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ETA_AX]] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`g:K`; `(n0:num->num->X->complex) a b`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SUBSET];
    MP_TAC(ISPECL [`K:K group`; `L:K->(X->complex)->(X->complex)`;
                   `R:K->(X->complex)->(X->complex)`; `s:num->num->K->bool`;
                   `c:num->num->K->complex`; `d:num`; `y:X->complex`;
                   `qy:num->num->X->complex`; `n0:num->num->X->complex`;
                   `a:num`; `b:num`] LTYPE_MATRIX_UNIT_ORBIT_SPAN) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:K group`; `d:num`; `rho:K->num->num->complex`;
                   `L:K->(X->complex)->(X->complex)`;
                   `R:K->(X->complex)->(X->complex)`; `s:num->num->K->bool`;
                   `c:num->num->K->complex`; `qy:num->num->X->complex`;
                   `n0:num->num->X->complex`; `a:num`; `b:num`; `h:K`]
       LTYPE_MATRIX_UNIT_DIAG_INVARIANT) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The span of a subset of a subspace stays in the subspace.                 *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_SUBSET_SUBSPACE = prove
 (`!(s:(X->complex)->bool) M.
        s SUBSET M /\ (\x. Cx(&0)) IN M /\
        (!f1 f2 c1 c2. f1 IN M /\ f2 IN M
                       ==> (\x. c1 * f1 x + c2 * f2 x) IN M)
        ==> complex_function_span s SUBSET M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; complex_function_span; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. i IN 1..p ==> (g:num->X->complex) i IN M` ASSUME_TAC
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\f:X->complex. f`; `M:(X->complex)->bool`]
    (INST_TYPE [`:num`,`:I`; `:X`,`:Y`] COMPLEX_FUNCTION_LINEAR_VSUM)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`1..p`; `c:num->complex`; `g:num->X->complex`]) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* Diagonal invariance at another place passes to the orbit span.            *)
(* ------------------------------------------------------------------------- *)

let ORBIT_SPAN_DIAG_INVARIANT = prove
 (`!(G:K group) (G':K group) (L:K->(X->complex)->(X->complex)) R L' R' n.
        (!k f1 f2 c1 c2. L' k (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L' k f1 x + c2 * L' k f2 x)) /\
        (!k f1 f2 c1 c2. R' k (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * R' k f1 x + c2 * R' k f2 x)) /\
        (!k g f. k IN group_carrier G' /\ g IN group_carrier G
                 ==> R' k (L g f) = L g (R' k f)) /\
        (!k g f. k IN group_carrier G' /\ g IN group_carrier G
                 ==> R' k (R g f) = R g (R' k f)) /\
        (!k g f. k IN group_carrier G' /\ g IN group_carrier G
                 ==> L' k (L g f) = L g (L' k f)) /\
        (!k g f. k IN group_carrier G' /\ g IN group_carrier G
                 ==> L' k (R g f) = R g (L' k f)) /\
        (!k. k IN group_carrier G' ==> L' k (R' k n) = n)
        ==> !k. k IN group_carrier G'
                ==> !m. m IN complex_function_span
                              {f | ?g h. g IN group_carrier G /\
                                         h IN group_carrier G /\
                                         f = L g (R h n)}
                        ==> L' k (R' k m) = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_LINEAR_EQ THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The orbit span of an element of an invariant subspace stays in it.        *)
(* ------------------------------------------------------------------------- *)

let ORBIT_SPAN_SUBSET_SUBSPACE = prove
 (`!(G:K group) (L:K->(X->complex)->(X->complex)) R n V.
        (\x. Cx(&0)) IN V /\
        (!f1 f2 c1 c2. f1 IN V /\ f2 IN V
                       ==> (\x. c1 * f1 x + c2 * f2 x) IN V) /\
        n IN V /\
        (!g f. g IN group_carrier G /\ f IN V ==> L g f IN V) /\
        (!g f. g IN group_carrier G /\ f IN V ==> R g f IN V)
        ==> complex_function_span
              {f | ?g h. g IN group_carrier G /\ h IN group_carrier G /\
                         f = L g (R h n)} SUBSET V`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_SUBSET_SUBSPACE THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many places: an invariant subspace of bi-typed functions         *)
(* lies in every subspace containing the diagonally invariant                *)
(* elements and closed under the translations.                               *)
(* ------------------------------------------------------------------------- *)

let BI_ISOTYPIC_MULTI_PLACE = prove
 (`!(W:P->bool) (H:P->K group) (d:P->num) (rho:P->K->num->num->complex)
    (L:P->K->(X->complex)->(X->complex))
    (R:P->K->(X->complex)->(X->complex)) V U.
        FINITE W /\
        (!w. w IN W
             ==> irreducible_group_module complex_ring (H w)
                   (product_module (1..d w) (\i. ring_module complex_ring))
                   (\g v. RESTRICTION (1..d w)
                            (\i. vsum (1..d w) (\j. rho w g i j * v j)))) /\
        (!w g f1 f2 c1 c2. L w g (\x. c1 * f1 x + c2 * f2 x) =
                           (\x. c1 * L w g f1 x + c2 * L w g f2 x)) /\
        (!w g f1 f2 c1 c2. R w g (\x. c1 * f1 x + c2 * f2 x) =
                           (\x. c1 * R w g f1 x + c2 * R w g f2 x)) /\
        (!w w' g h f. w IN W /\ w' IN W /\ g IN group_carrier (H w) /\
                      h IN group_carrier (H w')
                      ==> L w g (R w' h f) = R w' h (L w g f)) /\
        (!w w' g h f. w IN W /\ w' IN W /\ ~(w = w') /\
                      g IN group_carrier (H w) /\ h IN group_carrier (H w')
                      ==> L w g (L w' h f) = L w' h (L w g f)) /\
        (!w w' g h f. w IN W /\ w' IN W /\ ~(w = w') /\
                      g IN group_carrier (H w) /\ h IN group_carrier (H w')
                      ==> R w g (R w' h f) = R w' h (R w g f)) /\
        (\x. Cx(&0)) IN V /\
        (!f1 f2 c1 c2. f1 IN V /\ f2 IN V
                       ==> (\x. c1 * f1 x + c2 * f2 x) IN V) /\
        (!w g f. w IN W /\ g IN group_carrier (H w) /\ f IN V
                 ==> L w g f IN V) /\
        (!w g f. w IN W /\ g IN group_carrier (H w) /\ f IN V
                 ==> R w g f IN V) /\
        (!w. w IN W
             ==> V SUBSET
                 complex_function_span
                  {f | ?t j. (!j' g. j' IN 1..d w /\ g IN group_carrier (H w)
                                     ==> L w g (t j') =
                                         (\x. vsum (1..d w)
                                                (\i. rho w g i j' * t i x))) /\
                             j IN 1..d w /\ f = t j}) /\
        (!w. w IN W
             ==> V SUBSET
                 complex_function_span
                  {f | ?t j. (!j' g. j' IN 1..d w /\ g IN group_carrier (H w)
                                     ==> R w (group_inv (H w) g) (t j') =
                                         (\x. vsum (1..d w)
                                                (\i. rho w g j' i * t i x))) /\
                             j IN 1..d w /\ f = t j}) /\
        (\x. Cx(&0)) IN U /\
        (!f1 f2 c1 c2. f1 IN U /\ f2 IN U
                       ==> (\x. c1 * f1 x + c2 * f2 x) IN U) /\
        (!w g f. w IN W /\ g IN group_carrier (H w) /\ f IN U
                 ==> L w g f IN U) /\
        (!n. n IN V /\
             (!w g. w IN W /\ g IN group_carrier (H w)
                    ==> L w g (R w g n) = n)
             ==> n IN U)
        ==> V SUBSET U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN
   `!S. FINITE S
        ==> S SUBSET (W:P->bool)
            ==> !n. n IN V /\
                    (!w g. w IN W /\ ~(w IN S) /\
                           g IN group_carrier ((H:P->K group) w)
                           ==> (L:P->K->(X->complex)->(X->complex)) w g
                                 ((R:P->K->(X->complex)->(X->complex)) w g n) =
                               n)
                    ==> n IN U`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `W:P->bool`) THEN
    ASM_REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:P`; `S:P->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET; IN_INSERT; DE_MORGAN_THM] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`(H:P->K group) w`; `(d:P->num) w`;
                 `(rho:P->K->num->num->complex) w`;
                 `(L:P->K->(X->complex)->(X->complex)) w`;
                 `(R:P->K->(X->complex)->(X->complex)) w`; `n:X->complex`]
     BI_ISOTYPIC_SINGLE_PLACE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:A) IN s ==> x IN t`) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_SUBSET_SUBSPACE THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:X->complex`; `a:K`; `m:X->complex`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(m:X->complex) IN U` ASSUME_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[]] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t x:A. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC
     `complex_function_span
       {f | ?g h. g IN group_carrier ((H:P->K group) w) /\
                  h IN group_carrier (H w) /\
                  f = (L:P->K->(X->complex)->(X->complex)) w g
                        ((R:P->K->(X->complex)->(X->complex)) w h n)}` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC ORBIT_SPAN_SUBSET_SUBSPACE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:P`; `k:K`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `v:P = w` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(H:P->K group) w`; `(H:P->K group) v`;
                 `(L:P->K->(X->complex)->(X->complex)) w`;
                 `(R:P->K->(X->complex)->(X->complex)) w`;
                 `(L:P->K->(X->complex)->(X->complex)) v`;
                 `(R:P->K->(X->complex)->(X->complex)) v`; `n:X->complex`]
     ORBIT_SPAN_DIAG_INVARIANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `k:K`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The L-type span is invariant under L g.                                   *)
(* ------------------------------------------------------------------------- *)

let LTYPE_GROUP_INVARIANT = prove
 (`!(K:K group) d (rho:K->num->num->complex)
    (L:K->(X->complex)->(X->complex)) g z.
        (!g f1 f2 c1 c2. L g (\x. c1 * f1 x + c2 * f2 x) =
                         (\x. c1 * L g f1 x + c2 * L g f2 x)) /\
        g IN group_carrier K /\
        z IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}
        ==> L g z IN complex_function_span
              {f | ?t j. (!j' g. j' IN 1..d /\ g IN group_carrier K
                                 ==> L g (t j') =
                                     (\x. vsum (1..d)
                                            (\i. rho g i j' * t i x))) /\
                         j IN 1..d /\ f = t j}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`z:X->complex`,`z:X->complex`) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_LINEAR_IMAGE THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`t:num->X->complex`; `i:num`] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* C meet all types is invariant under every L and R.                        *)
(* ------------------------------------------------------------------------- *)

let BI_TYPES_SET_INVARIANT = prove
 (`!(W:P->bool) (H:P->K group) (d:P->num) (rho:P->K->num->num->complex)
    (L:P->K->(X->complex)->(X->complex))
    (R:P->K->(X->complex)->(X->complex)) w g q.
        (!w g f1 f2 c1 c2. L w g (\x. c1 * f1 x + c2 * f2 x) =
                           (\x. c1 * L w g f1 x + c2 * L w g f2 x)) /\
        (!w g f1 f2 c1 c2. R w g (\x. c1 * f1 x + c2 * f2 x) =
                           (\x. c1 * R w g f1 x + c2 * R w g f2 x)) /\
        (!w w' g h f. w IN W /\ w' IN W /\ g IN group_carrier (H w) /\
                      h IN group_carrier (H w')
                      ==> L w g (R w' h f) = R w' h (L w g f)) /\
        (!w w' g h f. w IN W /\ w' IN W /\ ~(w = w') /\
                      g IN group_carrier (H w) /\ h IN group_carrier (H w')
                      ==> L w g (L w' h f) = L w' h (L w g f)) /\
        (!w w' g h f. w IN W /\ w' IN W /\ ~(w = w') /\
                      g IN group_carrier (H w) /\ h IN group_carrier (H w')
                      ==> R w g (R w' h f) = R w' h (R w g f)) /\
        w IN W /\ g IN group_carrier (H w) /\
        (!v. v IN W
             ==> q IN complex_function_span
                {f | ?t j. (!j' g. j' IN 1..d v /\ g IN group_carrier (H v)
                                   ==> L v g (t j') =
                                       (\x. vsum (1..d v)
                                              (\i. rho v g i j' * t i x))) /\
                           j IN 1..d v /\ f = t j} /\
                 q IN complex_function_span
                {f | ?t j. (!j' g. j' IN 1..d v /\ g IN group_carrier (H v)
                                   ==> R v (group_inv (H v) g) (t j') =
                                       (\x. vsum (1..d v)
                                              (\i. rho v g j' i * t i x))) /\
                           j IN 1..d v /\ f = t j})
        ==> (!v. v IN W
                 ==> L w g q IN complex_function_span
                {f | ?t j. (!j' g. j' IN 1..d v /\ g IN group_carrier (H v)
                                   ==> L v g (t j') =
                                       (\x. vsum (1..d v)
                                              (\i. rho v g i j' * t i x))) /\
                           j IN 1..d v /\ f = t j} /\
                     L w g q IN complex_function_span
                {f | ?t j. (!j' g. j' IN 1..d v /\ g IN group_carrier (H v)
                                   ==> R v (group_inv (H v) g) (t j') =
                                       (\x. vsum (1..d v)
                                              (\i. rho v g j' i * t i x))) /\
                           j IN 1..d v /\ f = t j}) /\
            (!v. v IN W
                 ==> R w g q IN complex_function_span
                {f | ?t j. (!j' g. j' IN 1..d v /\ g IN group_carrier (H v)
                                   ==> L v g (t j') =
                                       (\x. vsum (1..d v)
                                              (\i. rho v g i j' * t i x))) /\
                           j IN 1..d v /\ f = t j} /\
                     R w g q IN complex_function_span
                {f | ?t j. (!j' g. j' IN 1..d v /\ g IN group_carrier (H v)
                                   ==> R v (group_inv (H v) g) (t j') =
                                       (\x. vsum (1..d v)
                                              (\i. rho v g j' i * t i x))) /\
                           j IN 1..d v /\ f = t j})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `v:P` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:P`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [ASM_CASES_TAC `v:P = w` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC LTYPE_GROUP_INVARIANT THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`(H:P->K group) w`; `(d:P->num) w`;
           `\g i j. (rho:P->K->num->num->complex) w g j i`;
           `\g. (R:P->K->(X->complex)->(X->complex)) w
                   (group_inv ((H:P->K group) w) g)`;
           `(L:P->K->(X->complex)->(X->complex)) w g`; `q:X->complex`]
          LTYPE_COMMUTING_INVARIANT) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          (FIRST_ASSUM MATCH_MP_TAC ORELSE
           (CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC)) THEN
          ASM_SIMP_TAC[GROUP_INV];
          REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC]];
      CONJ_TAC THENL
       [MATCH_MP_TAC LTYPE_COMMUTING_INVARIANT THEN REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          (FIRST_ASSUM MATCH_MP_TAC ORELSE
           (CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC)) THEN
          ASM_SIMP_TAC[GROUP_INV];
          REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC];
        MP_TAC(ISPECL [`(H:P->K group) v`; `(d:P->num) v`;
           `\g i j. (rho:P->K->num->num->complex) v g j i`;
           `\g. (R:P->K->(X->complex)->(X->complex)) v
                   (group_inv ((H:P->K group) v) g)`;
           `(L:P->K->(X->complex)->(X->complex)) w g`; `q:X->complex`]
          LTYPE_COMMUTING_INVARIANT) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          (FIRST_ASSUM MATCH_MP_TAC ORELSE
           (CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC)) THEN
          ASM_SIMP_TAC[GROUP_INV];
          REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC]]];
    ASM_CASES_TAC `v:P = w` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC LTYPE_COMMUTING_INVARIANT THEN REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          (FIRST_ASSUM MATCH_MP_TAC ORELSE
           (CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC)) THEN
          ASM_SIMP_TAC[GROUP_INV];
          REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC];
        MP_TAC(ISPECL [`(H:P->K group) w`; `(d:P->num) w`;
                       `\g i j. (rho:P->K->num->num->complex) w g j i`;
                       `\g. (R:P->K->(X->complex)->(X->complex)) w
                               (group_inv ((H:P->K group) w) g)`;
                       `group_inv ((H:P->K group) w) (g:K)`; `q:X->complex`]
           LTYPE_GROUP_INVARIANT) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV]; ASM_SIMP_TAC[GROUP_INV_INV]]];
      CONJ_TAC THENL
       [MATCH_MP_TAC LTYPE_COMMUTING_INVARIANT THEN REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          (FIRST_ASSUM MATCH_MP_TAC ORELSE
           (CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC)) THEN
          ASM_SIMP_TAC[GROUP_INV];
          REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC];
        MP_TAC(ISPECL [`(H:P->K group) v`; `(d:P->num) v`;
           `\g i j. (rho:P->K->num->num->complex) v g j i`;
           `\g. (R:P->K->(X->complex)->(X->complex)) v
                   (group_inv ((H:P->K group) v) g)`;
           `(R:P->K->(X->complex)->(X->complex)) w g`; `q:X->complex`]
          LTYPE_COMMUTING_INVARIANT) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
          (FIRST_ASSUM MATCH_MP_TAC ORELSE
           (CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC)) THEN
          ASM_SIMP_TAC[GROUP_INV];
          REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC]]]]);;

(* ------------------------------------------------------------------------- *)
(* The zero function is in every span.                                       *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_FUNCTION_SPAN_0 = prove
 (`!s:(X->complex)->bool. (\x. Cx(&0)) IN complex_function_span s`,
  GEN_TAC THEN REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
  EXISTS_TAC `0` THEN
  REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ; VSUM_CLAUSES; NOT_IN_EMPTY;
              COMPLEX_VEC_0] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A pairing that is symmetric on diagonally invariant elements and          *)
(* equivariant is symmetric on C meet all types.                             *)
(* ------------------------------------------------------------------------- *)

let BI_ISOTYPIC_PAIRING_SYMMETRIC = prove
 (`!(W:P->bool) (H:P->K group) (d:P->num) (rho:P->K->num->num->complex)
    (L:P->K->(X->complex)->(X->complex))
    (R:P->K->(X->complex)->(X->complex)) C
    (kk:(X->complex)->(X->complex)->(X->complex)) fa q.
        FINITE W /\
        (!w. w IN W
             ==> irreducible_group_module complex_ring (H w)
                   (product_module (1..d w) (\i. ring_module complex_ring))
                   (\g v. RESTRICTION (1..d w)
                            (\i. vsum (1..d w) (\j. rho w g i j * v j)))) /\
        (!w g f1 f2 c1 c2. L w g (\x. c1 * f1 x + c2 * f2 x) =
                           (\x. c1 * L w g f1 x + c2 * L w g f2 x)) /\
        (!w g f1 f2 c1 c2. R w g (\x. c1 * f1 x + c2 * f2 x) =
                           (\x. c1 * R w g f1 x + c2 * R w g f2 x)) /\
        (!w w' g h f. w IN W /\ w' IN W /\ g IN group_carrier (H w) /\
                      h IN group_carrier (H w')
                      ==> L w g (R w' h f) = R w' h (L w g f)) /\
        (!w w' g h f. w IN W /\ w' IN W /\ ~(w = w') /\
                      g IN group_carrier (H w) /\ h IN group_carrier (H w')
                      ==> L w g (L w' h f) = L w' h (L w g f)) /\
        (!w w' g h f. w IN W /\ w' IN W /\ ~(w = w') /\
                      g IN group_carrier (H w) /\ h IN group_carrier (H w')
                      ==> R w g (R w' h f) = R w' h (R w g f)) /\
        (\x. Cx(&0)) IN C /\
        (!f1 f2 c1 c2. f1 IN C /\ f2 IN C
                       ==> (\x. c1 * f1 x + c2 * f2 x) IN C) /\
        (!w g f. w IN W /\ g IN group_carrier (H w) /\ f IN C
                 ==> L w g f IN C) /\
        (!w g f. w IN W /\ g IN group_carrier (H w) /\ f IN C
                 ==> R w g f IN C) /\
        (!f1 f2 c1 c2. f1 IN C /\ f2 IN C
                       ==> kk (\x. c1 * f1 x + c2 * f2 x) fa =
                           (\x. c1 * kk f1 fa x + c2 * kk f2 fa x)) /\
        (!f1 f2 c1 c2. f1 IN C /\ f2 IN C
                       ==> kk fa (\x. c1 * f1 x + c2 * f2 x) =
                           (\x. c1 * kk fa f1 x + c2 * kk fa f2 x)) /\
        (!w g f. w IN W /\ g IN group_carrier (H w) /\ f IN C
                 ==> kk (L w g f) fa = L w g (kk f fa)) /\
        (!w g f. w IN W /\ g IN group_carrier (H w) /\ f IN C
                 ==> kk fa (L w g f) = L w g (kk fa f)) /\
        (!n. n IN C /\
             (!w g. w IN W /\ g IN group_carrier (H w)
                    ==> L w g (R w g n) = n)
             ==> kk fa n = kk n fa) /\
        q IN C /\
        (!v. v IN W
             ==> q IN complex_function_span
                {f | ?t j. (!j' g. j' IN 1..d v /\ g IN group_carrier (H v)
                                   ==> L v g (t j') =
                                       (\x. vsum (1..d v)
                                              (\i. rho v g i j' * t i x))) /\
                           j IN 1..d v /\ f = t j} /\
                 q IN complex_function_span
                {f | ?t j. (!j' g. j' IN 1..d v /\ g IN group_carrier (H v)
                                   ==> R v (group_inv (H v) g) (t j') =
                                       (\x. vsum (1..d v)
                                              (\i. rho v g j' i * t i x))) /\
                           j IN 1..d v /\ f = t j})
        ==> kk fa q = kk q fa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`W:P->bool`; `H:P->K group`; `d:P->num`;
    `rho:P->K->num->num->complex`; `L:P->K->(X->complex)->(X->complex)`;
    `R:P->K->(X->complex)->(X->complex)`;
    `{f | f IN (C:(X->complex)->bool) /\
          (!v. v IN (W:P->bool)
               ==> f IN complex_function_span
                    {f | ?t j. (!j' g. j' IN 1..(d:P->num) v /\
                                  g IN group_carrier ((H:P->K group) v)
                                  ==> (L:P->K->(X->complex)->(X->complex))
                                        v g (t j') =
                                      (\x. vsum (1..d v)
                                        (\i. (rho:P->K->num->num->complex)
                                               v g i j' * t i x))) /\
                               j IN 1..d v /\ f = t j} /\
                   f IN complex_function_span
                    {f | ?t j. (!j' g. j' IN 1..d v /\ g IN group_carrier (H v)
                                  ==> (R:P->K->(X->complex)->(X->complex))
                                        v (group_inv (H v) g) (t j') =
                                      (\x. vsum (1..d v)
                                             (\i. rho v g j' i * t i x))) /\
                               j IN 1..d v /\ f = t j})}`;
    `{f | f IN (C:(X->complex)->bool) /\
          (kk:(X->complex)->(X->complex)->(X->complex)) fa f = kk f fa}`]
   BI_ISOTYPIC_MULTI_PLACE) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `q:X->complex`) THEN ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[IN_ELIM_THM; COMPLEX_FUNCTION_SPAN_0] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_FUNCTION_SPAN_LINEAR_COMB];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`W:P->bool`; `H:P->K group`; `d:P->num`;
                     `rho:P->K->num->num->complex`;
                     `L:P->K->(X->complex)->(X->complex)`;
                     `R:P->K->(X->complex)->(X->complex)`; `w:P`; `g:K`;
                     `f:X->complex`] BI_TYPES_SET_INVARIANT) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`W:P->bool`; `H:P->K group`; `d:P->num`;
                     `rho:P->K->num->num->complex`;
                     `L:P->K->(X->complex)->(X->complex)`;
                     `R:P->K->(X->complex)->(X->complex)`; `w:P`; `g:K`;
                     `f:X->complex`] BI_TYPES_SET_INVARIANT) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SMT_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SMT_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `kk (\x:X. Cx(&0)) fa = (\x:X. Cx(&0)) /\
      kk fa (\x:X. Cx(&0)) = (\x:X. Cx(&0))`
     (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(kk:(X->complex)->(X->complex)->(X->complex))
          (\x:X. Cx(&0) * Cx(&0) + Cx(&0) * Cx(&0)) fa`;
      TRANS_TAC EQ_TRANS
       `(kk:(X->complex)->(X->complex)->(X->complex)) fa
          (\x:X. Cx(&0) * Cx(&0) + Cx(&0) * Cx(&0))`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Left and right translations by a family of commuting embeddings are       *)
(* linear and commute (the hypotheses of the bi-isotypic lemmas).            *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSLATION_FAMILY_HYPS = prove
 (`!(G:X group) (H:P->K group) (e:P->K->X) (W:P->bool)
    (L:P->K->(X->complex)->(X->complex))
    (R:P->K->(X->complex)->(X->complex)).
        (!w g f. L w g f =
                 (\y. if y IN group_carrier G
                      then f (group_mul G (group_inv G (e w g)) y)
                      else Cx(&0))) /\
        (!w g f. R w g f =
                 (\y. if y IN group_carrier G
                      then f (group_mul G y (e w g))
                      else Cx(&0))) /\
        (!w g. w IN W /\ g IN group_carrier (H w)
               ==> e w g IN group_carrier G) /\
        (!w w' g h. w IN W /\ w' IN W /\ ~(w = w') /\
                    g IN group_carrier (H w) /\ h IN group_carrier (H w')
                    ==> group_mul G (e w g) (e w' h) =
                        group_mul G (e w' h) (e w g))
        ==> (!w g f1 f2 c1 c2. L w g (\x. c1 * f1 x + c2 * f2 x) =
                               (\x. c1 * L w g f1 x + c2 * L w g f2 x)) /\
            (!w g f1 f2 c1 c2. R w g (\x. c1 * f1 x + c2 * f2 x) =
                               (\x. c1 * R w g f1 x + c2 * R w g f2 x)) /\
            (!w w' g h f. w IN W /\ w' IN W /\ g IN group_carrier (H w) /\
                          h IN group_carrier (H w')
                          ==> L w g (R w' h f) = R w' h (L w g f)) /\
            (!w w' g h f. w IN W /\ w' IN W /\ ~(w = w') /\
                          g IN group_carrier (H w) /\
                          h IN group_carrier (H w')
                          ==> L w g (L w' h f) = L w' h (L w g f)) /\
            (!w w' g h f. w IN W /\ w' IN W /\ ~(w = w') /\
                          g IN group_carrier (H w) /\
                          h IN group_carrier (H w')
                          ==> R w g (R w' h f) = R w' h (R w g f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMPLE_COMPLEX_ARITH_TAC;
    REPEAT GEN_TAC THEN COND_CASES_TAC THEN SIMPLE_COMPLEX_ARITH_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:X` THEN
    SUBGOAL_THEN `(e:P->K->X) w g IN group_carrier G /\
                  (e:P->K->X) w' h IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(y:X) IN group_carrier G` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:X` THEN
    SUBGOAL_THEN `(e:P->K->X) w g IN group_carrier G /\
                  (e:P->K->X) w' h IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(y:X) IN group_carrier G` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_INV_MUL] THEN AP_TERM_TAC THEN
    ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:X` THEN
    SUBGOAL_THEN `(e:P->K->X) w g IN group_carrier G /\
                  (e:P->K->X) w' h IN group_carrier G` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(y:X) IN group_carrier G` THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A function fixed by L g o R g at every place is invariant under           *)
(* conjugation by the embedded elements.                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_TRANSLATION_CONJ_INVARIANT = prove
 (`!(G:X group) (H:P->K group) (e:P->K->X) (W:P->bool)
    (L:P->K->(X->complex)->(X->complex))
    (R:P->K->(X->complex)->(X->complex)) (n:X->complex).
        (!w g f. L w g f =
                 (\y. if y IN group_carrier G
                      then f (group_mul G (group_inv G (e w g)) y)
                      else Cx(&0))) /\
        (!w g f. R w g f =
                 (\y. if y IN group_carrier G
                      then f (group_mul G y (e w g))
                      else Cx(&0))) /\
        (!w g. w IN W /\ g IN group_carrier (H w)
               ==> e w g IN group_carrier G) /\
        (!w g. w IN W /\ g IN group_carrier (H w) ==> L w g (R w g n) = n)
        ==> !w g y. w IN W /\ g IN group_carrier (H w) /\
                    y IN group_carrier G
                    ==> n (group_mul G (group_mul G (e w g) y)
                                       (group_inv G (e w g))) = n y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:P->K->X) w g IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:P`; `g:K`]) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_mul G (group_mul G ((e:P->K->X) w g) y) (group_inv G (e w g))`) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* If the composite with the inverse is in the right type span, the          *)
(* function is in the left-translation type span.                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_INVERSE_RTYPE_SPAN_LTYPE = prove
 (`!(G:X group) (S:K->bool) (e:K->X) (rho:K->num->num->complex) n
    (f:X->complex).
        (!m. m IN S ==> e m IN group_carrier G) /\
        (!x. ~(x IN group_carrier G) ==> f x = Cx(&0)) /\
        (\x. if x IN group_carrier G then f(group_inv G x) else Cx(&0)) IN
        complex_function_span
         {f | ?t c. (!j x. j IN 1..n /\ ~(x IN group_carrier G)
                           ==> t j x = Cx(&0)) /\
                    (!j m x. j IN 1..n /\ m IN S /\ x IN group_carrier G
                             ==> t j (group_mul G x (e m)) =
                                 vsum (1..n) (\i. rho m i j * t i x)) /\
                    f = (\x. vsum (1..n) (\j. c j * t j x))}
        ==> f IN complex_function_span
             {f | ?t j. (!j' g. j' IN 1..n /\ g IN S
                               ==> (\y. if y IN group_carrier G
                                        then t j' (group_mul G
                                                    (group_inv G (e g)) y)
                                        else Cx(&0)) =
                                   (\x. vsum (1..n)
                                          (\i. rho g i j' * t i x))) /\
                        j IN 1..n /\ f = t j}`,
  REPEAT GEN_TAC THEN
  W(fun (_,w) ->
    let rt = rand(rand(rand(rand(lhand w)))) and lt = rand(rand(rand w)) in
    ABBREV_TAC(mk_eq(mk_var("RT",type_of rt),rt)) THEN
    ABBREV_TAC(mk_eq(mk_var("LT",type_of lt),lt))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `f = (\x. if x IN group_carrier G
             then (\x. if x IN group_carrier G
                       then (f:X->complex)(group_inv G x)
                       else Cx(&0)) (group_inv G x)
             else Cx(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_function_span(complex_function_span LT) SUBSET
    complex_function_span (LT:(X->complex)->bool)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_FUNCTION_SPAN_SUBSET_SPAN;
                COMPLEX_FUNCTION_SPAN_SUPERSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`RT:(X->complex)->bool`;
                 `complex_function_span LT:(X->complex)->bool`;
                 `\x:X. x IN group_carrier G`; `group_inv(G:X group)`]
         COMPLEX_FUNCTION_SPAN_PULLBACK) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  EXPAND_TAC "RT" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `g:X->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->X->complex` (X_CHOOSE_THEN `c:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  SUBGOAL_THEN
   `(\x. if x IN group_carrier G
         then (\x. vsum (1..n) (\j. c j * (t:num->X->complex) j x))
              (group_inv G x)
         else Cx(&0)) =
    (\x. vsum (1..n)
          (\j. c j * (if x IN group_carrier G
                      then t j (group_inv G x) else Cx(&0))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:X` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`LT:(X->complex)->bool`; `n:num`; `c:num->complex`;
                 `\j x. if x IN group_carrier G
                       then (t:num->X->complex) j (group_inv G x)
                       else Cx(&0)`] COMPLEX_FUNCTION_SPAN_VSUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  EXPAND_TAC "LT" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `\j x. if x IN group_carrier G
                    then (t:num->X->complex) j (group_inv G x)
                    else Cx(&0)` THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j':num`; `m:K`] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:X` THEN
  SUBGOAL_THEN `(e:K->X) m IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(y:X) IN group_carrier G` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV];
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

(* ------------------------------------------------------------------------- *)
(* The right-equivariant type span is in the right-translation type          *)
(* span.                                                                     *)
(* ------------------------------------------------------------------------- *)

let GROUP_RTYPE_SPAN_SUBSET_RTYPE = prove
 (`!(G:X group) (S:K->bool) (e:K->X) (rho:K->num->num->complex) n.
        complex_function_span
         {f | ?t c. (!j x. j IN 1..n /\ ~(x IN group_carrier G)
                           ==> t j x = Cx(&0)) /\
                    (!j m x. j IN 1..n /\ m IN S /\ x IN group_carrier G
                             ==> t j (group_mul G x (e m)) =
                                 vsum (1..n) (\i. rho m i j * t i x)) /\
                    f = (\x. vsum (1..n) (\j. c j * t j x))} SUBSET
        complex_function_span
         {f | ?t j. (!j' g. j' IN 1..n /\ g IN S
                           ==> (\y. if y IN group_carrier G
                                    then t j' (group_mul G y (e g))
                                    else Cx(&0)) =
                               (\x. vsum (1..n) (\i. rho g i j' * t i x))) /\
                    j IN 1..n /\ f = t j}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_FUNCTION_SPAN_SUBSET_SPAN] THEN
  W(fun (_,w) -> let lt = rand(rand w) in
    ABBREV_TAC(mk_eq(mk_var("LT",type_of lt),lt))) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `f:X->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->X->complex` (X_CHOOSE_THEN `c:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MATCH_MP_TAC COMPLEX_FUNCTION_SPAN_VSUM THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  EXPAND_TAC "LT" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`t:num->X->complex`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j':num`; `m:K`] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:X` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN
  ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The arch-factor type submodule of the dual type is in the right           *)
(* type span with inverse translations.                                      *)
(* ------------------------------------------------------------------------- *)

let ARCH_FACTOR_TYPE_SUBMODULE_AT_DUAL_RTYPE = prove
 (`!(k:A ring) (w:A->real) n (rho:complex^2^2->num->num->complex).
        arch_factor_type_submodule_at k w (arch_rep_dual(n,rho)) SUBSET
        complex_function_span
         {f | ?t j. (!j' g. j' IN 1..n /\ g IN arch_row_isometry0 k w
                           ==> (\y. if y IN group_carrier
                                         (general_linear_group
                                           (infinite_adele_ring k))
                                    then t j'
                                          (group_mul
                                            (general_linear_group
                                              (infinite_adele_ring k)) y
                                            (arch_inf_gl_incl_at k w
                                              (ring_mat2 (g$2$2) (--(g$1$2))
                                                 (--(g$2$1)) (g$1$1))))
                                    else Cx(&0)) =
                               (\x. vsum (1..n) (\i. rho g j' i * t i x))) /\
                    j IN 1..n /\ f = t j}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_rep_dual; arch_factor_type_submodule_at; LET_DEF;
              LET_END_DEF] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring k):
     (((A->complex)->complex)^2^2)group`;
    `arch_row_isometry0 (k:A ring) w`; `arch_inf_gl_incl_at (k:A ring) w`;
    `\(m:complex^2^2) (i:num) (j:num).
       (rho:complex^2^2->num->num->complex)
         (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)) j i`;
    `n:num`] GROUP_RTYPE_SPAN_SUBSET_RTYPE) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS)) THEN
  REWRITE_TAC[GSYM COMPLEX_FUNCTION_SPAN_SUBSET_SPAN] THEN
  W(fun (_,w) -> let lt = rand(rand w) in
    ABBREV_TAC(mk_eq(mk_var("LT",type_of lt),lt))) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `f:(((A->complex)->complex)^2^2)->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->(((A->complex)->complex)^2^2)->complex`
   (X_CHOOSE_THEN `j:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] COMPLEX_FUNCTION_SPAN_SUPERSET) THEN
  EXPAND_TAC "LT" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`t:num->(((A->complex)->complex)^2^2)->complex`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j':num`; `g:complex^2^2`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`j':num`;
    `ring_mat2 ((g:complex^2^2)$2$2) (--(g$1$2)) (--(g$2$1)) (g$1$1)`]) THEN
  ASM_SIMP_TAC[ARCH_ROW_ISOMETRY0_ADJUGATE; RING_MAT2_COMPONENT;
               COMPLEX_NEG_NEG; GSYM RING_MAT2_EXPAND]);;

(* ------------------------------------------------------------------------- *)
(* A function vanishing off GL whose inverse composite is in the             *)
(* arch-factor type submodule is in the left-translation type span.          *)
(* ------------------------------------------------------------------------- *)

let ARCH_FACTOR_TYPE_SUBMODULE_AT_INV_LTYPE = prove
 (`!(k:A ring) (w:A->real) n (rho:complex^2^2->num->num->complex)
    (f:(((A->complex)->complex)^2^2)->complex).
        w IN infinite_places k /\
        (!x. ~(x IN group_carrier(general_linear_group(infinite_adele_ring k)))
             ==> f x = Cx(&0)) /\
        (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring k))
             then f(group_inv (general_linear_group(infinite_adele_ring k)) x)
             else Cx(&0)) IN arch_factor_type_submodule_at k w (n,rho)
        ==> f IN complex_function_span
             {f | ?t j. (!j' g. j' IN 1..n /\ g IN arch_row_isometry0 k w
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
                                   (\x. vsum (1..n)
                                          (\i. rho g i j' * t i x))) /\
                        j IN 1..n /\ f = t j}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_factor_type_submodule_at; LET_DEF; LET_END_DEF] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  STRIP_TAC THEN MATCH_MP_TAC GROUP_INVERSE_RTYPE_SPAN_LTYPE THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_IN_GL]);;

(* ------------------------------------------------------------------------- *)
(* The arch-factor type submodule is in the right-translation type           *)
(* span.                                                                     *)
(* ------------------------------------------------------------------------- *)

the_interface := convbiisotypic_saved_interface;;
