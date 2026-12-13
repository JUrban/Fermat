(* ========================================================================= *)
(* Archimedean types and test functions for GL2 over the adeles of a         *)
(* number field: the                                                         *)
(* determinant-one row isometries at an infinite place, their                *)
(* finite-dimensional representations in coordinates, the type submodules    *)
(* of functions on GL2 of the adeles, the families of archimedean types,     *)
(* the archimedean cut submodules, the cusp type spaces and the              *)
(* factorizable test functions.  Definitions only.                           *)
(*                                                                           *)
(* Definitions:                                                              *)
(*   arch_row_isometry0 (complex 2 by 2 matrices, with real entries at a     *)
(*     real place)                                                           *)
(*   arch_rep_at (a representation as a matrix of complex entries rho m i j, *)
(*     1 <= i,j <= n, multiplicative on the row isometries)                  *)
(*   type_submodule_at (the span of the right-equivariant families t 1, ..., *)
(*     t n of functions on GL2 of the adeles, specialised to the inclusion   *)
(*     arch_gl_incl_at of the row isometries at an infinite place)           *)
(*   arch_type_family                                                        *)
(*   arch_type_of_char                                                       *)
(*   arch_cut_submodule                                                      *)
(*   arch_dual_cut_submodule                                                 *)
(*   is_fin_test_factor (locally constant, vanishing off a compact set of    *)
(*     GL2 of the finite adeles)                                             *)
(*   is_factorizable_test_fn (the factors at the infinite and finite         *)
(*     components of the entries; zero off GL2 of the adeles)                *)
(*   arch_bi_finite_test_fn                                                  *)
(*                                                                           *)
(* Vocabulary of the statements: arch_rep_dual (the dual representation in   *)
(* coordinates, by the adjugate, which is the inverse in determinant one),   *)
(* arch_type_trivial (the trivial type at every infinite place),             *)
(* arch_type_weights (the weight characters of a finite set of weights at    *)
(* the real places, trivial at the complex places), cusp_type_space (the     *)
(* isotypic cusp forms of a cut type), arch_type_sigma_stable (stability of  *)
(* a type family under the Galois group, stated place by place: each type    *)
(* at w occurs at the place                                                  *)
(* w o sigma, through cnj when the chosen embeddings differ) and             *)
(* is_factorizable_test_fn_of_type (both test-function conditions).          *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/cuspspectral.ml";;

let arch_row_isometry0 = new_definition
 `arch_row_isometry0 (k:A ring) (w:A->real) =
        {m:complex^2^2 | (w IN real_infinite_places k ==> !i j. real(m$i$j)) /\
                         complex_row_isometry m /\
                         ring_matrix_det complex_ring m = Cx(&1)}`;;

let arch_rep_dual = new_definition
 `arch_rep_dual (n:num,rho:complex^2^2->num->num->complex) =
        n,(\(m:complex^2^2) (i:num) (j:num).
              rho (ring_mat2 (m$2$2) (--(m$1$2)) (--(m$2$1)) (m$1$1)) j i)`;;

let type_submodule_at = new_definition
 `type_submodule_at (k:A ring) (w:A->real)
                    (n:num,rho:complex^2^2->num->num->complex) =
        complex_function_span
         {f | ?t c.
                (!j g. j IN 1..n /\
                       ~(g IN group_carrier(general_linear_group(adele_ring k)))
                       ==> t j g = Cx(&0)) /\
                (!j m x. j IN 1..n /\ m IN arch_row_isometry0 k w /\
                         x IN group_carrier(general_linear_group(adele_ring k))
                         ==> t j (ring_matrix_mul (adele_ring k) x
                                    (arch_gl_incl_at k w m)) =
                             vsum (1..n) (\i. rho m i j * t i x)) /\
                f = (\x. vsum (1..n) (\j. c j * t j x))}`;;

let arch_type_of_char = new_definition
 `arch_type_of_char (chi:(A->real)->complex^2^2->complex) =
        (\w:A->real. 1),
        (\(w:A->real) (i:num).
           1,(\(m:complex^2^2) (r:num) (s:num). chi w m))`;;

let arch_type_trivial = new_definition
 `arch_type_trivial (k:A ring) =
        arch_type_of_char (\(w:A->real) (m:complex^2^2). Cx(&1))`;;

let arch_type_weights = new_definition
 `arch_type_weights (k:A ring) (ws:int->bool) =
        (\w:A->real. if w IN real_infinite_places k then CARD ws else 1),
        (\(w:A->real) (i:num).
           1,(\(m:complex^2^2) (r:num) (s:num).
                if w IN real_infinite_places k
                then arch_weight_char_real (EL i (list_of_set ws)) m
                else Cx(&1)))`;;

let arch_cut_submodule = new_definition
 `arch_cut_submodule (k:A ring)
     (card:(A->real)->num,
      rep:(A->real)->num->num#(complex^2^2->num->num->complex)) =
        {f | (!g. ~(g IN group_carrier(general_linear_group(adele_ring k)))
                  ==> f g = Cx(&0)) /\
             !w. w IN infinite_places k
                 ==> f IN complex_function_span
                           (UNIONS (IMAGE (\i. type_submodule_at k w (rep w i))
                                          {i | i < card w}))}`;;

let arch_dual_cut_submodule = new_definition
 `arch_dual_cut_submodule (k:A ring)
     (card:(A->real)->num,
      rep:(A->real)->num->num#(complex^2^2->num->num->complex)) =
        arch_cut_submodule k (card,(\w i. arch_rep_dual (rep w i)))`;;

let is_fin_test_factor = new_definition
 `is_fin_test_factor (k:A ring)
    (ff:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex) <=>
    let top = (general_linear_topology
                (finite_adele_ring (ring_of_integers k))
                (finite_adele_topology (ring_of_integers k))
               :(((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                topology) in
    (!g. g IN topspace top
         ==> ?v. open_in top v /\ g IN v /\ !h. h IN v ==> ff h = ff g) /\
    (?c. compact_in top c /\
         !g. g IN topspace top /\ ~(g IN c) ==> ff g = Cx(&0))`;;

let is_factorizable_test_fn = new_definition
 `is_factorizable_test_fn (k:A ring)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    ?fa ff. is_arch_test_factor k fa /\ is_fin_test_factor k ff /\
            (!g. ~(g IN group_carrier(general_linear_group(adele_ring k)))
                 ==> f g = Cx(&0)) /\
            !g. g IN group_carrier(general_linear_group(adele_ring k))
                ==> f g = fa(lambda i j. FST(g$i$j)) *
                          ff(lambda i j. SND(g$i$j))`;;

let arch_bi_finite_test_fn = new_definition
 `arch_bi_finite_test_fn (k:A ring) tys
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    (\x. if x IN group_carrier(general_linear_group(adele_ring k))
         then f(group_inv (general_linear_group(adele_ring k)) x)
         else Cx(&0)) IN arch_cut_submodule k tys /\
    f IN arch_dual_cut_submodule k tys`;;
