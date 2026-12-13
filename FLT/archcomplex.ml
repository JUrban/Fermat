(* ========================================================================= *)
(* Complex places for GL2 over the adeles of a number field: the             *)
(* inclusion of GL2 of the complex numbers at a complex infinite place,      *)
(* the lift of 2x2 complex matrices, smooth functions along it, the six      *)
(* real one-parameter flows of GL2 of the complex numbers and their          *)
(* derivatives, the operators del and del-bar, the Casimir element of the    *)
(* compact subgroup, the circle subgroup and the circle weights, with        *)
(* their basic properties.                                                   *)
(*                                                                           *)
(* Definitions:                                                              *)
(*   arch_complex_gl_at (on all complex 2x2 matrices; a group homomorphism   *)
(*     on the invertible ones)                                               *)
(*   arch_complex_lift_at                                                    *)
(*   is_arch_smooth_at_complex (smoothness in the 8 real coordinates of the  *)
(*     entries)                                                              *)
(*   arch_dir and arch_dir_complex (enumerated types with the constructors   *)
(*     ArchDir_H, ArchDir_E, ArchDir_Fm and ArchDirComplex_H,                *)
(*     ArchDirComplex_E, ArchDirComplex_Fm, ArchDirComplex_iH,               *)
(*     ArchDirComplex_iE, ArchDirComplex_iFm)                                *)
(*   arch_dir_to_complex                                                     *)
(*   arch_dir_to_complex_i                                                   *)
(*   split_torus_gl2_complex                                                 *)
(*   arch_flow_matrix_complex                                                *)
(*   arch_flow_at_complex                                                    *)
(*   arch_deriv_at_complex                                                   *)
(*   arch_del_at                                                             *)
(*   arch_del_bar_at                                                         *)
(*   arch_k_casimir_at_complex                                               *)
(*   circle_gl2 (on a complex number z, the matrix diag(z, inv z),           *)
(*     invertible for z nonzero)                                             *)
(*   arch_circle_at                                                          *)
(*   has_circle_weight_at (the power z ^ m written by cases on the sign of   *)
(*     the integer m)                                                        *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   ARCH_COMPLEX_LIFT_AT_OF_DET_NE_ZERO                                     *)
(*   IS_OPEN_SET_OF_DET_NE_ZERO_COMPLEX (in the 8 real coordinates)          *)
(*   IS_ARCH_SMOOTH_AT_COMPLEX_CONST                                         *)
(*   SPLIT_TORUS_GL2_COMPLEX_ZERO                                            *)
(*   SPLIT_TORUS_GL2_COMPLEX_ADD                                             *)
(*   ARCH_FLOW_MATRIX_COMPLEX_ZERO                                           *)
(*   ARCH_FLOW_MATRIX_COMPLEX_ADD                                            *)
(*   ARCH_FLOW_AT_COMPLEX_ZERO                                               *)
(*   ARCH_FLOW_AT_COMPLEX_ADD (w a complex place: then arch_gl_incl_at is    *)
(*     multiplicative)                                                       *)
(*   ARCH_DERIV_AT_COMPLEX_CONST                                             *)
(*   ARCH_DEL_AT_CONST                                                       *)
(*   ARCH_DEL_BAR_AT_CONST                                                   *)
(*   ARCH_CASIMIR_COMPLEX_CONST (on arch_casimir_complex of                  *)
(*     FLT/archadelic.ml)                                                    *)
(*   ARCH_CASIMIR_BAR_COMPLEX_CONST (on arch_casimir_bar_complex)            *)
(*   HAS_CIRCLE_WEIGHT_AT_ZERO                                               *)
(*                                                                           *)
(* Conventions: the place w is a parameter and the definitions are total     *)
(* (a complex place enters through the chosen embedding used by              *)
(* arch_gl_incl_at); GL2 of the complex numbers is represented by its 2x2    *)
(* matrices, and a function on GL2 of the adeles by a function on the 2x2    *)
(* adele matrices; a derivative at 0 is zero where the function is not       *)
(* differentiable.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 15 theorems of this file are kept.   *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/cinfinity.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/archadelic.ml";;

let arch_complex_gl_at = new_definition
 `arch_complex_gl_at (k:A ring) (w:A->real) (c:complex^2^2) =
        arch_gl_incl_at k w c`;;

let arch_complex_lift_at = new_definition
 `arch_complex_lift_at (k:A ring) (w:A->real) (e:complex^2^2) =
        if ~(ring_matrix_det complex_ring e = Cx(&0))
        then arch_complex_gl_at k w e
        else (ring_matrix_1 (adele_ring k)
              :(((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;;

let IS_OPEN_SET_OF_DET_NE_ZERO_COMPLEX = prove
 (`open {x:real^8 | ~(ring_matrix_det complex_ring
                       (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                  (complex(x$5,x$6)) (complex(x$7,x$8))
                        :complex^2^2) = Cx(&0))}`,
  let cc = prove
   (`!i j (a:real^8). (\x:real^8. complex(x$i,x$j)) continuous (at a)`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
    SIMP_TAC[linear; COMPLEX_EQ; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE; IM;
             VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]) in
  SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV; ring_sub;
           GSYM complex_sub] THEN
  MP_TAC(ISPECL
   [`\x:real^8. complex(x$1,x$2) * complex(x$7,x$8) -
                complex(x$3,x$4) * complex(x$5,x$6)`;
    `(:complex) DIFF {Cx(&0)}`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  SIMP_TAC[IN_DIFF; IN_UNIV; IN_SING; OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN
  DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_SUB THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_COMPLEX_MUL THEN REWRITE_TAC[cc]);;

let is_arch_smooth_at_complex = new_definition
 `is_arch_smooth_at_complex (k:A ring) (w:A->real)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    !g. g IN group_carrier(general_linear_group(adele_ring k))
        ==> let c = \x:real^8. (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                          (complex(x$5,x$6))
                                          (complex(x$7,x$8)):complex^2^2) in
            smooth_on {x:real^8 | ~(ring_matrix_det complex_ring (c x) =
                                    Cx(&0))}
                      (\x:real^8. f(ring_matrix_mul (adele_ring k) g
                                      (arch_complex_lift_at k w (c x))))`;;

let arch_dir_complex_INDUCT,arch_dir_complex_RECURSION = define_type
 "arch_dir_complex =
    ArchDirComplex_H | ArchDirComplex_E | ArchDirComplex_Fm |
    ArchDirComplex_iH | ArchDirComplex_iE | ArchDirComplex_iFm";;

let split_torus_gl2_complex = new_definition
 `split_torus_gl2_complex (z:complex) =
        (ring_mat2 (cexp z) (Cx(&0)) (Cx(&0)) (cexp(--z)):complex^2^2)`;;

let SPLIT_TORUS_GL2_COMPLEX_ZERO = prove
 (`split_torus_gl2_complex (Cx(&0)) = ring_matrix_1 complex_ring`,
  REWRITE_TAC[split_torus_gl2_complex; RING_MATRIX_1_MAT2;
              COMPLEX_RING_CLAUSES; COMPLEX_NEG_0; CEXP_0]);;

let arch_flow_matrix_complex = define
 `(!t:real. arch_flow_matrix_complex ArchDirComplex_H t =
            split_torus_gl2_complex (Cx t)) /\
  (!t:real. arch_flow_matrix_complex ArchDirComplex_E t =
            (ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)):complex^2^2)) /\
  (!t:real. arch_flow_matrix_complex ArchDirComplex_Fm t =
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1)):complex^2^2)) /\
  (!t:real. arch_flow_matrix_complex ArchDirComplex_iH t =
            split_torus_gl2_complex (Cx t * ii)) /\
  (!t:real. arch_flow_matrix_complex ArchDirComplex_iE t =
            (ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1)):complex^2^2)) /\
  (!t:real. arch_flow_matrix_complex ArchDirComplex_iFm t =
            (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1)):complex^2^2))`;;

let ARCH_FLOW_MATRIX_COMPLEX_ZERO = prove
 (`!d. arch_flow_matrix_complex d (&0) = ring_matrix_1 complex_ring`,
  MATCH_MP_TAC arch_dir_complex_INDUCT THEN
  REWRITE_TAC[arch_flow_matrix_complex; COMPLEX_MUL_LZERO;
              SPLIT_TORUS_GL2_COMPLEX_ZERO] THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2; COMPLEX_RING_CLAUSES]);;

let arch_flow_at_complex = new_definition
 `arch_flow_at_complex (k:A ring) (w:A->real) (d:arch_dir_complex) (t:real) =
        arch_complex_gl_at k w (arch_flow_matrix_complex d t)`;;

let ARCH_FLOW_AT_COMPLEX_ZERO = prove
 (`!(k:A ring) (w:A->real) (d:arch_dir_complex).
        arch_flow_at_complex k w d (&0) = ring_matrix_1 (adele_ring k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_flow_at_complex; ARCH_FLOW_MATRIX_COMPLEX_ZERO;
              arch_complex_gl_at; arch_gl_incl_at] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_1_COMPONENT; adele_ring;
           PROD_RING; INFINITE_ADELE_RING; COMPLEX_RING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX; COND_ID]);;
