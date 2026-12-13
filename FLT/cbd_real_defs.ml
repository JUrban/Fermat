(* ========================================================================= *)
(* Matching at the place C over R for GL2: the definitions                   *)
(* (Langlands-Tunnell).                                                      *)
(*                                                                           *)
(* The files FLT/cbd_real_*.ml prove that there is a linear map b from       *)
(* the smooth compactly supported bi-U(2)-invariant functions on GL2(C) to   *)
(* the sums b0 + b1 of smooth compactly supported functions of SO(2)-bi-     *)
(* weights 0 and 1 on GL2(R), supported on det > 0, such that for every pair *)
(* of Haar measures muR, muC and kap = cbd_real_kappa muR muC                *)
(*  (M) ph and kap * (b0 ph + b1 ph) are matching (are_matching_on for       *)
(*      real_ring, complex_ring, Cx, cnj, 2): CR_MATCHING_LOCAL              *)
(*      (cbd_real_matching.ml);                                              *)
(*  (H) kap * b_m is multiplicative for the convolutions of muC and muR, and *)
(*      the products of functions of different weights vanish:               *)
(*      CR_BC_CONVOLUTION, CR_BC_CONVOLUTION_CROSS (cbd_real_conv.ml);       *)
(*  (C) b_m intertwines local_casimir_hol and local_casimir_real:            *)
(*      CR_BC_CASIMIR (cbd_real_abel.ml);                                    *)
(* and the form of this on GL2 of the infinite adeles of the rationals and   *)
(* of an imaginary quadratic field (are_matching_arch): CR_ARCH_BASE_CHANGE  *)
(* (cbd_real_adelic.ml). The maps b_m are characterized by CR_BC_CLASS and   *)
(* CR_BC_UNIQUE (cbd_real_abel.ml); the wave operators are in cbd_real_wave  *)
(* .ml. This file has the nine constants the statements are written in:      *)
(*   cbd_real_u2_bi_invariant  invariance under U(2) on both sides;          *)
(*   cbd_real_gl2r_conv, cbd_real_gl2c_conv  convolution for a measure;      *)
(*   cbd_real_box_r, cbd_real_box_c  the boxes that normalize Haar measures; *)
(*   cbd_real_kappa            the constant kap of two Haar measures;        *)
(*   cbd_real_bc               b_m ph (m = 0, 1), by its characterization:   *)
(*                             the function of bi-weight m on det > 0 whose  *)
(*                             split transform is half the twisted split     *)
(*                             transform of ph on the positive quadrant;     *)
(*   cbd_real_wave             the wave operator W_c on GL2(C), by its       *)
(*                             twisted split transform;                      *)
(*   cbd_real_arch_bc          kap * b_m read on GL2 of the infinite adeles  *)
(*                             of a field with one real place and of a field *)
(*                             with one complex place.                       *)
(* Conventions: a function of so2_bi_weight m                                *)
(* acts by right convolution on the vectors of right weight -m; the          *)
(* transforms and their normalizations are those of archgl2.ml; the          *)
(* statements about transforms are for su2_bi_invariant functions (the       *)
(* twisted transforms contain the mean over the central circle), those about *)
(* orbital integrals and convolution for cbd_real_u2_bi_invariant ones.      *)
(*                                                                           *)
(* Loading: the three needs lines below are the COMMON block of the files on *)
(* the place C over R; each of these files needs this file first and then    *)
(* its own further files. THE ORDER MATTERS:                                 *)
(* archpwone.ml comes LAST. Its chain loads the Fourier library              *)
(* (Autoformalization/fourier_transform.ml), which defines the constant eta, *)
(* and lattice_twisted_count.ml (under twistedorbital.ml, so under the other *)
(* two files) uses eta as a variable in its proofs: it must be loaded before *)
(* that constant exists. The loads run with type_invention_error off; the    *)
(* value on entry is put back before the definitions, which load with the    *)
(* flag on.                                                                  *)
(* ========================================================================= *)

let cbd_real_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archsplitmatch.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
needs "FLT/archrealise.ml";;
needs "FLT/archcasimirmatch.ml";;
type_invention_error := cbd_real_defs_saved_tie;;

let cbd_real_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Invariance of a function on the complex 2 x 2 matrices under U(2) on both *)
(* sides (complex_row_isometry is U(2); su2_bi_invariant of archgl2.ml is    *)
(* the same for SU(2)).                                                      *)
let cbd_real_u2_bi_invariant = new_definition
 `cbd_real_u2_bi_invariant (f:complex^2^2->complex) <=>
    !(k1:complex^2^2) (k2:complex^2^2) (x:complex^2^2).
      complex_row_isometry k1 /\ complex_row_isometry k2
      ==> f(ring_matrix_mul complex_ring
              (ring_matrix_mul complex_ring k1 x) k2) = f x`;;

(* Convolution on GL2(R) for a measure mu: (f * g)(z) = INT f(y) g(y^-1 z)   *)
(* d mu(y), so that right convolution operators compose in the same order.   *)
let cbd_real_gl2r_conv = new_definition
 `cbd_real_gl2r_conv (mu:(real^2^2)measure_space)
     (f:real^2^2->complex) (g:real^2^2->complex) =
    \z:real^2^2. measure_integral mu
                   (\y:real^2^2. f y * g(matrix_inv y ** z))`;;

(* The same on GL2(C).                                                       *)
let cbd_real_gl2c_conv = new_definition
 `cbd_real_gl2c_conv (mu:(complex^2^2)measure_space)
     (f:complex^2^2->complex) (g:complex^2^2->complex) =
    \z:complex^2^2.
       measure_integral mu
         (\y:complex^2^2.
            f y * g(ring_matrix_mul complex_ring
                      (ring_matrix_inv complex_ring y) z))`;;

(* The box of GL2(R) in Iwasawa coordinates that normalizes a Haar measure   *)
(* (the set of GL2_REAL_ORBITAL_INTEGRAL_SPLIT_HALF, archorbsplit.ml).       *)
let cbd_real_box_r = new_definition
 `cbd_real_box_r =
    {g:real^2^2 | ?b1 b2 x k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             x IN real_interval[&0,&1] /\
             k IN {ring_mat2 a b (--b) a | a pow 2 + b pow 2 = &1} /\
             g = ring_mat2 b1 (b1 * x) (&0) b2 ** k}`;;

(* The box of GL2(C): diag(b1,b2) [[1,v],[0,1]] k with b1, b2 in [1,e], v in *)
(* the unit square and k in U(2).                                            *)
let cbd_real_box_c = new_definition
 `cbd_real_box_c =
    {g:complex^2^2 | ?b1 b2 v k.
             b1 IN real_interval[&1,exp(&1)] /\
             b2 IN real_interval[&1,exp(&1)] /\
             Re v IN real_interval[&0,&1] /\
             Im v IN real_interval[&0,&1] /\
             complex_row_isometry k /\
             g = ring_matrix_mul complex_ring
                   (ring_mat2 (Cx b1) (Cx b1 * v) (Cx(&0)) (Cx b2)) k}`;;

(* The constant kap of a pair of Haar measures of GL2(R) and GL2(C): the     *)
(* matching function of ph is kap * (b0 ph + b1 ph), and kap * b is          *)
(* multiplicative.                                                           *)
let cbd_real_kappa = new_definition
 `cbd_real_kappa (muR:(real^2^2)measure_space)
                   (muC:(complex^2^2)measure_space) =
    measure_value muC cbd_real_box_c /
    (&2 * measure_value muR cbd_real_box_r)`;;

(* The base change b_m ph of a test function ph on GL2(C) in weight m (m =   *)
(* 0, 1): the smooth compactly supported function of bi-weight m on det > 0  *)
(* whose split transform is half the twisted split transform of ph on the    *)
(* positive quadrant (unique by CR_SPLIT_TRANSFORM_INJECTIVE).               *)
let cbd_real_bc = new_definition
 `cbd_real_bc (m:num) (ph:complex^2^2->complex) =
    @f:real^2^2->complex.
       smooth_compact_gl2r f /\ so2_bi_weight m f /\
       (!x:real^2^2. det x <= &0 ==> f x = Cx(&0)) /\
       (!a1 a2:real.
          &0 < a1 /\ &0 < a2
          ==> split_transform f a1 a2 =
              twisted_split_transform ph a1 a2 / Cx(&2))`;;

(* The wave operator W_c on bi-U(2)-invariant test functions on GL2(C): the  *)
(* twisted split transform of W_c ph is the sum of the two translates of     *)
(* that of ph (unique by CR_TWISTED_SPLIT_INJECTIVE).                        *)
let cbd_real_wave = new_definition
 `cbd_real_wave (c:real) (ph:complex^2^2->complex) =
    @ps:complex^2^2->complex.
       smooth_compact_gl2c ps /\ cbd_real_u2_bi_invariant ps /\
       (!a1 a2:real.
          &0 < a1 /\ &0 < a2
          ==> twisted_split_transform ps a1 a2 =
              twisted_split_transform ph (a1 * exp c) (a2 * exp(--c)) +
              twisted_split_transform ph (a1 * exp(--c)) (a2 * exp c))`;;

(* The same map on GL2 of the infinite adeles, for a field k whose only      *)
(* infinite place v is real and a field l whose only infinite place w is     *)
(* complex: a test factor phia of l is read on GL2(C) through                *)
(* arch_inf_gl_incl_at l w (and cut off at the singular matrices), b_m is    *)
(* applied, and the result is read on GL2 of the infinite adeles of k, times *)
(* a constant kap.                                                           *)
let cbd_real_arch_bc = new_definition
 `cbd_real_arch_bc (k:A ring) (l:B ring) (v:A->real) (w:B->real)
     (kap:real) (m:num)
     (phia:((B->complex)->complex)^2^2->complex) =
    \x:((A->complex)->complex)^2^2.
       if x IN group_carrier(general_linear_group(infinite_adele_ring k))
       then Cx kap *
            cbd_real_bc m
              (\c:complex^2^2.
                  if ring_matrix_det complex_ring c = Cx(&0) then Cx(&0)
                  else phia(arch_inf_gl_incl_at l w c))
              ((lambda i j. Re((x$i$j) (infinite_place_embedding k v)))
               :real^2^2)
       else Cx(&0)`;;

the_interface := cbd_real_defs_saved_interface;;
