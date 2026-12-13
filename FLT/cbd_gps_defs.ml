(* ========================================================================= *)
(* Definitions for Langlands-Tunnell (the kernels of test functions on GL2   *)
(* of the adeles of a number field and their decay on Siegel sets; the       *)
(* cuspidal simple trace formula in class form, untwisted and twisted;       *)
(* files FLT/cbd_gps_<topic>.ml and FLT/cbd_stf_<topic>.ml). Five            *)
(* definitions, no theorem.                                                  *)
(*                                                                           *)
(* Notation of this header: G = GL2 of the adeles of k, haar = the Haar      *)
(* measure of G chosen by conv_op (FLT/cuspspectral.ml), n(t) = the          *)
(* unipotent matrix ring_mat2 1 t 0 1 of an adele t, z.y = the product of    *)
(* the scalar matrix of an idele z with y, R(f) = conv_op k f. The           *)
(* vocabulary of the trace formula is that of FLT/cbd_defs.ml: the           *)
(* kernel with central character cbd_kernel k nuz omega xc f x y (the        *)
(* integral over a fundamental domain omega of the ideles modulo the         *)
(* principal ideles of xc z * adelic_kernel k f x (z.y)), the volume         *)
(* cbd_central_volume k nuz omega alpha beta of the central slab, the        *)
(* measure data cbd_measure_data k alpha beta s0 nuz omega.                  *)
(*                                                                           *)
(*   cbd_box_average k f x    the function g |-> the average over the        *)
(*                            adelic box (for the normalized box measure of  *)
(*                            cbd_kills_constant_terms and of the class      *)
(*                            spaces) of t |-> f(x^-1 * n(t)^-1 * g): the    *)
(*                            box average of FLT/cuspunfold.ml.              *)
(*   cbd_kernel_const k nuz omega xc f x y   the constant term in the FIRST  *)
(*                            variable of the kernel with central character: *)
(*                            the integral over omega of xc z times the sum  *)
(*                            over the rational points q of the box average  *)
(*                            at q * (z.y). It is the average over the box   *)
(*                            of t |-> cbd_kernel k nuz omega xc f (n(t) *   *)
(*                            x) y. The difference cbd_kernel - cbd_kernel_  *)
(*                            const decays rapidly on Siegel sets for every  *)
(*                            test function; cbd_kernel_const vanishes for   *)
(*                            an annihilated one and integrates to 0 against *)
(*                            a cuspidal function.                           *)
(*   cbd_cont_members k s0 xc   the continuous automorphic functions with    *)
(*                            central character xc that are square           *)
(*                            integrable on the slab domain s0               *)
(*                            (cont_member_submodule of                      *)
(*                            FLT/spectralcarrier.ml) and vanish off G.      *)
(*                            With the pairing of L2 of the weighted measure *)
(*                            weighted_measure k s0 md this is a DEFINITE    *)
(*                            inner product space (an ips_space of           *)
(*                            FLT/cfunspectral.ml), not complete; all        *)
(*                            eigenvectors and all class spaces lie in it.   *)
(*   cbd_weighted_kernel k nuz omega alpha beta xc md f   the kernel of R(f) *)
(*                            on L2 of the weighted measure, as a function   *)
(*                            of the pair: at (x,y) it is cbd_kernel k nuz   *)
(*                            omega xc f x y divided by the central volume   *)
(*                            and multiplied by idele_norm(det y) rpow md    *)
(*                            (the inverse of the weight), and 0 when x is   *)
(*                            not in G. For a continuous automorphic u with  *)
(*                            central character xc,                          *)
(*                            integral_operator (weighted_measure k s0 md)   *)
(*                            (cbd_weighted_kernel ..) u = conv_op k f u.    *)
(*   cbd_hecke_op k pr reps v   the Hecke operator of a system reps of       *)
(*                            representatives indexed by 0..N(pr): the       *)
(*                            function x |-> the sum of v(x * reps i), 0 off *)
(*                            G (the coset sum of isotypic_cusp_form_at,     *)
(*                            FLT/cuspspectral.ml).                          *)
(*                                                                           *)
(* Explicit constants only: no overloads, no infix or priority changes. The  *)
(* file pins the numeral priorities after its needs line and restores the    *)
(* interface at its end.                                                     *)
(* ========================================================================= *)

let cbd_gps_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := cbd_gps_defs_saved_tie;;

let cbd_gps_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The box average and the constant term of the kernel.                      *)
(* ------------------------------------------------------------------------- *)

let cbd_box_average = new_definition
 `cbd_box_average (k:A ring)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    \y. measure_integral
          (measure_scale
            (inv(measure_value
                  (@m. haar_measure (ring_additive_group(adele_ring k))
                         (adele_topology k) m)
                  (adelic_box k
                    (@w. free_basis (integer_ring,ring_of_integers k)
                           (ring_of_int k)
                           (extension_degree
                             (subfield_generated k {},k) I) w))))
            (restrict_measure
              (@m. haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology k) m)
              (adelic_box k
                (@w. free_basis (integer_ring,ring_of_integers k)
                       (ring_of_int k)
                       (extension_degree
                         (subfield_generated k {},k) I) w))))
          (\t. f(ring_matrix_mul (adele_ring k)
                   (group_inv (general_linear_group(adele_ring k)) x)
                   (ring_matrix_mul (adele_ring k)
                      (group_inv (general_linear_group(adele_ring k))
                         (ring_mat2 (ring_1(adele_ring k)) t
                            (ring_0(adele_ring k)) (ring_1(adele_ring k))))
                      y)))`;;

let cbd_kernel_const = new_definition
 `cbd_kernel_const (k:A ring)
     (nuz:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
     omega xc f x y =
    measure_integral (restrict_measure nuz omega)
      (\z. xc z *
           adelic_kernel k (cbd_box_average k f x)
             (group_id(general_linear_group(adele_ring k)))
             (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k) z) y))`;;

(* ------------------------------------------------------------------------- *)
(* The continuous members that vanish off the group.                         *)
(* ------------------------------------------------------------------------- *)

let cbd_cont_members = new_definition
 `cbd_cont_members (k:A ring)
     (s0:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     xc =
    {v | v IN cont_member_submodule k s0 xc /\
         !x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
             ==> v x = Cx(&0)}`;;

(* ------------------------------------------------------------------------- *)
(* The kernel of R(f) on L2 of the weighted measure.                         *)
(* ------------------------------------------------------------------------- *)

let cbd_weighted_kernel = new_definition
 `cbd_weighted_kernel (k:A ring)
     (nuz:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
     omega (alpha:real) (beta:real) xc (md:real) f =
    \p. if FST p IN group_carrier(general_linear_group(adele_ring k))
        then Cx(inv(cbd_central_volume k nuz omega alpha beta)) *
             cbd_kernel k nuz omega xc f (FST p) (SND p) *
             Cx(idele_norm k (ring_matrix_det (adele_ring k) (SND p))
                rpow md)
        else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator of a system of representatives.                        *)
(* ------------------------------------------------------------------------- *)

let cbd_hecke_op = new_definition
 `cbd_hecke_op (k:A ring) (pr:A->bool)
     (reps:num->(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
     (v:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
    \x. if x IN group_carrier(general_linear_group(adele_ring k))
        then vsum (0..ideal_norm (ring_of_integers k) pr)
               (\i. v(ring_matrix_mul (adele_ring k) x (reps i)))
        else Cx(&0)`;;

the_interface := cbd_gps_defs_saved_interface;;
