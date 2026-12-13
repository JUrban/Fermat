(* ========================================================================= *)
(* The theorems of FLT/cbd_gps_kernel.ml (the kernel of a test function      *)
(* with central character on GL2 of the adeles of a number field) in the     *)
(* vocabulary of FLT/cbd_defs.ml (Langlands-Tunnell).                        *)
(*                                                                           *)
(* FLT/cbd_gps_kernel.ml does not load FLT/cbd_defs.ml: in                   *)
(* twelve of its statements the kernel with central character, the measure   *)
(* data, the central volume and the convolution are written out, and these   *)
(* theorems have the suffix _EXPLICIT there. Here the names without the      *)
(* suffix are bound to the same statements written with the constants        *)
(*   cbd_kernel k nuz omega xc f x y    the integral over omega of           *)
(*                                      xc z * adelic_kernel k f x (z y)     *)
(*   cbd_measure_data k alpha beta s0 nuz omega                              *)
(*                                      a slab fundamental domain s0, a Haar *)
(*                                      measure nuz of the ideles and a      *)
(*                                      fundamental domain omega of the      *)
(*                                      principal ideles                     *)
(*   cbd_central_volume k nuz omega alpha beta                               *)
(*                                      the measure of the band of omega     *)
(*   cbd_convolution k f1 f2            the convolution on GL2 of the adeles *)
(* These are the texts in which the other files use them:                    *)
(*   GPS_KERNEL_INTEGRABLE, GPS_KERNEL_LINEAR, GPS_KERNEL_VSUM,              *)
(*   GPS_KERNEL_CONTINUOUS, GPS_KERNEL_EQUIVARIANT, GPS_KERNEL_OMEGA,        *)
(*   GPS_VOLUME_UNFOLD (for a continuous function of compact support),       *)
(*   GPS_KERNEL_CONV_OP, GPS_CONVOLUTION_CONTINUOUS_COMPACT,                 *)
(*   GPS_KERNEL_COMPOSE, GPS_KERNEL_FLAT, STF_CONVOLUTION_VSUM.              *)
(* Each is its _EXPLICIT theorem rewritten with the four definitions. The    *)
(* other five statements of that file (GPS_GLOBAL_POINTS_COMPACT_FINITE,     *)
(* GPS_IDELE_BAND_FINITE, GPS_KERNEL_PARTS, GPS_FLAT_CONTINUOUS_COMPACT,     *)
(* GPS_FLAT_FLAT) do not mention the four notions and have one form.         *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is restored  *)
(* at the end; type_invention_error is on for the text.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 12 theorems of this file are kept.  *)

let cbd_gps_kernel_folded_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_kernel.ml";;
type_invention_error := true;;

let cbd_gps_kernel_folded_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The type of the adeles of k:A ring (parsing only; removed at the end).    *)
new_type_abbrev("gpskf_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* The statement in the constants of FLT/cbd_defs.ml from the theorem        *)
(* in which they are written out: both have the same normal form under the   *)
(* four definitions.                                                         *)

let GPSKF_FOLD_TAC (th:thm) : tactic =
  MP_TAC th THEN
  REWRITE_TAC[cbd_kernel; cbd_central_volume; cbd_measure_data;
              cbd_convolution];;

(* ------------------------------------------------------------------------- *)
(* The kernel exists and is linear in the test function.                     *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpskf_ad^2^2->complex) x y.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable (restrict_measure nuz omega)
              (\z. xc z *
                   adelic_kernel k f x
                     (ring_matrix_mul (adele_ring k)
                        (ring_matrix_scalar (adele_ring k) z) y))`,
  GPSKF_FOLD_TAC GPS_KERNEL_INTEGRABLE_EXPLICIT);;

let GPS_KERNEL_VSUM = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (m:num)
    (fj:num->gpskf_ad^2^2->complex) x y.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        (!j. j < m
             ==> continuous_map
                  (general_linear_topology (adele_ring k) (adele_topology k),
                   euclidean) (fj j) /\
                 (?cpt. compact_in
                         (general_linear_topology (adele_ring k)
                            (adele_topology k)) cpt /\
                        !pt. ~(pt IN cpt) ==> fj j pt = Cx(&0))) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_kernel k nuz omega xc
              (\r. vsum {j | j < m} (\j. fj j r)) x y =
            vsum {j | j < m} (\j. cbd_kernel k nuz omega xc (fj j) x y)`,
  GPSKF_FOLD_TAC GPS_KERNEL_VSUM_EXPLICIT);;

(* ------------------------------------------------------------------------- *)
(* The kernel is continuous on the product, invariant under GL2(k) in each   *)
(* variable, has the central character xc in the first and inv xc in the     *)
(* second variable, and does not depend on omega.                            *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_CONTINUOUS = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpskf_ad^2^2->complex).
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (general_linear_topology (adele_ring k) (adele_topology k)),
              euclidean)
             (\p. cbd_kernel k nuz omega xc f (FST p) (SND p))`,
  GPSKF_FOLD_TAC GPS_KERNEL_CONTINUOUS_EXPLICIT);;

let GPS_KERNEL_EQUIVARIANT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpskf_ad^2^2->complex) x y.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> (!q. q IN group_carrier(general_linear_group k)
                 ==> cbd_kernel k nuz omega xc f
                       (ring_matrix_mul (adele_ring k)
                          (ring_matrix_map (adele_map k) q) x) y =
                     cbd_kernel k nuz omega xc f x y /\
                     cbd_kernel k nuz omega xc f x
                       (ring_matrix_mul (adele_ring k)
                          (ring_matrix_map (adele_map k) q) y) =
                     cbd_kernel k nuz omega xc f x y) /\
            (!w. ring_unit (adele_ring k) w
                 ==> cbd_kernel k nuz omega xc f
                       (ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k) w) x) y =
                     xc w * cbd_kernel k nuz omega xc f x y /\
                     cbd_kernel k nuz omega xc f x
                       (ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k) w) y) =
                     inv(xc w) * cbd_kernel k nuz omega xc f x y)`,
  GPSKF_FOLD_TAC GPS_KERNEL_EQUIVARIANT_EXPLICIT);;

let GPS_KERNEL_OMEGA = prove
 (`!(k:A ring) alpha beta s0 nuz omega omega' xc
    (f:gpskf_ad^2^2->complex) x y.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
          nuz omega' /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_kernel k nuz omega xc f x y =
            cbd_kernel k nuz omega' xc f x y`,
  GPSKF_FOLD_TAC GPS_KERNEL_OMEGA_EXPLICIT);;

(* ------------------------------------------------------------------------- *)
(* The kernel represents conv_op on the functions that are invariant under   *)
(* GL2(k) with central character xc; the kernel of a convolution is the      *)
(* composition of the kernels.                                               *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_CONV_OP = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc (f:gpskf_ad^2^2->complex) v x.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                          (adele_topology k)) m)
                s0)
              (\y. cbd_kernel k nuz omega xc f x y * v y) /\
            Cx(cbd_central_volume k nuz omega alpha beta) *
            conv_op k f v x =
            measure_integral
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                          (adele_topology k)) m)
                s0)
              (\y. cbd_kernel k nuz omega xc f x y * v y)`,
  GPSKF_FOLD_TAC GPS_KERNEL_CONV_OP_EXPLICIT);;

let GPS_CONVOLUTION_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) (f1:gpskf_ad^2^2->complex) (f2:gpskf_ad^2^2->complex).
        number_field k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f1 /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f1 pt = Cx(&0)) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f2 /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f2 pt = Cx(&0))
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean) (cbd_convolution k f1 f2) /\
            (?cpt. compact_in
                    (general_linear_topology (adele_ring k)
                       (adele_topology k)) cpt /\
                   !pt. ~(pt IN cpt) ==> cbd_convolution k f1 f2 pt = Cx(&0))`,
  GPSKF_FOLD_TAC GPS_CONVOLUTION_CONTINUOUS_COMPACT_EXPLICIT);;

let GPS_KERNEL_COMPOSE = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc
    (f1:gpskf_ad^2^2->complex) (f2:gpskf_ad^2^2->complex) x y.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f1 /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f1 pt = Cx(&0)) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f2 /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f2 pt = Cx(&0)) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                          (adele_topology k)) m)
                s0)
              (\r. cbd_kernel k nuz omega xc f1 x r *
                   cbd_kernel k nuz omega xc f2 r y) /\
            measure_integral
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                          (adele_topology k)) m)
                s0)
              (\r. cbd_kernel k nuz omega xc f1 x r *
                   cbd_kernel k nuz omega xc f2 r y) =
            Cx(cbd_central_volume k nuz omega alpha beta) *
            cbd_kernel k nuz omega xc (cbd_convolution k f1 f2) x y`,
  GPSKF_FOLD_TAC GPS_KERNEL_COMPOSE_EXPLICIT);;

(* ------------------------------------------------------------------------- *)
(* The kernel of spectrum_flat k md f is the conjugate transpose of the      *)
(* kernel of f, up to the powers of the idele norms of the determinants.     *)
(* ------------------------------------------------------------------------- *)

let GPS_KERNEL_FLAT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:gpskf_ad^2^2->complex) x y.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_kernel k nuz omega xc (spectrum_flat k md f) x y *
            Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow md) =
            cnj(cbd_kernel k nuz omega xc f y x) *
            Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow md)`,
  GPSKF_FOLD_TAC GPS_KERNEL_FLAT_EXPLICIT);;

(* ------------------------------------------------------------------------- *)
(* The convolution is additive over finite sums in each argument.            *)
(* ------------------------------------------------------------------------- *)

let STF_CONVOLUTION_VSUM = prove
 (`!(k:A ring) (m:num) (fj:num->gpskf_ad^2^2->complex) f.
        number_field k /\
        (!j. j < m
             ==> continuous_map
                  (general_linear_topology (adele_ring k) (adele_topology k),
                   euclidean) (fj j) /\
                 (?cpt. compact_in
                         (general_linear_topology (adele_ring k)
                            (adele_topology k)) cpt /\
                        !r. ~(r IN cpt) ==> fj j r = Cx(&0))) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !r. ~(r IN cpt) ==> f r = Cx(&0))
        ==> cbd_convolution k (\r. vsum {j | j < m} (\j. fj j r)) f =
            (\r. vsum {j | j < m} (\j. cbd_convolution k (fj j) f r)) /\
            cbd_convolution k f (\r. vsum {j | j < m} (\j. fj j r)) =
            (\r. vsum {j | j < m} (\j. cbd_convolution k f (fj j) r))`,
  GPSKF_FOLD_TAC STF_CONVOLUTION_VSUM_EXPLICIT);;

remove_type_abbrev "gpskf_ad";;
the_interface := cbd_gps_kernel_folded_saved_interface;;
type_invention_error := cbd_gps_kernel_folded_saved_tie;;
