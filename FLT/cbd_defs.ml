(* ========================================================================= *)
(* Langlands-Tunnell at 3, the two cyclic descents K6 -> K -> Q for GL2: the *)
(* vocabulary of the cuspidal simple trace formula route. Definitions, and   *)
(* one theorem.                                                              *)
(*                                                                           *)
(* Notation of this header: G = GL2 of the adeles of a number field k, R(f)  *)
(* = conv_op k f (FLT/cuspspectral.ml, for the Haar measure of G chosen      *)
(* there). GL2 of the adeles and GL2 of the infinite adeles are proper       *)
(* subsets of their HOL types: the functions defined here are 0 outside      *)
(* them, and identities of functions are stated at their points. A TABLE     *)
(* over k is a triple ((N,a,b),chi,ch): a Hecke eigensystem of the tree      *)
(* (FLT/eigensystem.ml; N is not used), a character chi w of the row         *)
(* isometries of determinant 1 at each infinite place w (the K-type), and    *)
(* a functional ch on the archimedean algebra.                               *)
(*                                                                           *)
(* 1. Functions on G and at infinity                                         *)
(* cbd_convolution k f1 f2   the convolution INT f1(y) f2(y^-1 x) dy on G;   *)
(*                           R(f1 * f2) = R(f1) o R(f2).                     *)
(* cbd_weight_type k wt      the K-type of weight wt at the real places,     *)
(*                           trivial at the complex ones.                    *)
(* cbd_ktypes k              the K-types of the weights 0 and -1.            *)
(* cbd_arch_algebra k chis   the archimedean algebra: finite sums of         *)
(*                           archimedean test factors that are bi-finite of  *)
(*                           one of the types of chis (for cbd_ktypes k:     *)
(*                           bi-invariant under the isometries of            *)
(*                           determinant 1 at complex places, of bi-weight   *)
(*                           0 or -1 at real places).                        *)
(* cbd_arch_conv k fa f      the action of an archimedean factor on a        *)
(*                           function on G (for arch_haar_gl2 k).            *)
(* cbd_arch_convolution k fa1 fa2   the convolution of archimedean factors.  *)
(* cbd_arch_pure_tensor k f  the product over the infinite places w of f w   *)
(*                           at the complex matrix of the components of the  *)
(*                           argument at the embedding of w.                 *)
(* cbd_arch_tensors k        finite sums of pure tensors whose components    *)
(*                           are smooth with compact support on GL2(C) and   *)
(*                           invariant under U(2) on both sides.             *)
(* cbd_arch_accepted k       THE FACTORS THAT THE COMPANION ACCEPTS: the     *)
(*                           elements of cbd_arch_algebra k (cbd_ktypes k)   *)
(*                           that are bi-invariant under the full maximal    *)
(*                           compact groups (arch_bi_invariant) and, when k  *)
(*                           has more than one infinite place, lie in        *)
(*                           cbd_arch_tensors k.                             *)
(*                                                                           *)
(* 2. Levels and test functions                                              *)
(* cbd_level k s U           U is an open subgroup of the integral finite    *)
(*                           part of G, the product of local groups at the   *)
(*                           primes of the finite set s and of the integral  *)
(*                           groups at the other primes.                     *)
(* cbd_iwahori k p           the Iwahori subgroup of GL2 of the completion.  *)
(* cbd_iwahori_at k p U      the component of U at p is the Iwahori group,   *)
(*                           and U contains its embedding.                   *)
(* cbd_pure_test_fn k chis U s f   f is continuous with compact support,     *)
(*                           bi-invariant under U, with a unit factorization *)
(*                           over s whose archimedean factor is in the       *)
(*                           algebra; cbd_test_fn: finite sums of these.     *)
(* cbd_pure_test_fn_above (k,l) h chis U s ph, cbd_test_fn_above   the same  *)
(*                           over an extension l, with semi-local            *)
(*                           factorizations over the primes s of k.          *)
(* cbd_primes_above (k,l) h s   the primes of l above the primes of s.       *)
(* cbd_matching (k,l) h sg chisk chisl Uk Ul s ph f   ph and f are finite    *)
(*                           sums of pure tensors that match termwise        *)
(*                           (are_matching_at).                              *)
(* cbd_regular_iwahori k u n   the indicator of the Iwahori double coset of  *)
(*                           diag(pi^n,1).                                   *)
(* cbd_iwahori_s k u v, cbd_iwahori_om k u v, cbd_iwahori_u k u v   the      *)
(*                           operators of the Iwahori algebra at the prime u *)
(*                           on functions on GL2 of the adeles:              *)
(*                           the integral of the right                       *)
(*                           translates of v at u against the indicator of   *)
(*                           the Iwahori double coset of the Weyl element    *)
(*                           (s), of the element that normalizes the Iwahori *)
(*                           group (om), divided by the volume of the        *)
(*                           Iwahori group; u is s after om. Their values    *)
(*                           are 0 off GL2 of the adeles.                    *)
(* cbd_regular_at k u n f    on the support of f the trace is not 0 at u     *)
(*                           and has valuation 0 there, the determinant has  *)
(*                           valuation n.                                    *)
(* cbd_regular_above (k,l) h u w0 n ph   on the support of ph the component  *)
(*                           at w0 lies in the Iwahori double coset of       *)
(*                           diag(pi^n,1) and the components at the other    *)
(*                           primes above u in the Iwahori groups.           *)
(* cbd_support_off k su c f  outside the primes of su the support of f lies  *)
(*                           in the compact set c.                           *)
(* cbd_level_unit k U fa     the indicator of the level U times the          *)
(*                           archimedean factor fa.                          *)
(* cbd_local_convolution k p   convolution of local test functions for the   *)
(*                           measure of matching (local_haar k p).           *)
(*                                                                           *)
(* 3. Tables and class spaces                                                *)
(* cbd_class_space k d xi U s chis tb   the forms of the class of the table  *)
(*                           tb = ((N,a,b),chi,ch): isotypic cusp forms      *)
(*                           (FLT/cuspspectral.ml) on the domain d, with     *)
(*                           central character xi, of level U, with Hecke    *)
(*                           eigenvalues (a,b) outside s, of K-type chi, on  *)
(*                           which every fa of the archimedean algebra acts  *)
(*                           by ch fa.                                       *)
(* cbd_classes k d xi U s chis   the set of the nonzero class spaces of      *)
(*                           tables with K-type in chis.                     *)
(* cbd_classes_over (k,l) h sg d xi U s chisk chisl tbl   those of the       *)
(*                           tables with base change tbl outside the primes  *)
(*                           above s (cbd_table_lift).                       *)
(* cbd_class_simple k chis U s W   W has no proper nonzero subspace stable   *)
(*                           under the test functions of the level.          *)
(* cbd_sigma_stable l sg W   W is stable under v |-> v o sg (the function    *)
(*                           cut off outside G).                             *)
(* cbd_cuspidal k xi chis tb   some level has a nonzero class space of tb    *)
(*                           on every slab fundamental domain.               *)
(* cbd_table_casimir k chis tb lam   ch(left Casimir operator of fa at any   *)
(*                           infinite place, cut off outside GL2) = lam *    *)
(*                           ch fa for the elements fa of the algebra.       *)
(* cbd_table_invariant l sg chis tb   a and b are invariant under sg         *)
(*                           outside a finite set, and ch under sg (fa o sg  *)
(*                           cut off outside GL2).                           *)
(* cbd_table_spherical k chis tb   some factor that the companion accepts    *)
(*                           (cbd_arch_accepted k) has ch not 0. (chis is    *)
(*                           not used.)                                      *)
(* cbd_table_simple k xi chis tb   all class spaces of tb are simple.        *)
(* cbd_xi_positive k xi      xi is real and positive on the ideles with      *)
(*                           finite part 1.                                  *)
(* cbd_norm_characters (k,l) h xil   the Hecke characters xi of k with       *)
(*                           xi o norm = xil, each once: as functions that   *)
(*                           are 0 off the ideles.                           *)
(*                                                                           *)
(* 4. The partner at infinity and the relation of tables                     *)
(* cbd_split_arch_point, cbd_split_arch_bc (k,l) h sg iota a phia   where    *)
(*                           the infinite places split (k without real       *)
(*                           places, iota an embedding of l into the         *)
(*                           infinite adeles of k over k): a times the       *)
(*                           integral of phia over the fibres of the product *)
(*                           map (the function of the main statement of      *)
(*                           FLT/archsplitk3.ml).                            *)
(* cbd_split_arch_scale (k,l) h sg iota   the constant a, chosen with the    *)
(*                           properties of the statement LS_K3_SCALE.        *)
(* cbd_split_arch_partner (k,l) h sg pa   THE partner of pa in that case     *)
(*                           (iota chosen).                                  *)
(* cbd_real_arch_scale (k,l) h sg v w   the constant kap of the theorem      *)
(*                           CR_ARCH_BASE_CHANGE (FLT/cbd_real_adelic.ml),   *)
(*                           chosen with its whole conclusion.               *)
(* cbd_real_arch_partner (k,l) h sg pa   THE partner of pa at a real place   *)
(*                           under a complex place: the sum of the two       *)
(*                           summands cbd_real_arch_bc .. 0 pa and .. 1 pa   *)
(*                           with that constant (the places chosen).         *)
(* cbd_arch_partner (k,l) h sg chisk pa fa   fa is the designated partner    *)
(*                           of pa: fa matches pa (are_matching_arch) and    *)
(*                           fa is the split partner of pa (k without real   *)
(*                           places) or the real partner of pa (k with one   *)
(*                           infinite place, real; l without real places).   *)
(*                           A function of pa. (chisk is not used.)          *)
(* cbd_table_lift (k,l) h sg chisk chisl sl t tl   the table tl over l is    *)
(*                           the base change of the table t over k: formal   *)
(*                           base change of the eigenvalues at the primes    *)
(*                           outside sl, and ch_t fa = c * ch_tl pa for a    *)
(*                           constant c not 0 and the designated partners    *)
(*                           fa of the ACCEPTED factors pa of l.             *)
(* cbd_table_base_change     cbd_table_lift outside some finite set.         *)
(* cbd_arch_kind (k,l) h     the two kinds of extensions for which matching  *)
(*                           at infinity is available: the infinite places   *)
(*                           split (k without real places, with an           *)
(*                           embedding of l into the infinite adeles of k),  *)
(*                           or k has one infinite place, real, and l is of  *)
(*                           degree 2 without real places.                   *)
(*                                                                           *)
(* 5. Annihilation and the companion                                         *)
(* cbd_kills_constant_terms k xi f   R(f) maps continuous automorphic        *)
(*                           functions with central character xi to          *)
(*                           functions with constant term 0.                 *)
(* cbd_annihilated_by k a f  a in k^*, and the integral of f(x^-1 n(t) y)    *)
(*                           over t is B(x, diag(a,1) y) - B(x, y) for a     *)
(*                           kernel B that is invariant under the unipotent  *)
(*                           group in y, continuous, with compact support    *)
(*                           modulo it.                                      *)
(* cbd_annihilated k a md f  f and spectrum_flat k md f are annihilated by   *)
(*                           a.                                              *)
(* cbd_annihilator_element k U M a   a is a nonzero integer of k, 1 modulo   *)
(*                           the nonzero ideal M, positive at the real       *)
(*                           places, and U contains the principal level of   *)
(*                           M.                                              *)
(* cbd_annihilator_pair (k,l) h s Uk Ul M a   that for (Uk,M,a) over k, for  *)
(*                           the image h a and some modulus over l, and h a  *)
(*                           is a unit at the primes above s.                *)
(* cbd_ann_primes k a        the primes of k that contain a.                 *)
(* cbd_local_spherical k p, cbd_semilocal_spherical (k,l) h p   the          *)
(*                           spherical Hecke algebras of GL2 of the          *)
(*                           completion at p and of the fibre ring above p.  *)
(* cbd_fibre_tensor (k,l) h p x   the tensor of the local functions x Q      *)
(*                           over the primes Q above p.                      *)
(* cbd_local_partner (k,l) h sg p x y   y is the spherical function over k   *)
(*                           that matches the spherical function x over l.   *)
(* cbd_companion_terms k a m dp da s fa ff fs f fj f', cbd_companion_from    *)
(*                           the companion f' of a pure tensor f with the    *)
(*                           factorization (fa,ff,fs) over s, fa accepted,   *)
(*                           spherical components at the primes of a, built  *)
(*                           from pieces: the sum over j < m of the pure     *)
(*                           tensors with the factor da j fa at infinity,    *)
(*                           the components fs p * dp j p at the primes of   *)
(*                           a and those of f elsewhere.                     *)
(* cbd_hecke_power_pair, cbd_hecke_power_sum k p n   the n-th power sum of   *)
(*                           the spherical Hecke algebra at p.               *)
(* cbd_arch_wave k v c r fa  the wave operator in the variable at the        *)
(*                           infinite place v, read at r times the           *)
(*                           component at v.                                 *)
(* cbd_comp_wave k a i, cbd_comp_list k a   the archimedean piece of i, and  *)
(*                           the list of the terms of the companion of a     *)
(*                           (the compositions of the numbers up to 2 to     *)
(*                           the number of primes of a and infinite places). *)
(* cbd_comp_card k a, cbd_comp_fin k a j p, cbd_comp_arch k a j fa,          *)
(* cbd_comp_scalar k a tb    the pieces of the companion of a, written out:  *)
(*                           the number of terms,                            *)
(*                           the spherical function at the prime p of a and  *)
(*                           the map of the accepted factors of the j-th     *)
(*                           term, and the scalar by which the companion     *)
(*                           acts on the class of a table.                   *)
(* cbd_companion k a s f f'  f' is the companion f * D of f for these        *)
(*                           constants.                                      *)
(* cbd_seen_by k a tb        the scalar cbd_comp_scalar k a tb is not 0.     *)
(* cbd_lower_companion (k,l) h sg a s pa pf psl fa ff fs ph f ph' fe   the   *)
(*                           designated partner fe of the companion ph' of   *)
(*                           ph for h a: ph, f pure tensors with the         *)
(*                           factorizations (pa,pf,psl) over the primes      *)
(*                           above s and (fa,ff,fs) over s, pa accepted      *)
(*                           with designated partner fa, at the primes of a  *)
(*                           the component of f the designated partner of    *)
(*                           the tensor of those of ph; fe is the sum of     *)
(*                           the pure tensors with the designated partners   *)
(*                           of the components of the terms of ph' there     *)
(*                           and the components of f elsewhere.              *)
(* cbd_generic (k,l) h xil md chis tb   for every level over l and every     *)
(*                           nonzero ideal M of k there is a nonzero         *)
(*                           integer a of k, 1 modulo M, positive at the     *)
(*                           real places, whose image is an element of an    *)
(*                           annihilator for the level and a unit at its     *)
(*                           bad primes, with cbd_seen_by l (h a) tb. (xil,  *)
(*                           md, chis are not used.)                         *)
(* cbd_class_matching (k,l) h sg Uk Ul u s ph f   the matching pairs of the  *)
(*                           class identity: finite sums of pairs of pure    *)
(*                           tensors over l and k with an accepted factor    *)
(*                           over l and its designated partner over k,       *)
(*                           matching components at the primes of s, the     *)
(*                           Iwahori units at the primes above u and the     *)
(*                           power deg - 1 of the volume of the Iwahori      *)
(*                           group times the Iwahori unit at u.              *)
(*                                                                           *)
(* 6. The geometric sides and bundles of hypotheses                          *)
(* cbd_twisted_elliptic_set (k,l) h sg   the elements of GL2(l) whose norm   *)
(*                           class is elliptic.                              *)
(* cbd_central_volume k nuz omega alpha beta   the volume of the central     *)
(*                           slab modulo k^*.                                *)
(* cbd_kernel k nuz omega xi f x y   the kernel of f with central            *)
(*                           character.                                      *)
(* cbd_elliptic_side, cbd_twisted_elliptic_side   the integrals of the       *)
(*                           elliptic kernels over the domain and the        *)
(*                           centre.                                         *)
(* cbd_elliptic_only, cbd_twisted_elliptic_only   the other parts of the     *)
(*                           kernel vanish on the diagonal.                  *)
(* cbd_cyclic_extension (k,l) h sg   a Galois extension of number fields of  *)
(*                           prime degree with a generator sg of its group.  *)
(* cbd_measure_data k alpha beta s0 nuz omega   a slab fundamental domain,   *)
(*                           a Haar measure of the ideles and a fundamental  *)
(*                           domain of the ideles modulo k^*.                *)
(* cbd_comparison_levels (k,l) h sg u s Uk Ul   the levels of a comparison:  *)
(*                           Uk of bad set s, Ul of bad set the primes       *)
(*                           above s and stable under sg, u in s splits      *)
(*                           completely and both levels are Iwahori there,   *)
(*                           no ramification outside s.                      *)
(* cbd_rs_factor             the local factor of a Rankin-Selberg product    *)
(*                           (the unordered products over the primes are     *)
(*                           family_products of Multivariate/                *)
(*                           family_sums.ml).                                *)
(* cbd_lt_statement (OCaml)  builds statements about the tower of            *)
(*                           FLT/ltgalois.ml (at the end of the file).       *)
(*                                                                           *)
(* The file sets its own numeral priorities after the needs lines and        *)
(* restores the interface at the end. type_invention_error is switched off   *)
(* before every needs line. The needs lines are in the order in which they   *)
(* were loaded when the file was made; not all of them are needed by the     *)
(* definitions (FLT/oddvanishing.ml, FLT/spectralcuspops.ml,                 *)
(* FLT/spectralcuspfd.ml hold models and bridge theorems). NOTE on           *)
(* numerals: the index bounds of the finite sums are annotated (m:num);      *)
(* without the annotation they are read as real numbers.                     *)
(* ========================================================================= *)

let cbd_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;

(* The definitions of FLT/cbd_real_defs.ml (its needs lines are              *)
(* archorbsplit.ml, archsplitmatch.ml, archpwone.ml). After the files above  *)
(* the real numerals are on top, and Autoformalization/fourier_transform.ml  *)
(* (in the chain of archpwone.ml, through archwhitney.ml, which hides the    *)
(* constant phi around it) has no numeral pins and fails there (it applies   *)
(* COMPLEX_RING to a product that is then read over the reals). So it is     *)
(* loaded here by itself, under the complex numerals and with phi hidden,    *)
(* after the files that come before it in that chain (as they were loaded    *)
(* when this file was made). It defines the constant eta, which              *)
(* lattice_twisted_count.ml (loaded above) uses as a variable.               *)

type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;

(* FLT/adele_glhaar.ml (the Haar measure of GL2 of the adeles as a           *)
(* product) is not under the files above and CANNOT be loaded after the      *)
(* Fourier file below: it uses eta as a variable, and that file defines the  *)
(* constant eta. It is loaded here.                                          *)

type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;

let cbd_defs_fourier_interface = !the_interface;;
prioritize_complex();;
hide_constant "phi";;
type_invention_error := false;;
needs "Autoformalization/fourier_transform.ml";;
unhide_constant "phi";;
the_interface := cbd_defs_fourier_interface;;
type_invention_error := false;;
needs "FLT/cbd_real_defs.ml";;

(* The definitions of FLT/cbd_inert_defs.ml: gl2_hecke_constant_term.        *)
(* Its three needs lines are files loaded above.                             *)

type_invention_error := false;;
needs "FLT/cbd_inert_defs.ml";;

(* The unordered products of families of complex numbers are those of the    *)
(* library, Multivariate/family_sums.ml (family_products, family_product,    *)
(* family_multipliable). It sets the complex numerals itself; the interface  *)
(* is restored after it.                                                     *)

let cbd_defs_products_interface = !the_interface;;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
the_interface := cbd_defs_products_interface;;
type_invention_error := cbd_defs_saved_tie;;

let cbd_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Convolution of two functions on GL2 of the adeles.                        *)
(* ------------------------------------------------------------------------- *)

let cbd_convolution = new_definition
 `cbd_convolution (k:A ring)
     (f1:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (f2:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
    \x. if x IN group_carrier(general_linear_group(adele_ring k))
        then measure_integral
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               (\y. f1 y *
                    f2(ring_matrix_mul (adele_ring k)
                         (group_inv (general_linear_group(adele_ring k)) y)
                         x))
        else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* Types at infinity and the archimedean algebra.                            *)
(* ------------------------------------------------------------------------- *)

let cbd_weight_type = new_definition
 `cbd_weight_type (k:A ring) (wt:int) =
    \(w:A->real) (m:complex^2^2).
       if w IN real_infinite_places k then arch_weight_char_real wt m
       else Cx(&1)`;;

(* The family of K-types: the weights 0 and -1, the types of the two         *)
(* summands of the base change of an archimedean factor at the place C over  *)
(* R (cbd_real_arch_bc of FLT/cbd_real_defs.ml: a function of so2_bi_weight  *)
(* m acts on the vectors of weight -m). NOT the weight 1: the conjugate by   *)
(* diag(1,-1) of a function has the bi-weights 1 and -1 exchanged and the    *)
(* same orbital integrals, the representation at a real place of a form of   *)
(* odd parity has both weights, so with both in the algebra a function minus *)
(* its conjugate would match 0 and act by a nonzero scalar on the forms of   *)
(* one of the two weights.                                                   *)

let cbd_ktypes = new_definition
 `cbd_ktypes (k:A ring) =
    IMAGE (cbd_weight_type k) {(&0:int), -- &1}`;;

let cbd_arch_algebra = new_definition
 `cbd_arch_algebra (k:A ring)
     (chis:((A->real)->complex^2^2->complex)->bool) =
    {fa:((A->complex)->complex)^2^2->complex |
     ?(m:num) faj. (!j. j < m
                  ==> ?chi. chi IN chis /\
                            is_arch_test_factor k (faj j) /\
                            is_arch_factor_bi_finite k
                              (arch_type_of_char chi) (faj j)) /\
             fa = (\x. vsum {j | j < m} (\j. faj j x))}`;;

let cbd_arch_conv = new_definition
 `cbd_arch_conv (k:A ring)
     (fa:((A->complex)->complex)^2^2->complex)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
    \g. if g IN group_carrier(general_linear_group(adele_ring k))
        then measure_integral (arch_haar_gl2 k)
               (\y. f(ring_matrix_mul (adele_ring k) g
                        (arch_gl_embedding k y)) * fa y)
        else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* Levels. A level is a PRODUCT of local groups at the primes of s (last     *)
(* clause): only then do the pure tensors that are bi-invariant under U span *)
(* all bi-invariant test functions, and a class space is a simple module     *)
(* over them (for a group that is not a product, such as a congruence        *)
(* condition that couples two primes, it is not).                            *)
(* ------------------------------------------------------------------------- *)

let cbd_level = new_definition
 `cbd_level (k:A ring) (s:(A->bool)->bool)
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) <=>
    U subgroup_of general_linear_group(adele_ring k) /\
    is_integral_level k U /\
    open_in (subtopology
              (general_linear_topology (adele_ring k) (adele_topology k))
              (finite_adelic_gl_subgroup k)) U /\
    FINITE s /\
    (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
    (!g. g IN finite_adelic_gl_subgroup k /\
         g IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
         (!p. p IN s
              ==> local_at k p g =
                  group_id(general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p))))
         ==> g IN U) /\
    (?Up. U = {g | g IN finite_adelic_gl_subgroup k /\
                   g IN adelic_level_zero k
                          (ring_carrier(ring_of_integers k)) /\
                   !p. p IN s ==> local_at k p g IN Up p})`;;

let cbd_iwahori = new_definition
 `cbd_iwahori (k:A ring) (p:A->bool) =
    local_congruence_subgroup_0
      (adic_completion_ring (ring_of_integers k) p)
      (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
         {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a})
      (@wq. ring_irreducible (adic_completion_ring (ring_of_integers k) p) wq)
      1`;;

(* The Iwahori group is a subgroup of GL2 of the local field.                *)

let CMPR_IWAHORI_SUBGROUP = prove
 (`!(k:A ring) u.
        cbd_iwahori k u subgroup_of
        general_linear_group
          (fraction_ring(adic_completion_ring (ring_of_integers k) u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_iwahori] THEN
  MATCH_MP_TAC LOCAL_CONGRUENCE_SUBGROUP_0 THEN
  REWRITE_TAC[RING_HOMOMORPHISM_FRACTION_RING]);;

let cbd_iwahori_at = new_definition
 `cbd_iwahori_at (k:A ring) (p:A->bool)
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool) <=>
    IMAGE (local_at k p) U = cbd_iwahori k p /\
    (!x. x IN cbd_iwahori k p
         ==> finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) p x) IN U)`;;

(* ------------------------------------------------------------------------- *)
(* Test functions: finite sums of pure tensors.                              *)
(* ------------------------------------------------------------------------- *)

let cbd_pure_test_fn = new_definition
 `cbd_pure_test_fn (k:A ring)
     (chis:((A->real)->complex^2^2->complex)->bool)
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    FINITE s /\
    (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
    continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
      f /\
    (?c. compact_in
           (general_linear_topology (adele_ring k) (adele_topology k)) c /\
         !g. ~(g IN c) ==> f g = Cx(&0)) /\
    is_bi_invariant_under k U f /\
    ?fa ff fs. is_unit_factorization k s f fa ff fs /\
               fa IN cbd_arch_algebra k chis`;;

let cbd_test_fn = new_definition
 `cbd_test_fn (k:A ring)
     (chis:((A->real)->complex^2^2->complex)->bool)
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    ?(m:num) fj. (!j. j < m ==> cbd_pure_test_fn k chis U s (fj j)) /\
           f = (\g. vsum {j | j < m} (\j. fj j g))`;;

let cbd_pure_test_fn_above = new_definition
 `cbd_pure_test_fn_above (k:A ring,l:B ring) (h:A->B)
     (chis:((B->real)->complex^2^2->complex)->bool)
     (U:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (ph:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex) <=>
    FINITE s /\
    (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
    continuous_map
      (general_linear_topology (adele_ring l) (adele_topology l),euclidean)
      ph /\
    (?c. compact_in
           (general_linear_topology (adele_ring l) (adele_topology l)) c /\
         !g. ~(g IN c) ==> ph g = Cx(&0)) /\
    is_bi_invariant_under l U ph /\
    ?pa pf ps. is_semilocal_factorization (k,l) h s ph pa pf ps /\
               pa IN cbd_arch_algebra l chis`;;

let cbd_matching = new_definition
 `cbd_matching (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (chisk:((A->real)->complex^2^2->complex)->bool)
     (chisl:((B->real)->complex^2^2->complex)->bool)
     (Uk:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (Ul:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (ph:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    ?(m:num) pj fj.
       (!j. j < m
            ==> are_matching_at (k,l) h sg s (pj j) (fj j) /\
                cbd_pure_test_fn_above (k,l) h chisl Ul s (pj j) /\
                cbd_pure_test_fn k chisk Uk s (fj j)) /\
       ph = (\g. vsum {j | j < m} (\j. pj j g)) /\
       f = (\g. vsum {j | j < m} (\j. fj j g))`;;

let cbd_primes_above = new_definition
 `cbd_primes_above (k:A ring,l:B ring) (h:A->B) (s:(A->bool)->bool) =
    UNIONS {prime_fibre (k,l) h p | p IN s}`;;

(* ------------------------------------------------------------------------- *)
(* Tables and class spaces.                                                  *)
(* ------------------------------------------------------------------------- *)

let cbd_class_space = new_definition
 `cbd_class_space (k:A ring)
     (d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     xi
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (chis:((A->real)->complex^2^2->complex)->bool)
     (ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex),
      chi:(A->real)->complex^2^2->complex,
      ch:(((A->complex)->complex)^2^2->complex)->complex) =
    {f | isotypic_cusp_form_at k
           (production_pins_of k d (\J:A->bool. U) (hecke_generator k)
              (adelic_box k
                 (@w. free_basis (integer_ring,ring_of_integers k)
                        (ring_of_int k)
                        (extension_degree (subfield_generated k {},k) I) w)))
           xi (FST ev) s ev f /\
         (!w. w IN infinite_places k
              ==> has_arch_character_at0 k w (chi w) f) /\
         (!fa. fa IN cbd_arch_algebra k chis
               ==> cbd_arch_conv k fa f = (\g. ch fa * f g))}`;;

(* ------------------------------------------------------------------------- *)
(* The archimedean factors that the companion accepts, and the designated    *)
(* partners at infinity.                                                     *)
(* ------------------------------------------------------------------------- *)

(* Convolution of archimedean test factors.                                  *)

let cbd_arch_convolution = new_definition
 `cbd_arch_convolution (k:A ring)
     (fa1:((A->complex)->complex)^2^2->complex)
     (fa2:((A->complex)->complex)^2^2->complex) =
    \x. if x IN group_carrier(general_linear_group(infinite_adele_ring k))
        then measure_integral (arch_haar_gl2 k)
               (\y. fa1 y *
                    fa2(ring_matrix_mul (infinite_adele_ring k)
                          (group_inv
                             (general_linear_group(infinite_adele_ring k)) y)
                          x))
        else Cx(&0)`;;


(* Pure tensors over the infinite places of functions of one complex matrix  *)
(* (read at the embedding of the place), their finite sums with components   *)
(* that are smooth, of compact support and invariant under U(2) on both      *)
(* sides (the vocabulary of FLT/cbd_real_defs.ml), and the factors that the  *)
(* companion accepts: the bi-invariant elements of the algebra, which for a  *)
(* field with more than one infinite place must be such sums. (The wave      *)
(* operator of the annihilator acts on one matrix variable.)                 *)

let cbd_arch_pure_tensor = new_definition
 `cbd_arch_pure_tensor (k:A ring) (f:(A->real)->complex^2^2->complex) =
    \x:((A->complex)->complex)^2^2.
       if x IN group_carrier(general_linear_group(infinite_adele_ring k))
       then cproduct (infinite_places k)
              (\w. f w ((lambda i j. (x$i$j) (infinite_place_embedding k w))
                        :complex^2^2))
       else Cx(&0)`;;

let cbd_arch_tensors = new_definition
 `cbd_arch_tensors (k:A ring) =
    {fa:((A->complex)->complex)^2^2->complex |
     ?(m:num) ff.
        (!j w. j < m /\ w IN infinite_places k
               ==> smooth_compact_gl2c (ff j w) /\
                   cbd_real_u2_bi_invariant (ff j w)) /\
        fa = (\x. vsum {j | j < m} (\j. cbd_arch_pure_tensor k (ff j) x))}`;;

let cbd_arch_accepted = new_definition
 `cbd_arch_accepted (k:A ring) =
    {fa | fa IN cbd_arch_algebra k (cbd_ktypes k) /\ arch_bi_invariant k fa /\
          ((?w. infinite_places k = {w}) \/ fa IN cbd_arch_tensors k)}`;;

(* The partner where the infinite places split (k without real places, iota  *)
(* an embedding of l into the infinite adeles of k over k): the function fa  *)
(* of the proof of the main statement of FLT/archsplitk3.ml with the         *)
(* constant a in the place of its cK: a times the integral of phia over the  *)
(* fibres of the product map (the point with the components t j at the       *)
(* places above each place of k, in the order of the orbit of sg), 0 off     *)
(* GL2.                                                                      *)

let cbd_split_arch_point = new_definition
 `cbd_split_arch_point (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (iota:B->(A->complex)->complex)
     (t:num->((A->complex)->complex)^2^2) =
    ((lambda i i'.
        RESTRICTION (complex_embeddings l)
          (\g. ((t (@j. j <= extension_degree (k,l) h - 1 /\
                        g = RESTRICTION (ring_carrier l)
                              (\x. iota
                                     (group_pow (galois_group (k,l) h) sg j x)
                                     (RESTRICTION (ring_carrier k) (g o h)))))
                $i$i')
               (RESTRICTION (ring_carrier k) (g o h))))
     :((B->complex)->complex)^2^2)`;;

let cbd_split_arch_bc = new_definition
 `cbd_split_arch_bc (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (iota:B->(A->complex)->complex) (a:real)
     (phia:((B->complex)->complex)^2^2->complex) =
    \g:((A->complex)->complex)^2^2.
       if g IN group_carrier(general_linear_group(infinite_adele_ring k))
       then Cx a *
            measure_integral
              (pi_measure (extension_degree (k,l) h - 2) (arch_haar_gl2 k))
              (\x. phia
                (cbd_split_arch_point (k,l) h sg iota
                  (\j. if j = extension_degree (k,l) h - 1
                       then group_mul
                              (general_linear_group(infinite_adele_ring k))
                              (group_inv
                                (general_linear_group(infinite_adele_ring k))
                                (ITLIST
                                  (group_mul
                                    (general_linear_group
                                      (infinite_adele_ring k)))
                                  (list_of_seq x
                                    (extension_degree (k,l) h - 1))
                                  (group_id
                                    (general_linear_group
                                      (infinite_adele_ring k)))))
                              g
                       else x j)))
       else Cx(&0)`;;

(* The constant: chosen with the properties that LS_K3_SCALE proves to be    *)
(* satisfiable (the ratio of the measures): the partner of a factor that the *)
(* companion accepts over l is a bi-invariant element of the algebra of k    *)
(* and matches; on these factors the map is linear and commutes with         *)
(* convolution. (The clauses range over cbd_arch_accepted l: where the       *)
(* infinite places split, l has several infinite places, and the accepted    *)
(* factors are finite sums of pure tensors.)                                 *)

let cbd_split_arch_scale = new_definition
 `cbd_split_arch_scale (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (iota:B->(A->complex)->complex) =
    @a. &0 < a /\
    (!phia. phia IN cbd_arch_accepted l
            ==> cbd_split_arch_bc (k,l) h sg iota a phia IN
                cbd_arch_algebra k (cbd_ktypes k) /\
                arch_bi_invariant k
                  (cbd_split_arch_bc (k,l) h sg iota a phia) /\
                are_matching_arch (k,l) h sg phia
                  (cbd_split_arch_bc (k,l) h sg iota a phia)) /\
    (!phia psia c1 c2.
        phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
        ==> cbd_split_arch_bc (k,l) h sg iota a
              (\x. c1 * phia x + c2 * psia x) =
            (\x. c1 * cbd_split_arch_bc (k,l) h sg iota a phia x +
                 c2 * cbd_split_arch_bc (k,l) h sg iota a psia x)) /\
    (!phia psia.
        phia IN cbd_arch_accepted l /\ psia IN cbd_arch_accepted l
        ==> cbd_arch_convolution l phia psia IN
            cbd_arch_algebra l (cbd_ktypes l) /\
            arch_bi_invariant l (cbd_arch_convolution l phia psia) /\
            cbd_split_arch_bc (k,l) h sg iota a
              (cbd_arch_convolution l phia psia) =
            cbd_arch_convolution k
              (cbd_split_arch_bc (k,l) h sg iota a phia)
              (cbd_split_arch_bc (k,l) h sg iota a psia))`;;

let cbd_split_arch_partner = new_definition
 `cbd_split_arch_partner (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (pa:((B->complex)->complex)^2^2->complex) =
    cbd_split_arch_bc (k,l) h sg
      (@iota. arch_algebra_embedding (k,l) h iota)
      (cbd_split_arch_scale (k,l) h sg
         (@iota. arch_algebra_embedding (k,l) h iota))
      pa`;;

(* The partner at a real place under a complex place: the sum of the two     *)
(* summands of the base change map cbd_real_arch_bc with THE constant kap of *)
(* CR_ARCH_BASE_CHANGE: chosen with the whole conclusion of that theorem     *)
(* (the text below is its text), so that all its clauses hold for the chosen *)
(* constant. The places are chosen in the sets of infinite places            *)
(* (singletons in the case of use).                                          *)

let cbd_real_arch_scale = new_definition
 `cbd_real_arch_scale (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (v:A->real) (w:B->real) =
    @kap:real.
      &0 < kap /\
      (!(m:num) phia psia (a:complex) (b:complex).
      (m = 0 \/ m = 1) /\ is_arch_test_factor l phia /\ arch_bi_invariant l
          phia /\ is_arch_test_factor l psia /\ arch_bi_invariant l psia
      ==> (cbd_real_arch_bc k l v w kap m (\x. a * phia x + b * psia x)) =
      (\x. a * (cbd_real_arch_bc k l v w kap m phia) x + b * (cbd_real_arch_bc
          k l v w kap m psia) x)) /\
      (!phia.
      is_arch_test_factor l phia /\ arch_bi_invariant l phia
      ==> is_arch_test_factor k (cbd_real_arch_bc k l v w kap 0 phia) /\
      is_arch_test_factor k (cbd_real_arch_bc k l v w kap 1 phia) /\
      is_arch_factor_bi_finite k (arch_type_of_char (\(u:A->real)
          (m:complex^2^2). if u IN real_infinite_places k then
          arch_weight_char_real (&0) m else Cx(&1))) (cbd_real_arch_bc k l v w
          kap 0 phia) /\
      is_arch_factor_bi_finite k (arch_type_of_char (\(u:A->real)
          (m:complex^2^2). if u IN real_infinite_places k then
          arch_weight_char_real (-- &1) m else Cx(&1))) (cbd_real_arch_bc k l
          v w kap 1 phia) /\
      is_arch_test_factor k (\x. (cbd_real_arch_bc k l v w kap 0 phia) x +
          (cbd_real_arch_bc k l v w kap 1 phia) x) /\
      is_arch_factor_bi_finite k (arch_type_weights k {&0, -- &1})
      (\x. (cbd_real_arch_bc k l v w kap 0 phia) x + (cbd_real_arch_bc k l v w
          kap 1 phia) x) /\
      are_matching_arch (k,l) h sg phia
      (\x. (cbd_real_arch_bc k l v w kap 0 phia) x + (cbd_real_arch_bc k l v w
          kap 1 phia) x) /\
      is_arch_test_factor l (arch_left_casimir l w phia) /\
      arch_bi_invariant l (arch_left_casimir l w phia) /\
      (!(m:num) lam j x.
      (m = 0 \/ m = 1) /\ x IN
          group_carrier(general_linear_group(infinite_adele_ring k))
      ==> (cbd_real_arch_bc k l v w kap m (casimir_shift l w lam j phia)) x =
      casimir_shift k v lam j (cbd_real_arch_bc k l v w kap m phia) x)) /\
      (!phia psia.
      is_arch_test_factor l phia /\ arch_bi_invariant l phia /\
          is_arch_test_factor l psia /\ arch_bi_invariant l psia
      ==> is_arch_test_factor l (\x. if x IN
          group_carrier(general_linear_group(infinite_adele_ring l)) then
          measure_integral (arch_haar_gl2 l) (\y. phia y *
          psia(ring_matrix_mul (infinite_adele_ring l) (group_inv
          (general_linear_group(infinite_adele_ring l)) y) x)) else Cx(&0)) /\
      arch_bi_invariant l (\x. if x IN
          group_carrier(general_linear_group(infinite_adele_ring l)) then
          measure_integral (arch_haar_gl2 l) (\y. phia y *
          psia(ring_matrix_mul (infinite_adele_ring l) (group_inv
          (general_linear_group(infinite_adele_ring l)) y) x)) else Cx(&0)) /\
      (!(m:num) x.
      (m = 0 \/ m = 1) /\ x IN
          group_carrier(general_linear_group(infinite_adele_ring k))
      ==> (cbd_real_arch_bc k l v w kap m (\x. if x IN
          group_carrier(general_linear_group(infinite_adele_ring l)) then
          measure_integral (arch_haar_gl2 l) (\y. phia y *
          psia(ring_matrix_mul (infinite_adele_ring l) (group_inv
          (general_linear_group(infinite_adele_ring l)) y) x)) else Cx(&0))) x
          =
      (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring k))
          then measure_integral (arch_haar_gl2 k) (\y. (cbd_real_arch_bc k l v
          w kap m phia) y * (cbd_real_arch_bc k l v w kap m
          psia)(ring_matrix_mul (infinite_adele_ring k) (group_inv
          (general_linear_group(infinite_adele_ring k)) y) x)) else Cx(&0)) x)
          /\
      (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
      ==> (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring
          k)) then measure_integral (arch_haar_gl2 k) (\y. (cbd_real_arch_bc k
          l v w kap 0 phia) y * (cbd_real_arch_bc k l v w kap 1
          psia)(ring_matrix_mul (infinite_adele_ring k) (group_inv
          (general_linear_group(infinite_adele_ring k)) y) x)) else Cx(&0)) x
          = Cx(&0) /\
      (\x. if x IN group_carrier(general_linear_group(infinite_adele_ring k))
          then measure_integral (arch_haar_gl2 k) (\y. (cbd_real_arch_bc k l v
          w kap 1 phia) y * (cbd_real_arch_bc k l v w kap 0
          psia)(ring_matrix_mul (infinite_adele_ring k) (group_inv
          (general_linear_group(infinite_adele_ring k)) y) x)) else Cx(&0)) x
          = Cx(&0)))`;;

let cbd_real_arch_partner = new_definition
 `cbd_real_arch_partner (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (pa:((B->complex)->complex)^2^2->complex) =
    \x:((A->complex)->complex)^2^2.
       cbd_real_arch_bc k l (@v. v IN infinite_places k)
         (@w. w IN infinite_places l)
         (cbd_real_arch_scale (k,l) h sg (@v. v IN infinite_places k)
            (@w. w IN infinite_places l))
         0 pa x +
       cbd_real_arch_bc k l (@v. v IN infinite_places k)
         (@w. w IN infinite_places l)
         (cbd_real_arch_scale (k,l) h sg (@v. v IN infinite_places k)
            (@w. w IN infinite_places l))
         1 pa x`;;

(* The designated partner at infinity of a factor pa over l: THE function    *)
(* above (one for each pa), and it matches pa. Over a field k without real   *)
(* places (the infinite places split in l) the split partner; over a field k *)
(* with one infinite place, real, under l without real place, the real       *)
(* partner. The relation of tables is stated for these partners and not for  *)
(* all matching pairs (over the reals a function minus its conjugate by      *)
(* diag(1,-1) matches 0). The argument chisk is not used.                    *)

let cbd_arch_partner = new_definition
 `cbd_arch_partner (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (chisk:((A->real)->complex^2^2->complex)->bool)
     (pa:((B->complex)->complex)^2^2->complex)
     (fa:((A->complex)->complex)^2^2->complex) <=>
    are_matching_arch (k,l) h sg pa fa /\
    (real_infinite_places k = {} /\
     fa = cbd_split_arch_partner (k,l) h sg pa \/
     (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
     real_infinite_places l = {} /\
     fa = cbd_real_arch_partner (k,l) h sg pa)`;;

let cbd_table_lift = new_definition
 `cbd_table_lift (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (chisk:((A->real)->complex^2^2->complex)->bool)
     (chisl:((B->real)->complex^2^2->complex)->bool)
     (sl:(B->bool)->bool)
     (ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex),
      chi:(A->real)->complex^2^2->complex,
      ch:(((A->complex)->complex)^2^2->complex)->complex)
     (evl:(B->bool)#((B->bool)->complex)#((B->bool)->complex),
      chil:(B->real)->complex^2^2->complex,
      chl:(((B->complex)->complex)^2^2->complex)->complex) <=>
    (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
         ~(Q IN sl)
         ==> FST(SND(formal_base_change (k,l) h complex_ring ev)) Q =
             FST(SND evl) Q /\
             SND(SND(formal_base_change (k,l) h complex_ring ev)) Q =
             SND(SND evl) Q) /\
    (?c. ~(c = Cx(&0)) /\
         !pa fa. pa IN cbd_arch_algebra l chisl /\ arch_bi_invariant l pa /\
                 pa IN cbd_arch_accepted l /\
                 cbd_arch_partner (k,l) h sg chisk pa fa
                 ==> ch fa = c * chl pa)`;;

let cbd_classes = new_definition
 `cbd_classes (k:A ring)
     (d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     xi
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (chis:((A->real)->complex^2^2->complex)->bool) =
    {W | ?ev chi ch. chi IN chis /\
                     W = cbd_class_space k d xi U s chis (ev,chi,ch) /\
                     ~(W SUBSET {(\g. Cx(&0))})}`;;

let cbd_classes_over = new_definition
 `cbd_classes_over (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (d:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     xi
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (chisk:((A->real)->complex^2^2->complex)->bool)
     (chisl:((B->real)->complex^2^2->complex)->bool)
     (tbl:((B->bool)#((B->bool)->complex)#((B->bool)->complex))#
          ((B->real)->complex^2^2->complex)#
          ((((B->complex)->complex)^2^2->complex)->complex)) =
    {W | ?ev chi ch.
           chi IN chisk /\
           W = cbd_class_space k d xi U s chisk (ev,chi,ch) /\
           ~(W SUBSET {(\g. Cx(&0))}) /\
           cbd_table_lift (k,l) h sg chisk chisl
             (cbd_primes_above (k,l) h s)
             (ev,chi,ch) tbl}`;;

(* ------------------------------------------------------------------------- *)
(* Regular functions. (The component at u of the trace is not 0: the         *)
(* valuation of 0 is an unspecified integer.)                                *)
(* ------------------------------------------------------------------------- *)

let cbd_regular_at = new_definition
 `cbd_regular_at (k:A ring) (u:A->bool) (n:num)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    !g. g IN group_carrier(general_linear_group(adele_ring k)) /\
        ~(f g = Cx(&0))
        ==> ~(SND(ring_matrix_trace (adele_ring k) g) u =
              ring_0(fraction_ring
                       (adic_completion_ring (ring_of_integers k) u))) /\
            finite_adele_valuation (ring_of_integers k) u
              (SND(ring_matrix_trace (adele_ring k) g)) = &0 /\
            finite_adele_valuation (ring_of_integers k) u
              (SND(ring_matrix_det (adele_ring k) g)) = &n`;;

(* ------------------------------------------------------------------------- *)
(* Annihilation.                                                             *)
(* ------------------------------------------------------------------------- *)

let cbd_kills_constant_terms = new_definition
 `cbd_kills_constant_terms (k:A ring) xi
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    !ph. is_ls_xi_function k {x | ring_unit (adele_ring k) x} xi ph /\
         continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) ph
         ==> cuspidal_fn (general_linear_group(adele_ring k))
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
               (\x. ring_mat2 (ring_1(adele_ring k)) x
                              (ring_0(adele_ring k)) (ring_1(adele_ring k)))
               (conv_op k f ph)`;;

let cbd_annihilated_by = new_definition
 `cbd_annihilated_by (k:A ring) (a:A)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    a IN ring_carrier k /\ ~(a = ring_0 k) /\
    ?B. (!x t y.
           x IN group_carrier(general_linear_group(adele_ring k)) /\
           y IN group_carrier(general_linear_group(adele_ring k)) /\
           t IN ring_carrier(adele_ring k)
           ==> B x (ring_matrix_mul (adele_ring k)
                      (ring_mat2 (ring_1(adele_ring k)) t
                                 (ring_0(adele_ring k))
                                 (ring_1(adele_ring k))) y) =
               B x y) /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> continuous_map
                  (general_linear_topology (adele_ring k) (adele_topology k),
                   euclidean) (B x) /\
                 ?c. compact_in
                      (general_linear_topology (adele_ring k)
                         (adele_topology k)) c /\
                     !y. y IN group_carrier
                               (general_linear_group(adele_ring k)) /\
                         ~(B x y = Cx(&0))
                         ==> ?t. t IN ring_carrier(adele_ring k) /\
                                 ring_matrix_mul (adele_ring k)
                                   (ring_mat2 (ring_1(adele_ring k)) t
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k))) y IN c) /\
        !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
              y IN group_carrier(general_linear_group(adele_ring k))
              ==> measure_integral
                    (@m. haar_measure (ring_additive_group(adele_ring k))
                           (adele_topology k) m)
                    (\t. f(ring_matrix_mul (adele_ring k)
                            (ring_matrix_mul (adele_ring k)
                               (group_inv (general_linear_group(adele_ring k))
                                  x)
                               (ring_mat2 (ring_1(adele_ring k)) t
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))))
                            y)) =
                  B x (ring_matrix_mul (adele_ring k)
                         (ring_matrix_map (adele_map k)
                            (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
                         y) -
                  B x y`;;

let cbd_annihilated = new_definition
 `cbd_annihilated (k:A ring) (a:A) (md:real)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    cbd_annihilated_by k a f /\
    cbd_annihilated_by k a (spectrum_flat k md f)`;;

(* ------------------------------------------------------------------------- *)
(* Simple class spaces; stability under an automorphism. (cbd_sigma_stable   *)
(* is stated for the function that is v o sg on GL2 of the adeles and 0      *)
(* elsewhere: the members of a class space are 0 off GL2 of the adeles, and  *)
(* the transport maps points outside GL2 into it.)                           *)
(* ------------------------------------------------------------------------- *)

let cbd_class_simple = new_definition
 `cbd_class_simple (k:A ring)
     (chis:((A->real)->complex^2^2->complex)->bool)
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (W:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
        ->bool) <=>
    !V. V SUBSET W /\ (\g. Cx(&0)) IN V /\
        (!v1 v2. v1 IN V /\ v2 IN V ==> (\g. v1 g + v2 g) IN V) /\
        (!c v. v IN V ==> (\g. c * v g) IN V) /\
        (!f v. cbd_test_fn k chis U s f /\ v IN V ==> conv_op k f v IN V)
        ==> V SUBSET {(\g. Cx(&0))} \/ V = W`;;

let cbd_sigma_stable = new_definition
 `cbd_sigma_stable (l:B ring) (sg:B->B)
     (W:((((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
        ->bool) <=>
    !v. v IN W
        ==> (\g. if g IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l sg g) else Cx(&0)) IN W`;;

(* ------------------------------------------------------------------------- *)
(* The geometric sides.                                                      *)
(* ------------------------------------------------------------------------- *)

let cbd_twisted_elliptic_set = new_definition
 `cbd_twisted_elliptic_set (k:A ring,l:B ring) (h:A->B) (sg:B->B) =
    {d | d IN group_carrier(general_linear_group l) /\
         ?g. g IN gl2_elliptic_cell k /\
             norm_class_map (k,l) h sg (sigma_conj_class l sg d) =
             {c | c IN group_carrier(general_linear_group k) /\
                  ?p. p IN group_carrier(general_linear_group k) /\
                      c = ring_matrix_mul k
                            (ring_matrix_mul k
                               (group_inv (general_linear_group k) p) g)
                            p}}`;;

(* The Hecke characters of k above xil, each ONCE: a character is a function *)
(* on the whole type of the adeles, and hecke_character (FLT/heckechar.ml)   *)
(* and the norm clause read it at the ideles only, so the functions are      *)
(* taken with the value 0 off the ideles (the usual extension by zero).      *)
(* Without the second clause the set would contain, with xi, every function  *)
(* that agrees with xi on the ideles: it would be infinite whenever it is    *)
(* not empty, and ORB_FINITE_XI would be false.                              *)

let cbd_norm_characters = new_definition
 `cbd_norm_characters (k:A ring,l:B ring) (h:A->B)
     (xil:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex) =
    {xi | hecke_character k xi /\
          (!z. ~ring_unit (adele_ring k) z ==> xi z = Cx(&0)) /\
          !z. ring_unit (adele_ring l) z
              ==> xi(idelic_norm (k,l) h z) = xil z}`;;

let cbd_central_volume = new_definition
 `cbd_central_volume (k:A ring)
     (nuz:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
     omega (alpha:real) (beta:real) =
    measure_value nuz
      (omega INTER {z | alpha <= idele_norm k z pow 2 /\
                        idele_norm k z pow 2 <= beta})`;;

let cbd_elliptic_side = new_definition
 `cbd_elliptic_side (k:A ring)
     (s0:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (nuz:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
     omega xi f =
    measure_integral
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)
        s0)
      (\x. measure_integral (restrict_measure nuz omega)
             (\z. xi z *
                  adelic_kernel_elliptic_part k f x
                    (ring_matrix_mul (adele_ring k)
                       (ring_matrix_scalar (adele_ring k) z) x)))`;;

let cbd_twisted_elliptic_side = new_definition
 `cbd_twisted_elliptic_side (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (s0:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool)
     (nuz:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))measure_space)
     omega xil ph =
    measure_integral
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring l))
               (general_linear_topology (adele_ring l) (adele_topology l)) m)
        s0)
      (\x. measure_integral (restrict_measure nuz omega)
             (\z. xil z *
                  adelic_kernel_on l (cbd_twisted_elliptic_set (k,l) h sg)
                    ph x
                    (sigma_adelic_act l sg
                       (ring_matrix_mul (adele_ring l)
                          (ring_matrix_scalar (adele_ring l) z) x))))`;;

let cbd_elliptic_only = new_definition
 `cbd_elliptic_only (k:A ring)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    !x z. x IN group_carrier(general_linear_group(adele_ring k)) /\
          ring_unit (adele_ring k) z
          ==> adelic_kernel_central_part k f x
                (ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) z) x) = Cx(&0) /\
              adelic_kernel_unipotent_part k f x
                (ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) z) x) = Cx(&0) /\
              adelic_kernel_hyperbolic_part k f x
                (ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) z) x) = Cx(&0)`;;

let cbd_twisted_elliptic_only = new_definition
 `cbd_twisted_elliptic_only (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (ph:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex) <=>
    !x z. x IN group_carrier(general_linear_group(adele_ring l)) /\
          ring_unit (adele_ring l) z
          ==> adelic_kernel_on l
                (group_carrier(general_linear_group l) DIFF
                 cbd_twisted_elliptic_set (k,l) h sg)
                ph x
                (sigma_adelic_act l sg
                   (ring_matrix_mul (adele_ring l)
                      (ring_matrix_scalar (adele_ring l) z) x)) = Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* Table level notions.                                                      *)
(* ------------------------------------------------------------------------- *)

let cbd_cuspidal = new_definition
 `cbd_cuspidal (k:A ring) xi
     (chis:((A->real)->complex^2^2->complex)->bool)
     (tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#
         ((((A->complex)->complex)^2^2->complex)->complex)) <=>
    ?U s. cbd_level k s U /\
          !alpha beta s0.
             is_slab_fundamental_domain k alpha beta s0
             ==> ~(cbd_class_space k s0 xi U s chis tb SUBSET
                   {(\g. Cx(&0))})`;;

let cbd_table_casimir = new_definition
 `cbd_table_casimir (k:A ring)
     (chis:((A->real)->complex^2^2->complex)->bool)
     (ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex),
      chi:(A->real)->complex^2^2->complex,
      ch:(((A->complex)->complex)^2^2->complex)->complex)
     (lam:complex) <=>
    !w fa. w IN infinite_places k /\ fa IN cbd_arch_algebra k chis
           ==> ch(\x. if x IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                      then arch_left_casimir k w fa x else Cx(&0)) =
               lam * ch fa`;;

let cbd_table_invariant = new_definition
 `cbd_table_invariant (l:B ring) (sg:B->B)
     (chis:((B->real)->complex^2^2->complex)->bool)
     ((N:B->bool,a:(B->bool)->complex,b:(B->bool)->complex),
      chi:(B->real)->complex^2^2->complex,
      ch:(((B->complex)->complex)^2^2->complex)->complex) <=>
    (?s. FINITE s /\
         !Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
             ~(Q IN s)
             ==> a(IMAGE sg Q) = a Q /\ b(IMAGE sg Q) = b Q) /\
    (!fa. fa IN cbd_arch_algebra l chis
          ==> ch(\x. if x IN group_carrier
                             (general_linear_group(infinite_adele_ring l))
                     then fa(ring_matrix_map
                               (infinite_adele_transport (l,l) sg) x)
                     else Cx(&0)) = ch fa)`;;

(* Some factor that the companion accepts acts by a nonzero scalar           *)
(* (cbd_arch_accepted k: the elements of the archimedean algebra of the      *)
(* K-types cbd_ktypes k that are bi-invariant under the full maximal compact *)
(* groups and, when k has more than one infinite place, are finite sums of   *)
(* pure tensors). The relation of tables (cbd_table_lift) speaks of accepted *)
(* factors only. The clause can hold only if the central character is        *)
(* trivial on the complex numbers of absolute value 1 at the complex places. *)
(* The argument chis is not used (every statement has cbd_ktypes k there).   *)

let cbd_table_spherical = new_definition
 `cbd_table_spherical (k:A ring)
     (chis:((A->real)->complex^2^2->complex)->bool)
     (ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex),
      chi:(A->real)->complex^2^2->complex,
      ch:(((A->complex)->complex)^2^2->complex)->complex) <=>
    ?fa. fa IN cbd_arch_accepted k /\ ~(ch fa = Cx(&0))`;;

let cbd_table_base_change = new_definition
 `cbd_table_base_change (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (chisk:((A->real)->complex^2^2->complex)->bool)
     (chisl:((B->real)->complex^2^2->complex)->bool)
     (tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#
         ((((A->complex)->complex)^2^2->complex)->complex))
     (tbl:((B->bool)#((B->bool)->complex)#((B->bool)->complex))#
          ((B->real)->complex^2^2->complex)#
          ((((B->complex)->complex)^2^2->complex)->complex)) <=>
    ?sl. FINITE sl /\ cbd_table_lift (k,l) h sg chisk chisl sl tb tbl`;;

let cbd_table_simple = new_definition
 `cbd_table_simple (k:A ring) xi
     (chis:((A->real)->complex^2^2->complex)->bool)
     (tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#
         ((((A->complex)->complex)^2^2->complex)->complex)) <=>
    !U s alpha beta s0.
       cbd_level k s U /\ is_slab_fundamental_domain k alpha beta s0
       ==> cbd_class_simple k chis U s
             (cbd_class_space k s0 xi U s chis tb)`;;

(* ------------------------------------------------------------------------- *)
(* Bundles of hypotheses.                                                    *)
(* ------------------------------------------------------------------------- *)

let cbd_cyclic_extension = new_definition
 `cbd_cyclic_extension (k:A ring,l:B ring) (h:A->B) (sg:B->B) <=>
    number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
    galois_extension (k,l) h /\ prime(extension_degree (k,l) h) /\
    sg IN group_carrier(galois_group (k,l) h) /\
    subgroup_generated (galois_group (k,l) h) {sg} = galois_group (k,l) h`;;

(* The two kinds of extensions at infinity for which matching of archimedean *)
(* factors is available: k without real places, with a ring homomorphism of  *)
(* l into the infinite adeles of k over k (the infinite places split:        *)
(* LS_K3); or k with one infinite place, real, under l of degree 2 without   *)
(* real place (the place C over R: CR_ARCH_BASE_CHANGE). The two cyclic      *)
(* descents have K6 over K and K over the rationals.                         *)

let cbd_arch_kind = new_definition
 `cbd_arch_kind (k:A ring,l:B ring) (h:A->B) <=>
    real_infinite_places k = {} /\
    (?iota. arch_algebra_embedding (k,l) h iota) \/
    (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
    extension_degree (k,l) h = 2 /\ real_infinite_places l = {}`;;

let cbd_measure_data = new_definition
 `cbd_measure_data (k:A ring) (alpha:real) (beta:real)
     (s0:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (nuz:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
     omega <=>
    is_slab_fundamental_domain k alpha beta s0 /\
    haar_measure (unit_group(adele_ring k)) (idele_topology k) nuz /\
    fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) nuz
                       omega`;;

let cbd_comparison_levels = new_definition
 `cbd_comparison_levels (k:A ring,l:B ring) (h:A->B) (sg:B->B) (u:A->bool)
     (s:(A->bool)->bool)
     (Uk:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (Ul:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool) <=>
    cbd_level k s Uk /\
    cbd_level l (cbd_primes_above (k,l) h s) Ul /\
    (!g. g IN Ul ==> sigma_adelic_act l sg g IN Ul) /\
    u IN s /\
    prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
    cbd_iwahori_at k u Uk /\
    (!w. w IN prime_fibre (k,l) h u ==> cbd_iwahori_at l w Ul) /\
    (!p Q. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
           ~(p IN s) /\ Q IN prime_fibre (k,l) h p
           ==> ramification_index (ring_of_integers k,ring_of_integers l) h Q
               = 1)`;;

let cbd_test_fn_above = new_definition
 `cbd_test_fn_above (k:A ring,l:B ring) (h:A->B)
     (chis:((B->real)->complex^2^2->complex)->bool)
     (U:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool)
     (s:(A->bool)->bool)
     (ph:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex) <=>
    ?(m:num) pj.
       (!j. j < m ==> cbd_pure_test_fn_above (k,l) h chis U s (pj j)) /\
       ph = (\g. vsum {j | j < m} (\j. pj j g))`;;

(* ------------------------------------------------------------------------- *)
(* The regular Iwahori function and the supports away from a prime.          *)
(* ------------------------------------------------------------------------- *)

let cbd_regular_iwahori = new_definition
 `cbd_regular_iwahori (k:A ring) (u:A->bool) (n:num) =
    hecke_indicator
      (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
      (cbd_iwahori k u) complex_ring
      (ring_mat2
        (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers k) u))
          (ring_fractionate (adic_completion_ring (ring_of_integers k) u)
             {a | ring_regular
                   (adic_completion_ring (ring_of_integers k) u) a}
             (@wq. ring_irreducible
                     (adic_completion_ring (ring_of_integers k) u) wq))
          n)
        (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) u)))
        (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) u)))
        (ring_1
          (fraction_ring(adic_completion_ring (ring_of_integers k) u))))`;;

(* ------------------------------------------------------------------------- *)
(* The operators of the Iwahori Hecke algebra at a prime u on the functions  *)
(* on GL2 of the adeles: right convolution at u (the integral of v(g x)      *)
(* against local_haar k u, x embedded at u) with the indicator of a double   *)
(* coset of the Iwahori group I = cbd_iwahori k u, divided by the volume of  *)
(* I. cbd_iwahori_s: the double coset I w I of the Weyl element w;           *)
(* cbd_iwahori_om: the double coset I om I = om I of om = [0 1; pi 0], which *)
(* normalizes I; cbd_iwahori_u = S o Om, the operator of the double coset of *)
(* w om = diag(pi,1) (the element of cbd_regular_iwahori k u 1). On a        *)
(* function v that is right invariant under the Iwahori group at u,          *)
(* cbd_iwahori_s k u v g is the sum of the q translates v(g x), x through    *)
(* representatives of I w I / I, and cbd_iwahori_om k u v g = v(g om): the   *)
(* action of the Iwahori Hecke algebra of FLT/localgl2iwahori.ml, with       *)
(* S S = (q - 1) S + q, Om Om = the translation by the scalar pi. No choice  *)
(* of representatives; the values are 0 off GL2 of the adeles, as those of   *)
(* the members of a class space.                                             *)
(* ------------------------------------------------------------------------- *)

let cbd_iwahori_s = new_definition
 `cbd_iwahori_s (k:A ring) (u:A->bool)
     (v:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
    \g. if g IN group_carrier(general_linear_group(adele_ring k))
        then inv(Cx(measure_value (local_haar k u) (cbd_iwahori k u))) *
             measure_integral (local_haar k u)
               (\x. v(ring_matrix_mul (adele_ring k) g
                        (finite_gl_embedding k
                          (local_gl_embedding (ring_of_integers k) u x))) *
                    hecke_indicator
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) u)))
                      (cbd_iwahori k u) complex_ring
                      (ring_mat2
                        (ring_0
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) u)))
                        (ring_1
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) u)))
                        (ring_1
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) u)))
                        (ring_0
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) u))))
                      x)
        else Cx(&0)`;;

let cbd_iwahori_om = new_definition
 `cbd_iwahori_om (k:A ring) (u:A->bool)
     (v:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
    \g. if g IN group_carrier(general_linear_group(adele_ring k))
        then inv(Cx(measure_value (local_haar k u) (cbd_iwahori k u))) *
             measure_integral (local_haar k u)
               (\x. v(ring_matrix_mul (adele_ring k) g
                        (finite_gl_embedding k
                          (local_gl_embedding (ring_of_integers k) u x))) *
                    hecke_indicator
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) u)))
                      (cbd_iwahori k u) complex_ring
                      (ring_mat2
                        (ring_0
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) u)))
                        (ring_1
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) u)))
                        (ring_fractionate
                          (adic_completion_ring (ring_of_integers k) u)
                          {a | ring_regular
                                 (adic_completion_ring (ring_of_integers k) u)
                                 a}
                          (@wq. ring_irreducible
                                  (adic_completion_ring
                                    (ring_of_integers k) u)
                                  wq))
                        (ring_0
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) u))))
                      x)
        else Cx(&0)`;;

let cbd_iwahori_u = new_definition
 `cbd_iwahori_u (k:A ring) (u:A->bool)
     (v:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) =
    cbd_iwahori_s k u (cbd_iwahori_om k u v)`;;

let cbd_support_off = new_definition
 `cbd_support_off (k:A ring) (su:(A->bool)->bool)
     (c:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    !g. ~(f g = Cx(&0))
        ==> ?g'. g' IN c /\
                 (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                        ==> FST(g$i$j) = FST(g'$i$j)) /\
                 (!p. ~(p IN su) ==> local_at k p g = local_at k p g')`;;

(* ------------------------------------------------------------------------- *)
(* The kernel with central character; the element of an annihilator.         *)
(* ------------------------------------------------------------------------- *)

let cbd_kernel = new_definition
 `cbd_kernel (k:A ring)
     (nuz:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))measure_space)
     omega xi f x y =
    measure_integral (restrict_measure nuz omega)
      (\z. xi z *
           adelic_kernel k f x
             (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k) z) y))`;;

let cbd_annihilator_element = new_definition
 `cbd_annihilator_element (k:A ring)
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (M:A->bool) (a:A) <=>
    ring_ideal (ring_of_integers k) M /\ ~(M = {ring_0 k}) /\
    adelic_principal_level k M INTER finite_adelic_gl_subgroup k SUBSET U /\
    a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
    ring_sub k a (ring_1 k) IN M /\
    (!e. e IN real_embeddings k ==> &0 < Re(e a))`;;

(* ------------------------------------------------------------------------- *)
(* Rankin-Selberg local factors. (The unordered products over the primes are *)
(* family_products of Multivariate/family_sums.ml; the convolution of        *)
(* archimedean test factors is defined with the partners at infinity.)       *)
(* ------------------------------------------------------------------------- *)

let cbd_rs_factor = new_definition
 `cbd_rs_factor (a1:complex) (b1:complex) (a2:complex) (b2:complex)
                (x:complex) =
    inv(Cx(&1) - a1 * cnj a2 * x +
        (a1 pow 2 * cnj b2 + cnj a2 pow 2 * b1 - Cx(&2) * b1 * cnj b2) *
        x pow 2 -
        a1 * cnj a2 * b1 * cnj b2 * x pow 3 +
        b1 pow 2 * cnj b2 pow 2 * x pow 4)`;;

(* ------------------------------------------------------------------------- *)
(* The lower side of the comparison: the primes of an element, spherical     *)
(* functions and their designated partners at an unramified prime, the unit  *)
(* function of a level, the companion (f -> f * D) through its pieces, the   *)
(* designated partner of the companion, the element of an annihilator for    *)
(* both fields, the matching pairs of the class identity.                    *)
(* ------------------------------------------------------------------------- *)

(* A Hecke character that is real and positive on the ideles with finite     *)
(* part 1 (the hypothesis of the nonvanishing of the scalar of the           *)
(* companion).                                                               *)

let cbd_xi_positive = new_definition
 `cbd_xi_positive (k:A ring)
     (xi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) <=>
    !z. ring_unit (adele_ring k) z /\
        SND z = ring_1(finite_adele_ring(ring_of_integers k))
        ==> real(xi z) /\ &0 < Re(xi z)`;;

let cbd_ann_primes = new_definition
 `cbd_ann_primes (k:A ring) (a:A) =
    {p | prime_ideal (ring_of_integers k) p /\ a IN p}`;;

let cbd_local_spherical = new_definition
 `cbd_local_spherical (k:A ring) (p:A->bool) =
    hecke_functions
      (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
      (local_integral_set k p) complex_ring`;;

let cbd_semilocal_spherical = new_definition
 `cbd_semilocal_spherical (k:A ring,l:B ring) (h:A->B) (p:A->bool) =
    hecke_functions
      (general_linear_group (completion_fibre (k,l) h p))
      (semilocal_integral_set (k,l) h p) complex_ring`;;

(* The tensor over the primes above p of local functions, as a function on   *)
(* GL2 of the fibre ring (zero off the group).                               *)

let cbd_fibre_tensor = new_definition
 `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) (p:A->bool)
     (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) =
    \g:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2.
       if g IN group_carrier(general_linear_group(completion_fibre (k,l) h p))
       then cproduct (prime_fibre (k,l) h p)
              (\Q. x Q (ring_matrix_map (\y. y Q) g))
       else Cx(&0)`;;

(* The designated partner at a finite prime of a spherical function over l:  *)
(* THE spherical function over k that matches it (unique: LP_PARTNER_UNIQUE; *)
(* at an inert prime the image under the base change homomorphism of li6, at *)
(* a split prime the convolution of the components: LS_SPLIT_SPHERICAL).     *)

let cbd_local_partner = new_definition
 `cbd_local_partner (k:A ring,l:B ring) (h:A->B) (sg:B->B) (p:A->bool)
     (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)
     (y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) <=>
    x IN cbd_semilocal_spherical (k,l) h p /\
    y IN cbd_local_spherical k p /\
    are_matching_local (k,l) h p sg x y`;;

(* Convolution of local test functions for the measure of matching.          *)

let cbd_local_convolution = new_definition
 `cbd_local_convolution (k:A ring) (p:A->bool)
     (f1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) =
    \x. if x IN group_carrier
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) p)))
        then measure_integral (local_haar k p)
               (\y. f1 y *
                    f2(ring_matrix_mul
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) p))
                         (group_inv
                           (general_linear_group
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers k) p)))
                           y)
                         x))
        else Cx(&0)`;;

(* The unit function of a level with a given archimedean factor.             *)

let cbd_level_unit = new_definition
 `cbd_level_unit (k:A ring)
     (U:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (fa:((A->complex)->complex)^2^2->complex) =
    \g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       if g IN group_carrier(general_linear_group(adele_ring k)) /\
          finite_gl_embedding k
            ((lambda i j. SND(g$i$j)):
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) IN U
       then fa((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2)
       else Cx(&0)`;;

(* The companion of a pure tensor f with factorization (fa,ff,fs) over s,    *)
(* built from pieces: a number m, spherical functions dp j p at the primes   *)
(* of a and maps da j of archimedean factors (j < m). The j-th term has the  *)
(* components of f outside the primes of a and infinity, fs p * dp j p at    *)
(* the primes of a and da j fa at infinity; the companion is their sum.      *)

let cbd_companion_terms = new_definition
 `cbd_companion_terms (k:A ring) (a:A) (m:num)
     (dp:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (da:num->(((A->complex)->complex)^2^2->complex)->
         ((A->complex)->complex)^2^2->complex)
     (s:(A->bool)->bool)
     (fa:((A->complex)->complex)^2^2->complex)
     (ff:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (fj:num->(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (f':(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    is_unit_factorization k s f fa ff fs /\
    fa IN cbd_arch_accepted k /\
    (!p. p IN cbd_ann_primes k a
         ==> p IN s /\ fs p IN cbd_local_spherical k p) /\
    (!j. j < m
         ==> (!g. ~(g IN group_carrier(general_linear_group(adele_ring k)))
                  ==> fj j g = Cx(&0)) /\
             ?ff'. is_unit_factorization k s (fj j) (da j fa) ff'
                     (\p. if a IN p
                          then hecke_convolution
                                 (general_linear_group
                                   (fraction_ring
                                     (adic_completion_ring
                                        (ring_of_integers k) p)))
                                 (local_integral_set k p) complex_ring
                                 (fs p) (dp j p)
                          else fs p)) /\
    f' = (\g. vsum {j | j < m} (\j. fj j g))`;;

let cbd_companion_from = new_definition
 `cbd_companion_from (k:A ring) (a:A) (m:num)
     (dp:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (da:num->(((A->complex)->complex)^2^2->complex)->
         ((A->complex)->complex)^2^2->complex)
     (s:(A->bool)->bool)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (f':(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    ?fa ff fs fj. cbd_companion_terms k a m dp da s fa ff fs f fj f'`;;

(* THE PIECES OF THE COMPANION, WRITTEN OUT. Notation: P = cbd_ann_primes k  *)
(* a, h_p the                                                                *)
(* valuation of a at p, |a|_v = v a the absolute value of a at the infinite  *)
(* place v (a place is the function x |-> norm(g x) of an embedding g), gam  *)
(* = the inverse of the product of the |a|_v over the infinite places (the   *)
(* inverse square root of the norm of a for a field without real places),    *)
(* NN = 2^(CARD P + the number of infinite places). The companion is the     *)
(* norm, over the NN sign patterns e, of 1 - gam m_e, expressed by the power *)
(* sums of the m_e, which are pure tensors:                                  *)
(*   the sum, over the compositions [i1;..;ir] (lists of parts >= 1) of the  *)
(*   numbers n <= NN, of prod_t (-(gam^i_t) / (i_t + .. + i_r)) times the    *)
(*   term with the pieces of i1, .., ir applied                              *)
(* (Newton's identities solved: D_0 = 1, n D_n = -(sum over i = 1..n of      *)
(* gam^i P_i D_(n-i)), and the companion is the sum of the D_n; there are    *)
(* 2^NN compositions). The piece of i is, at a prime p of P, the convolution *)
(* with the power sum pw_p(i h_p) of the spherical Hecke algebra and, at an  *)
(* infinite place v, the wave operator of FLT/cbd_real_wave.ml with the      *)
(* parameter i log |a|_v, applied in the variable at v and read at           *)
(* |a|_v^(-i/2) times the component at v. On the horocycle kernels these     *)
(* are the power sums y(.,0)^i + y(.,1)^i of the left translations           *)
(*   y(p,0) = diag(a,1)^-1 at p,        y(p,1) = N(p)^h_p diag(1,a)^-1 at p, *)
(*   y(v,0) = |a|_v diag(a,1)^-1 at v,  y(v,1) = |a|_v^-1 diag(1,a)^-1 at v, *)
(* and gam times the product of the y(.,0) is the translation by the inverse *)
(* of diag(a,1) at the places of P and at infinity. The statements           *)
(* for these constants are ANN_COMP_PIECES, ANN_COMP_EXISTS (C0),            *)
(* ANN_COMP_ANNIHILATED (C1), ANN_COMP_CONV (C2), ANN_COMP_CLASS (C3),       *)
(* ANN_COMP_NONZERO.                                                         *)

(* The power sums of the spherical Hecke algebra at p (the pw of             *)
(* LP_POWER_SUM_CLASS and of INERT_HECKE_BASE_CHANGE_MATCHING, for the       *)
(* chosen irreducible element): twice the unit, the indicator of the double  *)
(* coset of diag(pi,1), and pw(n+2) = pw 1 * pw(n+1) - q (R * pw n) with R   *)
(* the indicator of the scalar pi and q the cardinality of the residue       *)
(* field. The recursion is written for the pairs (pw n, pw(n+1)) (define     *)
(* does not accept a two-step recursion whose values are functions); the     *)
(* three clauses are ANN_POWER_SUM_CLAUSES. For 1 <= n the constant term of  *)
(* pw n is q^n at (n,0) and 1 at (0,n), and pw n acts on a class by the      *)
(* power sum satake_pow n of its parameters.                                 *)

let cbd_hecke_power_pair = new_recursive_definition num_RECURSION
 `cbd_hecke_power_pair (k:A ring) (p:A->bool) 0 =
    ((\x. Cx(&2) *
          hecke_indicator
            (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
            (local_integral_set k p) complex_ring
            (group_id
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) p)))) x),
     hecke_indicator
       (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
       (local_integral_set k p) complex_ring
       (ring_mat2
         (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
            {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}
            (@wq. ring_irreducible
                    (adic_completion_ring (ring_of_integers k) p) wq))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) p)))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) p)))
         (ring_1
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))))) /\
  cbd_hecke_power_pair k p (SUC n) =
    (SND(cbd_hecke_power_pair k p n),
     (\x. hecke_convolution
            (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
            (local_integral_set k p) complex_ring
            (hecke_indicator
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (local_integral_set k p) complex_ring
              (ring_mat2
                (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) p)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) p) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) p) wq))
                (ring_0
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))
                (ring_0
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))
                (ring_1
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))))
            (SND(cbd_hecke_power_pair k p n)) x -
          Cx(&(CARD(ring_carrier
                     (quotient_ring
                       (adic_completion_ring (ring_of_integers k) p)
                       (ideal_generated
                         (adic_completion_ring (ring_of_integers k) p)
                         {@wq. ring_irreducible
                                 (adic_completion_ring (ring_of_integers k) p)
                                 wq}))))) *
          hecke_convolution
            (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
            (local_integral_set k p) complex_ring
            (hecke_indicator
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (local_integral_set k p) complex_ring
              (ring_mat2
                (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) p)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) p) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) p) wq))
                (ring_0
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))
                (ring_0
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))
                (ring_fractionate
                   (adic_completion_ring (ring_of_integers k) p)
                   {a | ring_regular
                          (adic_completion_ring (ring_of_integers k) p) a}
                   (@wq. ring_irreducible
                           (adic_completion_ring (ring_of_integers k) p)
                           wq))))
            (FST(cbd_hecke_power_pair k p n)) x))`;;

let cbd_hecke_power_sum = new_definition
 `cbd_hecke_power_sum (k:A ring) (p:A->bool) (n:num) =
    FST(cbd_hecke_power_pair k p n)`;;

(* The wave operator of FLT/cbd_real_defs.ml in the variable at the          *)
(* infinite place v of a function on GL2 of the infinite adeles, read at r   *)
(* times the component at v: at a point x of GL2 the function of one complex *)
(* matrix m that is fa at x with m in the place of its component at v (m at  *)
(* the embedding of v, its conjugate at the conjugate embedding; 0 at the    *)
(* singular matrices) goes through cbd_real_wave c and is evaluated at r     *)
(* times the component of x at v. On a pure tensor it acts on the factor at  *)
(* v; the twisted split transform at (a1,a2) of that factor becomes          *)
(* r^-2 times the sum of the transforms at (r^2 exp c a1, r^2 exp(-c) a2)    *)
(* and at (r^2 exp(-c) a1, r^2 exp c a2).                                    *)

let cbd_arch_wave = new_definition
 `cbd_arch_wave (k:A ring) (v:A->real) (c:real) (r:real)
     (fa:((A->complex)->complex)^2^2->complex) =
    \x:((A->complex)->complex)^2^2.
       if x IN group_carrier(general_linear_group(infinite_adele_ring k))
       then cbd_real_wave c
              (\m:complex^2^2.
                 if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
                 else fa((lambda i j.
                            RESTRICTION (complex_embeddings k)
                              (\em. if em = infinite_place_embedding k v
                                    then m$i$j
                                    else if em =
                                            RESTRICTION (ring_carrier k)
                                              (cnj o
                                               infinite_place_embedding k v)
                                    then cnj(m$i$j)
                                    else (x$i$j) em))
                         :((A->complex)->complex)^2^2))
              ((lambda i j. Cx r * (x$i$j) (infinite_place_embedding k v))
               :complex^2^2)
       else Cx(&0)`;;

(* The piece of i at infinity: the wave operators with the parameters        *)
(* i log |a|_v, read at |a|_v^(-i/2) times the component, at all infinite    *)
(* places v (in the order of a list of the places; on the factors that the   *)
(* companion accepts the order does not matter).                             *)

let cbd_comp_wave = new_definition
 `cbd_comp_wave (k:A ring) (a:A) (i:num)
     (fa:((A->complex)->complex)^2^2->complex) =
    ITLIST (\(v:A->real) fb.
              cbd_arch_wave k v (&i * log(v a)) (inv(sqrt(v a)) pow i) fb)
           (list_of_set (infinite_places k)) fa`;;

(* The compositions of the numbers n <= NN, in a list without repetition:    *)
(* the terms of the companion.                                               *)

let cbd_comp_list = new_definition
 `cbd_comp_list (k:A ring) (a:A) =
    list_of_set
      {l:num list |
       ALL (\i. 1 <= i) l /\
       ITLIST (\i n. i + n) l 0 <=
       2 EXP (CARD(cbd_ann_primes k a) + CARD(infinite_places k))}`;;

(* The pieces as constants: the number of terms; at a prime p of a the       *)
(* convolution product of the power sums pw_p(i h_p) over the parts i of the *)
(* j-th composition; at infinity the coefficient of the j-th composition     *)
(* times the composite of the pieces of its parts; and the scalar by which   *)
(* the companion acts on the class of a table ((N,ea,eb),chi,ch): the sum    *)
(* over the terms of the products of the power sums satake_pow (i h_p) of    *)
(* the parameters at the primes of a, times the scalar of the archimedean    *)
(* map on ch (the ratio of the values of ch at the image of an accepted      *)
(* factor on which ch is not 0 and at that factor).                          *)

let cbd_comp_card = new_definition
 `cbd_comp_card (k:A ring) (a:A) = LENGTH(cbd_comp_list k a)`;;

let cbd_comp_fin = new_definition
 `cbd_comp_fin (k:A ring) (a:A) (j:num) (p:A->bool) =
    ITLIST (\i y. hecke_convolution
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) p)))
                    (local_integral_set k p) complex_ring
                    (cbd_hecke_power_sum k p
                       (i * num_of_int
                              (dedekind_valuation
                                 (ring_of_integers k,k) I p a)))
                    y)
           (EL j (cbd_comp_list k a))
           (hecke_indicator
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
              (local_integral_set k p) complex_ring
              (group_id
                (general_linear_group
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) p)))))`;;

let cbd_comp_arch = new_definition
 `cbd_comp_arch (k:A ring) (a:A) (j:num)
     (fa:((A->complex)->complex)^2^2->complex) =
    \x:((A->complex)->complex)^2^2.
       Cx(FST(ITLIST
               (\i cs. (--(inv(product (infinite_places k) (\v. v a)) pow i) /
                        &(i + SND cs) * FST cs,
                        i + SND cs))
               (EL j (cbd_comp_list k a)) (&1,0))) *
       ITLIST (\i fb. cbd_comp_wave k a i fb) (EL j (cbd_comp_list k a)) fa
         x`;;

let cbd_comp_scalar = new_definition
 `cbd_comp_scalar (k:A ring) (a:A)
     ((N:A->bool,ea:(A->bool)->complex,eb:(A->bool)->complex),
      chi:(A->real)->complex^2^2->complex,
      ch:(((A->complex)->complex)^2^2->complex)->complex) =
    vsum {j | j < cbd_comp_card k a}
      (\j. cproduct (cbd_ann_primes k a)
             (\p. ITLIST
                    (\i z. satake_pow complex_ring
                             (i * num_of_int
                                    (dedekind_valuation
                                       (ring_of_integers k,k) I p a))
                             (ea p) (eb p) * z)
                    (EL j (cbd_comp_list k a)) (Cx(&1))) *
           ch(cbd_comp_arch k a j
                (@fa. fa IN cbd_arch_accepted k /\ ~(ch fa = Cx(&0)))) /
           ch(@fa. fa IN cbd_arch_accepted k /\ ~(ch fa = Cx(&0))))`;;

(* The companion.                                                            *)

let cbd_companion = new_definition
 `cbd_companion (k:A ring) (a:A) (s:(A->bool)->bool)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (f':(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    cbd_companion_from k a (cbd_comp_card k a) (cbd_comp_fin k a)
      (cbd_comp_arch k a) s f f'`;;

(* A table is seen by the companion of a: the scalar is not 0.               *)

let cbd_seen_by = new_definition
 `cbd_seen_by (k:A ring) (a:A)
     (tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#
         ((((A->complex)->complex)^2^2->complex)->complex)) <=>
    ~(cbd_comp_scalar k a tb = Cx(&0))`;;

(* Regular above u (twisted side). On the support the component at w0 lies   *)
(* in the Iwahori double coset of diag(pi^n,1) (the support of the regular   *)
(* Iwahori function of l at w0), and the components at the other primes      *)
(* above u lie in the Iwahori groups.                                        *)

let cbd_regular_above = new_definition
 `cbd_regular_above (k:A ring,l:B ring) (h:A->B) (u:A->bool) (w0:B->bool)
     (n:num)
     (ph:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex) <=>
    w0 IN prime_fibre (k,l) h u /\
    !g. g IN group_carrier(general_linear_group(adele_ring l)) /\
        ~(ph g = Cx(&0))
        ==> ~(cbd_regular_iwahori l w0 n (local_at l w0 g) = Cx(&0)) /\
            !w. w IN prime_fibre (k,l) h u /\ ~(w = w0)
                ==> local_at l w g IN cbd_iwahori l w`;;

(* The designated partner of the companion. ph and f are pure tensors over l *)
(* and k with the factorizations (pa,pf,psl) over the primes above s and     *)
(* (fa,ff,fs) over s; pa is accepted, with designated partner fa, and at     *)
(* the primes of a the component of f is the designated partner of that of   *)
(* ph. ph' is the companion of ph for h a. fe is the sum of the pure tensors *)
(* with the components of f outside the primes of a and infinity, and with   *)
(* the designated partners of the components of the terms of ph' there.      *)
(* (No matching is asked at the other primes of s: the components there are  *)
(* common to all terms.)                                                     *)

let cbd_lower_companion = new_definition
 `cbd_lower_companion (k:A ring,l:B ring) (h:A->B) (sg:B->B) (a:A)
     (s:(A->bool)->bool)
     (pa:((B->complex)->complex)^2^2->complex)
     (pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex)
     (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
     (fa:((A->complex)->complex)^2^2->complex)
     (ff:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (ph:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
     (ph':(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
     (fe:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    ?pj ej faj dkj.
       cbd_companion_terms l (h a) (cbd_comp_card l (h a))
         (cbd_comp_fin l (h a)) (cbd_comp_arch l (h a))
         (cbd_primes_above (k,l) h s) pa pf psl ph pj ph' /\
       is_unit_factorization k s f fa ff fs /\
       cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
       (!p. p IN cbd_ann_primes k a
            ==> p IN s /\
                cbd_local_partner (k,l) h sg p
                  (cbd_fibre_tensor (k,l) h p psl) (fs p)) /\
       (!j. j < cbd_comp_card l (h a)
            ==> cbd_arch_partner (k,l) h sg (cbd_ktypes k)
                  (cbd_comp_arch l (h a) j pa) (faj j) /\
                (!p. p IN cbd_ann_primes k a
                     ==> cbd_local_partner (k,l) h sg p
                           (cbd_fibre_tensor (k,l) h p
                              (\Q. hecke_convolution
                                     (general_linear_group
                                       (fraction_ring
                                         (adic_completion_ring
                                            (ring_of_integers l) Q)))
                                     (local_integral_set l Q) complex_ring
                                     (psl Q) (cbd_comp_fin l (h a) j Q)))
                           (dkj j p)) /\
                (!g. ~(g IN group_carrier(general_linear_group(adele_ring k)))
                     ==> ej j g = Cx(&0)) /\
                ?ff'. is_unit_factorization k s (ej j) (faj j) ff'
                        (\p. if a IN p then dkj j p else fs p)) /\
       fe = (\g. vsum {j | j < cbd_comp_card l (h a)} (\j. ej j g))`;;

(* The element of an annihilator for a pair of levels: the conditions over   *)
(* k, the same over l for the image, and a unit at the bad primes (stated    *)
(* over l).                                                                  *)

let cbd_annihilator_pair = new_definition
 `cbd_annihilator_pair (k:A ring,l:B ring) (h:A->B) (s:(A->bool)->bool)
     (Uk:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (Ul:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool)
     (M:A->bool) (a:A) <=>
    cbd_annihilator_element k Uk M a /\
    (?Ml. cbd_annihilator_element l Ul Ml (h a)) /\
    (!Q. Q IN cbd_primes_above (k,l) h s ==> ~(h a IN Q))`;;

(* A table over l is seen from k: for every level over l and every modulus   *)
(* of k there is an element a of k, 1 modulo it, whose image is an element   *)
(* of an annihilator for the level, a unit at the bad primes, and such that  *)
(* the table is seen by the companion of h a. (xil, md and chis are not      *)
(* used: the scalar depends on the table only.)                              *)

let cbd_generic = new_definition
 `cbd_generic (k:A ring,l:B ring) (h:A->B)
     (xil:((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex)
     (md:real)
     (chis:((B->real)->complex^2^2->complex)->bool)
     (tb:((B->bool)#((B->bool)->complex)#((B->bool)->complex))#
         ((B->real)->complex^2^2->complex)#
         ((((B->complex)->complex)^2^2->complex)->complex)) <=>
    !U s M. cbd_level l s U /\
            ring_ideal (ring_of_integers k) M /\ ~(M = {ring_0 k})
            ==> ?a. a IN ring_carrier(ring_of_integers k) /\
                    ~(a = ring_0 k) /\
                    ring_sub k a (ring_1 k) IN M /\
                    (!e. e IN real_embeddings k ==> &0 < Re(e a)) /\
                    (?Ml. cbd_annihilator_element l U Ml (h a)) /\
                    (!Q. Q IN s ==> ~(h a IN Q)) /\
                    cbd_seen_by l (h a) tb`;;

(* The matching pairs of the class identity: finite sums of pairs of pure    *)
(* tensors over l and k (factorizations over the primes above s and over s)  *)
(* with an accepted archimedean factor over l and its designated partner     *)
(* over k, matching components at the primes of s, the Iwahori units at the  *)
(* primes above u and, at u, the Iwahori unit times the power deg - 1 of the *)
(* volume of the Iwahori group.                                              *)

let cbd_class_matching = new_definition
 `cbd_class_matching (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (Uk:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool)
     (Ul:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool)
     (u:A->bool) (s:(A->bool)->bool)
     (ph:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
     (f:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) <=>
    ?(m:num) pj fj.
       (!j. j < m
            ==> ?pa pf psl fa ff fs.
                  cbd_pure_test_fn l (cbd_ktypes l) Ul
                    (cbd_primes_above (k,l) h s) (pj j) /\
                  cbd_pure_test_fn k (cbd_ktypes k) Uk s (fj j) /\
                  is_unit_factorization l (cbd_primes_above (k,l) h s)
                    (pj j) pa pf psl /\
                  is_unit_factorization k s (fj j) fa ff fs /\
                  pa IN cbd_arch_accepted l /\
                  cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
                  (!p. p IN s
                       ==> are_matching_local (k,l) h p sg
                             (cbd_fibre_tensor (k,l) h p psl) (fs p)) /\
                  (!Q. Q IN prime_fibre (k,l) h u
                       ==> psl Q = cbd_regular_iwahori l Q 0) /\
                  fs u =
                  (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
                          (extension_degree (k,l) h - 1)) *
                       cbd_regular_iwahori k u 0 x)) /\
       ph = (\g. vsum {j | j < m} (\j. pj j g)) /\
       f = (\g. vsum {j | j < m} (\j. fj j g))`;;

(* ------------------------------------------------------------------------- *)
(* Statements about the tower Q0 < K < K6 < L of FLT/ltgalois.ml. A body is  *)
(* written with the free variables L, e and Q0f, Kf, K6f, Qrf, SEEDf;        *)
(* cbd_lt_statement body is                                                  *)
(*   !L e. (the hypotheses of LT_DIHEDRAL_FORM on L, e) ==> body             *)
(* with the fields and the complex seed written out.                         *)
(* ------------------------------------------------------------------------- *)

let cbd_lt_fields =
  [`subfield_generated (L:A ring) {}`,`Q0f:A ring`;
   `subfield_generated (L:A ring)
      (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))`,`Kf:A ring`;
   `subfield_generated (L:A ring)
      (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))`,`K6f:A ring`;
   `subfield_generated real_ring {}`,`Qrf:real ring`;
   `eigensystem_map lt_iota
      (lt_lift_trace_seed (L:A ring) (e:(A->A)->int^2^2) (lt_quat_h L e))`,
   `SEEDf:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`];;

let cbd_lt_hyp =
 `number_field (L:A ring) /\
  galois_extension(subfield_generated L {},L) I /\
  group_isomorphism
    (galois_group(subfield_generated L {},L) I,
     general_linear_group(integer_mod_ring 3)) (e:(A->A)->int^2^2) /\
  lt_det_dictionary_row L e`;;

let cbd_lt_statement (body:term) =
  list_mk_forall([`L:A ring`; `e:(A->A)->int^2^2`],
                 mk_imp(cbd_lt_hyp,vsubst cbd_lt_fields body));;

the_interface := cbd_defs_saved_interface;;
