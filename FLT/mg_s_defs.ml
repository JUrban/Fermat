(* ========================================================================= *)
(* The type of the weight one form of Langlands-Tunnell at the primes where  *)
(* the 3-torsion is ramified: THE DEFINITIONS, and the needs lines of the    *)
(* constants that the statements on these notions use. Nothing is proved in  *)
(* this file.                                                                *)
(*                                                                           *)
(* A TORUS SET (mgs_torus_set m xs a x0) is a finite set xs with an action a *)
(* of GL2(Z/m), transitive, and a base point x0 whose stabilizer is the      *)
(* group of the diagonal matrices. The two instances that occur: for a       *)
(* prime q the ordered pairs of distinct lines of F_q^2 (ml_line_pairs q of  *)
(* FLT/ml_aut_shapiro.ml, with mgs_pairs_act q and the base point            *)
(* ml_line_pairs_base q), and for a finite set sq of primes the product of   *)
(* these sets (mgs_pairs sq, mgs_pairs_acts sq, mgs_pairs_base sq; m the     *)
(* product of the primes). GL2(Z/m) acts on the functions on xs by           *)
(* mgs_fun_act m a xs: (s . ph)(x) = ph(s^-1 x), the form of cuspidal_ind    *)
(* and of ml_line_pairs_ind.                                                 *)
(*                                                                           *)
(* For a form f of weight k on Gamma_0(n m^2) with a character c modulo n (m *)
(* prime to n) and a torus set:                                              *)
(*   mgs_phi m n k c xs a x0 f z    the function on xs with the value        *)
(*       c(g22) * (f' |_k g^-1)(z) at g x0, g in Gamma_0(n), f'(z) = f(z/m)  *)
(*       (the slash is modular_slash of the library, the character is read   *)
(*       as in cusp_forms_character; mgs_lift chooses g);                    *)
(*   mgs_type m n k c xs a x0 f     the smallest GL2(Z/m)-submodule of the   *)
(*       complex functions on xs that holds all mgs_phi .. f z, z in the     *)
(*       upper half plane: "the type of f at m";                             *)
(*   mgs_cocycle m n xs a x0 f      for weight 2 and the trivial character:  *)
(*       g |-> the integral of mgs_phi .. f from i to g i (eperiod,          *)
(*       coordinate by coordinate, with the character chi_0 n), a            *)
(*       function on Gamma_0(n).                                             *)
(*                                                                           *)
(* Lattices and reductions. mgs_res_ring os kf pl: os is a subring of the    *)
(* complex numbers that is a discrete valuation ring, pl its residue map     *)
(* onto the field kf. mgs_lattice_reduction m xs a os kf pl wt vm ra: the    *)
(* submodule wt of the functions on xs has an os-lattice la, stable under    *)
(* GL2(Z/m), free with a basis that is a complex basis of wt, and a map u of *)
(* la onto the module vm over kf with the action ra, additive, semilinear    *)
(* over pl, equivariant, with kernel (ker pl) la: the hypotheses of          *)
(* ML_COEFF_REDUCE (FLT/ml_aut_coeff.ml) for the lattice la.                 *)
(* mgs_sq_module mm sa sb and mgs_sq_act mm sa sb act: the subquotient sa/sb *)
(* of a module mm with the induced action (for the augmentation and the      *)
(* constants of a permutation module it is permutation_heart_module).        *)
(* mgs_simple_type q wt: wt is a simple type at the prime q.                 *)
(* mgs_line_reduction q os kf pl wt: wt, a submodule of the functions on the *)
(* pairs of lines modulo q, has a lattice whose reduction is a subquotient   *)
(* sa/sb of the functions on the projective line over F_q with values in kf, *)
(* where sb = 0 (a submodule) or sa, sb are the functions of sum 0 and the   *)
(* constants (the heart). mgs_line_reduction_tw: the same with the action on *)
(* the subquotient twisted by mgs_quad q kf of the determinant, the          *)
(* quadratic character of the units modulo q with values in kf.              *)
(*                                                                           *)
(* Several primes. mgs_lines sq with mgs_lines_act sq: the product of the    *)
(* projective lines over F_q, q in sq (the projective line over Z/m).        *)
(* mgs_box sq wf: the functions on mgs_pairs sq all of whose partial         *)
(* functions in the coordinate q lie in wf q.                                *)
(*                                                                           *)
(* The Langlands-Tunnell data. mgs_chi3 n: the character chi_-3 as a         *)
(* Dirichlet character modulo a multiple n of 3. mgs_e1: the Eisenstein      *)
(* series of weight 1 and character chi_-3 by its q-expansion (coefficients  *)
(* e1_chi3); mgs_f0 m h = h(z) E1(m z). mgs_red2: the reduction of           *)
(* Z[sqrt -2] modulo sqrt -2. mgs_lt_data k w rb psi iota N1 f1 N b h: the   *)
(* 3-torsion representation rb of the curve w, the section psi, the newform  *)
(* f1 of weight one and level N1 of iota o psi o rb, the level N and the     *)
(* form h with its eigensystem b, the facts on the levels at the primes      *)
(* other than 3, and the clause on 9 | N. mgs_w1 q N1 f1: the type of f1 at  *)
(* a prime q whose square divides N1.                                        *)
(*                                                                           *)
(* Loading. The needs lines bring the constants of these definitions and of  *)
(* the statements on them: jonehyp.ml, mfnotions.ml and ltcond.ml (with      *)
(* ltlift.ml and ltgalois.ml: zsqrtd_ring, lt_red, chi_neg_three,            *)
(* formal_hecke_eigensystem), mf_modular_bridge.ml (hecke_newforms and the   *)
(* bridge to the forms of FLT), galrepcond.ml                                *)
(* (galois_rep_unipotent_on_inertia_at), mf_heckemaxthree.ml (e1_chi3),      *)
(* ml_aut_shapiro.ml (ml_line_pairs and ml_coeff_eigen),                     *)
(* ml_aut_modular_defs.ml (ml_res_modular), gl2_projective_line.ml (with     *)
(* dsresidualrep.ml: permutation_heart_module), mf_periods.ml (eperiod).     *)
(* The order of the lines and the calls of prioritize between them are       *)
(* chosen so that in a fresh load every file starts under the order of the   *)
(* numeral priorities under which a fresh load of the first of these lines   *)
(* that reads it starts it (the complex numbers last where that load has     *)
(* none yet). The last line reads no new file; the calls before it leave the *)
(* complex numbers on top. type_invention_error is off for the needs lines   *)
(* and on for the text of this file, which is read under prioritize_num with *)
(* every numeral typed; the interface and the flag are restored at the end.  *)
(* ========================================================================= *)

let mg_s_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/ltcond.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_modular_bridge.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckemaxthree.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_modular_defs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/gl2_projective_line.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_periods.ml";;
type_invention_error := mg_s_defs_saved_tie;;

let mg_s_defs_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Torus sets and the action on functions.                                   *)
(* ------------------------------------------------------------------------- *)

let mgs_fun_act = new_definition
 `mgs_fun_act m (a:int^2^2->P->P) (xs:P->bool) =
        \(s:int^2^2) (ph:P->A).
           RESTRICTION xs
            (\x. ph (a (ring_matrix_inv (integer_mod_ring m) s) x))`;;

let mgs_pairs_act = new_definition
 `mgs_pairs_act q =
        \(s:int^2^2) (pr:(int^2->bool)#(int^2->bool)).
           IMAGE (ring_matrix_vector_mul (integer_mod_ring q) s) (FST pr),
           IMAGE (ring_matrix_vector_mul (integer_mod_ring q) s) (SND pr)`;;

let mgs_torus_set = new_definition
 `mgs_torus_set m (xs:P->bool) (a:int^2^2->P->P) (x0:P) <=>
        FINITE xs /\
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        x0 IN xs /\
        (!x. x IN xs
             ==> ?s. s IN group_carrier
                           (general_linear_group (integer_mod_ring m)) /\
                     a s x0 = x) /\
        (!s. s IN group_carrier(general_linear_group (integer_mod_ring m))
             ==> (a s x0 = x0 <=>
                  s$1$2 = ring_0 (integer_mod_ring m) /\
                  s$2$1 = ring_0 (integer_mod_ring m)))`;;

(* ------------------------------------------------------------------------- *)
(* The map PHI, the type of a form and the cocycle of a form of weight 2.    *)
(* ------------------------------------------------------------------------- *)

let mgs_lift = new_definition
 `mgs_lift m n (a:int^2^2->P->P) (x0:P) (x:P) =
        @s. s IN congruence_subgroup_0 n /\
            a (ring_matrix_map (ring_of_int (integer_mod_ring m)) s) x0 = x`;;

let mgs_phi = new_definition
 `mgs_phi m n (k:int) (c:num->complex) (xs:P->bool) (a:int^2^2->P->P)
          (x0:P) (f:complex->complex) =
        \z. RESTRICTION xs
             (\x. c(num_of_int((mgs_lift m n a x0 x)$2$2 rem &n)) *
                  modular_slash k
                   (group_inv (special_linear_group integer_ring)
                              (mgs_lift m n a x0 x))
                   (\t. f(t / Cx(&m))) z)`;;

let mgs_type = new_definition
 `mgs_type m n (k:int) (c:num->complex) (xs:P->bool) (a:int^2^2->P->P)
           (x0:P) (f:complex->complex) =
        INTERS
         {wt | group_submodule complex_ring
                 (general_linear_group (integer_mod_ring m))
                 (product_module xs (\x:P. ring_module complex_ring))
                 (mgs_fun_act m a xs) wt /\
               !z. z IN upper_halfplane
                   ==> mgs_phi m n k c xs a x0 f z IN wt}`;;

let mgs_cocycle = new_definition
 `mgs_cocycle m n (xs:P->bool) (a:int^2^2->P->P) (x0:P)
              (f:complex->complex) =
        RESTRICTION (congruence_subgroup_0 n)
         (\s:int^2^2.
            RESTRICTION xs
             (\x. eperiod
                   (\z. mgs_phi m n (&2) (chi_0 n) xs a x0 f z x) s))`;;

(* ------------------------------------------------------------------------- *)
(* Discrete valuation rings inside the complex numbers, lattices and their   *)
(* reductions, subquotients.                                                 *)
(* ------------------------------------------------------------------------- *)

let mgs_res_ring = new_definition
 `mgs_res_ring (os:complex->bool) (kf:K ring) (pl:complex->K) <=>
        os subring_of complex_ring /\
        DVR (subring_generated complex_ring os) /\ field kf /\
        residue_map (subring_generated complex_ring os,kf) pl`;;

let mgs_lattice_reduction = new_definition
 `mgs_lattice_reduction m (xs:P->bool) (a:int^2^2->P->P)
        (os:complex->bool) (kf:K ring) (pl:complex->K)
        (wt:(P->complex)->bool) (vm:B group#(K->B->B)) (ra:int^2^2->B->B) <=>
        group_module kf (general_linear_group (integer_mod_ring m)) vm ra /\
        ?la bs (u:(P->complex)->B).
           la SUBSET wt /\
           submodule (subring_generated complex_ring os)
             (product_module xs (\x:P. ring_module complex_ring)) la /\
           FINITE bs /\
           module_basis (subring_generated complex_ring os)
             (subgroup_generated
               (FST(product_module xs (\x:P. ring_module complex_ring))) la,
              SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
           module_basis complex_ring
             (subgroup_generated
               (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
              SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
           (!s y. s IN group_carrier
                        (general_linear_group (integer_mod_ring m)) /\
                  y IN la
                  ==> mgs_fun_act m a xs s y IN la) /\
           group_homomorphism
             (subgroup_generated
               (FST(product_module xs (\x:P. ring_module complex_ring))) la,
              FST vm) u /\
           IMAGE u la = group_carrier(FST vm) /\
           (!d y. d IN os /\ y IN la
                  ==> u(SND(product_module xs
                             (\x:P. ring_module complex_ring)) d y) =
                      SND vm (pl d) (u y)) /\
           (!s y. s IN group_carrier
                        (general_linear_group (integer_mod_ring m)) /\
                  y IN la
                  ==> u(mgs_fun_act m a xs s y) = ra s (u y)) /\
           (!y. y IN la
                ==> (u y = group_id(FST vm) <=>
                     ?d z. d IN os /\ pl d = ring_0 kf /\ z IN la /\
                           y = SND(product_module xs
                                    (\x:P. ring_module complex_ring)) d z))`;;

(* A simple type at a prime q: a submodule of the complex functions on the   *)
(* pairs of lines modulo q that is irreducible, occurs once (every           *)
(* equivariant map of it into all functions is a multiple of the inclusion)  *)
(* and is not the trivial module.                                            *)
let mgs_simple_type = new_definition
 `mgs_simple_type q (wt:((int^2->bool)#(int^2->bool)->complex)->bool) <=>
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring q))
          (product_module (ml_line_pairs q)
             (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring))
          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) wt /\
        irreducible_group_module complex_ring
          (general_linear_group (integer_mod_ring q))
          (subgroup_generated
            (FST(product_module (ml_line_pairs q)
                  (\pr:(int^2->bool)#(int^2->bool).
                       ring_module complex_ring))) wt,
           SND(product_module (ml_line_pairs q)
                 (\pr:(int^2->bool)#(int^2->bool).
                      ring_module complex_ring)))
          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) /\
        (!e. group_module_homomorphism complex_ring
               (general_linear_group (integer_mod_ring q))
               ((subgroup_generated
                  (FST(product_module (ml_line_pairs q)
                        (\pr:(int^2->bool)#(int^2->bool).
                             ring_module complex_ring))) wt,
                 SND(product_module (ml_line_pairs q)
                       (\pr:(int^2->bool)#(int^2->bool).
                            ring_module complex_ring))),
                product_module (ml_line_pairs q)
                  (\pr:(int^2->bool)#(int^2->bool).
                       ring_module complex_ring))
               (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q),
                mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) e
             ==> ?d. !y. y IN wt
                         ==> e y =
                             SND(product_module (ml_line_pairs q)
                                  (\pr:(int^2->bool)#(int^2->bool).
                                       ring_module complex_ring)) d y) /\
        ~(!s y. s IN group_carrier
                      (general_linear_group (integer_mod_ring q)) /\
                y IN wt
                ==> mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q) s y =
                    y)`;;

let mgs_sq_module = new_definition
 `mgs_sq_module (mm:B group#(A->B->B)) (sa:B->bool) (sb:B->bool) =
        quotient_module (subgroup_generated (FST mm) sa,SND mm) sb`;;

let mgs_sq_act = new_definition
 `mgs_sq_act (mm:B group#(A->B->B)) (sa:B->bool) (sb:B->bool)
             (act:int^2^2->B->B) =
        group_quotient_module_action
          (subgroup_generated (FST mm) sa,SND mm) sb act`;;

let mgs_quad = new_definition
 `mgs_quad q (kf:K ring) =
        \d:int. if ?y. y IN ring_carrier(integer_mod_ring q) /\
                       ring_mul (integer_mod_ring q) y y = d
                then ring_1 kf else ring_neg kf (ring_1 kf)`;;

(* The reduction of a lattice of wt (functions on the pairs of lines modulo  *)
(* q) is a subquotient sa/sb of the functions on the projective line with    *)
(* values in kf: a submodule (sb = 0) or the heart (sa the functions of sum  *)
(* 0, sb the constants). In mgs_line_reduction the reduction map is          *)
(* equivariant for the action on the subquotient; in mgs_line_reduction_tw   *)
(* for that action twisted by the quadratic character of the determinant.    *)
let mgs_line_reduction = new_definition
 `mgs_line_reduction q (os:complex->bool) (kf:K ring) (pl:complex->K)
        (wt:((int^2->bool)#(int^2->bool)->complex)->bool) <=>
        ?sa sb.
           group_submodule kf (general_linear_group (integer_mod_ring q))
             (product_module (cuspidal_projline q)
                (\L:int^2->bool. ring_module kf))
             (cuspidal_ind q kf) sa /\
           group_submodule kf (general_linear_group (integer_mod_ring q))
             (product_module (cuspidal_projline q)
                (\L:int^2->bool. ring_module kf))
             (cuspidal_ind q kf) sb /\
           sb SUBSET sa /\
           (sb = {group_id(FST(product_module (cuspidal_projline q)
                                 (\L:int^2->bool. ring_module kf)))} \/
            sa = permutation_augmentation (cuspidal_projline q) kf /\
            sb = permutation_constants (cuspidal_projline q) kf) /\
           mgs_lattice_reduction q (ml_line_pairs q) (mgs_pairs_act q)
             os kf pl wt
             (mgs_sq_module
               (product_module (cuspidal_projline q)
                  (\L:int^2->bool. ring_module kf)) sa sb)
             (mgs_sq_act
               (product_module (cuspidal_projline q)
                  (\L:int^2->bool. ring_module kf)) sa sb
               (cuspidal_ind q kf))`;;

let mgs_line_reduction_tw = new_definition
 `mgs_line_reduction_tw q (os:complex->bool) (kf:K ring) (pl:complex->K)
        (wt:((int^2->bool)#(int^2->bool)->complex)->bool) <=>
        ?sa sb.
           group_submodule kf (general_linear_group (integer_mod_ring q))
             (product_module (cuspidal_projline q)
                (\L:int^2->bool. ring_module kf))
             (cuspidal_ind q kf) sa /\
           group_submodule kf (general_linear_group (integer_mod_ring q))
             (product_module (cuspidal_projline q)
                (\L:int^2->bool. ring_module kf))
             (cuspidal_ind q kf) sb /\
           sb SUBSET sa /\
           (sb = {group_id(FST(product_module (cuspidal_projline q)
                                 (\L:int^2->bool. ring_module kf)))} \/
            sa = permutation_augmentation (cuspidal_projline q) kf /\
            sb = permutation_constants (cuspidal_projline q) kf) /\
           mgs_lattice_reduction q (ml_line_pairs q) (mgs_pairs_act q)
             os kf pl wt
             (mgs_sq_module
               (product_module (cuspidal_projline q)
                  (\L:int^2->bool. ring_module kf)) sa sb)
             (\s y. SND(mgs_sq_module
                         (product_module (cuspidal_projline q)
                            (\L:int^2->bool. ring_module kf)) sa sb)
                       (mgs_quad q kf
                          (ring_matrix_det (integer_mod_ring q) s))
                       (mgs_sq_act
                         (product_module (cuspidal_projline q)
                            (\L:int^2->bool. ring_module kf)) sa sb
                         (cuspidal_ind q kf) s y))`;;

(* ------------------------------------------------------------------------- *)
(* Several primes: the products of the projective lines and of the sets of   *)
(* pairs of lines over a set sq of primes, and the box of a family of sets   *)
(* of functions.                                                             *)
(* ------------------------------------------------------------------------- *)

let mgs_lines = new_definition
 `mgs_lines (sq:num->bool) = cartesian_product sq (\q. cuspidal_projline q)`;;

let mgs_lines_act = new_definition
 `mgs_lines_act (sq:num->bool) =
        \(s:int^2^2) (y:num->int^2->bool).
           RESTRICTION sq
            (\q. IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                         (ring_matrix_map (ring_of_int (integer_mod_ring q))
                                          s))
                       (y q))`;;

let mgs_pairs = new_definition
 `mgs_pairs (sq:num->bool) = cartesian_product sq (\q. ml_line_pairs q)`;;

let mgs_pairs_acts = new_definition
 `mgs_pairs_acts (sq:num->bool) =
        \(s:int^2^2) (x:num->(int^2->bool)#(int^2->bool)).
           RESTRICTION sq
            (\q. mgs_pairs_act q
                  (ring_matrix_map (ring_of_int (integer_mod_ring q)) s)
                  (x q))`;;

let mgs_pairs_base = new_definition
 `mgs_pairs_base (sq:num->bool) = RESTRICTION sq (\q. ml_line_pairs_base q)`;;

let mgs_box = new_definition
 `mgs_box (sq:num->bool)
          (wf:num->((int^2->bool)#(int^2->bool)->complex)->bool) =
        {ph | ph IN group_carrier
                     (FST(product_module (mgs_pairs sq)
                           (\x:num->(int^2->bool)#(int^2->bool).
                                ring_module complex_ring))) /\
              !q x. q IN sq /\ x IN mgs_pairs sq
                    ==> RESTRICTION (ml_line_pairs q)
                         (\pr. ph (\r. if r = q then pr else x r)) IN wf q}`;;

(* ------------------------------------------------------------------------- *)
(* The data of Langlands-Tunnell.                                            *)
(* ------------------------------------------------------------------------- *)

let mgs_chi3 = new_definition
 `mgs_chi3 n =
        \j. if coprime(j,n) then Cx(real_of_int(chi_neg_three j))
            else Cx(&0)`;;

let mgs_e1 = new_definition
 `mgs_e1 =
        \z. infsum (from 0)
             (\j. Cx(real_of_int(e1_chi3 j)) * nome (&1) z pow j)`;;

let mgs_f0 = new_definition
 `mgs_f0 m (h:complex->complex) = \z. h z * mgs_e1 (Cx(&m) * z)`;;

let mgs_red2 = new_definition
 `mgs_red2 (x:int#int) = FST x rem &2`;;

let mgs_lt_data = new_definition
 `mgs_lt_data (k:A ring) (w:int#int#int#int#int)
        (rb:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
        (iota:int#int->complex) (N1:num) (f1:complex->complex)
        (N:num) (b:num->int#int) (h:complex->complex) <=>
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\ ec_mod_rep_irreducible k w 3 /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rb /\
        IMAGE rb (group_carrier(galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3)) /\
        (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
              ==> ring_matrix_det (integer_mod_ring 3) (rb sg) =
                  cyclotomic_character k 3 sg) /\
        (!l v m sg.
            prime l /\ ec_good_prime_for w l /\ ~(l = 3) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
            ==> ring_matrix_trace (integer_mod_ring 3) (rb sg) =
                ring_of_int (integer_mod_ring 3) (ec_ap w l)) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!y. y IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi y) = y) /\
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        ~(N1 = 0) /\ 3 divides N1 /\
        f1 IN hecke_newforms (&1) N1 /\
        f1 IN cusp_forms_character (&1) N1 (mgs_chi3 N1) /\
        (!p v m sg.
            prime p /\ ~(p divides N1) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p sg
            ==> qcoefficient (&1) f1 p =
                ring_matrix_trace complex_ring
                  (ring_matrix_map iota (psi(rb sg)))) /\
        (!q. prime q /\ ~(q = 3)
             ==> (q divides N1 <=>
                  ~galois_rep_unramified_at (subfield_generated k {},k) I
                     (general_linear_group (integer_mod_ring 3)) rb q) /\
                 (q divides N1
                  ==> q EXP 2 divides N1 /\ ~(q EXP 3 divides N1))) /\
        ~(N = 0) /\ N1 divides N /\
        (!q. prime q /\ q divides N DIV N1 ==> q = 3) /\
        formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
          (\l. if l divides N then (&0,&0) else (chi_neg_three l,&0)) b /\
        cusp_form 1 (congruence_subgroup_1 N) h /\
            (!j. qcoefficient (&1) h j = iota(b j)) /\
        (?cf. !z. z IN upper_halfplane
                  ==> h z = vsum {d | d divides N DIV N1}
                                 (\d. cf d * f1(Cx(&d) * z))) /\
        (!p v m sg.
            prime p /\ ~(p divides 3 * N) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p sg
            ==> b p = ring_matrix_trace (zsqrtd_ring(--(&2))) (psi(rb sg))) /\
        (3 EXP 2 divides N ==> ec_no_inertia_fixed_torsion k w 3)`;;

(* The type of the newform f1 of level N1 at a prime q with q^2 || N1.       *)
let mgs_w1 = new_definition
 `mgs_w1 q N1 (f1:complex->complex) =
        mgs_type q (N1 DIV q EXP 2) (&1) (mgs_chi3 (N1 DIV q EXP 2))
                 (ml_line_pairs q) (mgs_pairs_act q) (ml_line_pairs_base q)
                 f1`;;

the_interface := mg_s_defs_saved_interface;;
type_invention_error := mg_s_defs_saved_tie;;
