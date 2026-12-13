(* ========================================================================= *)
(* Archimedean adelic vocabulary for GL2 over the adeles and the infinite    *)
(* adeles of a number field: the inclusion of GL2 at an infinite place, the  *)
(* weight characters, smoothness, derivatives, the Casimir operators at a    *)
(* real place (right and left) and at a complex place (holomorphic and       *)
(* antiholomorphic), archimedean test factors and the archimedean matching   *)
(* of test factors.                                                          *)
(* Definitions only.                                                         *)
(*                                                                           *)
(* Definitions:                                                              *)
(*   arch_gl_incl_at                                                         *)
(*   arch_weight_char_real                                                   *)
(*   has_arch_character_at0                                                  *)
(*   arch_smooth_at                                                          *)
(*   arch_deriv_at (0 off differentiability, by a guard)                     *)
(*   arch_casimir_real                                                       *)
(*   arch_casimir_complex                                                    *)
(*   arch_casimir_bar_complex                                                *)
(*     (both at the embedding infinite_place_embedding k w of                *)
(*     arch_gl_incl_at, del = (D_X - i D_iX) / 2 and its conjugate as local  *)
(*     lets)                                                                 *)
(*   is_arch_test_factor (smoothness on                                      *)
(*     the open set GL2 of the infinite adeles as a family closed under all  *)
(*     directional derivatives, with continuous members)                     *)
(*   gl2_regular_semisimple                                                  *)
(*   twisted_coupled                                                         *)
(*   are_matching_on                                                         *)
(*   arch_haar_gl2 (a Haar measure by choice; the L side uses arch_haar_gl2  *)
(*     of L)                                                                 *)
(*   are_matching_arch (on GL2 of the                                        *)
(*     infinite adeles of L, the Galois twist z |-> z(e o sigma) and the     *)
(*     base change a |-> a(e o h) at each complex embedding e)               *)
(*                                                                           *)
(* Vocabulary of the statements: arch_algebra_embedding (a K-algebra map     *)
(* from L to the infinite adeles of K), arch_bi_invariant (bi-invariance     *)
(* under the row isometries at every complex embedding) and                  *)
(* left_casimir_real (the Casimir operator at a real place built from the    *)
(* left derivatives along t |-> f(m(-t) g)).                                 *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/cinfinity.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/twistedorbital.ml";;

let arch_gl_incl_at = new_definition
 `arch_gl_incl_at (k:A ring) (w:A->real) (c:complex^2^2) =
    (lambda i j.
       RESTRICTION (complex_embeddings k)
         (\g:A->complex.
            if g = infinite_place_embedding k w then c$i$j
            else if g = RESTRICTION (ring_carrier k)
                          (cnj o infinite_place_embedding k w)
            then cnj(c$i$j)
            else if i = j then Cx(&1) else Cx(&0)),
       (if i = j then ring_1 (finite_adele_ring (ring_of_integers k))
        else ring_0 (finite_adele_ring (ring_of_integers k))))
    :(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;;

let arch_weight_char_real = new_definition
 `arch_weight_char_real (n:int) (m:complex^2^2) =
    let z = complex(Re(m$1$1),Re(m$1$2)) in
    if &0 <= n then z pow num_of_int n else inv(z pow num_of_int(--n))`;;

let has_arch_character_at0 = new_definition
 `has_arch_character_at0 (k:A ring) (w:A->real) (chi:complex^2^2->complex)
     (f:((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex) <=>
    !(m:complex^2^2) g.
      (w IN real_infinite_places k ==> !i j. real(m$i$j)) /\
      complex_row_isometry m /\ ring_matrix_det complex_ring m = Cx(&1) /\
      g IN group_carrier(general_linear_group(adele_ring k))
      ==> f(ring_matrix_mul (adele_ring k) g (arch_gl_incl_at k w m)) =
          chi m * f g`;;

let arch_smooth_at = new_definition
 `arch_smooth_at (k:A ring) (w:A->real)
     (f:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex) <=>
    !g. g IN group_carrier(general_linear_group(adele_ring k))
        ==> smooth_on {x:real^4 | ~(det(ring_mat2 (x$1) (x$2) (x$3) (x$4)
                                          :real^2^2) = &0)}
              (\x:real^4.
                 f(ring_matrix_mul (adele_ring k) g
                     (arch_gl_incl_at k w
                       (ring_mat2 (Cx(x$1)) (Cx(x$2)) (Cx(x$3)) (Cx(x$4))))))`;;

let arch_deriv_at = new_definition
 `arch_deriv_at (k:A ring) (w:A->real) (d:real->complex^2^2)
     (f:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
    let q = \t:real^1. f(ring_matrix_mul (adele_ring k) g
                           (arch_gl_incl_at k w (d(drop t)))) in
    if q differentiable (at (lift(&0))) then vector_derivative q (at (lift(&0)))
    else Cx(&0)`;;

let arch_casimir_real = new_definition
 `arch_casimir_real (k:A ring) (w:A->real)
     (f:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex) =
    let dh = arch_deriv_at k w
               (\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t))))
    and de = arch_deriv_at k w
               (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
    and df = arch_deriv_at k w
               (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) in
    \g. --((Cx(&1 / &4) * dh (dh f) g - Cx(&1 / &2) * dh f g) +
           de (df f) g)`;;

let arch_casimir_complex = new_definition
 `arch_casimir_complex (k:A ring) (w:A->real)
     (f:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex) =
    let del = \(m:real->complex^2^2) (mi:real->complex^2^2)
               (q:((((A->complex)->complex)#
                    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                  ->complex)
               (g:(((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
               Cx(&1 / &2) *
               (arch_deriv_at k w m q g - ii * arch_deriv_at k w mi q g) in
    let mh = (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0)) (cexp(--Cx t)))
        and
        mih = (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                  (cexp(--(Cx t * ii)))) and
        me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1))) and
        mie = (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1))) and
        mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) and
        mif = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) in
    \g. --((Cx(&1 / &4) * del mh mih (del mh mih f) g -
            Cx(&1 / &2) * del mh mih f g) + del me mie (del mf mif f) g)`;;

let is_arch_test_factor = new_definition
 `is_arch_test_factor (l:B ring)
    (fa:((B->complex)->complex)^2^2->complex) <=>
    let top = (general_linear_topology (infinite_adele_ring l)
                (infinite_adele_topology l)
               :(((B->complex)->complex)^2^2)topology)
    and lin = \(x:((B->complex)->complex)^2^2) (u:((B->complex)->complex)^2^2)
              (s:real).
              (lambda i j. RESTRICTION (complex_embeddings l)
                 (\e. (x$i$j) e + Cx s * (u$i$j) e))
              :((B->complex)->complex)^2^2 in
    (?d. fa IN d /\
         !q. q IN d
             ==> continuous_map (top,euclidean) q /\
                 !u. (!i j. u$i$j IN ring_carrier(infinite_adele_ring l))
                     ==> (!x. x IN topspace top
                              ==> (\t:real^1. q(lin x u (drop t)))
                                  differentiable (at (lift(&0)))) /\
                         (\x. vector_derivative
                                (\t:real^1. q(lin x u (drop t)))
                                (at (lift(&0)))) IN d) /\
    (?c. compact_in top c /\
         !g. g IN topspace top /\ ~(g IN c) ==> fa g = Cx(&0))`;;

let arch_algebra_embedding = new_definition
 `arch_algebra_embedding (k:A ring,l:B ring) (h:A->B)
     (iota:B->(A->complex)->complex) <=>
    ring_homomorphism(l,infinite_adele_ring k) iota /\
    !x. x IN ring_carrier k ==> iota(h x) = infinite_adele_map k x`;;

let arch_bi_invariant = new_definition
 `arch_bi_invariant (l:B ring)
     (fa:((B->complex)->complex)^2^2->complex) <=>
    let gl = group_carrier(general_linear_group(infinite_adele_ring l))
             :(((B->complex)->complex)^2^2)->bool in
    let kc = {m | m IN gl /\
                  !e. e IN complex_embeddings l
                      ==> complex_row_isometry
                            ((lambda i j. (m$i$j) e):complex^2^2)} in
    !g m1 m2. g IN gl /\ m1 IN kc /\ m2 IN kc
              ==> fa(ring_matrix_mul (infinite_adele_ring l)
                       (ring_matrix_mul (infinite_adele_ring l) m1 g) m2) =
                  fa g`;;

let gl2_regular_semisimple = new_definition
 `gl2_regular_semisimple (r:A ring) (g:A^2^2) <=>
    ring_unit r (ring_sub r (ring_pow r (ring_matrix_trace r g) 2)
                  (ring_mul r (ring_of_num r 4) (ring_matrix_det r g)))`;;

let twisted_coupled = new_definition
 `twisted_coupled (gl:B group) (j:A->B) (y:B) (nu1:A measure_space)
     (nu2:B measure_space) <=>
    pushforward_measure
      (\t. group_mul gl (group_inv gl y) (group_mul gl t y))
      (group_carrier gl) nu2 =
    pushforward_measure j (group_carrier gl) nu1`;;

let are_matching_on = new_definition
 `are_matching_on (rk:A ring) (topk:A topology) (rl:B ring) (topl:B topology)
     (j:A->B) (s:B->B) (n:num) (mul2:(B^2^2)measure_space)
     (muk2:(A^2^2)measure_space) (psi:B^2^2->complex) (f:A^2^2->complex) <=>
    let gk = general_linear_group rk and gl = general_linear_group rl
    and tk = (general_linear_topology rk topk:(A^2^2)topology)
    and tl = (general_linear_topology rl topl:(B^2^2)topology)
    and jm = (ring_matrix_map j:A^2^2->B^2^2)
    and sm = (ring_matrix_map s:B^2^2->B^2^2) in
    let nc = \c. group_centralizer gk {c}
    and tc = \d. {t | t IN group_carrier gl /\
                      group_mul gl (group_mul gl t d) (group_inv gl (sm t)) =
                      d} in
    let hk = \c nu1. haar_measure (subgroup_generated gk (nc c))
                       (subtopology tk (nc c)) nu1
    and hl = \d nu2. haar_measure (subgroup_generated gl (tc d))
                        (subtopology tl (tc d)) nu2
    and nconj = \c d y. y IN group_carrier gl /\
                        jm c = group_mul gl (group_inv gl y)
                                 (group_mul gl (sigma_norm_pow gl sm n d) y) in
    (!d c y nu1 nu2 v v'.
       d IN group_carrier gl /\
       gl2_regular_semisimple rl (sigma_norm_pow gl sm n d) /\
       c IN group_carrier gk /\ gl2_regular_semisimple rk c /\
       nconj c d y /\ hk c nu1 /\ hl d nu2 /\
       twisted_coupled gl jm y nu1 nu2 /\
       is_twisted_orbital_integral_on gl tl sm d mul2 nu2 psi v' /\
       is_orbital_integral_on gk tk c muk2 nu1 f v
       ==> v' = v) /\
    (!c nu1 v.
       c IN group_carrier gk /\ gl2_regular_semisimple rk c /\
       ~(?d y. d IN group_carrier gl /\ nconj c d y) /\
       hk c nu1 /\ is_orbital_integral_on gk tk c muk2 nu1 f v
       ==> v = Cx(&0))`;;

let arch_haar_gl2 = new_definition
 `arch_haar_gl2 (k:A ring) =
    @m:(((A->complex)->complex)^2^2)measure_space.
      haar_measure (general_linear_group(infinite_adele_ring k))
        (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k)) m`;;

let are_matching_arch = new_definition
 `are_matching_arch (k:A ring,l:B ring) (h:A->B) (sg:B->B)
     (phia:((B->complex)->complex)^2^2->complex)
     (fa:((A->complex)->complex)^2^2->complex) <=>
    are_matching_on (infinite_adele_ring k) (infinite_adele_topology k)
      (infinite_adele_ring l) (infinite_adele_topology l)
      (\a. RESTRICTION (complex_embeddings l)
             (\e. a(RESTRICTION (ring_carrier k) (e o h))))
      (\z. RESTRICTION (complex_embeddings l)
             (\e. z(RESTRICTION (ring_carrier l) (e o sg))))
      (extension_degree(k,l) h) (arch_haar_gl2 l) (arch_haar_gl2 k) phia fa`;;
