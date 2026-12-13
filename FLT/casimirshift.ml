(* ========================================================================= *)
(* Casimir operators at an infinite place for GL2 over the adeles of a       *)
(* number field. Definitions only.                                           *)
(*                                                                           *)
(* arch_left_casimir k w f: the left Casimir at the infinite place w on      *)
(* functions f on GL2 of the infinite adeles, by the left flow at w (the     *)
(* infinite components of arch_gl_incl_at k w): at a real place the formula  *)
(* of left_casimir_real, at a complex place the left-flow form of the        *)
(* holomorphic Casimir arch_casimir_complex.                                 *)
(*                                                                           *)
(* casimir_shift k w lam j f: the j-fold iterate of f |-> LC_w f - lam f     *)
(* with LC_w = arch_left_casimir k w (the shifted iterate of the descent     *)
(* step; the matching statements take w among the places above a place v of  *)
(* the base field and the base side at v).                                   *)
(*                                                                           *)
(* casimir_eigen_at k w lam u: u, a function on GL2 of the adeles, is an     *)
(* eigenfunction with eigenvalue lam of the Casimir at w: of                 *)
(* arch_casimir_real at a real place, of both complex Casimirs               *)
(* arch_casimir_complex and arch_casimir_bar_complex at a complex place.     *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/archadelic.ml";;

let arch_left_casimir = new_definition
 `arch_left_casimir (k:A ring) (w:A->real)
     (f:((A->complex)->complex)^2^2->complex) =
    let ld = \(d:real->complex^2^2)
              (q:((A->complex)->complex)^2^2->complex)
              (g:((A->complex)->complex)^2^2).
               let p = \t:real^1.
                         q(ring_matrix_mul (infinite_adele_ring k)
                             ((lambda i j.
                                 FST((arch_gl_incl_at k w (d(--(drop t))))$i$j))
                              :((A->complex)->complex)^2^2) g) in
               if p differentiable (at (lift(&0)))
               then vector_derivative p (at (lift(&0))) else Cx(&0) in
    if w IN real_infinite_places k then
      let mh = (\t:real. ring_mat2 (Cx(exp t)) (Cx(&0)) (Cx(&0)) (Cx(exp(--t))))
      and me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
      and mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1))) in
      \g. --((Cx(&1 / &4) * ld mh (ld mh f) g - Cx(&1 / &2) * ld mh f g) +
             ld me (ld mf f) g)
    else
      let del = \(m:real->complex^2^2) (mi:real->complex^2^2)
                 (q:((A->complex)->complex)^2^2->complex)
                 (g:((A->complex)->complex)^2^2).
                 Cx(&1 / &2) * (ld m q g - ii * ld mi q g) in
      let mh = (\t:real. ring_mat2 (cexp(Cx t)) (Cx(&0)) (Cx(&0))
                                   (cexp(--Cx t)))
      and mih = (\t:real. ring_mat2 (cexp(Cx t * ii)) (Cx(&0)) (Cx(&0))
                                    (cexp(--(Cx t * ii))))
      and me = (\t:real. ring_mat2 (Cx(&1)) (Cx t) (Cx(&0)) (Cx(&1)))
      and mie = (\t:real. ring_mat2 (Cx(&1)) (Cx t * ii) (Cx(&0)) (Cx(&1)))
      and mf = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t) (Cx(&1)))
      and mif = (\t:real. ring_mat2 (Cx(&1)) (Cx(&0)) (Cx t * ii) (Cx(&1))) in
      \g. --((Cx(&1 / &4) * del mh mih (del mh mih f) g -
              Cx(&1 / &2) * del mh mih f g) + del me mie (del mf mif f) g)`;;

let casimir_shift = new_definition
 `casimir_shift (k:A ring) (w:A->real) (lam:complex) (j:num)
     (f:((A->complex)->complex)^2^2->complex) =
    ITER j (\(q:((A->complex)->complex)^2^2->complex)
             (g:((A->complex)->complex)^2^2).
              arch_left_casimir k w q g - lam * q g) f`;;
