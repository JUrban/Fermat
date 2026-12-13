(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the theta    *)
(* lift of a Hecke character of a quadratic extension m / k to GL2           *)
(* of the adeles of k, and the "theta kernel datum" through which the Weil   *)
(* representation enters it (fourteen definitions, no theorem).              *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k (the     *)
(* inclusion is I), s the conjugation of m over k, chi a Hecke character of  *)
(* m. Notation of this header: A = adele_ring k, A_m = adele_ring m, J(k)    *)
(* and J(m) the ideles, G = GL2(A), Nm = idelic_norm (k,m) I (the norm from  *)
(* A_m to A, a function on all adeles: the norm form), j = adele_transport   *)
(* (k,m) I from A to A_m, |h| = idele_norm m h, psi =                        *)
(* standard_adelic_character k, n(b) = [1 b; 0 1], dg(t) = [t 0; 0 1],       *)
(* sc(z) = [z 0; 0 z]; an adele has the infinite part FST and the finite     *)
(* part SND.                                                                 *)
(*                                                                           *)
(* theta_sum m f                                                             *)
(*     The sum of f over the principal adeles of m.                          *)
(* theta_pairs (k,m), theta_pair_mul (k,m), theta_rational_pairs (k,m)       *)
(*     R(A) = the pairs (g,h), g in G, h in J(m), with det g = Nm h; their   *)
(*     product (componentwise); R(k) = the pairs (c,y), c in GL2(k), y in    *)
(*     m^x, with det c = N(y), as elements of R(A).                          *)
(* theta_local_idele (k,m) P Q t                                             *)
(*     The idele of m that is the image of t (an element of the completion   *)
(*     of k at P) at the prime Q over P, and 1 at all other places.          *)
(* idele_conj_ratio m s y                                                    *)
(*     y / s(y), an idele of m of norm 1 over k.                             *)
(* theta_class_average m s mu d J                                            *)
(*     The integral of J(y / s(y)) over the y in d with 1 <= |y| <= 2 for    *)
(*     the measure mu (in the theorems: mu a Haar measure of J(m), d a       *)
(*     fundamental domain of the principal ideles). It stands for the        *)
(*     integral of J over the ideles of norm 1 modulo the elements of m of   *)
(*     norm 1, up to a positive factor.                                      *)
(* theta_class_function (k,m) J                                              *)
(*     J is continuous on the ideles of m of norm 1 over k and invariant     *)
(*     under the elements of m of norm 1.                                    *)
(* theta_lift_pairs (k,m) chi s mu d (act,ev) v (g,h)                        *)
(*     On R(A): sqrt |h| times the class average over u of                   *)
(*     chi(h u) * theta_sum m (ev (act (g,h u) v)).                          *)
(* theta_lift (k,m) chi s mu d (act,ev) v g                                  *)
(*     On G: theta_lift_pairs at (dg(a)^-1 g,h) if det g = a * Nm h with a   *)
(*     in k^x and h in J(m) (a pair picked by choice; the value does not     *)
(*     depend on it), and 0 if det g is not of this form.                    *)
(* theta_level_lift (k,m) chi s mu d (act,ev) v R g                          *)
(*     The sum over t in R of theta_lift at g dg(t).                         *)
(* theta_central_character (k,m) chi eps z                                   *)
(*     chi(j z) * eps z * (idele norm of z): the central character of the    *)
(*     lift.                                                                 *)
(* theta_unit_transversal (k,m) s0 R                                         *)
(*     R is a finite set of unit ideles of k with infinite part 1 and with   *)
(*     component 1 at the primes outside s0, and every unit idele of k with  *)
(*     infinite part 1 is t * Nm e for exactly one t in R and some unit      *)
(*     idele e of m with infinite part 1.                                    *)
(* theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)                       *)
(*     S is a set of "vectors" (on any type), act the action of R(A) on it,  *)
(*     ev v the function on A_m that the vector v stands for, eps the        *)
(*     quadratic character of m / k on J(k), v0 the vector that is lifted,   *)
(*     N the level and s0 the set of bad primes of k:                        *)
(*     K1  act maps S to S, and act (p p') v = act p (act p' v);             *)
(*     K2  ev (act (n(b),1) v) x = psi(b * Nm x) * ev v x, b in A;           *)
(*     K3  ev (act (dg(Nm h),h) v) x = sqrt |h| * ev v (x h), h in J(m);     *)
(*     K4  ev (act (sc z,j z) v) x = eps z * ev v x, z in J(k);              *)
(*     K5  eps is a homomorphism from J(k) to {1,-1}, it is 1 on k^x and on  *)
(*         Nm(J(m)), and -1 at the uniformizer ideles of the primes outside  *)
(*         s0 with a prime of residue degree 2 above them;                   *)
(*     K6  ev v is absolutely summable over m and continuous on A_m, and     *)
(*         theta_sum m (ev (act p v)) = theta_sum m (ev v) for p in R(k);    *)
(*     K7  for p in a compact set of pairs, ev (act p v) x is bounded by a   *)
(*         Gaussian in the infinite part of x times a Schwartz-Bruhat        *)
(*         function of the finite part;                                      *)
(*     K8  p |-> ev (act p v) x is continuous on R(A);                       *)
(*     K9  N is a nonzero ideal contained in no prime outside s0, s0 is      *)
(*         finite, and chi e * ev (act (p (kappa,e)) v0) x = ev (act p v0) x *)
(*         for kappa in the level group (adelic_level_one k N, infinite part *)
(*         1) and e a unit idele of m with infinite part 1 and Nm e = det    *)
(*         kappa;                                                            *)
(*     K10 at a prime P outside s0 with two primes P1, P2 above it, for w    *)
(*         with dg(w) at P equal to hecke_generator k P, h1 and h2 the       *)
(*         ideles theta_local_idele (k,m) P P1 w and ... P P2 w, q the       *)
(*         absolute norm of P and c a set of representatives of the integers *)
(*         modulo P: there are v1, v2 in S such that for all p, x            *)
(*           sum over b in c of ev (act (p ([w b; 0 1],h1)) v0) x =          *)
(*             sqrt q * (ev (act p v0) x + ev (act (p (1,h1 / h2)) v1) x),   *)
(*           ev (act (p ([1 0; 0 w],h2)) v0) x = sqrt q * ev (act p v2) x,   *)
(*           ev (act p v1) x + ev (act p v2) x = ev (act p v0) x             *)
(*         (the matrices at P, 1 at the other places);                       *)
(*     K11 at a prime P outside s0 with a prime of residue degree 2 above    *)
(*         it, for w and c as before and all p, x:                           *)
(*           ev (act p v0) x +                                               *)
(*           sum over b in c of ev (act (p ([w b; 0 1 / w],1)) v0) x = 0;    *)
(*     K12 v0 is in S, chi u * ev v0 u is real and not negative for the      *)
(*         ideles u of m of norm 1 over k, and ev v0 1 is real and positive; *)
(*     K13 at the primes of m over a prime outside s0, chi is unramified     *)
(*         and the ramification index is 1.                                  *)
(*     K9 to K11 are stated under act p because S carries no linear          *)
(*     structure.                                                            *)
(*                                                                           *)
(* The theorems on these notions are in the files that need this             *)
(* one. Loading: the six needs lines below in this order; the file sets its  *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetadatum_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/heckechar.ml";;
type_invention_error := false;;
needs "FLT/adelicfourier.ml";;
type_invention_error := false;;
needs "FLT/adelicgl2.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_fourier.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/gltopology.ml";;
type_invention_error := thetadatum_saved_tie;;

let thetadatum_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The theta function: the sum over the field.                               *)
(* ------------------------------------------------------------------------- *)

let theta_sum = new_definition
 `theta_sum (m:A ring) f =
        (family_sum (ring_carrier m) (\x. f(adele_map m x)):complex)`;;

(* ------------------------------------------------------------------------- *)
(* The group of pairs and its rational points.                               *)
(* ------------------------------------------------------------------------- *)

let theta_pairs = new_definition
 `theta_pairs (k:A ring,m:A ring) =
        {(g:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2,h) |
         g IN group_carrier(general_linear_group(adele_ring k)) /\
         ring_unit (adele_ring m) h /\
         idelic_norm (k,m) I h = ring_matrix_det (adele_ring k) g}`;;

let theta_pair_mul = new_definition
 `theta_pair_mul (k:A ring,m:A ring)
        (g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2,h)
        (g':(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2,h') =
        (ring_matrix_mul (adele_ring k) g g',ring_mul (adele_ring m) h h')`;;

let theta_rational_pairs = new_definition
 `theta_rational_pairs (k:A ring,m:A ring) =
        {(ring_matrix_map (adele_map k) (c:A^2^2),adele_map m y) | c,y |
         c IN group_carrier(general_linear_group k) /\ ring_unit m y /\
         algebra_norm (k,m) I y = ring_matrix_det k c}`;;

(* ------------------------------------------------------------------------- *)
(* The idele of m with one component from the completion of k at P.          *)
(* ------------------------------------------------------------------------- *)

let theta_local_idele = new_definition
 `theta_local_idele (k:A ring,m:A ring) P Q t =
        (ring_1(infinite_adele_ring m),
         RESTRICTION {Q' | prime_ideal (ring_of_integers m) Q' /\
                           ~(Q' = {ring_0 m})}
           (\Q'. if Q' = Q
                 then adic_completion_field_hom
                        (ring_of_integers k,ring_of_integers m) I P Q t
                 else ring_1(fraction_ring
                              (adic_completion_ring (ring_of_integers m)
                                                    Q'))))`;;

(* ------------------------------------------------------------------------- *)
(* The average over the idele classes of norm 1.                             *)
(* ------------------------------------------------------------------------- *)

let idele_conj_ratio = new_definition
 `idele_conj_ratio (m:A ring) s y =
        ring_mul (adele_ring m) y
                 (ring_inv (adele_ring m) (adele_transport (m,m) s y))`;;

let theta_class_average = new_definition
 `theta_class_average (m:A ring) s mu d J =
        (measure_integral
          (restrict_measure mu
             (d INTER {y | ring_unit (adele_ring m) y /\
                           &1 <= idele_norm m y /\ idele_norm m y <= &2}))
          (\y. J(idele_conj_ratio m s y)):complex)`;;

let theta_class_function = new_definition
 `theta_class_function (k:A ring,m:A ring) J <=>
        continuous_map
          (subtopology (idele_topology m)
             {u | ring_unit (adele_ring m) u /\
                  idelic_norm (k,m) I u = ring_1(adele_ring k)},
           (euclidean:complex topology)) J /\
        (!c u. ring_unit m c /\ algebra_norm (k,m) I c = ring_1 k /\
               ring_unit (adele_ring m) u /\
               idelic_norm (k,m) I u = ring_1(adele_ring k)
               ==> J(ring_mul (adele_ring m) (adele_map m c) u) = J u)`;;

(* ------------------------------------------------------------------------- *)
(* The lift: on the pairs, on GL2 of the adeles, and with the level.         *)
(* ------------------------------------------------------------------------- *)

let theta_lift_pairs = new_definition
 `theta_lift_pairs (k:A ring,m:A ring) chi s mu d (act,ev) (v:X)
        (g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2,h) =
        Cx(sqrt(idele_norm m h)) *
        theta_class_average m s mu d
          (\u. chi(ring_mul (adele_ring m) h u) *
               theta_sum m
                 (ev ((act (g,ring_mul (adele_ring m) h u) v):X)))`;;

let theta_lift = new_definition
 `theta_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v:X) g =
        if ?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                 ring_matrix_det (adele_ring k) g =
                 ring_mul (adele_ring k) (adele_map k a)
                                         (idelic_norm (k,m) I h)
        then theta_lift_pairs (k,m) chi s mu d (act,ev) v
               (@p. ?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                          ring_matrix_det (adele_ring k) g =
                          ring_mul (adele_ring k) (adele_map k a)
                                   (idelic_norm (k,m) I h) /\
                          p = (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_map (adele_map k)
                                    (ring_mat2 (ring_inv k a) (ring_0 k)
                                               (ring_0 k) (ring_1 k))) g,
                               h))
        else Cx(&0)`;;

let theta_level_lift = new_definition
 `theta_level_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v:X) R g =
        vsum R (\t. theta_lift (k,m) chi s mu d (act,ev) v
                      (ring_matrix_mul (adele_ring k) g
                         (ring_mat2 t (ring_0(adele_ring k))
                                      (ring_0(adele_ring k))
                                      (ring_1(adele_ring k)))))`;;

let theta_central_character = new_definition
 `theta_central_character (k:A ring,m:A ring) chi eps z =
        chi(adele_transport (k,m) I z) * eps z * Cx(idele_norm k z)`;;

(* ------------------------------------------------------------------------- *)
(* Representatives of the unit ideles of k modulo norms of unit ideles of m. *)
(* ------------------------------------------------------------------------- *)

let theta_unit_transversal = new_definition
 `theta_unit_transversal (k:A ring,m:A ring) s0 R <=>
        FINITE R /\
        (!t. t IN R
             ==> t IN unit_ideles_outside k {} /\
                 FST t = ring_1(infinite_adele_ring k) /\
                 !P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN s0)
                     ==> SND t P =
                         ring_1(fraction_ring
                                 (adic_completion_ring (ring_of_integers k)
                                                       P))) /\
        (!u. u IN unit_ideles_outside k {} /\
             FST u = ring_1(infinite_adele_ring k)
             ==> ?!t. t IN R /\
                      ?e. e IN unit_ideles_outside m {} /\
                          FST e = ring_1(infinite_adele_ring m) /\
                          u = ring_mul (adele_ring k) t
                                       (idelic_norm (k,m) I e))`;;

(* ------------------------------------------------------------------------- *)
(* The theta kernel datum (clauses K1 to K13 of the header, in this order).  *)
(* ------------------------------------------------------------------------- *)

let theta_kernel_datum = new_definition
 `theta_kernel_datum (k:A ring,m:A ring) chi
        (S:X->bool,act,ev,eps,v0,N,s0) <=>
   (!p v. p IN theta_pairs (k,m) /\ v IN S ==> act p v IN S) /\
   (!p p' v. p IN theta_pairs (k,m) /\ p' IN theta_pairs (k,m) /\ v IN S
             ==> act (theta_pair_mul (k,m) p p') v = act p (act p' v)) /\
   (!b v x. b IN ring_carrier(adele_ring k) /\ v IN S /\
            x IN ring_carrier(adele_ring m)
            ==> ev (act (ring_mat2 (ring_1(adele_ring k)) b
                                   (ring_0(adele_ring k))
                                   (ring_1(adele_ring k)),
                         ring_1(adele_ring m)) v) x =
                standard_adelic_character k
                  (ring_mul (adele_ring k) b (idelic_norm (k,m) I x)) *
                ev v x) /\
   (!h v x. ring_unit (adele_ring m) h /\ v IN S /\
            x IN ring_carrier(adele_ring m)
            ==> ev (act (ring_mat2 (idelic_norm (k,m) I h)
                                   (ring_0(adele_ring k))
                                   (ring_0(adele_ring k))
                                   (ring_1(adele_ring k)),
                         h) v) x =
                Cx(sqrt(idele_norm m h)) *
                ev v (ring_mul (adele_ring m) x h)) /\
   (!z v x. ring_unit (adele_ring k) z /\ v IN S /\
            x IN ring_carrier(adele_ring m)
            ==> ev (act (ring_matrix_scalar (adele_ring k) z,
                         adele_transport (k,m) I z) v) x =
                eps z * ev v x) /\
   (!z. ring_unit (adele_ring k) z
        ==> eps z = Cx(&1) \/ eps z = --Cx(&1)) /\
   (!z z'. ring_unit (adele_ring k) z /\ ring_unit (adele_ring k) z'
           ==> eps(ring_mul (adele_ring k) z z') = eps z * eps z') /\
   (!a. ring_unit k a ==> eps(adele_map k a) = Cx(&1)) /\
   (!h. ring_unit (adele_ring m) h
        ==> eps(idelic_norm (k,m) I h) = Cx(&1)) /\
   (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN s0) /\
          prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
          residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2
          ==> eps(uniformizer_idele k P) = --Cx(&1)) /\
   (!v. v IN S
        ==> family_summable (ring_carrier m) (\x. ev v (adele_map m x)) /\
            continuous_map (adele_topology m,euclidean) (ev v)) /\
   (!p v. p IN theta_rational_pairs (k,m) /\ v IN S
          ==> theta_sum m (ev (act p v)) = theta_sum m (ev v)) /\
   (!C v. compact_in
            (prod_topology
              (general_linear_topology (adele_ring k) (adele_topology k))
              (idele_topology m)) C /\
          C SUBSET theta_pairs (k,m) /\ v IN S
          ==> ?a0 c0 H.
                &0 < c0 /\ (!y. &0 <= H y) /\
                schwartz_bruhat
                  (finite_adele_topology (ring_of_integers m))
                  (\y. Cx(H y)) /\
                !p x. p IN C /\ x IN ring_carrier(adele_ring m)
                      ==> norm(ev (act p v) x) <=
                          a0 * exp(--c0 * sum (complex_embeddings m)
                                              (\g. norm(FST x g) pow 2)) *
                          H(SND x)) /\
   (!v x. v IN S /\ x IN ring_carrier(adele_ring m)
          ==> continuous_map
                (subtopology
                  (prod_topology
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k))
                    (idele_topology m))
                  (theta_pairs (k,m)),
                 euclidean)
                (\p. ev (act p v) x)) /\
   ring_ideal (ring_of_integers k) N /\ ~(N = {ring_0 k}) /\ FINITE s0 /\
   (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0)
        ==> ~(N SUBSET P)) /\
   (!p kappa e x.
        p IN theta_pairs (k,m) /\
        kappa IN adelic_level_one k N INTER finite_adelic_gl_subgroup k /\
        e IN unit_ideles_outside m {} /\
        FST e = ring_1(infinite_adele_ring m) /\
        idelic_norm (k,m) I e = ring_matrix_det (adele_ring k) kappa /\
        x IN ring_carrier(adele_ring m)
        ==> chi e * ev (act (theta_pair_mul (k,m) p (kappa,e)) v0) x =
            ev (act p v0) x) /\
   (!P P1 P2 w c.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2) /\
        w IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) P
            (ring_mat2 w
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              (ring_1
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P))))) =
        hecke_generator k P /\
        c SUBSET ring_carrier(ring_of_integers k) /\
        (!y. y IN ring_carrier(ring_of_integers k)
             ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P)
        ==> ?v1 v2.
              v1 IN S /\ v2 IN S /\
              !p x. p IN theta_pairs (k,m) /\
                    x IN ring_carrier(adele_ring m)
                    ==> vsum c
                         (\b. ev (act (theta_pair_mul (k,m) p
                                (finite_gl_embedding k
                                  (local_gl_embedding (ring_of_integers k) P
                                    (ring_mat2 w
                                      (finite_adele_map
                                        (ring_of_integers k,k) I b P)
                                      (ring_0
                                        (fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers k) P)))
                                      (ring_1
                                        (fraction_ring
                                          (adic_completion_ring
                                            (ring_of_integers k) P))))),
                                 theta_local_idele (k,m) P P1 w)) v0) x) =
                        Cx(sqrt(&(ideal_norm (ring_of_integers k) P))) *
                        (ev (act p v0) x +
                         ev (act (theta_pair_mul (k,m) p
                                   (ring_matrix_1(adele_ring k),
                                    ring_mul (adele_ring m)
                                      (theta_local_idele (k,m) P P1 w)
                                      (ring_inv (adele_ring m)
                                        (theta_local_idele (k,m) P P2 w))))
                                 v1) x) /\
                        ev (act (theta_pair_mul (k,m) p
                                  (finite_gl_embedding k
                                    (local_gl_embedding
                                      (ring_of_integers k) P
                                      (ring_mat2
                                        (ring_1
                                          (fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers k) P)))
                                        (ring_0
                                          (fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers k) P)))
                                        (ring_0
                                          (fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers k) P)))
                                        w)),
                                   theta_local_idele (k,m) P P2 w)) v0) x =
                        Cx(sqrt(&(ideal_norm (ring_of_integers k) P))) *
                        ev (act p v2) x /\
                        ev (act p v1) x + ev (act p v2) x =
                        ev (act p v0) x) /\
   (!P Q w c p x.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2 /\
        w IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) P
            (ring_mat2 w
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
              (ring_1
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P))))) =
        hecke_generator k P /\
        c SUBSET ring_carrier(ring_of_integers k) /\
        (!y. y IN ring_carrier(ring_of_integers k)
             ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P) /\
        p IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m)
        ==> ev (act p v0) x +
            vsum c
             (\b. ev (act (theta_pair_mul (k,m) p
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) P
                        (ring_mat2 w
                          (finite_adele_map (ring_of_integers k,k) I b P)
                          (ring_0
                            (fraction_ring
                              (adic_completion_ring
                                (ring_of_integers k) P)))
                          (ring_inv
                            (fraction_ring
                              (adic_completion_ring
                                (ring_of_integers k) P)) w))),
                     ring_1(adele_ring m))) v0) x) =
            Cx(&0)) /\
   v0 IN S /\
   (!u. ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> real(chi u * ev v0 u) /\ &0 <= Re(chi u * ev v0 u)) /\
   real(ev v0 (ring_1(adele_ring m))) /\
   &0 < Re(ev v0 (ring_1(adele_ring m))) /\
   (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN s0) /\
          prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
          ==> hecke_unramified_at m chi Q /\
              ramification_index
                (ring_of_integers k,ring_of_integers m) I Q = 1)`;;

the_interface := thetadatum_saved_interface;;
