(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the Weil     *)
(* representation of SL2 over a local field attached to a quadratic algebra  *)
(* with its norm form, as it enters the theta kernel datum of                *)
(* FLT/thetadatum.ml (twenty-one definitions, no theorem).                   *)
(*                                                                           *)
(* The nonarchimedean datum. Every constant of the first group takes one     *)
(* tuple D = (k,l,h,nv,p0,psi,mu): k a local field with the normalized       *)
(* absolute value nv and a uniformizer p0 (the form (k,nv,p0) of the         *)
(* tatelocal files), l a commutative k-algebra through h : k -> l that is    *)
(* free of rank 2 (k x k, or a quadratic field extension), psi an additive   *)
(* character of k, mu a Haar measure of the additive group of l. N and Tr    *)
(* are algebra_norm (k,l) h and algebra_trace (k,l) h. Not every constant    *)
(* uses every component.                                                     *)
(*                                                                           *)
(* weil_polar D x y                                                          *)
(*     B(x,y) = N(x + y) - N x - N y, the polar form of the norm form, with  *)
(*     values in k (it is Tr(x y') for the conjugation y' = Tr y - y).       *)
(* weil_ball D j                                                             *)
(*     {x in l | nv(N x) <= nv p0 ^ (2j), nv(Tr x) <= nv p0 ^ j} for an      *)
(*     integer j: p0^j O_l, with O_l = weil_ball D 0 the integers of l.      *)
(* weil_dual D s                                                             *)
(*     {y in l | psi(B(x,y)) = 1 for all x in s}: the dual of a lattice s    *)
(*     for the pairing psi o B.                                              *)
(* weil_schwartz D f                                                         *)
(*     f : l -> complex is 0 off the carrier of l and off some ball, and     *)
(*     periodic under some ball: the Schwartz-Bruhat space S(l).             *)
(* weil_eta D a                                                              *)
(*     1 if a is the norm of a unit of l (a in norm_group (k,l) h of         *)
(*     Algebra/galois_cohomology.ml), -1 otherwise: the quadratic character  *)
(*     of l / k (trivial if l splits).                                       *)
(* weil_gauss D b                                                            *)
(*     The value of the integral of psi(b N y) over weil_ball D (-j) for all *)
(*     large j (for b in k^x it is constant from some j on): the Gauss       *)
(*     integral G(b) of the norm form.                                       *)
(* weil_gamma D                                                              *)
(*     weil_gauss D 1: the Weil constant (G(b) = gamma eta(b) / nv b).       *)
(* weil_n D b f, weil_d D a f, weil_w D f (functions on l)                   *)
(*     n(b) f (x) = psi(b N x) f(x);  d(a) f (x) = eta(a) nv(a) f(a x);      *)
(*     w f (x) = gamma times the integral of f(y) psi(B(x,y)) d mu(y); the   *)
(*     last two are 0 off the carrier of l.                                  *)
(* weil_rep D g f                                                            *)
(*     r(g) f for a matrix g = [a b; c d] over k (in the theorems: in SL2):  *)
(*     n(a b) d(a) f if c = 0, and n(a/c) d(-1/c) w n(d/c) f otherwise (the  *)
(*     Bruhat normal form of g).                                             *)
(* weil_torus D t f                                                          *)
(*     L(t) f (x) = sqrt(nv(N t)) f(x t) for a unit t of l.                  *)
(* weil_pair D (g,t) f                                                       *)
(*     rho(g,t) f = L(t) r(diag(N t,1)^-1 g) f, for g in GL2(k) and a unit   *)
(*     t of l with det g = N t: the action of the local pairs.               *)
(* weil_datum D n top                                                        *)
(*     The hypotheses on the field, the algebra, the character and the       *)
(*     measure; n is the level of psi and top the topology of l. Clauses,    *)
(*     in order:                                                             *)
(*     W1  k is a field, nv a nonarchimedean absolute value with values the  *)
(*         powers of nv p0 < 1, with compact balls;                          *)
(*     W2  k has a Haar measure that multiplication by a scales by nv a      *)
(*         (nv is normalized);                                               *)
(*     W3  psi is additive with values of absolute value 1, trivial on the   *)
(*         ball of radius nv p0 ^ -n and not on the next one;                *)
(*     W4  h is a ring homomorphism and l has a k-basis of two elements      *)
(*         whose combinations with coefficients of absolute value at most 1  *)
(*         are exactly the integers weil_ball D 0;                           *)
(*     W5  the polar form is nondegenerate;                                  *)
(*     W6  mu is a Haar measure for top, the balls are compact and open and  *)
(*         a base of neighbourhoods of 0;                                    *)
(*     W7  multiplication by a unit t of l scales mu by nv(N t);             *)
(*     W8  l has an idempotent other than 0 and 1 (the split case), or: N    *)
(*         vanishes only at 0, nv(N x) <= 1 only for x in O_l, the product   *)
(*         of two elements of k^x that are not norms is a norm, and all u    *)
(*         close to 1 are norms (the field case).                            *)
(* weil_selfdual D                                                           *)
(*     mu(O_l) mu(weil_dual D O_l) = 1: mu is the self-dual Haar measure for *)
(*     psi o B. The operators are a representation under weil_datum and      *)
(*     weil_selfdual; some positive multiple of a Haar measure is self-dual. *)
(*                                                                           *)
(* The complex place: l = C x C with N(y1,y2) = y1 y2; s = 1 or -1 is the    *)
(* sign of the additive character.                                           *)
(* weil_arch_psi s z                                                         *)
(*     exp(s 2 pi i (z + cnj z)) (s = 1: the component of                    *)
(*     standard_adelic_character at a complex place; s = -1:                 *)
(*     arch_psi_complex of FLT/archseedc1.ml).                               *)
(* weil_arch_gauss s (b,al,be) y                                             *)
(*     sqrt(al be) psi(b y1 y2) exp(-2 pi (al |y1|^2 + be |y2|^2)): the      *)
(*     Gaussian family; (0,1,1) is the Gaussian.                             *)
(* weil_arch_act (g,t) (b,al,be)                                             *)
(*     The parameters of rho(g,t) applied to the member (b,al,be), for g a   *)
(*     complex 2 x 2 matrix and t = (t1,t2) with det g = t1 t2: with D =     *)
(*     |c b + d|^2 + |c|^2 al be (g = [a b0; c d]) they are                  *)
(*     ((a b + b0) cnj(c b + d) + a cnj(c) al be) / D, al |t1|^2 / D,        *)
(*     be |t2|^2 / D.                                                        *)
(* weil_arch_n s b0 f, weil_arch_torus t f, weil_arch_w s f                  *)
(*     The operators at the complex place: psi(b0 y1 y2) f(y);               *)
(*     |t1 t2| f(t1 y1,t2 y2); the integral of f(y) psi(x1 y2 + x2 y1) for   *)
(*     twice the Lebesgue measure on each factor (the self-dual measure).    *)
(*                                                                           *)
(* The theorems on these notions are in the files that need this one.        *)
(* Loading: the two needs lines below in this order; the file sets its       *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weildatum_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/tatelocal_fourier.ml";;
type_invention_error := false;;
needs "Library/matrix_groups.ml";;
type_invention_error := weildatum_saved_tie;;

let weildatum_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The polar form, the lattices p0^j O_l, duals, the Schwartz-Bruhat space.  *)
(* ------------------------------------------------------------------------- *)

let weil_polar = new_definition
 `weil_polar (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) x y =
        ring_sub k
          (ring_sub k (algebra_norm (k,l) h (ring_add l x y))
                      (algebra_norm (k,l) h x))
          (algebra_norm (k,l) h y)`;;

let weil_ball = new_definition
 `weil_ball (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
             mu:B measure_space) (j:int) =
        {x | x IN ring_carrier l /\
             nv(algebra_norm (k,l) h x) <= nv p0 zpow (&2 * j) /\
             nv(algebra_trace (k,l) h x) <= nv p0 zpow j}`;;

let weil_dual = new_definition
 `weil_dual (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
             mu:B measure_space) s =
        {y | y IN ring_carrier l /\
             !x. x IN s
                 ==> psi(weil_polar (k,l,h,nv,p0,psi,mu) x y) = Cx(&1)}`;;

let weil_schwartz = new_definition
 `weil_schwartz (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
                 mu:B measure_space) (f:B->complex) <=>
        (!x. ~(x IN ring_carrier l) ==> f x = Cx(&0)) /\
        ?i j. (!x. x IN ring_carrier l /\
                   ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) (--i))
                   ==> f x = Cx(&0)) /\
              (!x y. x IN ring_carrier l /\
                     y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                     ==> f(ring_add l x y) = f x)`;;

(* ------------------------------------------------------------------------- *)
(* The quadratic character, the Gauss integral and the Weil constant.        *)
(* ------------------------------------------------------------------------- *)

let weil_eta = new_definition
 `weil_eta (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
            mu:B measure_space) a =
        if ?t. ring_unit l t /\ algebra_norm (k,l) h t = a
        then Cx(&1) else --Cx(&1)`;;

let weil_gauss = new_definition
 `weil_gauss (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) b =
        @c. ?j0. !j. j0 <= j
                     ==> measure_integral mu
                           (\y. if y IN weil_ball (k,l,h,nv,p0,psi,mu) (--j)
                                then psi(ring_mul k b
                                           (algebra_norm (k,l) h y))
                                else Cx(&0)) = c`;;

let weil_gamma = new_definition
 `weil_gamma (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) =
        weil_gauss (k,l,h,nv,p0,psi,mu) (ring_1 k)`;;

(* ------------------------------------------------------------------------- *)
(* The operators n(b), d(a), w and the representation r.                     *)
(* ------------------------------------------------------------------------- *)

let weil_n = new_definition
 `weil_n (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
          mu:B measure_space) b (f:B->complex) x =
        psi(ring_mul k b (algebra_norm (k,l) h x)) * f x`;;

let weil_d = new_definition
 `weil_d (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
          mu:B measure_space) a (f:B->complex) x =
        if x IN ring_carrier l
        then weil_eta (k,l,h,nv,p0,psi,mu) a * Cx(nv a) *
             f(ring_mul l (h a) x)
        else Cx(&0)`;;

let weil_w = new_definition
 `weil_w (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
          mu:B measure_space) (f:B->complex) x =
        if x IN ring_carrier l
        then weil_gamma (k,l,h,nv,p0,psi,mu) *
             measure_integral mu
               (\y. f y * psi(weil_polar (k,l,h,nv,p0,psi,mu) x y))
        else Cx(&0)`;;

let weil_rep = new_definition
 `weil_rep (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
            mu:B measure_space) (g:A^2^2) (f:B->complex) =
        if g$2$1 = ring_0 k
        then weil_n (k,l,h,nv,p0,psi,mu) (ring_mul k (g$1$1) (g$1$2))
               (weil_d (k,l,h,nv,p0,psi,mu) (g$1$1) f)
        else weil_n (k,l,h,nv,p0,psi,mu) (ring_div k (g$1$1) (g$2$1))
               (weil_d (k,l,h,nv,p0,psi,mu)
                  (ring_neg k (ring_inv k (g$2$1)))
                  (weil_w (k,l,h,nv,p0,psi,mu)
                     (weil_n (k,l,h,nv,p0,psi,mu)
                        (ring_div k (g$2$2) (g$2$1)) f)))`;;

(* ------------------------------------------------------------------------- *)
(* The torus and the action of the pairs.                                    *)
(* ------------------------------------------------------------------------- *)

let weil_torus = new_definition
 `weil_torus (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) t (f:B->complex) x =
        if x IN ring_carrier l
        then Cx(sqrt(nv(algebra_norm (k,l) h t))) * f(ring_mul l x t)
        else Cx(&0)`;;

let weil_pair = new_definition
 `weil_pair (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
             mu:B measure_space) (g:A^2^2,t) (f:B->complex) =
        weil_torus (k,l,h,nv,p0,psi,mu) t
          (weil_rep (k,l,h,nv,p0,psi,mu)
             (ring_matrix_mul k
                (ring_mat2 (ring_inv k (algebra_norm (k,l) h t))
                           (ring_0 k) (ring_0 k) (ring_1 k)) g) f)`;;

(* ------------------------------------------------------------------------- *)
(* The datum, and the self-dual measure.                                     *)
(* ------------------------------------------------------------------------- *)

let weil_datum = new_definition
 `weil_datum (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
              mu:B measure_space) (n:int) (top:B topology) <=>
   field k /\ nonarchimedean_absolute_value k nv /\
   p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
   (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ?j:int. nv x = nv p0 zpow j) /\
   (!r. compact_in (mtopology(absolute_value_metric k nv))
                   {x | x IN ring_carrier k /\ nv x <= r}) /\
   (?mk. haar_measure (ring_additive_group k)
                      (mtopology(absolute_value_metric k nv)) mk /\
         !a s. a IN ring_carrier k /\ ~(a = ring_0 k) /\
               s IN measure_finite mk
               ==> IMAGE (ring_mul k a) s IN measure_finite mk /\
                   measure_value mk (IMAGE (ring_mul k a) s) =
                   nv a * measure_value mk s) /\
   (!x y. x IN ring_carrier k /\ y IN ring_carrier k
          ==> psi(ring_add k x y) = psi x * psi y) /\
   (!x. x IN ring_carrier k ==> norm(psi x) = &1) /\
   (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
        ==> psi x = Cx(&1)) /\
   (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
        ~(psi x = Cx(&1))) /\
   ring_homomorphism (k,l) h /\
   (?w. free_basis (k,l) h 2 w /\
        weil_ball (k,l,h,nv,p0,psi,mu) (&0) =
        {ring_add l (ring_mul l (h a) (w 0)) (ring_mul l (h b) (w 1)) |
         a,b | a IN ring_carrier k /\ b IN ring_carrier k /\
               nv a <= &1 /\ nv b <= &1}) /\
   (!x. x IN ring_carrier l /\
        (!y. y IN ring_carrier l
             ==> weil_polar (k,l,h,nv,p0,psi,mu) x y = ring_0 k)
        ==> x = ring_0 l) /\
   haar_measure (ring_additive_group l) top mu /\
   (!j. compact_in top (weil_ball (k,l,h,nv,p0,psi,mu) j) /\
        open_in top (weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
   (!u. open_in top u /\ ring_0 l IN u
        ==> ?j. weil_ball (k,l,h,nv,p0,psi,mu) j SUBSET u) /\
   (!t s. ring_unit l t /\ s IN measure_finite mu
          ==> IMAGE (ring_mul l t) s IN measure_finite mu /\
              measure_value mu (IMAGE (ring_mul l t) s) =
              nv(algebra_norm (k,l) h t) * measure_value mu s) /\
   ((?e. e IN ring_carrier l /\ ring_mul l e e = e /\
         ~(e = ring_0 l) /\ ~(e = ring_1 l)) \/
    (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
         ==> x = ring_0 l) /\
    (!x. x IN ring_carrier l /\ nv(algebra_norm (k,l) h x) <= &1
         ==> x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)) /\
    (!a b. ring_unit k a /\ ring_unit k b /\
           ~(?t. ring_unit l t /\ algebra_norm (k,l) h t = a) /\
           ~(?t. ring_unit l t /\ algebra_norm (k,l) h t = b)
           ==> ?t. ring_unit l t /\
                   algebra_norm (k,l) h t = ring_mul k a b) /\
    (?m. !u. u IN ring_carrier k /\
             nv(ring_sub k u (ring_1 k)) <= nv p0 pow m
             ==> ?t. ring_unit l t /\ algebra_norm (k,l) h t = u))`;;

let weil_selfdual = new_definition
 `weil_selfdual (k:A ring,l:B ring,h:A->B,nv:A->real,p0:A,psi:A->complex,
                 mu:B measure_space) <=>
        measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) *
        measure_value mu
          (weil_dual (k,l,h,nv,p0,psi,mu)
             (weil_ball (k,l,h,nv,p0,psi,mu) (&0))) = &1`;;

(* ------------------------------------------------------------------------- *)
(* The complex place: the Gaussian family and the action on its parameters.  *)
(* ------------------------------------------------------------------------- *)

let weil_arch_psi = new_definition
 `weil_arch_psi (s:real) (z:complex) =
        cexp(Cx(s * &2 * pi) * ii * (z + cnj z))`;;

let weil_arch_gauss = new_definition
 `weil_arch_gauss (s:real) (b:complex,al:real,be:real)
                  (y:complex#complex) =
        Cx(sqrt(al * be)) * weil_arch_psi s (b * FST y * SND y) *
        cexp(--Cx(&2 * pi * (al * norm(FST y) pow 2 +
                             be * norm(SND y) pow 2)))`;;

let weil_arch_act = new_definition
 `weil_arch_act (g:complex^2^2,t:complex#complex)
                (b:complex,al:real,be:real) =
        (((g$1$1 * b + g$1$2) * cnj(g$2$1 * b + g$2$2) +
          g$1$1 * cnj(g$2$1) * Cx(al * be)) /
         Cx(norm(g$2$1 * b + g$2$2) pow 2 + norm(g$2$1) pow 2 * al * be),
         al * norm(FST t) pow 2 /
         (norm(g$2$1 * b + g$2$2) pow 2 + norm(g$2$1) pow 2 * al * be),
         be * norm(SND t) pow 2 /
         (norm(g$2$1 * b + g$2$2) pow 2 + norm(g$2$1) pow 2 * al * be))`;;

let weil_arch_n = new_definition
 `weil_arch_n (s:real) (b0:complex) (f:complex#complex->complex) y =
        weil_arch_psi s (b0 * FST y * SND y) * f y`;;

let weil_arch_torus = new_definition
 `weil_arch_torus (t:complex#complex) (f:complex#complex->complex) y =
        Cx(norm(FST t) * norm(SND t)) * f(FST t * FST y,SND t * SND y)`;;

let weil_arch_w = new_definition
 `weil_arch_w (s:real) (f:complex#complex->complex) x =
        measure_integral
          (prod_measure
             (measure_scale (&2) (lebesgue_measure:complex measure_space))
             (measure_scale (&2) (lebesgue_measure:complex measure_space)))
          (\y. f y * weil_arch_psi s (FST x * SND y + SND x * FST y))`;;

the_interface := weildatum_saved_interface;;
