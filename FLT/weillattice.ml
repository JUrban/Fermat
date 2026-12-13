(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the Weil     *)
(* representation of a quadratic algebra over a nonarchimedean local field,  *)
(* part 1: the algebra of norm and trace, the lattices p0^j O_l              *)
(* and their duals for psi o B, a self-dual multiple of the measure.         *)
(*                                                                           *)
(* Setting: weil_datum D n top with D = (k,l,h,nv,p0,psi,mu) as in           *)
(* FLT/weildatum.ml. N and Tr are algebra_norm (k,l) h and                   *)
(* algebra_trace (k,l) h, B = weil_polar D, O_l = weil_ball D (&0), and      *)
(* q = nv p0. No theorem of this file assumes weil_selfdual.                 *)
(*                                                                           *)
(* The five interface theorems (the other local files use them as stated):   *)
(*                                                                           *)
(* WEIL_NORM_TRACE                                                           *)
(*     N and Tr have values in k; N(x y) = N x N y, Tr(x + y) = Tr x + Tr y; *)
(*     N(h a x) = a^2 N x, Tr(h a x) = a Tr x; N(h a) = a^2, Tr(h a) = 2 a;  *)
(*     x (h(Tr x) - x) = h(N x) (Cayley-Hamilton); x is a unit of l iff N x  *)
(*     is not 0.                                                             *)
(* WEIL_POLAR_BILINEAR                                                       *)
(*     B(x,y) is in k, symmetric, equal to Tr x Tr y - Tr(x y); N(x + y) =   *)
(*     N x + N y + B(x,y); B is additive in the first argument, B(x z,y z) = *)
(*     N z B(x,y), B(h a x,y) = a B(x,y).                                    *)
(* WEIL_BALL_LATTICE                                                         *)
(*     The balls weil_ball D j are subgroups of (l,+), decreasing in j, with *)
(*     union l and intersection 0; 1 is in O_l; a product of elements of the *)
(*     balls i and j is in the ball i + j, and B has absolute value at most  *)
(*     q^(i+j) there; h a x is in the ball i + j iff x is in the ball j, for *)
(*     nv a = q^i; an x in O_l with nv(N x) = 1 is a unit with inverse in    *)
(*     O_l; some basis w of l has, for every j, the ball j as the set of the *)
(*     combinations with both coefficients of absolute value at most q^j;    *)
(*     the ball j has finite measure q^(2j) mu(O_l), and mu(O_l) > 0.        *)
(* WEIL_DUAL_BALL                                                            *)
(*     For some natural number c and every j: the dual of the ball j         *)
(*     contains the ball -j-n, lies in the ball -j-n-c, has the ball j as    *)
(*     its dual, is a compact open subgroup of finite positive measure, N    *)
(*     has absolute value at most q^(-2j-2n-c) on it, h a y is in the dual   *)
(*     of the ball j-i iff y is in the dual of the ball j (nv a = q^i), and  *)
(*     mu(ball j) mu(its dual) does not depend on j.                         *)
(* WEIL_SELFDUAL_EXISTS                                                      *)
(*     For some c > 0 the tuple with measure_scale c mu in place of mu       *)
(*     satisfies weil_datum again and weil_selfdual.                         *)
(*                                                                           *)
(* Route. Algebra: Library/ring_det.ml has the facts on a free algebra with  *)
(* a basis of two elements (mul_matrix: the 2 x 2 matrix of multiplication   *)
(* by x in the basis gives N x as its determinant and Tr x as its trace;     *)
(* Cayley-Hamilton; N(x + y) = N x + N y + Tr x Tr y - Tr(x y), which is the *)
(* identity det(X + Y) = det X + det Y + tr X tr Y - tr(X Y) of 2 x 2        *)
(* matrices; N(h a x) = a^2 N x), and ALGEBRA_NORM_MUL, ALGEBRA_TRACE_ADD,   *)
(* ALGEBRA_TRACE_SCALAR, ALGEBRA_TRACE_NORM_BASE_FREE_BASIS and              *)
(* ALGEBRA_NORM_UNIT.                                                        *)
(* Lattices: scaling by h a (WLAT_BALL_MODULE, WLAT_BALL_SCALE) carries the  *)
(* basis description of O_l of clause W4 to every ball (WLAT_BALL_BASIS);    *)
(* all clauses follow in coordinates, the measure from clause W7 with t = h  *)
(* a, nv a = q^j. Duals: with the Gram determinant d = (N w0 + N w0)(N w1 +  *)
(* N w1) - B(w0,w1)^2 of the basis (not 0 by clause W5: WLAT_GRAM_NONZERO)   *)
(* and nv d = q^c, the dual of the ball j is the set of the y with nv        *)
(* B(w0,y), nv B(w1,y) <= q^(-j-n) (WLAT_DUAL_BALL_GRAM, from the level of   *)
(* psi: WLAT_CHARACTER_LEVEL); d times the coordinates of y and d N y are    *)
(* integral combinations of B(w0,y), B(w1,y) and of their products           *)
(* (WLAT_BINARY_FORM_ESTIMATE), and every pair of values B(w0,y), B(w1,y)    *)
(* occurs (WLAT_LINEAR_SOLVE_2); these give WLAT_DUAL_BALL_BOUNDS. A         *)
(* subgroup between two balls is compact and open                            *)
(* (WLAT_SUBGROUP_BETWEEN_COMPACT_OPEN, from                                 *)
(* Multivariate/profinite_groups.ml) and of finite positive measure          *)
(* (HAAR_MEASURE_OPEN_POS of FLT/haarmeasure.ml). Self-dual measure: c       *)
(* = 1 / sqrt(mu(O_l) mu(dual of O_l)); the balls, B and the duals do not    *)
(* depend on mu (WLAT_MEASURE_INDEPENDENT), and a positive multiple of a     *)
(* Haar measure is a Haar measure (WLAT_HAAR_MEASURE_SCALE, proved again     *)
(* here: HAAR_MEASURE_SCALE is in FLT/adelicpoisson.ml, outside the          *)
(* closure of this file).                                                    *)
(*                                                                           *)
(* The first section holds general lemmas (no weil notion) in textbook form; *)
(* several are corollaries of theorems of Library/ring_det.ml,               *)
(* ANT/algmisc.ml and ANT/dedekind_absolute.ml. WLAT_RING_TAC proves ring    *)
(* identities by                                                             *)
(* RING_RULE, with the carrier conditions from the assumptions.              *)
(*                                                                           *)
(* Loading: the needs line below; the file sets its numeral priorities and   *)
(* restores the interface at its end.                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weillattice_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := weillattice_saved_tie;;

let weillattice_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas (no notion of the Weil representation; textbook form).     *)
(* A tactic for identities in a commutative ring: RING_RULE on the goal,     *)
(* its carrier side conditions by ASM_SIMP_TAC with the given theorems.      *)
(* ------------------------------------------------------------------------- *)

let WLAT_RING_TAC ths =
  W(fun (asl,w) ->
      let th = RING_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC ths));;

(* ------------------------------------------------------------------------- *)
(* Free algebras of rank 2 (h : k -> l a ring homomorphism, w a basis):      *)
(* coordinates, norm and trace of scalars, Cayley-Hamilton (corollaries of   *)
(* theorems of Library/ring_det.ml, which also has the norm of a sum),       *)
(* linear combinations.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Every element is h a w0 + h b w1 with unique a, b (FREE_BASIS_SIZE_2).    *)
let WLAT_FREE_BASIS_2 = prove
 (`!(h:A->B) k l w.
        ring_homomorphism (k,l) h /\ free_basis (k,l) h 2 w
        ==> w 0 IN ring_carrier l /\ w 1 IN ring_carrier l /\
            (!x. x IN ring_carrier l
                 ==> ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                           x = ring_add l (ring_mul l (h a) (w 0))
                                          (ring_mul l (h b) (w 1))) /\
            (!a b a' b'.
                   a IN ring_carrier k /\ b IN ring_carrier k /\
                   a' IN ring_carrier k /\ b' IN ring_carrier k /\
                   ring_add l (ring_mul l (h a) (w 0))
                              (ring_mul l (h b) (w 1)) =
                   ring_add l (ring_mul l (h a') (w 0))
                              (ring_mul l (h b') (w 1))
                   ==> a = a' /\ b = b')`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `!z. z IN ring_carrier k ==> (h:A->B) z IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FREE_BASIS_SIZE_2 th]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `a':A`; `b':A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_sub k a a':A`; `ring_sub k b b':A`]) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h a' IN ring_carrier l /\
    h b IN ring_carrier l /\ h b' IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; RING_TAC]);;

(* N(h a) = a^2 and Tr(h a) = 2 a.                                           *)
let WLAT_ALGEBRA_NORM_TRACE_BASE_RANK_2 = prove
 (`!(h:A->B) k l w a.
        ring_homomorphism (k,l) h /\ free_basis (k,l) h 2 w /\
        a IN ring_carrier k
        ==> algebra_norm (k,l) h (h a) = ring_mul k a a /\
            algebra_trace (k,l) h (h a) = ring_add k a a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `2`; `w:num->B`; `a:A`]
    ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  WLAT_RING_TAC[]);;

(* N(h a x) = a^2 N x (the case n = 2 of ALGEBRA_NORM_SCALAR_FREE_BASIS).    *)
let WLAT_ALGEBRA_NORM_SCALAR_RANK_2 = prove
 (`!(h:A->B) k l w a x.
        ring_homomorphism (k,l) h /\ free_basis (k,l) h 2 w /\
        a IN ring_carrier k /\ x IN ring_carrier l
        ==> algebra_norm (k,l) h (ring_mul l (h a) x) =
            ring_mul k (ring_mul k a a) (algebra_norm (k,l) h x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `2`; `w:num->B`; `a:A`;
                 `x:B`] ALGEBRA_NORM_SCALAR_FREE_BASIS) THEN
  ASM_SIMP_TAC[RING_POW_2]);;

(* Cayley-Hamilton: x (h(Tr x) - x) = h(N x) (from the quadratic equation    *)
(* ALGEBRA_CAYLEY_HAMILTON_FREE_BASIS_2).                                    *)
let WLAT_CAYLEY_HAMILTON_RANK_2 = prove
 (`!(h:A->B) k l w x.
        ring_homomorphism (k,l) h /\ free_basis (k,l) h 2 w /\
        x IN ring_carrier l
        ==> ring_mul l x (ring_sub l (h(algebra_trace (k,l) h x)) x) =
            h(algebra_norm (k,l) h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:num->B`; `x:B`]
    ALGEBRA_CAYLEY_HAMILTON_FREE_BASIS_2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(h:A->B)(algebra_trace (k,l) h x) IN ring_carrier l /\
    h(algebra_norm (k,l) h x) IN ring_carrier l`
  MP_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  UNDISCH_TAC `(x:B) IN ring_carrier l` THEN
  SPEC_TAC(`(h:A->B)(algebra_norm (k,l) h x)`,`n:B`) THEN
  SPEC_TAC(`(h:A->B)(algebra_trace (k,l) h x)`,`t:B`) THEN
  RING_TAC);;

(* The combinations h a u + h b v: carrier, zero, negation, sums, scalar     *)
(* multiples.                                                                *)
let WLAT_LINCOMB = prove
 (`!(h:A->B) k l u v.
        ring_homomorphism (k,l) h /\
        u IN ring_carrier l /\ v IN ring_carrier l
        ==> (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                   ==> ring_add l (ring_mul l (h a) u) (ring_mul l (h b) v)
                       IN ring_carrier l) /\
            ring_add l (ring_mul l (h(ring_0 k)) u)
                       (ring_mul l (h(ring_0 k)) v) = ring_0 l /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                   ==> ring_neg l (ring_add l (ring_mul l (h a) u)
                                              (ring_mul l (h b) v)) =
                       ring_add l (ring_mul l (h(ring_neg k a)) u)
                                  (ring_mul l (h(ring_neg k b)) v)) /\
            (!a b a' b'.
                   a IN ring_carrier k /\ b IN ring_carrier k /\
                   a' IN ring_carrier k /\ b' IN ring_carrier k
                   ==> ring_add l
                        (ring_add l (ring_mul l (h a) u)
                                    (ring_mul l (h b) v))
                        (ring_add l (ring_mul l (h a') u)
                                    (ring_mul l (h b') v)) =
                       ring_add l (ring_mul l (h(ring_add k a a')) u)
                                  (ring_mul l (h(ring_add k b b')) v)) /\
            (!c a b.
                   c IN ring_carrier k /\ a IN ring_carrier k /\
                   b IN ring_carrier k
                   ==> ring_mul l (h c)
                        (ring_add l (ring_mul l (h a) u)
                                    (ring_mul l (h b) v)) =
                       ring_add l (ring_mul l (h(ring_mul k c a)) u)
                                  (ring_mul l (h(ring_mul k c b)) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                 MATCH_MP RING_HOMOMORPHISM_NEG th;
                 MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_MUL_LZERO; RING_ADD_LZERO; RING_0] THEN
  REPEAT STRIP_TAC THEN WLAT_RING_TAC[]);;

(* The image of a nonzero element of a field is a unit, with inverse the     *)
(* image of the inverse.                                                     *)
let WLAT_HOM_UNIT = prove
 (`!(h:A->B) k l a.
        field k /\ ring_homomorphism (k,l) h /\
        a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> h a IN ring_carrier l /\ h(ring_inv k a) IN ring_carrier l /\
            ring_unit l (h a) /\
            (!y. y IN ring_carrier l
                 ==> ring_mul l (h a) (ring_mul l (h(ring_inv k a)) y) = y /\
                     ring_mul l (h(ring_inv k a)) (ring_mul l (h a) y) = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h(ring_inv k a) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) a) (h(ring_inv k a)) = ring_1 l /\
    ring_mul l (h(ring_inv k a)) (h a) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_INV]) THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; FIELD_MUL_LINV] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_unit] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Integer powers of a real number q with 0 < q < 1.                         *)
(* ------------------------------------------------------------------------- *)

let WLAT_ZPOW_ANTIMONO = prove
 (`!(q:real) (i:int) (j:int).
        &0 < q /\ q < &1 /\ i <= j ==> q zpow j <= q zpow i`,
  SIMP_TAC[REAL_ZPOW_MONO_INV; REAL_LT_IMP_LE]);;

let WLAT_ZPOW_ARCH = prove
 (`!(q:real) (r:real).
        &0 < q /\ q < &1
        ==> (?j:int. r <= q zpow j) /\ (&0 < r ==> ?j:int. q zpow j <= r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:real`; `r:real`] REAL_ARCH_ZPOW) THEN
  MP_TAC(SPECL [`q:real`; `r:real`] REAL_ARCH_ZPOW_INV) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NE] THEN MESON_TAC[REAL_LT_IMP_LE]);;

let WLAT_ZPOW_SUB_LE = prove
 (`!(q:real) x (m:int) (c:int).
        &0 < q /\ q zpow c * x <= q zpow m ==> x <= q zpow (m - c)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_LT_IMP_NZ; REAL_LE_RDIV_EQ;
               REAL_ZPOW_LT] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Nonarchimedean absolute values (ANT/dedekind_absolute.ml has the          *)
(* ultrametric inequality with a bound and the bound of a product): a        *)
(* product with a factor of value at most 1, the powers of a uniformizer,    *)
(* the gap in a discrete value group, lattices spanned by two elements,      *)
(* binary quadratic forms, a 2 x 2 linear system.                            *)
(* ------------------------------------------------------------------------- *)

let WLAT_ABSOLUTE_VALUE_MUL_LE1 = prove
 (`!(k:A ring) (nv:A->real) x y r.
        absolute_value k nv /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ nv x <= &1 /\ nv y <= r
        ==> nv(ring_mul k x y) <= r`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN ASM_REWRITE_TAC[]);;

(* Every integer power of nv p0 is the absolute value of a nonzero element   *)
(* (from ABSOLUTE_VALUE_ZPOW_EXISTS of ANT/dedekind_absolute.ml).            *)
let WLAT_UNIFORMIZER_ZPOW = prove
 (`!(k:A ring) (nv:A->real) p0 (j:int).
        field k /\ absolute_value k nv /\
        p0 IN ring_carrier k /\ &0 < nv p0
        ==> ?a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                nv a = nv p0 zpow j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_ZPOW_EXISTS THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `&0 < (nv:A->real)(ring_0 k)` THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL]);;

(* If the values are the powers of q = nv p0 < 1, a value above q^i is at    *)
(* least q^(i-1) (ABSOLUTE_VALUE_DISCRETE_STEP of ANT/dedekind_absolute.ml). *)
let WLAT_VALUE_GAP = prove
 (`!(k:A ring) (nv:A->real) p0 x (i:int).
        absolute_value k nv /\ &0 < nv p0 /\ nv p0 < &1 /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?j:int. nv x = nv p0 zpow j) /\
        x IN ring_carrier k /\ nv p0 zpow i < nv x
        ==> nv p0 zpow (i - &1) <= nv x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `(nv:A->real) p0`; `x:A`;
                 `(i:int) - &1`] ABSOLUTE_VALUE_DISCRETE_STEP) THEN
  ASM_REWRITE_TAC[INT_ARITH `(i:int) - &1 + &1 = i`] THEN
  ASM_REAL_ARITH_TAC);;

(* The combinations h a u + h b v with nv a, nv b <= r form a subgroup.      *)
let WLAT_LATTICE_SUBGROUP = prove
 (`!(h:A->B) k l nv u v r.
        nonarchimedean_absolute_value k nv /\ ring_homomorphism (k,l) h /\
        u IN ring_carrier l /\ v IN ring_carrier l /\ &0 <= r
        ==> {ring_add l (ring_mul l (h a) u) (ring_mul l (h b) v) |
             a,b | a IN ring_carrier k /\ b IN ring_carrier k /\
                   nv a <= r /\ nv b <= r}
            subgroup_of ring_additive_group l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `u:B`; `v:B`]
    WLAT_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_0 k:A`] THEN
    ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0];
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_neg k a:A`; `ring_neg k b:A`] THEN
    ASM_SIMP_TAC[RING_NEG; ABSOLUTE_VALUE_NEG];
    REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_add k a a':A`; `ring_add k b b':A`] THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    CONJ_TAC THEN MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_REWRITE_TAC[]]);;

(* Multiplication by h c maps that lattice onto the lattice of radius        *)
(* nv c * r.                                                                 *)
let WLAT_LATTICE_SCALE = prove
 (`!(h:A->B) k l nv u v c r.
        field k /\ absolute_value k nv /\ ring_homomorphism (k,l) h /\
        u IN ring_carrier l /\ v IN ring_carrier l /\
        c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> IMAGE (ring_mul l (h c))
              {ring_add l (ring_mul l (h a) u) (ring_mul l (h b) v) |
               a,b | a IN ring_carrier k /\ b IN ring_carrier k /\
                     nv a <= r /\ nv b <= r} =
            {ring_add l (ring_mul l (h a) u) (ring_mul l (h b) v) |
             a,b | a IN ring_carrier k /\ b IN ring_carrier k /\
                   nv a <= nv c * r /\ nv b <= nv c * r}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `u:B`; `v:B`]
    WLAT_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (nv:A->real) c` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`ring_mul k c a:A`; `ring_mul k c b:A`] THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; REAL_LE_LMUL_EQ];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
    REWRITE_TAC[EXISTS_IN_GSPEC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k (ring_inv k c) a:A`; `ring_mul k (ring_inv k c) b:A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_INV] THEN
    REWRITE_TAC[REAL_ARITH `inv c * a <= r <=> a / c <= (r:real)`] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_LID]]);;

(* The binary quadratic form Q(a,b) = n0 a^2 + g a b + n1 b^2 with           *)
(* integral n0, n1, g and d = 4 n0 n1 - g^2: if the two partial              *)
(* derivatives 2 n0 a + g b and g a + 2 n1 b have absolute value at most     *)
(* r, then nv d nv a, nv d nv b <= r and nv d nv Q(a,b) <= r^2 (d a, d b     *)
(* and d Q(a,b) are integral combinations of the derivatives and of their    *)
(* products).                                                                *)
let WLAT_BINARY_FORM_ESTIMATE = prove
 (`!(k:A ring) (nv:A->real) n0 n1 g a b r.
        nonarchimedean_absolute_value k nv /\
        n0 IN ring_carrier k /\ n1 IN ring_carrier k /\
        g IN ring_carrier k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        nv n0 <= &1 /\ nv n1 <= &1 /\ nv g <= &1 /\
        nv(ring_add k (ring_mul k a (ring_add k n0 n0)) (ring_mul k b g))
        <= r /\
        nv(ring_add k (ring_mul k a g) (ring_mul k b (ring_add k n1 n1)))
        <= r
        ==> nv(ring_sub k (ring_mul k (ring_add k n0 n0) (ring_add k n1 n1))
                          (ring_mul k g g)) * nv a <= r /\
            nv(ring_sub k (ring_mul k (ring_add k n0 n0) (ring_add k n1 n1))
                          (ring_mul k g g)) * nv b <= r /\
            nv(ring_sub k (ring_mul k (ring_add k n0 n0) (ring_add k n1 n1))
                          (ring_mul k g g)) *
            nv(ring_add k
                (ring_add k (ring_mul k (ring_mul k a a) n0)
                            (ring_mul k (ring_mul k b b) n1))
                (ring_mul k a (ring_mul k b g))) <= r * r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ABBREV_TAC
   `u = ring_add k (ring_mul k a (ring_add k n0 n0)) (ring_mul k b g):A` THEN
  ABBREV_TAC
   `v = ring_add k (ring_mul k a g) (ring_mul k b (ring_add k n1 n1)):A` THEN
  ABBREV_TAC
   `d = ring_sub k (ring_mul k (ring_add k n0 n0) (ring_add k n1 n1))
                   (ring_mul k g g):A` THEN
  ABBREV_TAC
   `q = ring_add k
         (ring_add k (ring_mul k (ring_mul k a a) n0)
                     (ring_mul k (ring_mul k b b) n1))
         (ring_mul k a (ring_mul k b g)):A` THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\ v IN ring_carrier k /\
    d IN ring_carrier k /\ q IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"; "d"; "q"] THEN
    REPEAT CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB) THEN
           CONJ_TAC) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k d a:A =
    ring_sub k (ring_mul k (ring_add k n1 n1) u) (ring_mul k g v) /\
    ring_mul k d b:A =
    ring_sub k (ring_mul k (ring_add k n0 n0) v) (ring_mul k g u) /\
    ring_mul k d q:A =
    ring_add k
     (ring_sub k (ring_mul k n1 (ring_mul k u u))
                 (ring_mul k g (ring_mul k u v)))
     (ring_mul k n0 (ring_mul k v v))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"; "d"; "q"] THEN WLAT_RING_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nv:A->real)(ring_add k n0 n0) <= &1 /\ nv(ring_add k n1 n1) <= &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nv:A->real)(ring_mul k u u) <= r * r /\ nv(ring_mul k u v) <= r * r /\
    nv(ring_mul k v v) <= r * r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_MUL);
               RING_ADD; RING_MUL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND;
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND;
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND; ALL_TAC]] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC WLAT_ABSOLUTE_VALUE_MUL_LE1 THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL]);;

(* A symmetric 2 x 2 linear system with nonzero determinant is solvable.     *)
let WLAT_LINEAR_SOLVE_2 = prove
 (`!(k:A ring) g00 g01 g11 s t.
        field k /\
        g00 IN ring_carrier k /\ g01 IN ring_carrier k /\
        g11 IN ring_carrier k /\ s IN ring_carrier k /\
        t IN ring_carrier k /\
        ~(ring_sub k (ring_mul k g00 g11) (ring_mul k g01 g01) = ring_0 k)
        ==> ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                  ring_add k (ring_mul k a g00) (ring_mul k b g01) = s /\
                  ring_add k (ring_mul k a g01) (ring_mul k b g11) = t`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `d = ring_sub k (ring_mul k g00 g11) (ring_mul k g01 g01):A` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_inv k (d:A) IN ring_carrier k` MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv k (d:A)`,`e:A`) THEN GEN_TAC THEN
  DISCH_TAC THEN EXPAND_TAC "d" THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k e
       (ring_sub k (ring_mul k g11 s) (ring_mul k g01 t)):A`;
    `ring_mul k e
       (ring_sub k (ring_mul k g00 t) (ring_mul k g01 s)):A`] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  WLAT_RING_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The level of an additive character: if psi is trivial on the ball of      *)
(* radius q^-n and not on the next one, then psi(a x) = 1 for all x with     *)
(* nv x <= q^i iff nv a <= q^(-i-n) (the largest fractional ideal on         *)
(* which x |-> psi(a x) is trivial).                                         *)
(* ------------------------------------------------------------------------- *)

let WLAT_CHARACTER_LEVEL = prove
 (`!(k:A ring) (nv:A->real) p0 (psi:A->complex) (n:int) a (i:int).
        field k /\ absolute_value k nv /\
        p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?j:int. nv x = nv p0 zpow j) /\
        (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
             ==> psi x = Cx(&1)) /\
        (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
             ~(psi x = Cx(&1))) /\
        a IN ring_carrier k
        ==> ((!x. x IN ring_carrier k /\ nv x <= nv p0 zpow i
                  ==> psi(ring_mul k a x) = Cx(&1)) <=>
             nv a <= nv p0 zpow (--i - n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  SUBGOAL_THEN `~((nv:A->real) p0 = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < (nv:A->real) p0` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE; NOT_FORALL_THM; NOT_IMP] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `a:A`; `--i - n:int`]
      WLAT_VALUE_GAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (nv:A->real) a` ASSUME_TAC THENL
     [TRANS_TAC REAL_LT_TRANS `(nv:A->real) p0 zpow (--i - n)` THEN
      ASM_SIMP_TAC[REAL_ZPOW_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `&0 < (nv:A->real)(ring_0 k)` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul k (ring_inv k a) (z:A)` THEN
    SUBGOAL_THEN `ring_mul k a (ring_mul k (ring_inv k a) z) = (z:A)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_INV] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `inv((nv:A->real) p0) zpow (n + &1)` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `(nv:A->real) p0 zpow i * nv p0 zpow (--i - n - &1)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_ZPOW_INV; GSYM REAL_ZPOW_NEG] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN INT_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_ZPOW_LE; REAL_LT_IMP_LE]];
    DISCH_TAC THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_eq(snd(dest_imp(snd(dest_forall(concl th)))))))
    THEN ASM_SIMP_TAC[RING_MUL] THEN
    TRANS_TAC REAL_LE_TRANS
     `(nv:A->real) p0 zpow (--i - n) * nv p0 zpow i` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_ZPOW_INV; GSYM REAL_ZPOW_NEG] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN INT_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Topological groups and Haar measures: a subgroup that contains an         *)
(* open neighbourhood of the identity and lies in a compact set is open,     *)
(* closed and compact; a positive multiple of a Haar measure is a Haar       *)
(* measure (as HAAR_MEASURE_SCALE of FLT/adelicpoisson.ml, which is          *)
(* outside the closure of this file); a compact set has finite measure,      *)
(* positive if the set is open and not empty.                                *)
(* ------------------------------------------------------------------------- *)

let WLAT_SUBGROUP_BETWEEN_COMPACT_OPEN = prove
 (`!(G:A group) (top:A topology) u c s.
        topological_group G top /\ s subgroup_of G /\
        open_in top u /\ group_id G IN u /\ u SUBSET s /\
        compact_in top c /\ s SUBSET c
        ==> open_in top s /\ closed_in top s /\ compact_in top s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open_in top (s:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `u:A->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `closed_in top (s:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN EXISTS_TAC `G:A group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[]);;

let WLAT_HAAR_MEASURE_SCALE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (c:real).
     haar_measure G top m /\ &0 < c
     ==> haar_measure G top (measure_scale c m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "O") (LABEL_TAC "I")))))) THEN
  SUBGOAL_THEN
   `!s. measure_null (measure_scale c m) s <=>
        measure_null (m:A measure_space) s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_null; MEASURE_SCALE_COMPONENTS; REAL_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:A->A) u.
      (!x. x IN measure_carrier m ==> f x IN u)
      ==> pushforward_measure f u (measure_scale c m) =
          measure_scale c (pushforward_measure f u m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; PUSHFORWARD_MEASURE] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[haar_measure] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[radon_measure] THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "O" (MP_TAC o SPECL [`s:A->bool`; `(e:real) / c`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN
      EXISTS_TAC `c * (measure_value (m:A measure_space) s + e / c)` THEN
      ASM_SIMP_TAC[REAL_LT_LMUL; REAL_LE_REFL;
                   REAL_FIELD
                    `~((c:real) = &0) ==> c * (a + e / c) = c * a + e`];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "I" (MP_TAC o SPECL [`u:A->bool`; `(b:real) / c`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
        ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:A->bool` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `b / c < measure_value (m:A measure_space) k` THEN
        ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC]];
    REWRITE_TAC[left_invariant_measure] THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; GROUP_MUL]]);;

let WLAT_HAAR_MEASURE_COMPACT_OPEN = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) s.
        haar_measure G top m /\ compact_in top s
        ==> s IN measure_finite m /\
            (open_in top s /\ ~(s = {}) ==> &0 < measure_value m s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `s:A->bool` o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure] o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [haar_measure]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `s:A->bool`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[measure_null] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `s:A->bool`] MEASURE_VALUE_POS) THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The clauses of weil_datum, by groups.                                     *)
(* ------------------------------------------------------------------------- *)

let WLAT_DATUM_FIELD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> field k /\ nonarchimedean_absolute_value k nv /\
            absolute_value k nv /\
            p0 IN ring_carrier k /\ &0 < nv p0 /\ nv p0 < &1 /\
            ~(nv p0 = &0) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> ?j:int. nv x = nv p0 zpow j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC(CONJUNCTS th) THEN
    MP_TAC(el 3 (CONJUNCTS th)) THEN ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN REAL_ARITH_TAC);;

let WLAT_DATUM_CHARACTER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> psi(ring_add k x y) = psi x * psi y) /\
            (!x. x IN ring_carrier k ==> norm(psi x) = &1) /\
            (!x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow n
                 ==> psi x = Cx(&1)) /\
            (?x. x IN ring_carrier k /\ nv x <= inv(nv p0) zpow (n + &1) /\
                 ~(psi x = Cx(&1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(fun th -> REWRITE_TAC(CONJUNCTS th)));;

let WLAT_DATUM_ALGEBRA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> ring_homomorphism (k,l) h /\
            (?w. free_basis (k,l) h 2 w /\
                 weil_ball (k,l,h,nv,p0,psi,mu) (&0) =
                 {ring_add l (ring_mul l (h a) (w 0))
                             (ring_mul l (h b) (w 1)) |
                  a,b | a IN ring_carrier k /\ b IN ring_carrier k /\
                        nv a <= &1 /\ nv b <= &1}) /\
            (!x. x IN ring_carrier l /\
                 (!y. y IN ring_carrier l
                      ==> weil_polar (k,l,h,nv,p0,psi,mu) x y = ring_0 k)
                 ==> x = ring_0 l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(fun th -> REWRITE_TAC(CONJUNCTS th)));;

let WLAT_DATUM_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> ring_homomorphism (k,l) h /\
            (!a. a IN ring_carrier k ==> h a IN ring_carrier l) /\
            (?w. free_basis (k,l) h 2 w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let WLAT_DATUM_MEASURE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> haar_measure (ring_additive_group l) top mu /\
            (!j. compact_in top (weil_ball (k,l,h,nv,p0,psi,mu) j) /\
                 open_in top (weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
            (!t s. ring_unit l t /\ s IN measure_finite mu
                   ==> IMAGE (ring_mul l t) s IN measure_finite mu /\
                       measure_value mu (IMAGE (ring_mul l t) s) =
                       nv(algebra_norm (k,l) h t) * measure_value mu s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(fun th -> REWRITE_TAC(CONJUNCTS th)));;

(* ------------------------------------------------------------------------- *)
(* Norm, trace and the polar form.                                           *)
(* ------------------------------------------------------------------------- *)

let WEIL_NORM_TRACE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
   weil_datum (k,l,h,nv,p0,psi,mu) n top
   ==> (!x. x IN ring_carrier l
            ==> algebra_norm (k,l) h x IN ring_carrier k /\
                algebra_trace (k,l) h x IN ring_carrier k) /\
       (!x y. x IN ring_carrier l /\ y IN ring_carrier l
              ==> algebra_norm (k,l) h (ring_mul l x y) =
                  ring_mul k (algebra_norm (k,l) h x)
                             (algebra_norm (k,l) h y) /\
                  algebra_trace (k,l) h (ring_add l x y) =
                  ring_add k (algebra_trace (k,l) h x)
                             (algebra_trace (k,l) h y)) /\
       (!a x. a IN ring_carrier k /\ x IN ring_carrier l
              ==> algebra_norm (k,l) h (ring_mul l (h a) x) =
                  ring_mul k (ring_mul k a a) (algebra_norm (k,l) h x) /\
                  algebra_trace (k,l) h (ring_mul l (h a) x) =
                  ring_mul k a (algebra_trace (k,l) h x)) /\
       (!a. a IN ring_carrier k
            ==> algebra_norm (k,l) h (h a) = ring_mul k a a /\
                algebra_trace (k,l) h (h a) = ring_add k a a) /\
       (!x. x IN ring_carrier l
            ==> ring_mul l x (ring_sub l (h(algebra_trace (k,l) h x)) x) =
                h(algebra_norm (k,l) h x) /\
                (ring_unit l x <=> ~(algebra_norm (k,l) h x = ring_0 k)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ASM_SIMP_TAC[ALGEBRA_NORM_MUL; ALGEBRA_TRACE_ADD];
    REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[WLAT_ALGEBRA_NORM_SCALAR_RANK_2];
      ASM_SIMP_TAC[ALGEBRA_TRACE_SCALAR]];
    ASM_SMT_TAC[WLAT_ALGEBRA_NORM_TRACE_BASE_RANK_2];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[WLAT_CAYLEY_HAMILTON_RANK_2]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      ALGEBRA_NORM_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[FIELD_UNIT; ALGEBRA_TRACE_NORM_IN_CARRIER]]);;

let WEIL_POLAR_BILINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
   weil_datum (k,l,h,nv,p0,psi,mu) n top
   ==> (!x y. x IN ring_carrier l /\ y IN ring_carrier l
              ==> weil_polar (k,l,h,nv,p0,psi,mu) x y IN ring_carrier k /\
                  weil_polar (k,l,h,nv,p0,psi,mu) x y =
                  weil_polar (k,l,h,nv,p0,psi,mu) y x /\
                  weil_polar (k,l,h,nv,p0,psi,mu) x y =
                  ring_sub k (ring_mul k (algebra_trace (k,l) h x)
                                         (algebra_trace (k,l) h y))
                             (algebra_trace (k,l) h (ring_mul l x y)) /\
                  algebra_norm (k,l) h (ring_add l x y) =
                  ring_add k (ring_add k (algebra_norm (k,l) h x)
                                         (algebra_norm (k,l) h y))
                             (weil_polar (k,l,h,nv,p0,psi,mu) x y)) /\
       (!x y z. x IN ring_carrier l /\ y IN ring_carrier l /\
                z IN ring_carrier l
                ==> weil_polar (k,l,h,nv,p0,psi,mu) (ring_add l x y) z =
                    ring_add k (weil_polar (k,l,h,nv,p0,psi,mu) x z)
                               (weil_polar (k,l,h,nv,p0,psi,mu) y z) /\
                    weil_polar (k,l,h,nv,p0,psi,mu)
                      (ring_mul l x z) (ring_mul l y z) =
                    ring_mul k (algebra_norm (k,l) h z)
                               (weil_polar (k,l,h,nv,p0,psi,mu) x y)) /\
       (!a x y. a IN ring_carrier k /\ x IN ring_carrier l /\
                y IN ring_carrier l
                ==> weil_polar (k,l,h,nv,p0,psi,mu) (ring_mul l (h a) x) y =
                    ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) x y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l
          ==> weil_polar (k,l,(h:A->B),nv,p0,psi,mu) x y =
              ring_sub k (ring_mul k (algebra_trace (k,l) h x)
                                     (algebra_trace (k,l) h y))
                         (algebra_trace (k,l) h (ring_mul l x y))`
  (LABEL_TAC "tr") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[weil_polar] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:num->B`; `x:B`;
                   `y:B`] ALGEBRA_NORM_ADD_FREE_BASIS_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    WLAT_RING_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[weil_polar] THEN
      SIMP_TAC[RING_SUB; ALGEBRA_TRACE_NORM_IN_CARRIER];
      REWRITE_TAC[weil_polar] THEN
      SUBGOAL_THEN `ring_add l y x:B = ring_add l x y` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_ADD_SYM]; ALL_TAC] THEN
      WLAT_RING_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      ASM_SIMP_TAC[];
      REWRITE_TAC[weil_polar] THEN
      WLAT_RING_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`; `z:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_ADD_RDISTRIB; ALGEBRA_TRACE_ADD;
                   RING_MUL] THEN
      WLAT_RING_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      REWRITE_TAC[weil_polar] THEN
      ASM_SIMP_TAC[GSYM RING_ADD_RDISTRIB; ALGEBRA_NORM_MUL; RING_ADD] THEN
      WLAT_RING_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; GSYM RING_MUL_ASSOC; ALGEBRA_TRACE_SCALAR] THEN
    WLAT_RING_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]]);;

let WLAT_POLAR_SYM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x y. x IN ring_carrier l /\ y IN ring_carrier l
                  ==> weil_polar (k,l,h,nv,p0,psi,mu) x y =
                      weil_polar (k,l,h,nv,p0,psi,mu) y x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2));;

(* The polar form clause by clause (as rewrite rules): values in k,          *)
(* additive and k-linear in each argument, zero, B(x,x) = 2 N x,             *)
(* negation.                                                                 *)
let WLAT_POLAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> weil_polar (k,l,h,nv,p0,psi,mu) x y IN
                       ring_carrier k) /\
            (!x y z. x IN ring_carrier l /\ y IN ring_carrier l /\
                     z IN ring_carrier l
                     ==> weil_polar (k,l,h,nv,p0,psi,mu) (ring_add l x y) z =
                         ring_add k (weil_polar (k,l,h,nv,p0,psi,mu) x z)
                                    (weil_polar (k,l,h,nv,p0,psi,mu) y z)) /\
            (!x y z. x IN ring_carrier l /\ y IN ring_carrier l /\
                     z IN ring_carrier l
                     ==> weil_polar (k,l,h,nv,p0,psi,mu) z (ring_add l x y) =
                         ring_add k (weil_polar (k,l,h,nv,p0,psi,mu) z x)
                                    (weil_polar (k,l,h,nv,p0,psi,mu) z y)) /\
            (!a x y. a IN ring_carrier k /\ x IN ring_carrier l /\
                     y IN ring_carrier l
                     ==> weil_polar (k,l,h,nv,p0,psi,mu)
                           (ring_mul l (h a) x) y =
                         ring_mul k a
                           (weil_polar (k,l,h,nv,p0,psi,mu) x y)) /\
            (!a x y. a IN ring_carrier k /\ x IN ring_carrier l /\
                     y IN ring_carrier l
                     ==> weil_polar (k,l,h,nv,p0,psi,mu)
                           x (ring_mul l (h a) y) =
                         ring_mul k a
                           (weil_polar (k,l,h,nv,p0,psi,mu) x y)) /\
            (!x. x IN ring_carrier l
                 ==> weil_polar (k,l,h,nv,p0,psi,mu) (ring_0 l) x =
                     ring_0 k) /\
            (!x. x IN ring_carrier l
                 ==> weil_polar (k,l,h,nv,p0,psi,mu) x (ring_0 l) =
                     ring_0 k) /\
            (!x. x IN ring_carrier l
                 ==> weil_polar (k,l,h,nv,p0,psi,mu) x x =
                     ring_add k (algebra_norm (k,l) h x)
                                (algebra_norm (k,l) h x)) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> weil_polar (k,l,h,nv,p0,psi,mu) x (ring_neg l y) =
                       ring_neg k (weil_polar (k,l,h,nv,p0,psi,mu) x y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(LABEL_TAC "sym" o MATCH_MP WLAT_POLAR_SYM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1")
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "mul"))) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l
          ==> weil_polar (k,l,(h:A->B),nv,p0,psi,mu) x y IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "p1" (MP_TAC o SPECL [`x:B`; `y:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  REMOVE_THEN "p1" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!a x y. a IN ring_carrier k /\ x IN ring_carrier l /\
            y IN ring_carrier l
            ==> weil_polar (k,l,(h:A->B),nv,p0,psi,mu)
                  (ring_mul l (h a) x) y =
                ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) x y)`
  (LABEL_TAC "lmul") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x y. a IN ring_carrier k /\ x IN ring_carrier l /\
            y IN ring_carrier l
            ==> weil_polar (k,l,(h:A->B),nv,p0,psi,mu)
                  x (ring_mul l (h a) y) =
                ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) x y)`
  (LABEL_TAC "rmul") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (ring_mul l (h a) y) x` THEN
    CONJ_TAC THENL
     [USE_THEN "sym" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul k a (weil_polar (k,l,(h:A->B),nv,p0,psi,mu) y x)` THEN
    CONJ_TAC THENL
     [USE_THEN "lmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    AP_TERM_TAC THEN USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> weil_polar (k,l,(h:A->B),nv,p0,psi,mu) x x =
            ring_add k (algebra_norm (k,l) h x) (algebra_norm (k,l) h x)`
  (LABEL_TAC "refl") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[weil_polar] THEN
    SUBGOAL_THEN
     `ring_add l x x:B =
      ring_mul l ((h:A->B)(ring_add k (ring_1 k) (ring_1 k))) x`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th; RING_1;
                 MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
      WLAT_RING_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_add k (ring_1 k) (ring_1 k):A`; `x:B`] o
      el 2 o CONJUNCTS o MATCH_MP WEIL_NORM_TRACE) THEN
    ASM_SIMP_TAC[RING_ADD; RING_1] THEN DISCH_THEN(K ALL_TAC) THEN
    WLAT_RING_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (ring_0 l) x = ring_0 k`
  (LABEL_TAC "lzero") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_0 l:B = ring_mul l ((h:A->B)(ring_0 k)) x`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    USE_THEN "lmul" (fun th -> ASM_SIMP_TAC[th; RING_0; RING_MUL_LZERO]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "add" (fun th -> ASM_SIMP_TAC[th]);
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (ring_add l x y) z` THEN
    CONJ_TAC THENL
     [USE_THEN "sym" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_add k (weil_polar (k,l,(h:A->B),nv,p0,psi,mu) x z)
                 (weil_polar (k,l,(h:A->B),nv,p0,psi,mu) y z)` THEN
    CONJ_TAC THENL
     [USE_THEN "add" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
    BINOP_TAC THEN USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (ring_0 l) x` THEN
    CONJ_TAC THENL
     [USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0];
      ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_neg l y:B = ring_mul l ((h:A->B)(ring_neg k (ring_1 k))) y`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th; RING_1;
                 MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      WLAT_RING_TAC[];
      ALL_TAC] THEN
    USE_THEN "rmul" (fun th -> ASM_SIMP_TAC[th; RING_NEG; RING_1]) THEN
    WLAT_RING_TAC[]]);;

let WLAT_POLAR_LINCOMB = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a b u v y.
                a IN ring_carrier k /\ b IN ring_carrier k /\
                u IN ring_carrier l /\ v IN ring_carrier l /\
                y IN ring_carrier l
                ==> weil_polar (k,l,h,nv,p0,psi,mu)
                      (ring_add l (ring_mul l (h a) u) (ring_mul l (h b) v))
                      y =
                    ring_add k
                     (ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) u y))
                     (ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) v y)) /\
                    weil_polar (k,l,h,nv,p0,psi,mu) y
                      (ring_add l (ring_mul l (h a) u) (ring_mul l (h b) v)) =
                    ring_add k
                     (ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) y u))
                     (ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) y v))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let cl = CONJUNCTS(MATCH_MP WLAT_POLAR th) in
    ASM_SIMP_TAC[el 1 cl; el 2 cl; el 3 cl; el 4 cl; RING_MUL]));;

(* B(u,y), B(v,y) and N y for y = h a u + h b v, in terms of N u, N v and    *)
(* B(u,v).                                                                   *)
let WLAT_GRAM_FORMULAS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !u v a b.
              u IN ring_carrier l /\ v IN ring_carrier l /\
              a IN ring_carrier k /\ b IN ring_carrier k
              ==> weil_polar (k,l,h,nv,p0,psi,mu) u
                    (ring_add l (ring_mul l (h a) u) (ring_mul l (h b) v)) =
                  ring_add k
                    (ring_mul k a (ring_add k (algebra_norm (k,l) h u)
                                              (algebra_norm (k,l) h u)))
                    (ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) u v)) /\
                  weil_polar (k,l,h,nv,p0,psi,mu) v
                    (ring_add l (ring_mul l (h a) u) (ring_mul l (h b) v)) =
                  ring_add k
                    (ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) u v))
                    (ring_mul k b (ring_add k (algebra_norm (k,l) h v)
                                              (algebra_norm (k,l) h v))) /\
                  algebra_norm (k,l) h
                    (ring_add l (ring_mul l (h a) u) (ring_mul l (h b) v)) =
                  ring_add k
                    (ring_add k
                      (ring_mul k (ring_mul k a a) (algebra_norm (k,l) h u))
                      (ring_mul k (ring_mul k b b) (algebra_norm (k,l) h v)))
                    (ring_mul k a
                      (ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) u v)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(LABEL_TAC "lin" o MATCH_MP WLAT_POLAR_LINCOMB) THEN
  FIRST_ASSUM(LABEL_TAC "sym" o MATCH_MP WLAT_POLAR_SYM) THEN
  FIRST_ASSUM(fun th ->
    let cl = CONJUNCTS(MATCH_MP WLAT_POLAR th) in
    LABEL_TAC "lmul" (el 3 cl) THEN LABEL_TAC "rmul" (el 4 cl) THEN
    LABEL_TAC "refl" (el 7 cl)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "lin" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "refl" (fun th -> ASM_SIMP_TAC[th]);
    USE_THEN "lin" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "refl" (fun th -> ASM_SIMP_TAC[th]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "sym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o SPECL
     [`ring_mul l ((h:A->B) a) u`; `ring_mul l ((h:A->B) b) v`] o
     CONJUNCT1 o MATCH_MP WEIL_POLAR_BILINEAR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "lmul" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
    USE_THEN "rmul" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[el 2 (CONJUNCTS(MATCH_MP WEIL_NORM_TRACE th))])]);;

(* ------------------------------------------------------------------------- *)
(* The lattices weil_ball D j = p0^j O_l.                                    *)
(* ------------------------------------------------------------------------- *)

let WLAT_BALL_IN_CARRIER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu j x.
        x IN weil_ball (k,l,h,nv,p0,psi,mu) j ==> x IN ring_carrier l`,
  SIMP_TAC[weil_ball; IN_ELIM_THM]);;

(* h a x is in the ball i + j for nv a <= q^i and x in the ball j.           *)
let WLAT_BALL_MODULE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a x i j. a IN ring_carrier k /\ nv a <= nv p0 zpow i /\
                      x IN weil_ball (k,l,h,nv,p0,psi,mu) j
                      ==> ring_mul l (h a) x IN
                          weil_ball (k,l,h,nv,p0,psi,mu) (i + j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(fun th ->
    let cl = CONJUNCTS(MATCH_MP WEIL_NORM_TRACE th) in
    ASSUME_TAC(el 0 cl) THEN ASSUME_TAC(el 2 cl)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_ball; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `nv p0 zpow (&2 * (i + j)) =
    ((nv:A->real) p0 zpow i * nv p0 zpow i) * nv p0 zpow (&2 * j)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nv p0 zpow (i + j) = (nv:A->real) p0 zpow i * nv p0 zpow j`
  SUBST1_TAC THENL [ASM_SIMP_TAC[REAL_ZPOW_ADD]; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN ASM_REWRITE_TAC[]);;

let WLAT_BALL_SCALE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a x i j. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                      nv a = nv p0 zpow i /\ x IN ring_carrier l
                      ==> (ring_mul l (h a) x IN
                           weil_ball (k,l,h,nv,p0,psi,mu) (i + j) <=>
                           x IN weil_ball (k,l,h,nv,p0,psi,mu) j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "mod" o MATCH_MP WLAT_BALL_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:A`] WLAT_HOM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [REMOVE_THEN "mod" (MP_TAC o SPECL
     [`ring_inv k a:A`; `ring_mul l ((h:A->B) a) x`; `--i:int`;
      `i + j:int`]) THEN
    ASM_SIMP_TAC[RING_INV; ABSOLUTE_VALUE_INV; REAL_ZPOW_NEG; REAL_LE_REFL;
                 INT_ARITH `--i + i + j:int = j`];
    USE_THEN "mod" MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL]]);;

let WLAT_BALL_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a i j. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                    nv a = nv p0 zpow i
                    ==> IMAGE (ring_mul l (h a))
                              (weil_ball (k,l,h,nv,p0,psi,mu) j) =
                        weil_ball (k,l,h,nv,p0,psi,mu) (i + j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "sc" o MATCH_MP WLAT_BALL_SCALE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:A`] WLAT_HOM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THENL
   [USE_THEN "sc" (fun th -> ASM_SIMP_TAC[th]);
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mul l ((h:A->B)(ring_inv k a)) x` THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "sc" (MP_TAC o SPECL
     [`a:A`; `ring_mul l ((h:A->B)(ring_inv k a)) x`; `i:int`; `j:int`]) THEN
    ASM_SIMP_TAC[RING_MUL]]);;

(* The basis description of clause W4, for every j.                          *)
let WLAT_BALL_BASIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top w.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        free_basis (k,l) h 2 w /\
        weil_ball (k,l,h,nv,p0,psi,mu) (&0) =
        {ring_add l (ring_mul l (h a) (w 0)) (ring_mul l (h b) (w 1)) |
         a,b | a IN ring_carrier k /\ b IN ring_carrier k /\
               nv a <= &1 /\ nv b <= &1}
        ==> !j. weil_ball (k,l,h,nv,p0,psi,mu) j =
                {ring_add l (ring_mul l (h a) (w 0))
                            (ring_mul l (h b) (w 1)) |
                 a,b | a IN ring_carrier k /\ b IN ring_carrier k /\
                       nv a <= nv p0 zpow j /\ nv b <= nv p0 zpow j}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:int` THEN
  FIRST_ASSUM(LABEL_TAC "im" o MATCH_MP WLAT_BALL_IMAGE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `j:int`]
    WLAT_UNIFORMIZER_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "im" (MP_TAC o SPECL [`c:A`; `j:int`; `&0:int`]) THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `nv:A->real`;
                 `(w:num->B) 0`; `(w:num->B) 1`; `c:A`; `&1:real`]
    WLAT_LATTICE_SCALE) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; ARITH_RULE `0 < 2 /\ 1 < 2`]);;

let WLAT_BALL_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !j. weil_ball (k,l,h,nv,p0,psi,mu) j subgroup_of
                ring_additive_group l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `j:int` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WLAT_DATUM_ALGEBRA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:num->B` STRIP_ASSUME_TAC) (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `w:num->B`] WLAT_BALL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC WLAT_LATTICE_SUBGROUP THEN
  ASM_SIMP_TAC[REAL_ZPOW_LE; REAL_LT_IMP_LE] THEN
  ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; ARITH_RULE `0 < 2 /\ 1 < 2`]);;

let WLAT_BALL_MONO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !i j. i <= j
                  ==> weil_ball (k,l,h,nv,p0,psi,mu) j SUBSET
                      weil_ball (k,l,h,nv,p0,psi,mu) i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * i <= &2 * j:int` ASSUME_TAC THENL
   [UNDISCH_TAC `i <= j:int` THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[weil_ball; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(nv:A->real) p0 zpow (&2 * j)`;
    TRANS_TAC REAL_LE_TRANS `(nv:A->real) p0 zpow j`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC WLAT_ZPOW_ANTIMONO THEN
  ASM_REWRITE_TAC[]);;

let WLAT_BALL_EXHAUST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x. x IN ring_carrier l
                ==> ?j. x IN weil_ball (k,l,h,nv,p0,psi,mu) j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WLAT_DATUM_ALGEBRA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:num->B` STRIP_ASSUME_TAC) (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `w:num->B`] WLAT_BALL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:num->B`]
    WLAT_FREE_BASIS_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(nv:A->real) p0`; `max ((nv:A->real) a) (nv b)`]
    WLAT_ZPOW_ARCH) THEN
  ASM_REWRITE_TAC[REAL_MAX_LE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `j:int` THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[]);;

let WLAT_BALL_INTERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x. (!j. x IN weil_ball (k,l,h,nv,p0,psi,mu) j)
                ==> x = ring_0 l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WLAT_DATUM_ALGEBRA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `w:num->B` STRIP_ASSUME_TAC) (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `w:num->B`] WLAT_BALL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:num->B`]
    WLAT_FREE_BASIS_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "uniq")))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `&0:int`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:int. (nv:A->real) a <= nv p0 zpow j /\ nv b <= nv p0 zpow j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:int` THEN
    UNDISCH_TAC
     `!j:int. ?a b. (a IN ring_carrier k /\ b IN ring_carrier k /\
                     (nv:A->real) a <= nv p0 zpow j /\
                     nv b <= nv p0 zpow j) /\
                    x = ring_add l (ring_mul l ((h:A->B) a) (w 0))
                                   (ring_mul l (h b) (w 1))` THEN
    DISCH_THEN(MP_TAC o SPEC `j:int`) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a':A`; `b':A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `a:A = a' /\ b:A = b'` (fun th -> ASM_REWRITE_TAC[th]) THEN
    REMOVE_THEN "uniq" MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "uniq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!c:A. c IN ring_carrier k /\ (!j:int. nv c <= (nv:A->real) p0 zpow j)
          ==> c = ring_0 k`
  (LABEL_TAC "zc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `c:A`] ABSOLUTE_VALUE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `c:A`] ABSOLUTE_VALUE_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= x /\ ~(&0 < x) ==> (x:real) = &0`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(nv:A->real) p0`; `(nv:A->real) c / &2`]
      WLAT_ZPOW_ARCH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[REAL_HALF; NOT_EXISTS_THM] THEN X_GEN_TAC `j:int` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN
    UNDISCH_TAC `&0 < (nv:A->real) c` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a:A = ring_0 k /\ b:A = ring_0 k`
   (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [CONJ_TAC THEN REMOVE_THEN "zc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "zc" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `(w:num->B) 0`;
                 `(w:num->B) 1`] WLAT_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2));;

let WLAT_BALL_ONE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> ring_1 l IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(MP_TAC o SPEC `ring_1 k:A` o el 3 o CONJUNCTS o
    MATCH_MP WEIL_NORM_TRACE) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  REWRITE_TAC[RING_1] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[weil_ball; IN_ELIM_THM; RING_1; INT_MUL_RZERO;
                  REAL_ZPOW_0] THEN
  SUBGOAL_THEN `(nv:A->real)(ring_1 k) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_1; REAL_LE_REFL] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
  ASM_REWRITE_TAC[RING_1; REAL_LE_REFL]);;

let WLAT_BALL_POLAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x y i j. x IN weil_ball (k,l,h,nv,p0,psi,mu) i /\
                      y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                      ==> nv(weil_polar (k,l,h,nv,p0,psi,mu) x y) <=
                          nv p0 zpow (i + j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  SUBGOAL_THEN
   `!x y. x IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0) /\
          y IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
          ==> nv(weil_polar (k,l,h,nv,p0,psi,mu) x y) <= &1`
  (LABEL_TAC "zero") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add l x y IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0)`
    MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `&0:int` o MATCH_MP WLAT_BALL_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`x IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0)`;
      `y IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0)`] THEN
    REWRITE_TAC[weil_ball; IN_ELIM_THM; INT_MUL_RZERO; REAL_ZPOW_0] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[weil_polar] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    SIMP_TAC[RING_SUB; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`; `i:int`; `j:int`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`] WLAT_UNIFORMIZER_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC (SPEC `i:int` th) THEN
    X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC (SPEC `j:int` th)) THEN
  FIRST_ASSUM(LABEL_TAC "sc" o MATCH_MP WLAT_BALL_SCALE) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] WLAT_HOM_UNIT) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `a:A` th) THEN MP_TAC(SPEC `c:A` th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[WLAT_BALL_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `x' = ring_mul l ((h:A->B)(ring_inv k a)) x` THEN
  ABBREV_TAC `y' = ring_mul l ((h:A->B)(ring_inv k c)) y` THEN
  SUBGOAL_THEN
   `(x':B) IN ring_carrier l /\ (y':B) IN ring_carrier l /\
    x = ring_mul l ((h:A->B) a) x' /\ y = ring_mul l (h c) y'`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x'"; "y'"] THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x' IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0) /\
    y' IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0)`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "sc" (fun th ->
      MP_TAC(SPECL [`a:A`; `x':B`; `i:int`; `&0:int`] th) THEN
      MP_TAC(SPECL [`c:A`; `y':B`; `j:int`; `&0:int`] th)) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MAP_EVERY UNDISCH_TAC
     [`x IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) i`;
      `y IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) j`] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) x y =
    ring_mul k a (ring_mul k c (weil_polar (k,l,h,nv,p0,psi,mu) x' y'))`
  SUBST1_TAC THENL
   [UNDISCH_THEN `x = ring_mul l ((h:A->B) a) x'` SUBST1_TAC THEN
    UNDISCH_THEN `y = ring_mul l ((h:A->B) c) y'` SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      let cl = CONJUNCTS(MATCH_MP WLAT_POLAR th) in
      ASM_SIMP_TAC[el 3 cl; RING_MUL] THEN ASM_SIMP_TAC[el 4 cl]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) x' y' IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[CONJUNCT1(MATCH_MP WLAT_POLAR th)]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_MUL; REAL_ZPOW_ADD] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_ZPOW_LE; REAL_LT_IMP_LE]);;

let WLAT_BALL_MUL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x y i j. x IN weil_ball (k,l,h,nv,p0,psi,mu) i /\
                      y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                      ==> ring_mul l x y IN
                          weil_ball (k,l,h,nv,p0,psi,mu) (i + j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`; `i:int`; `j:int`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`; `i:int`; `j:int`] o
    MATCH_MP WLAT_BALL_POLAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[WLAT_BALL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) x y IN ring_carrier k`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[CONJUNCT1(MATCH_MP WLAT_POLAR th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_trace (k,l) (h:A->B) (ring_mul l x y) =
    ring_sub k (ring_mul k (algebra_trace (k,l) h x)
                           (algebra_trace (k,l) h y))
               (weil_polar (k,l,h,nv,p0,psi,mu) x y)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o CONJUNCT1 o
      MATCH_MP WEIL_POLAR_BILINEAR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
    WLAT_RING_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`x IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) i`;
    `y IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) j`] THEN
  REWRITE_TAC[weil_ball; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_MUL; ALGEBRA_NORM_MUL] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `nv p0 zpow (&2 * (i + j)) =
      (nv:A->real) p0 zpow (&2 * i) * nv p0 zpow (&2 * j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND THEN
    ASM_SIMP_TAC[RING_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    ASM_SIMP_TAC[REAL_ZPOW_ADD] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_MUL_BOUND THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]]);;

let WLAT_BALL_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x. x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                nv(algebra_norm (k,l) h x) = &1
                ==> ring_unit l x /\
                    ring_inv l x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(fun th ->
    let cl = CONJUNCTS(MATCH_MP WEIL_NORM_TRACE th) in
    LABEL_TAC "mul" (el 1 cl) THEN LABEL_TAC "scal" (el 2 cl) THEN
    LABEL_TAC "base" (el 3 cl) THEN LABEL_TAC "ch" (el 4 cl)) THEN
  REWRITE_TAC[weil_ball; IN_ELIM_THM; INT_MUL_RZERO; REAL_ZPOW_0] THEN
  STRIP_TAC THEN
  ABBREV_TAC `s = algebra_norm (k,l) (h:A->B) x` THEN
  ABBREV_TAC `t = algebra_trace (k,l) (h:A->B) x` THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier k /\ (t:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(s:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ch" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z:B = ring_inv l x` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l /\ ring_mul l x z = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(nv:A->real)(algebra_norm (k,l) (h:A->B) z) = &1`
  ASSUME_TAC THENL
   [REMOVE_THEN "mul" (MP_TAC o SPECL [`x:B`; `z:B`]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP ALGEBRA_NORM_1 th]) THEN
    DISCH_THEN(MP_TAC o AP_TERM `nv:A->real` o CONJUNCT1) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER;
                 ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL; REAL_MUL_LID] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) s) z = ring_sub l (h t) x`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul l x (ring_sub l ((h:A->B) t) x) = h s` THEN
    UNDISCH_TAC `ring_mul l x z:B = ring_1 l` THEN
    SUBGOAL_THEN
     `(h:A->B) s IN ring_carrier l /\ (h:A->B) t IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    WLAT_RING_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k s (algebra_trace (k,l) (h:A->B) z) = t`
  ASSUME_TAC THENL
   [REMOVE_THEN "scal" (MP_TAC o SPECL [`s:A`; `z:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_SUB] THEN
    REMOVE_THEN "base" (MP_TAC o SPEC `t:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN WLAT_RING_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `nv:A->real`) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER;
               REAL_MUL_LID]);;

let WLAT_BALL_MEASURE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!j. weil_ball (k,l,h,nv,p0,psi,mu) j IN measure_finite mu /\
                 measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j) =
                 nv p0 zpow (&2 * j) *
                 measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0))) /\
            &0 < measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WLAT_DATUM_MEASURE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sc"))) THEN
  SUBGOAL_THEN
   `!j. weil_ball (k,l,(h:A->B),nv,p0,psi,mu) j IN measure_finite mu`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `top:B topology`;
                   `mu:B measure_space`;
                   `weil_ball (k,l,(h:A->B),nv,p0,psi,mu) j`]
      WLAT_HAAR_MEASURE_COMPACT_OPEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:int` THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `j:int`]
      WLAT_UNIFORMIZER_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`c:A`; `j:int`; `&0:int`] o
      MATCH_MP WLAT_BALL_IMAGE) THEN
    ASM_REWRITE_TAC[INT_ADD_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:A`]
      WLAT_HOM_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "sc" (MP_TAC o SPECL
     [`(h:A->B) c`; `weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0)`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `c:A` o el 3 o CONJUNCTS o
      MATCH_MP WEIL_NORM_TRACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; GSYM REAL_ZPOW_ADD] THEN
    AP_TERM_TAC THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `top:B topology`;
                   `mu:B measure_space`;
                   `weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0)`]
      WLAT_HAAR_MEASURE_COMPACT_OPEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP WLAT_BALL_ONE) THEN SET_TAC[]]);;

let WEIL_BALL_LATTICE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
   weil_datum (k,l,h,nv,p0,psi,mu) n top
   ==> (!j. weil_ball (k,l,h,nv,p0,psi,mu) (j) subgroup_of
            ring_additive_group l) /\
       (!i j. i <= j
              ==> weil_ball (k,l,h,nv,p0,psi,mu) (j) SUBSET
                  weil_ball (k,l,h,nv,p0,psi,mu) (i)) /\
       (!x. x IN ring_carrier l
            ==> ?j. x IN weil_ball (k,l,h,nv,p0,psi,mu) (j)) /\
       (!x. (!j. x IN weil_ball (k,l,h,nv,p0,psi,mu) (j))
            ==> x = ring_0 l) /\
       ring_1 l IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
       (!x y i j. x IN weil_ball (k,l,h,nv,p0,psi,mu) (i) /\
                  y IN weil_ball (k,l,h,nv,p0,psi,mu) (j)
                  ==> ring_mul l x y IN
                      weil_ball (k,l,h,nv,p0,psi,mu) (i + j) /\
                      nv(weil_polar (k,l,h,nv,p0,psi,mu) x y) <=
                      nv p0 zpow (i + j)) /\
       (!a x i j. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                  nv a = nv p0 zpow i /\ x IN ring_carrier l
                  ==> (ring_mul l (h a) x IN
                       weil_ball (k,l,h,nv,p0,psi,mu) (i + j) <=>
                       x IN weil_ball (k,l,h,nv,p0,psi,mu) (j))) /\
       (!x. x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
            nv(algebra_norm (k,l) h x) = &1
            ==> ring_unit l x /\
                ring_inv l x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)) /\
       (?w. free_basis (k,l) h 2 w /\
            !j. weil_ball (k,l,h,nv,p0,psi,mu) (j) =
                {ring_add l (ring_mul l (h a) (w 0))
                            (ring_mul l (h b) (w 1)) |
                 a,b | a IN ring_carrier k /\ b IN ring_carrier k /\
                       nv a <= nv p0 zpow j /\ nv b <= nv p0 zpow j}) /\
       (!j. weil_ball (k,l,h,nv,p0,psi,mu) (j) IN measure_finite mu /\
            measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (j)) =
            nv p0 zpow (&2 * j) *
            measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0))) /\
       &0 < measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP WLAT_BALL_SUBGROUP);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP WLAT_BALL_MONO);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP WLAT_BALL_EXHAUST);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP WLAT_BALL_INTERS);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP WLAT_BALL_ONE);
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP WLAT_BALL_MUL);
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP WLAT_BALL_POLAR)] THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP WLAT_BALL_SCALE);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP WLAT_BALL_UNIT);
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_ALGEBRA) THEN
    EXISTS_TAC `w:num->B` THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC WLAT_BALL_BASIS THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP WLAT_BALL_MEASURE);
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o MATCH_MP WLAT_BALL_MEASURE)]);;

(* The integral basis with the two halves of the description of the balls    *)
(* as implications (an equation for weil_ball D j among the assumptions      *)
(* would rewrite every ball).                                                *)
let WLAT_BASIS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> ?w. free_basis (k,l) h 2 w /\
                w 0 IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                w 1 IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                (!j x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j
                       ==> ?a b. a IN ring_carrier k /\
                                 b IN ring_carrier k /\
                                 nv a <= nv p0 zpow j /\
                                 nv b <= nv p0 zpow j /\
                                 x = ring_add l (ring_mul l (h a) (w 0))
                                                (ring_mul l (h b) (w 1))) /\
                (!j a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                         nv a <= nv p0 zpow j /\ nv b <= nv p0 zpow j
                         ==> ring_add l (ring_mul l (h a) (w 0))
                                        (ring_mul l (h b) (w 1)) IN
                             weil_ball (k,l,h,nv,p0,psi,mu) j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(MP_TAC o el 8 o CONJUNCTS o MATCH_MP WEIL_BALL_LATTICE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `(v:num->B) 0 IN ring_carrier l /\ v 1 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real)(ring_1 k) = &1 /\ nv(ring_0 k) = &0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_1; ABSOLUTE_VALUE_0; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `ring_0 k:A`];
    MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_1 k:A`];
    REPEAT GEN_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`j:int`; `a:A`; `b:A`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[RING_0; RING_1; REAL_ZPOW_0; REAL_LE_REFL; REAL_POS] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO;
               RING_ADD_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Duals for psi o B.                                                        *)
(* ------------------------------------------------------------------------- *)

let WLAT_CHARACTER_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> psi(ring_0 k) = Cx(&1) /\
            (!a. a IN ring_carrier k /\ psi a = Cx(&1)
                 ==> psi(ring_neg k a) = Cx(&1)) /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                   psi a = Cx(&1) /\ psi b = Cx(&1)
                   ==> psi(ring_add k a b) = Cx(&1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WLAT_DATUM_CHARACTER) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "lev")
     (K ALL_TAC)))) THEN
  SUBGOAL_THEN `(psi:A->complex)(ring_0 k) = Cx(&1)` ASSUME_TAC THENL
   [USE_THEN "lev" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0] THEN
    MATCH_MP_TAC REAL_ZPOW_LE THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "add" (MP_TAC o SPECL [`a:A`; `ring_neg k a:A`]) THEN
    ASM_SIMP_TAC[RING_NEG; RING_ADD_RNEG; COMPLEX_MUL_LID] THEN
    MESON_TAC[];
    REPEAT STRIP_TAC THEN
    USE_THEN "add" (fun th -> ASM_SIMP_TAC[th; COMPLEX_MUL_LID])]);;

let WLAT_IN_DUAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu s x.
        x IN weil_dual (k,l,h,nv,p0,psi,mu) s <=>
        x IN ring_carrier l /\
        !y. y IN s
            ==> psi(weil_polar (k,l,h,nv,p0,psi,mu) y x) = Cx(&1)`,
  REWRITE_TAC[weil_dual; IN_ELIM_THM]);;

let WLAT_DUAL_IN_CARRIER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu s x.
        x IN weil_dual (k,l,h,nv,p0,psi,mu) s ==> x IN ring_carrier l`,
  SIMP_TAC[weil_dual; IN_ELIM_THM]);;

let WLAT_DUAL_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !s. s SUBSET ring_carrier l
                ==> weil_dual (k,l,h,nv,p0,psi,mu) s subgroup_of
                    ring_additive_group l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_CHARACTER_UNIT) THEN
  FIRST_ASSUM(fun th ->
    let cl = CONJUNCTS(MATCH_MP WLAT_POLAR th) in
    ASSUME_TAC(el 0 cl) THEN ASSUME_TAC(el 2 cl) THEN
    ASSUME_TAC(el 6 cl) THEN ASSUME_TAC(el 8 cl)) THEN
  GEN_TAC THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; weil_dual;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let WLAT_DUAL_SCALE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a y i j.
                a IN ring_carrier k /\ ~(a = ring_0 k) /\
                nv a = nv p0 zpow i /\ y IN ring_carrier l
                ==> (ring_mul l (h a) y IN
                     weil_dual (k,l,h,nv,p0,psi,mu)
                       (weil_ball (k,l,h,nv,p0,psi,mu) (j - i)) <=>
                     y IN weil_dual (k,l,h,nv,p0,psi,mu)
                            (weil_ball (k,l,h,nv,p0,psi,mu) j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(LABEL_TAC "sc" o MATCH_MP WLAT_BALL_SCALE) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:A`] WLAT_HOM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[weil_dual; IN_ELIM_THM; RING_MUL] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> weil_polar (k,l,(h:A->B),nv,p0,psi,mu) x (ring_mul l (h a) y) =
            weil_polar (k,l,h,nv,p0,psi,mu) (ring_mul l (h a) x) y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      let cl = CONJUNCTS(MATCH_MP WLAT_POLAR th) in
      ASM_SIMP_TAC[el 3 cl; el 4 cl]);
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THEN X_GEN_TAC `x:B` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THENL
   [REMOVE_THEN "hyp"
     (MP_TAC o SPEC `ring_mul l ((h:A->B)(ring_inv k a)) x`) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "sc" (MP_TAC o SPECL
     [`a:A`; `ring_mul l ((h:A->B)(ring_inv k a)) x`; `i:int`;
      `j - i:int`]) THEN
    ASM_SIMP_TAC[RING_MUL; INT_ARITH `i + j - i:int = j`];
    ASM_SIMP_TAC[] THEN USE_THEN "hyp" MATCH_MP_TAC THEN
    REMOVE_THEN "sc" (MP_TAC o SPECL
     [`a:A`; `x:B`; `i:int`; `j - i:int`]) THEN
    ASM_SIMP_TAC[INT_ARITH `i + j - i:int = j`]]);;

(* The Gram determinant of a basis is not 0 (clause W5).                     *)
let WLAT_GRAM_NONZERO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top w.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ free_basis (k,l) h 2 w
        ==> ~(ring_sub k
               (ring_mul k
                 (ring_add k (algebra_norm (k,l) h (w 0))
                             (algebra_norm (k,l) h (w 0)))
                 (ring_add k (algebra_norm (k,l) h (w 1))
                             (algebra_norm (k,l) h (w 1))))
               (ring_mul k (weil_polar (k,l,h,nv,p0,psi,mu) (w 0) (w 1))
                           (weil_polar (k,l,h,nv,p0,psi,mu) (w 0) (w 1))) =
              ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP WLAT_DATUM_HOM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> ?y. y IN ring_carrier l /\
                ~(weil_polar (k,l,(h:A->B),nv,p0,psi,mu) x y = ring_0 k)`
  (LABEL_TAC "nd") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      MATCH_MP WLAT_DATUM_ALGEBRA) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:num->B`]
    WLAT_FREE_BASIS_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "span") MP_TAC))) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `(w:num->B) 0`;
                 `(w:num->B) 1`] WLAT_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lcar")
   (CONJUNCTS_THEN2 (LABEL_TAC "lzero") (K ALL_TAC))) THEN
  DISCH_THEN(fun uniq ->
    SUBGOAL_THEN
     `!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
            ring_add l (ring_mul l ((h:A->B) a) (w 0))
                       (ring_mul l (h b) (w 1)) = ring_0 l
            ==> a = ring_0 k /\ b = ring_0 k`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC uniq THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC]) THEN
  DISCH_THEN(fun th -> LABEL_TAC "indep"
   (ONCE_REWRITE_RULE
     [TAUT `p /\ q /\ r ==> s <=> p /\ q /\ ~s ==> ~r`] th)) THEN
  FIRST_ASSUM(LABEL_TAC "lin" o MATCH_MP WLAT_POLAR_LINCOMB) THEN
  FIRST_ASSUM(fun th ->
    LABEL_TAC "form"
     (SPECL [`(w:num->B) 0`; `(w:num->B) 1`]
            (MATCH_MP WLAT_GRAM_FORMULAS th))) THEN
  SUBGOAL_THEN
   `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 0) (w 1) IN ring_carrier k`
  MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[CONJUNCT1(MATCH_MP WLAT_POLAR th)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    ALGEBRA_TRACE_NORM_IN_CARRIER) THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT2(SPEC `(w:num->B) 1` th)) THEN
    MP_TAC(CONJUNCT2(SPEC `(w:num->B) 0` th))) THEN
  ABBREV_TAC `n0 = algebra_norm (k,l) (h:A->B) (w 0)` THEN
  ABBREV_TAC `n1 = algebra_norm (k,l) (h:A->B) (w 1)` THEN
  ABBREV_TAC `g = weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 0) (w 1)` THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_add l (ring_mul l ((h:A->B)(ring_add k n1 n1)) (w 0))
               (ring_mul l (h(ring_neg k g)) (w 1)) = ring_0 l`
  MP_TAC THENL
   [ABBREV_TAC
     `y1 = ring_add l (ring_mul l ((h:A->B)(ring_add k n1 n1)) (w 0))
                      (ring_mul l (h(ring_neg k g)) (w 1))` THEN
    SUBGOAL_THEN `(y1:B) IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "y1" THEN ASM_SIMP_TAC[RING_ADD; RING_NEG]; ALL_TAC] THEN
    ASM_CASES_TAC `y1:B = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "nd" (MP_TAC o SPEC `y1:B`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REMOVE_THEN "span" (MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    TRANS_TAC EQ_TRANS
     `weil_polar (k,l,(h:A->B),nv,p0,psi,mu)
        (ring_add l (ring_mul l (h a) (w 0)) (ring_mul l (h b) (w 1)))
        y1` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP WLAT_POLAR_SYM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "lin" (fun th -> ASM_SIMP_TAC[th]) THEN
    EXPAND_TAC "y1" THEN
    REMOVE_THEN "form" (fun th -> ASM_SIMP_TAC[th; RING_ADD; RING_NEG]) THEN
    UNDISCH_TAC
     `ring_sub k (ring_mul k (ring_add k n0 n0) (ring_add k n1 n1))
                 (ring_mul k g g):A = ring_0 k` THEN
    WLAT_RING_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REMOVE_THEN "indep" (fun th ->
    MP_TAC(SPECL [`ring_0 k:A`; `ring_1 k:A`] th) THEN
    MP_TAC(SPECL [`ring_add k n1 n1:A`; `ring_neg k g:A`] th)) THEN
  ASM_SIMP_TAC[RING_ADD; RING_NEG] THEN STRIP_TAC THEN
  SUBGOAL_THEN `g:A = ring_0 k` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `g:A`] RING_NEG_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LZERO] THEN
  ASM_CASES_TAC `(w:num->B) 1 = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "nd" (MP_TAC o SPEC `(w:num->B) 1`) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  REMOVE_THEN "span" (MP_TAC o SPEC `y:B`) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REMOVE_THEN "form" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_0]);;

(* The Gram determinant d of an integral basis w: it is integral and not     *)
(* 0; if nv B(w0,y), nv B(w1,y) <= r then d times the coordinates of y       *)
(* has absolute value at most r and nv d nv(N y) <= r^2; every pair of       *)
(* values B(w0,y), B(w1,y) occurs.                                           *)
let WLAT_GRAM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top w.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        free_basis (k,l) h 2 w /\
        w 0 IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        w 1 IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)
        ==> ?d. d IN ring_carrier k /\ ~(d = ring_0 k) /\ nv d <= &1 /\
                (!y r. y IN ring_carrier l /\
                       nv(weil_polar (k,l,h,nv,p0,psi,mu) (w 0) y) <= r /\
                       nv(weil_polar (k,l,h,nv,p0,psi,mu) (w 1) y) <= r
                       ==> nv d * nv(algebra_norm (k,l) h y) <= r * r /\
                           ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                                 y = ring_add l (ring_mul l (h a) (w 0))
                                                (ring_mul l (h b) (w 1)) /\
                                 nv d * nv a <= r /\ nv d * nv b <= r) /\
                (!s t. s IN ring_carrier k /\ t IN ring_carrier k
                       ==> ?y. y IN ring_carrier l /\
                               weil_polar (k,l,h,nv,p0,psi,mu) (w 0) y = s /\
                               weil_polar (k,l,h,nv,p0,psi,mu) (w 1) y = t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP WLAT_DATUM_HOM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `w:num->B`] WLAT_GRAM_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:num->B`]
    WLAT_FREE_BASIS_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "span") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `(w:num->B) 0`;
                 `(w:num->B) 1`] WLAT_LINCOMB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "lcar" o CONJUNCT1) THEN
  FIRST_ASSUM(fun th ->
    LABEL_TAC "form"
     (SPECL [`(w:num->B) 0`; `(w:num->B) 1`]
            (MATCH_MP WLAT_GRAM_FORMULAS th))) THEN
  SUBGOAL_THEN
   `nv(algebra_norm (k,l) (h:A->B) (w 0)) <= &1 /\
    nv(algebra_norm (k,l) (h:A->B) (w 1)) <= &1 /\
    nv(weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 0) (w 1)) <= &1`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      SPECL [`(w:num->B) 0`; `(w:num->B) 1`; `&0:int`; `&0:int`] o
      MATCH_MP WLAT_BALL_POLAR) THEN
    ASM_REWRITE_TAC[INT_ADD_LID; REAL_ZPOW_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC
     [`w 0 IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0)`;
      `w 1 IN weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0)`] THEN
    REWRITE_TAC[weil_ball; IN_ELIM_THM; INT_MUL_RZERO; REAL_ZPOW_0] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 0) (w 1) IN ring_carrier k`
  MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[CONJUNCT1(MATCH_MP WLAT_POLAR th)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    ALGEBRA_TRACE_NORM_IN_CARRIER) THEN
  DISCH_THEN(fun th ->
    MP_TAC(CONJUNCT2(SPEC `(w:num->B) 1` th)) THEN
    MP_TAC(CONJUNCT2(SPEC `(w:num->B) 0` th))) THEN
  ABBREV_TAC `n0 = algebra_norm (k,l) (h:A->B) (w 0)` THEN
  ABBREV_TAC `n1 = algebra_norm (k,l) (h:A->B) (w 1)` THEN
  ABBREV_TAC `g = weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 0) (w 1)` THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_add k n0 n0:A IN ring_carrier k /\
    ring_add k n1 n1:A IN ring_carrier k /\
    (nv:A->real)(ring_add k n0 n0) <= &1 /\ nv(ring_add k n1 n1) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD] THEN CONJ_TAC THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = ring_sub k (ring_mul k (ring_add k n0 n0) (ring_add k n1 n1))
                   (ring_mul k g g):A` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "d" THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC WLAT_ABSOLUTE_VALUE_MUL_LE1 THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`y:B`; `r:real`] THEN STRIP_TAC THEN
    REMOVE_THEN "span" (MP_TAC o SPEC `y:B`) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REMOVE_THEN "form" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `n0:A`; `n1:A`; `g:A`; `a:A`;
                   `b:A`; `r:real`] WLAT_BINARY_FORM_ESTIMATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`nv(weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 0)
            (ring_add l (ring_mul l (h a) (w 0))
                        (ring_mul l (h b) (w 1)))) <= r`;
        `nv(weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 1)
            (ring_add l (ring_mul l (h a) (w 0))
                        (ring_mul l (h b) (w 1)))) <= r`] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`s:A`; `t:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_add k n0 n0:A`; `g:A`;
                   `ring_add k n1 n1:A`; `s:A`; `t:A`]
      WLAT_LINEAR_SOLVE_2) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_add l (ring_mul l ((h:A->B) a) (w 0))
                 (ring_mul l (h b) (w 1))` THEN
    REMOVE_THEN "form" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
    ASM_SIMP_TAC[]]);;

(* The dual of the ball j is the set of the y with nv B(w0,y),               *)
(* nv B(w1,y) <= q^(-j-n).                                                   *)
let WLAT_DUAL_BALL_GRAM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top w.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        free_basis (k,l) h 2 w /\
        (!j x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j
               ==> ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                         nv a <= nv p0 zpow j /\ nv b <= nv p0 zpow j /\
                         x = ring_add l (ring_mul l (h a) (w 0))
                                        (ring_mul l (h b) (w 1))) /\
        (!j a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                 nv a <= nv p0 zpow j /\ nv b <= nv p0 zpow j
                 ==> ring_add l (ring_mul l (h a) (w 0))
                                (ring_mul l (h b) (w 1)) IN
                     weil_ball (k,l,h,nv,p0,psi,mu) j)
        ==> !j y. y IN weil_dual (k,l,h,nv,p0,psi,mu)
                         (weil_ball (k,l,h,nv,p0,psi,mu) j) <=>
                  y IN ring_carrier l /\
                  nv(weil_polar (k,l,h,nv,p0,psi,mu) (w 0) y) <=
                  nv p0 zpow (--j - n) /\
                  nv(weil_polar (k,l,h,nv,p0,psi,mu) (w 1) y) <=
                  nv p0 zpow (--j - n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bas1") (LABEL_TAC "bas2")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WLAT_DATUM_CHARACTER) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "padd")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "lev")
     (LABEL_TAC "nontriv")))) THEN
  SUBGOAL_THEN `(w:num->B) 0 IN ring_carrier l /\ w 1 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "lin" o MATCH_MP WLAT_POLAR_LINCOMB) THEN
  FIRST_ASSUM(LABEL_TAC "car" o CONJUNCT1 o MATCH_MP WLAT_POLAR) THEN
  MAP_EVERY X_GEN_TAC [`j:int`; `y:B`] THEN
  REWRITE_TAC[weil_dual; IN_ELIM_THM] THEN
  ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 0) y IN ring_carrier k /\
    weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 1) y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u0 = weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 0) y` THEN
  ABBREV_TAC `u1 = weil_polar (k,l,(h:A->B),nv,p0,psi,mu) (w 1) y` THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `psi:A->complex`;
                 `n:int`] WLAT_CHARACTER_LEVEL) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`u0:A`; `j:int`] th) THEN
    MP_TAC(SPECL [`u1:A`; `j:int`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier k /\ b IN ring_carrier k
          ==> weil_polar (k,l,(h:A->B),nv,p0,psi,mu)
                (ring_add l (ring_mul l (h a) (w 0))
                            (ring_mul l (h b) (w 1))) y =
              ring_add k (ring_mul k u0 a) (ring_mul k u1 b)`
  (LABEL_TAC "val") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "lin" (fun th -> ASM_SIMP_TAC[th]) THEN
    BINOP_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "lin" (K ALL_TAC) THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "hyp") THEN CONJ_TAC THEN X_GEN_TAC `t:A` THEN
    STRIP_TAC THENL
     [REMOVE_THEN "hyp" (MP_TAC o SPEC
       `ring_add l (ring_mul l ((h:A->B) t) (w 0))
                   (ring_mul l (h(ring_0 k)) (w 1))`) THEN
      REMOVE_THEN "bas2" (MP_TAC o SPECL [`j:int`; `t:A`; `ring_0 k:A`]);
      REMOVE_THEN "hyp" (MP_TAC o SPEC
       `ring_add l (ring_mul l ((h:A->B)(ring_0 k)) (w 0))
                   (ring_mul l (h t) (w 1))`) THEN
      REMOVE_THEN "bas2" (MP_TAC o SPECL [`j:int`; `ring_0 k:A`; `t:A`])] THEN
    ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0; REAL_ZPOW_LE; REAL_LT_IMP_LE;
                 RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL];
    STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REMOVE_THEN "bas1" (MP_TAC o SPECL [`j:int`; `x:B`]) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REMOVE_THEN "padd" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

(* The four clauses of WEIL_DUAL_BALL that fix the natural number c (the     *)
(* valuation of the Gram determinant).                                       *)
let WLAT_DUAL_BALL_BOUNDS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> ?c. !j.
              weil_ball (k,l,h,nv,p0,psi,mu) (--j - n) SUBSET
              weil_dual (k,l,h,nv,p0,psi,mu)
                (weil_ball (k,l,h,nv,p0,psi,mu) j) /\
              weil_dual (k,l,h,nv,p0,psi,mu)
                (weil_ball (k,l,h,nv,p0,psi,mu) j) SUBSET
              weil_ball (k,l,h,nv,p0,psi,mu) (--j - n - &c) /\
              weil_dual (k,l,h,nv,p0,psi,mu)
                (weil_dual (k,l,h,nv,p0,psi,mu)
                   (weil_ball (k,l,h,nv,p0,psi,mu) j)) =
              weil_ball (k,l,h,nv,p0,psi,mu) j /\
              (!y. y IN weil_dual (k,l,h,nv,p0,psi,mu)
                          (weil_ball (k,l,h,nv,p0,psi,mu) j)
                   ==> nv(algebra_norm (k,l) h y) <=
                       nv p0 zpow (--(&2 * j) - &2 * n - &c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP WLAT_DATUM_HOM) THEN
  FIRST_ASSUM(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS(MATCH_MP WLAT_DATUM_CHARACTER th))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WLAT_BASIS) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "bas1") (LABEL_TAC "bas2")))))) THEN
  SUBGOAL_THEN `(w:num->B) 0 IN ring_carrier l /\ w 1 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[WLAT_BALL_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `w:num->B`] WLAT_GRAM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "est") (LABEL_TAC "sol")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `w:num->B`] WLAT_DUAL_BALL_GRAM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "dual")] THEN
  SUBGOAL_THEN `?c:num. (nv:A->real) d = nv p0 zpow (&c)`
  (X_CHOOSE_TAC `c:num`) THENL
   [FIRST_ASSUM(MP_TAC o SPEC `d:A` o last o CONJUNCTS o
      MATCH_MP WLAT_DATUM_FIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
    EXISTS_TAC `num_of_int m` THEN
    SUBGOAL_THEN `&0:int <= m` (fun th -> ASM_SIMP_TAC[th; INT_OF_NUM_OF_INT])
    THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(nv:A->real) p0`; `m:int`; `--(&1):int`]
      WLAT_ZPOW_ANTIMONO) THEN
    ASM_REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1; NOT_IMP] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `m:int < &0` THEN INT_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPEC `(nv:A->real) p0` REAL_INV_1_LT) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(nv:A->real) d <= &1` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `c:num` THEN X_GEN_TAC `j:int` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [`(w:num->B) 0`; `y:B`; `&0:int`; `--j - n:int`]
               (MATCH_MP WLAT_BALL_POLAR th)) THEN
      MP_TAC(SPECL [`(w:num->B) 1`; `y:B`; `&0:int`; `--j - n:int`]
               (MATCH_MP WLAT_BALL_POLAR th))) THEN
    ASM_REWRITE_TAC[INT_ADD_LID] THEN SIMP_TAC[];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REMOVE_THEN "est" (MP_TAC o SPECL
     [`y:B`; `(nv:A->real) p0 zpow (--j - n)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REMOVE_THEN "bas2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC WLAT_ZPOW_SUB_LE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `x:B` THENL
     [GEN_REWRITE_TAC LAND_CONV [WLAT_IN_DUAL] THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hyp")) THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:num->B`]
        WLAT_FREE_BASIS_2) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REMOVE_THEN "bas2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `psi:A->complex`;
                     `n:int`] WLAT_CHARACTER_LEVEL) THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPECL [`a:A`; `--j - n:int`] th) THEN
        MP_TAC(SPECL [`b:A`; `--j - n:int`] th)) THEN
      ASM_REWRITE_TAC[INT_ARITH `--(--j - n) - n:int = j`] THEN
      REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
      CONJ_TAC THEN X_GEN_TAC `t:A` THEN STRIP_TAC THENL
       [REMOVE_THEN "sol" (MP_TAC o SPECL [`t:A`; `ring_0 k:A`]);
        REMOVE_THEN "sol" (MP_TAC o SPECL [`ring_0 k:A`; `t:A`])] THEN
      ASM_REWRITE_TAC[RING_0; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      REMOVE_THEN "hyp" (MP_TAC o SPEC `y:B`) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_ZPOW_LE; REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP WLAT_POLAR_LINCOMB th]) THEN
      (SUBGOAL_THEN
        `weil_polar (k,l,(h:A->B),nv,p0,psi,mu) y (w 0) =
         weil_polar (k,l,h,nv,p0,psi,mu) (w 0) y /\
         weil_polar (k,l,(h:A->B),nv,p0,psi,mu) y (w 1) =
         weil_polar (k,l,h,nv,p0,psi,mu) (w 1) y`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
        [CONJ_TAC THEN
         FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP WLAT_POLAR_SYM) THEN
         ASM_REWRITE_TAC[];
         ALL_TAC]) THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL];
      DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP WLAT_BALL_IN_CARRIER) THEN
      REWRITE_TAC[weil_dual; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP WLAT_POLAR_SYM) THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "est" (MP_TAC o SPECL
     [`y:B`; `(nv:A->real) p0 zpow (--j - n)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `--(&2 * j) - &2 * n - &c:int = ((--j - n) + (--j - n)) - &c`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC WLAT_ZPOW_SUB_LE THEN ASM_SIMP_TAC[REAL_ZPOW_ADD]]);;

(* A dual of a ball between two balls is a compact open subgroup of          *)
(* finite positive measure.                                                  *)
let WLAT_DUAL_BALL_LATTICE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top i1 i2 j.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_ball (k,l,h,nv,p0,psi,mu) i1 SUBSET
        weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball (k,l,h,nv,p0,psi,mu) j) /\
        weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball (k,l,h,nv,p0,psi,mu) j)
        SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i2
        ==> weil_dual (k,l,h,nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) j) subgroup_of
            ring_additive_group l /\
            compact_in top
              (weil_dual (k,l,h,nv,p0,psi,mu)
                 (weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
            open_in top
              (weil_dual (k,l,h,nv,p0,psi,mu)
                 (weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
            weil_dual (k,l,h,nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) j) IN measure_finite mu /\
            &0 < measure_value mu
                   (weil_dual (k,l,h,nv,p0,psi,mu)
                      (weil_ball (k,l,h,nv,p0,psi,mu) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WLAT_DATUM_MEASURE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `weil_dual (k,l,(h:A->B),nv,p0,psi,mu)
      (weil_ball (k,l,h,nv,p0,psi,mu) j) subgroup_of ring_additive_group l`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP WLAT_DUAL_SUBGROUP) THEN
    REWRITE_TAC[SUBSET; WLAT_BALL_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `dball = weil_dual (k,l,(h:A->B),nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) j)` THEN
  MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `top:B topology`;
                 `weil_ball (k,l,(h:A->B),nv,p0,psi,mu) i1`;
                 `weil_ball (k,l,(h:A->B),nv,p0,psi,mu) i2`; `dball:B->bool`]
    WLAT_SUBGROUP_BETWEEN_COMPACT_OPEN) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[haar_measure];
      FIRST_ASSUM(MP_TAC o SPEC `i1:int` o MATCH_MP WLAT_BALL_SUBGROUP) THEN
      SIMP_TAC[subgroup_of; RING_ADDITIVE_GROUP]];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `top:B topology`;
                 `mu:B measure_space`; `dball:B->bool`]
    WLAT_HAAR_MEASURE_COMPACT_OPEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1 th] THEN MATCH_MP_TAC(CONJUNCT2 th)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN SET_TAC[]);;

let WLAT_DUAL_BALL_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a i j. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                    nv a = nv p0 zpow i
                    ==> IMAGE (ring_mul l (h a))
                          (weil_dual (k,l,h,nv,p0,psi,mu)
                             (weil_ball (k,l,h,nv,p0,psi,mu) j)) =
                        weil_dual (k,l,h,nv,p0,psi,mu)
                          (weil_ball (k,l,h,nv,p0,psi,mu) (j - i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "sc" o MATCH_MP WLAT_DUAL_SCALE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP WLAT_DATUM_HOM) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:A`] WLAT_HOM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:B` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WLAT_DUAL_IN_CARRIER) THENL
   [REMOVE_THEN "sc" (fun th -> ASM_SIMP_TAC[th]);
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_mul l ((h:A->B)(ring_inv k a)) x` THEN
    ASM_SIMP_TAC[] THEN
    REMOVE_THEN "sc" (MP_TAC o SPECL
     [`a:A`; `ring_mul l ((h:A->B)(ring_inv k a)) x`; `i:int`; `j:int`]) THEN
    ASM_SIMP_TAC[RING_MUL]]);;

let WLAT_DUAL_BALL_MEASURE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_dual (k,l,h,nv,p0,psi,mu)
          (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) IN measure_finite mu
        ==> !j. measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j) *
                measure_value mu
                  (weil_dual (k,l,h,nv,p0,psi,mu)
                     (weil_ball (k,l,h,nv,p0,psi,mu) j)) =
                measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) *
                measure_value mu
                  (weil_dual (k,l,h,nv,p0,psi,mu)
                     (weil_ball (k,l,h,nv,p0,psi,mu) (&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:int` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WLAT_DATUM_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP WLAT_DATUM_HOM) THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `--j:int`]
    WLAT_UNIFORMIZER_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `--j:int`; `&0:int`] o
    MATCH_MP WLAT_DUAL_BALL_IMAGE) THEN
  ASM_REWRITE_TAC[INT_ARITH `&0 - --j:int = j`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `a:A`] WLAT_HOM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`(h:A->B) a`;
    `weil_dual (k,l,(h:A->B),nv,p0,psi,mu)
       (weil_ball (k,l,h,nv,p0,psi,mu) (&0))`] o
   CONJUNCT2 o CONJUNCT2 o MATCH_MP WLAT_DATUM_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A` o el 3 o CONJUNCTS o
    MATCH_MP WEIL_NORM_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:int` o CONJUNCT1 o
    MATCH_MP WLAT_BALL_MEASURE) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  SUBGOAL_THEN
   `(nv:A->real) p0 zpow (&2 * j) * nv p0 zpow --j * nv p0 zpow --j = &1`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD] THEN
    SUBGOAL_THEN `&2 * j + --j + --j:int = &0` SUBST1_TAC THENL
     [INT_ARITH_TAC; REWRITE_TAC[REAL_ZPOW_0]];
    CONV_TAC REAL_RING]);;

let WEIL_DUAL_BALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
   weil_datum (k,l,h,nv,p0,psi,mu) n top
   ==> ?c. !j.
         weil_ball (k,l,h,nv,p0,psi,mu) (--j - n) SUBSET
         weil_dual (k,l,h,nv,p0,psi,mu)
           (weil_ball (k,l,h,nv,p0,psi,mu) (j)) /\
         weil_dual (k,l,h,nv,p0,psi,mu)
           (weil_ball (k,l,h,nv,p0,psi,mu) (j)) SUBSET
         weil_ball (k,l,h,nv,p0,psi,mu) (--j - n - &c) /\
         weil_dual (k,l,h,nv,p0,psi,mu)
           (weil_dual (k,l,h,nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) (j))) =
         weil_ball (k,l,h,nv,p0,psi,mu) (j) /\
         weil_dual (k,l,h,nv,p0,psi,mu)
           (weil_ball (k,l,h,nv,p0,psi,mu) (j)) subgroup_of
         ring_additive_group l /\
         compact_in top
           (weil_dual (k,l,h,nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) (j))) /\
         open_in top
           (weil_dual (k,l,h,nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) (j))) /\
         weil_dual (k,l,h,nv,p0,psi,mu)
           (weil_ball (k,l,h,nv,p0,psi,mu) (j)) IN measure_finite mu /\
         &0 < measure_value mu
                (weil_dual (k,l,h,nv,p0,psi,mu)
                   (weil_ball (k,l,h,nv,p0,psi,mu) (j))) /\
         (!y. y IN weil_dual (k,l,h,nv,p0,psi,mu)
                     (weil_ball (k,l,h,nv,p0,psi,mu) (j))
              ==> nv(algebra_norm (k,l) h y) <=
                  nv p0 zpow (--(&2 * j) - &2 * n - &c)) /\
         (!a y i. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                  nv a = nv p0 zpow i /\ y IN ring_carrier l
                  ==> (ring_mul l (h a) y IN
                       weil_dual (k,l,h,nv,p0,psi,mu)
                         (weil_ball (k,l,h,nv,p0,psi,mu) (j - i)) <=>
                       y IN weil_dual (k,l,h,nv,p0,psi,mu)
                              (weil_ball (k,l,h,nv,p0,psi,mu) (j)))) /\
         measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (j)) *
         measure_value mu
           (weil_dual (k,l,h,nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) (j))) =
         measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) *
         measure_value mu
           (weil_dual (k,l,h,nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) (&0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num` (LABEL_TAC "bd") o
    MATCH_MP WLAT_DUAL_BALL_BOUNDS) THEN
  EXISTS_TAC `c:num` THEN X_GEN_TAC `j:int` THEN
  USE_THEN "bd" (STRIP_ASSUME_TAC o SPEC `j:int`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `--j - n:int`; `--j - n - &c:int`;
                 `j:int`] WLAT_DUAL_BALL_LATTICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP WLAT_DUAL_SCALE) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] WLAT_DUAL_BALL_MEASURE)) THEN
    ANTS_TAC THENL
     [REMOVE_THEN "bd" (STRIP_ASSUME_TAC o SPEC `&0:int`) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                     `psi:A->complex`; `mu:B measure_space`; `n:int`;
                     `top:B topology`; `--(&0) - n:int`;
                     `--(&0) - n - &c:int`; `&0:int`]
        WLAT_DUAL_BALL_LATTICE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      DISCH_THEN(ACCEPT_TAC o SPEC `j:int`)]]);;

(* ------------------------------------------------------------------------- *)
(* A self-dual multiple of the measure.                                      *)
(* ------------------------------------------------------------------------- *)

(* The balls, the polar form and the duals do not depend on the measure.     *)
let WLAT_MEASURE_INDEPENDENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu mu'.
        (!j. weil_ball (k,l,h,nv,p0,psi,mu') j =
             weil_ball (k,l,h,nv,p0,psi,mu) j) /\
        (!x y. weil_polar (k,l,h,nv,p0,psi,mu') x y =
               weil_polar (k,l,h,nv,p0,psi,mu) x y) /\
        (!s. weil_dual (k,l,h,nv,p0,psi,mu') s =
             weil_dual (k,l,h,nv,p0,psi,mu) s)`,
  REWRITE_TAC[weil_ball; weil_polar; weil_dual]);;

let WEIL_SELFDUAL_EXISTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
   weil_datum (k,l,h,nv,p0,psi,mu) n top
   ==> ?c. &0 < c /\
           weil_datum (k,l,h,nv,p0,psi,measure_scale c mu) n top /\
           weil_selfdual (k,l,h,nv,p0,psi,measure_scale c mu)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `m1 = measure_value mu (weil_ball (k,l,(h:A->B),nv,p0,psi,mu) (&0))` THEN
  ABBREV_TAC
   `m2 = measure_value mu
           (weil_dual (k,l,(h:A->B),nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) (&0)))` THEN
  SUBGOAL_THEN `&0 < (m1:real) /\ &0 < (m2:real)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m1"; "m2"] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o el 10 o CONJUNCTS o
        MATCH_MP WEIL_BALL_LATTICE);
      FIRST_ASSUM(X_CHOOSE_THEN `c:num` (MP_TAC o SPEC `&0:int`) o
        MATCH_MP WEIL_DUAL_BALL) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `c = inv(sqrt(m1 * m2))` THEN
  SUBGOAL_THEN `&0 < (c:real)` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_LT_INV THEN
    MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`;
                 `measure_scale c (mu:B measure_space)`]
    WLAT_MEASURE_INDEPENDENT) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[weil_datum; weil_selfdual; th]) THEN
  ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weil_datum]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC(CONJUNCTS th) THEN
    ASSUME_TAC(el 15 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 18 (CONJUNCTS th))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC WLAT_HAAR_MEASURE_SCALE THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `(c:real) pow 2 * (m1 * m2) = &1` MP_TAC THENL
     [EXPAND_TAC "c" THEN REWRITE_TAC[REAL_POW_INV] THEN
      SUBGOAL_THEN `sqrt(m1 * m2) pow 2 = m1 * m2` SUBST1_TAC THENL
       [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MATCH_MP_TAC REAL_MUL_LINV THEN
        MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REWRITE_TAC[]];
      CONV_TAC REAL_RING]]);;

the_interface := weillattice_saved_interface;;
