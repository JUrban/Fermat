(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the Weil     *)
(* representation of SL2 over a local field attached to a quadratic          *)
(* algebra, part 3: the constants gamma and eta.                             *)
(*                                                                           *)
(* Setting: D = (k,l,h,nv,p0,psi,mu) with weil_datum D n top                 *)
(* (FLT/weildatum.ml): k a nonarchimedean local field with absolute          *)
(* value nv and uniformizer p0, r = nv p0, l a k-algebra of rank 2 with norm *)
(* N and trace Tr, B the polar form of N, psi a character of level n, mu a   *)
(* Haar measure of l; weil_ball D j = p0^j O_l. G(b) = weil_gauss D b is the *)
(* stable value of the integral of psi(b N y) over large lattices, gamma =   *)
(* weil_gamma D = G(1), and eta = weil_eta D is 1 on the norms of the units  *)
(* of l and -1 elsewhere. Clause W8 of the datum: l has an idempotent other  *)
(* than 0, 1 (the split case) or N vanishes only at 0 (the field case, with  *)
(* (F2) to (F4): nv(N x) <= 1 only for integers, the norms have index at     *)
(* most 2, the elements close to 1 are norms).                               *)
(*                                                                           *)
(* The statements:                                                           *)
(*   WEIL_SPLIT_COORDINATES     for an idempotent e other than 0, 1: every x *)
(*     is h x1 e + h x2 (1 - e), N = x1 x2, Tr = x1 + x2, and x is in the    *)
(*     ball j iff nv x1, nv x2 <= r^j.                                       *)
(*   WEIL_SPLIT_CONSTANTS       split and self-dual: gamma = 1, eta = 1 on   *)
(*     k^x, the dual of O_l is the ball -n.                                  *)
(*   WEIL_GAUSS_ETA             G(b) = gamma eta(b) / nv b.                  *)
(*   WEIL_GAUSS_STABLE          the same for the integral of psi(b N) over   *)
(*     every lattice that contains a large ball.                             *)
(*   WEIL_GAMMA_ETA             |gamma| = 1, gamma^2 = eta(-1), eta is       *)
(*     multiplicative on k^x, 1 on norms, 1 near 1, with values 1, -1.       *)
(*   WEIL_UNRAMIFIED_CONSTANTS  level 0 and the dual of O_l equal to O_l:    *)
(*     gamma = 1, mu(O_l) = 1, eta = 1 on the units of k, which are norms    *)
(*     of integers; in the field case eta(p0) = -1 and the integers of norm  *)
(*     in p are in p0 O_l.                                                   *)
(* Further theorems (prefix WCON_), all without the self-duality:            *)
(*   WCON_GAUSS_SCALING     G(b N t) = G(b) / nv(N t) for every unit t of l. *)
(*   WCON_GAUSS_STABLE_GEN  the integral of psi(b N) over every lattice that *)
(*     contains a large ball is G(b).                                        *)
(*   WCON_SPLIT_GAUSS       split: G(b) = r^-(i + n) mu(O_l) for nv b = r^i. *)
(*   WCON_FIELD_POLAR_COORDINATES  field: polar coordinates for the norm     *)
(*     map (see the route below).                                            *)
(*   WCON_FIELD_NONNORM     field: G(1) + nv(b) G(b) = 0 if b is not a norm. *)
(*   WCON_FIELD_GAUSS       field: G(b) = gamma eta(b) / nv b.               *)
(*   WCON_GAUSS_ETA_GEN     both cases: G(b) = gamma eta(b) / nv b.          *)
(*                                                                           *)
(* Route. Algebra of an idempotent e: N e = 0, Tr e = 1 by Cayley-Hamilton   *)
(* (WEIL_NORM_TRACE); a nilpotent is 0 because the polar form is             *)
(* nondegenerate; hence x e = h(Tr(x e)) e and the coordinates. A subgroup   *)
(* between two balls is compact and open (OPEN_IN_SUBGROUP_NEIGHBOURHOOD,    *)
(* CLOSED_IN_OPEN_SUBGROUP of Multivariate/profinite_groups.ml), so          *)
(* WEIL_GAUSS_STABLE_RAW and WEIL_DUAL_BALL give G(b) on every large         *)
(* lattice, and WEIL_INTEGRAL_SUBST for psi(b N) on a large ball gives the   *)
(* scaling rule. Split case: for nv b = r^i with i + n even the ball j, 2 j  *)
(* = -i - n, contains its dual for psi(b B) and psi(b N) = 1 on it, so G(b)  *)
(* is its measure; the odd case follows by the scaling rule with the unit    *)
(* p0 e + (1 - e) of norm p0.                                                *)
(* Field case. By the scaling rule nv(b) G(b) = gamma for norms b. For a     *)
(* non-norm b: G(1) + nv(b) G(b) = 0 by polar coordinates in a symmetric     *)
(* form: with U =                                                            *)
(* {u | nv(u - 1) <= r^m} inside the norms, a shell of k is a finite         *)
(* disjoint union of cosets c U; the set {y | N y in c U} has volume nv(c)   *)
(* V if c is a norm (WEIL_INTEGRAL_SUBST) and is empty otherwise, and every  *)
(* c is in exactly one of H, b H by (F3); so for g constant on the cosets,   *)
(* mk(U) times (the integral of g(N y) plus nv(b) times that of g(b N y)     *)
(* over l) is V times the integral of g over the shell for the Haar measure  *)
(* mk of clause W2 (WCON_FIELD_POLAR_COORDINATES). With g = psi on the       *)
(* shell between r^-n and r^-J and g = 1 on the next two shells, and the     *)
(* volumes of {nv(b N y) <= r^e} (lattices, because nv o N is ultrametric),  *)
(* the sum is a multiple of the integral of psi over a ball of k on which    *)
(* psi is not trivial, which is 0.                                           *)
(* Both cases: clause W8. gamma^2 = eta(-1) from WEIL_GAUSS_NORM (G(-1) =    *)
(* cnj G(1)); eta multiplicative from a general lemma on subgroups of index  *)
(* at most 2 applied to unit_group k. Unramified: WEIL_GAUSS_STABLE_RAW      *)
(* with j = 0 gives G(a) = mu(O_l) = 1 for units a; the inert facts: x / p0  *)
(* is in the dual of O_l.                                                    *)
(*                                                                           *)
(* Ingredients of the tree. Absolute values: ANT/dedekind_absolute.ml        *)
(* (ABSOLUTE_VALUE_MUL, _INV, _POW, NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE,    *)
(* _SUB_LE, _ADD_STRICT) and FLT/localfield_topology.ml                      *)
(* (ABSOLUTE_VALUE_METRIC_FIELD, OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD).       *)
(* Measures and integrals: FLT/measurespace.ml (the definitions,             *)
(* MEASURE_INTEGRAL_PUSHFORWARD, MEASURE_VALUE_POS), measureintegral.ml      *)
(* (MEASURE_INTEGRAL_0, _ADD, _VSUM, _COMPLEX_LMUL) and haarmeasure.ml       *)
(* (MEASURE_INTEGRAL_EQ_ON, MEASURE_INTEGRAL_INDICATOR_CONST,                *)
(* HAAR_MEASURE_OPEN_POS). Compactness: Multivariate/metric.ml               *)
(* (COMPACT_IN_IMP_TOTALLY_BOUNDED_IN, CLOSED_COMPACT_IN). Open subgroups:   *)
(* Multivariate/profinite_groups.ml (as above). Rings and groups:            *)
(* Library/ringtheory.ml, Library/ring_groups.ml, Library/grouptheory.ml.    *)
(* Norm and trace enter only through WEIL_NORM_TRACE.                        *)
(*                                                                           *)
(* Of FLT/weillattice.ml and FLT/weilfourier.ml the main theorems            *)
(* are used (WEIL_NORM_TRACE, WEIL_POLAR_BILINEAR, WEIL_BALL_LATTICE,        *)
(* WEIL_DUAL_BALL; WEIL_INTEGRAL_SUBST, WEIL_SCHWARTZ_OPERATORS,             *)
(* WEIL_GAUSS_STABLE_RAW, WEIL_GAUSS_NORM), and two lemmas of weillattice.ml *)
(* (WLAT_UNIFORMIZER_ZPOW, WLAT_POLAR_SYM). Never STRIP_ASSUME_TAC           *)
(* WEIL_BALL_LATTICE or WEIL_POLAR_BILINEAR as a whole: the measure of a     *)
(* ball in terms of the ball 0 and the equations for the polar form are      *)
(* looping rewrite rules; use WCON_BALL, WCON_BALL_MEASURE, the WCON_POLAR_  *)
(* theorems and WLAT_POLAR_SYM.                                              *)
(*                                                                           *)
(* Loading: the three needs lines below; the file sets its numeral           *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 77 of the 78 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weilconst_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/weillattice.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
needs "ANT/dedekind_absolute_lemmas.ml";;
type_invention_error := weilconst_saved_tie;;

let weilconst_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* RING_TAC on the listed assumptions only (the other assumptions are        *)
(* dropped: equations between sets would stop RING_RULE).                    *)

let WCON_RING_TAC tms =
  MAP_EVERY UNDISCH_TAC tms THEN POP_ASSUM_LIST(K ALL_TAC) THEN RING_TAC;;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let WCON_ZERODIVISOR_NOT_UNIT = prove
 (`!(l:B ring) x y.
        x IN ring_carrier l /\ y IN ring_carrier l /\
        ring_mul l x y = ring_0 l /\ ~(y = ring_0 l)
        ==> ~(ring_unit l x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `~(y:B = ring_0 l)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `y:B = ring_mul l (ring_mul l x y) u` SUBST1_TAC THENL
   [RING_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_MUL_LZERO]]);;

(* h is a homomorphism of a field: h a is a unit of l for a <> 0. *)

let WCON_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        ring_homomorphism (k,l) h
        ==> (!a. a IN ring_carrier k ==> h a IN ring_carrier l) /\
            h(ring_0 k) = ring_0 l /\ h(ring_1 k) = ring_1 l /\
            (!a. a IN ring_carrier k
                 ==> h(ring_neg k a) = ring_neg l (h a)) /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                   ==> h(ring_add k a b) = ring_add l (h a) (h b)) /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                   ==> h(ring_sub k a b) = ring_sub l (h a) (h b)) /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                   ==> h(ring_mul k a b) = ring_mul l (h a) (h b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_SUB] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[]);;

let WCON_SCALAR_CANCEL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a x.
        field k /\ ring_homomorphism (k,l) h /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\ x IN ring_carrier l
        ==> ring_mul l (h(ring_inv k a)) (ring_mul l (h a) x) = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  SUBGOAL_THEN `ring_inv k (a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`ring_inv k (a:A)`; `a:A`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[FIELD_MUL_LINV; RING_MUL_LID]);;

let WCON_SCALAR_CANCEL_INV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a x.
        field k /\ ring_homomorphism (k,l) h /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\ x IN ring_carrier l
        ==> ring_mul l (h a) (ring_mul l (h(ring_inv k a)) x) = x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  SUBGOAL_THEN `ring_inv k (a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`a:A`; `ring_inv k (a:A)`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_LID]);;


(* The complementary idempotent. *)

let WCON_IDEMPOTENT_COMPLEMENT = prove
 (`!(l:B ring) e.
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> ring_sub l (ring_1 l) e IN ring_carrier l /\
            ring_mul l (ring_sub l (ring_1 l) e) (ring_sub l (ring_1 l) e) =
            ring_sub l (ring_1 l) e /\
            ~(ring_sub l (ring_1 l) e = ring_0 l) /\
            ~(ring_sub l (ring_1 l) e = ring_1 l) /\
            ring_mul l e (ring_sub l (ring_1 l) e) = ring_0 l /\
            ring_add l e (ring_sub l (ring_1 l) e) = ring_1 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN
  REPEAT CONJ_TAC THENL
   [WCON_RING_TAC [`ring_mul l (e:B) e = e`; `(e:B) IN ring_carrier l`];
    DISCH_TAC THEN UNDISCH_TAC `~(e:B = ring_0 l)` THEN REWRITE_TAC[] THEN
    WCON_RING_TAC [`ring_sub l (ring_1 l) e:B = ring_1 l`;
                   `(e:B) IN ring_carrier l`];
    WCON_RING_TAC [`ring_mul l (e:B) e = e`; `(e:B) IN ring_carrier l`];
    WCON_RING_TAC [`(e:B) IN ring_carrier l`]]);;

(* Two elements of k with small product and small sum are small (from        *)
(* NONARCHIMEDEAN_ABSOLUTE_VALUE_MUL_ADD_BOUND of ANT/dedekind_absolute.ml). *)

let WCON_ULTRA_PRODUCT_SUM = prove
 (`!(k:A ring) nv x1 x2 R.
        nonarchimedean_absolute_value k nv /\
        x1 IN ring_carrier k /\ x2 IN ring_carrier k /\ &0 <= R
        ==> (nv(ring_mul k x1 x2) <= R * R /\ nv(ring_add k x1 x2) <= R <=>
             nv x1 <= R /\ nv x2 <= R)`,
  SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_MUL_ADD_BOUND]);;

(* The values of nv are powers of r: strict inequalities improve by one      *)
(* (from ABSOLUTE_VALUE_DISCRETE_STEP of ANT/dedekind_absolute.ml).          *)

let WCON_VALUE_STEP = prove
 (`!(k:A ring) nv p0 x (j:int).
        absolute_value k nv /\ &0 < nv p0 /\ nv p0 < &1 /\
        (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
             ==> ?j:int. nv x = nv p0 zpow j) /\
        x IN ring_carrier k
        ==> (nv x < nv p0 zpow j <=> nv x <= nv p0 zpow (j + &1))`,
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC(ISPECL
   [`k:A ring`; `nv:A->real`; `(nv:A->real) p0`; `x:A`; `j:int`]
   ABSOLUTE_VALUE_DISCRETE_STEP));;

(* A subgroup H of a group G such that the product of two elements           *)
(* outside H is in H (index at most 2) gives a character with values 1, -1.  *)

let WCON_INDEX_TWO_CHARACTER = prove
 (`!(G:A group) H.
        H subgroup_of G /\
        (!a b. a IN group_carrier G /\ b IN group_carrier G /\
               ~(a IN H) /\ ~(b IN H)
               ==> group_mul G a b IN H)
        ==> !a b. a IN group_carrier G /\ b IN group_carrier G
                  ==> (if group_mul G a b IN H then Cx(&1) else --Cx(&1)) =
                      (if a IN H then Cx(&1) else --Cx(&1)) *
                      (if b IN H then Cx(&1) else --Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(a:A) IN H` THEN ASM_CASES_TAC `(b:A) IN H` THEN
  ASM_SIMP_TAC[] THENL
   [CONV_TAC COMPLEX_RING;
    SUBGOAL_THEN `~(group_mul G (a:A) b IN H)`
     (fun th -> REWRITE_TAC[th] THEN CONV_TAC COMPLEX_RING) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((b:A) IN H)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `b:A = group_mul G (group_inv G a) (group_mul G a b)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                   GROUP_MUL_LID];
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN `~(group_mul G (a:A) b IN H)`
     (fun th -> REWRITE_TAC[th] THEN CONV_TAC COMPLEX_RING) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((a:A) IN H)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `a:A = group_mul G (group_mul G a b) (group_inv G b)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID];
      ASM_SIMP_TAC[]];
    CONV_TAC COMPLEX_RING]);;

(* x in c (1 + p^m) has the absolute value of c. *)

let WCON_UNIT_COSET_VALUE = prove
 (`!(k:A ring) nv q x c.
        nonarchimedean_absolute_value k nv /\
        x IN ring_carrier k /\ c IN ring_carrier k /\ q < &1 /\
        nv(ring_sub k x c) <= q * nv c
        ==> nv x = nv c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `absolute_value (k:A ring) nv` ASSUME_TAC THENL
   [ASM_MESON_TAC[nonarchimedean_absolute_value]; ALL_TAC] THEN
  ASM_CASES_TAC `c:A = ring_0 k` THENL
   [UNDISCH_TAC `nv(ring_sub k x c:A) <= q * nv c` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; RING_SUB_RZERO; REAL_MUL_RZERO] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `x:A`] ABSOLUTE_VALUE_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (nv:A->real) c` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `x:A = ring_add k c (ring_sub k x c)` SUBST1_TAC THENL
   [UNDISCH_TAC `(c:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(x:A) IN ring_carrier k` THEN
    REPEAT STRIP_TAC THEN RING_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  TRANS_TAC REAL_LET_TRANS `q * (nv:A->real) c` THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  ASM_SIMP_TAC[REAL_LT_RMUL_EQ]);;

(* The relation "x is in c U" is symmetric and transitive. *)

let WCON_UNIT_COSET_SYM = prove
 (`!(k:A ring) nv q x c.
        nonarchimedean_absolute_value k nv /\
        x IN ring_carrier k /\ c IN ring_carrier k /\ q < &1 /\
        nv(ring_sub k x c) <= q * nv c
        ==> nv(ring_sub k c x) <= q * nv x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `q:real`; `x:A`; `c:A`]
    WCON_UNIT_COSET_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `c:A`; `x:A`]
    ABSOLUTE_VALUE_SUB) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[nonarchimedean_absolute_value];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let WCON_UNIT_COSET_TRANS = prove
 (`!(k:A ring) nv q x c e.
        nonarchimedean_absolute_value k nv /\
        x IN ring_carrier k /\ c IN ring_carrier k /\ e IN ring_carrier k /\
        q < &1 /\
        nv(ring_sub k x c) <= q * nv c /\ nv(ring_sub k c e) <= q * nv e
        ==> nv(ring_sub k x e) <= q * nv e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `q:real`; `c:A`; `e:A`]
    WCON_UNIT_COSET_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub k x e:A = ring_add k (ring_sub k x c) (ring_sub k c e)`
  SUBST1_TAC THENL
   [WCON_RING_TAC
     [`(x:A) IN ring_carrier k`; `(c:A) IN ring_carrier k`;
      `(e:A) IN ring_carrier k`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_sub k x c:A`;
                 `ring_sub k c e:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  UNDISCH_TAC `nv(ring_sub k c e:A) <= q * nv e` THEN
  UNDISCH_TAC `nv(ring_sub k x c:A) <= q * nv c` THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* A set of nonzero elements of a nonarchimedean field that is totally       *)
(* bounded, bounded away from 0 and stable under multiplication by U =       *)
(* {u | nv(u - 1) <= q} is a finite disjoint union of cosets c U: a finite   *)
(* set R of representatives and a choice function rep.                       *)

let WCON_UNIT_COSET_REPRESENTATIVES = prove
 (`!(k:A ring) nv q d s.
        field k /\ nonarchimedean_absolute_value k nv /\
        &0 < q /\ q < &1 /\ &0 < d /\
        totally_bounded_in (absolute_value_metric k nv) s /\
        s SUBSET ring_carrier k /\
        (!x. x IN s ==> d <= nv x) /\
        (!x c. x IN ring_carrier k /\ c IN s /\
               nv(ring_sub k x c) <= q * nv c ==> x IN s)
        ==> ?R rep. FINITE R /\ R SUBSET s /\
                    (!x. x IN s
                         ==> rep x IN R /\
                             nv(ring_sub k x (rep x)) <= q * nv(rep x)) /\
                    (!x c. x IN ring_carrier k /\ c IN R /\
                           nv(ring_sub k x c) <= q * nv c
                           ==> rep x = c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `absolute_value (k:A ring) nv` ASSUME_TAC THENL
   [ASM_MESON_TAC[nonarchimedean_absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN s ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep:A->A. !x. rep x = @c. c IN s /\ nv(ring_sub k x c) <= q * nv c`
   (X_CHOOSE_THEN `rep:A->A` (LABEL_TAC "repdef"))
  THENL
   [EXISTS_TAC `\x:A. @c:A. c IN s /\ nv(ring_sub k x c) <= q * nv c` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN s
          ==> rep x IN s /\ nv(ring_sub k x (rep x)) <= q * nv(rep x)`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "repdef" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN
    ASM_SIMP_TAC[RING_SUB_REFL; ABSOLUTE_VALUE_0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ y IN s /\
            nv(ring_sub k x y) <= q * nv y
            ==> (rep:A->A) x = rep y`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "repdef" (fun th -> REWRITE_TAC[th]) THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `(c:A) IN s` THEN ASM_REWRITE_TAC[] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC WCON_UNIT_COSET_TRANS THEN EXISTS_TAC `x:A` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC WCON_UNIT_COSET_SYM THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC WCON_UNIT_COSET_TRANS THEN EXISTS_TAC `y:A` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "repdef" (K ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC [`IMAGE (rep:A->A) s`; `rep:A->A`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `q * d:real` o
      GEN_REWRITE_RULE I [totally_bounded_in]) THEN
    ASM_SIMP_TAC[REAL_LT_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE (rep:A->A) t` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC; IN_MBALL] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "key" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(y:A) IN s` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `x:A`; `y:A`]
      ABSOLUTE_VALUE_SUB) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC REAL_LE_TRANS `q * d:real` THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_LMUL_EQ];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `x0:A` THEN
    REPEAT DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(rep:A->A)(rep(x0:A))` THEN CONJ_TAC THENL
     [USE_THEN "key" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      CONV_TAC SYM_CONV THEN USE_THEN "key" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]]]);;

(* A shell {lo < nv x <= hi} of k is a finite disjoint union of cosets of    *)
(* the unit group {u | nv(u - 1) <= q}, in the form of a sum formula.        *)

let WCON_SHELL_PARTITION = prove
 (`!(k:A ring) nv q lo hi.
        field k /\ nonarchimedean_absolute_value k nv /\
        (!r. compact_in (mtopology(absolute_value_metric k nv))
                        {x | x IN ring_carrier k /\ nv x <= r}) /\
        &0 < q /\ q < &1 /\ &0 < lo
        ==> ?R rep.
              FINITE R /\
              (!c. c IN R
                   ==> c IN ring_carrier k /\ ~(c = ring_0 k) /\
                       lo < nv c /\ nv c <= hi) /\
              (!x. x IN ring_carrier k /\ lo < nv x /\ nv x <= hi
                   ==> rep x IN ring_carrier k /\
                       lo < nv(rep x) /\ nv(rep x) <= hi /\
                       nv(ring_sub k x (rep x)) <= q * nv(rep x)) /\
              (!x (g:A->complex).
                   x IN ring_carrier k
                   ==> vsum R (\c. if nv(ring_sub k x c) <= q * nv c
                                   then g c else Cx(&0)) =
                       if lo < nv x /\ nv x <= hi then g(rep x)
                       else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `absolute_value (k:A ring) nv` ASSUME_TAC THENL
   [ASM_MESON_TAC[nonarchimedean_absolute_value]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nv:A->real`; `q:real`; `lo:real`;
    `{x:A | x IN ring_carrier k /\ lo < nv x /\ nv x <= hi}`]
   WCON_UNIT_COSET_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TOTALLY_BOUNDED_IN_SUBSET THEN
      EXISTS_TAC `{x:A | x IN ring_carrier k /\ nv x <= hi}` THEN
      ASM_SIMP_TAC[COMPACT_IN_IMP_TOTALLY_BOUNDED_IN] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(nv:A->real) x = nv c` (fun th -> ASM_REWRITE_TAC[th])
      THEN MATCH_MP_TAC WCON_UNIT_COSET_VALUE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `q:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `R:A->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rep:A->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "rep") (LABEL_TAC "uniq")))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    USE_THEN "sub" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(c:A) IN R`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `lo < (nv:A->real)(ring_0 k)` THEN
    UNDISCH_TAC `&0 < lo` THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "sub" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(rep:A->A) x IN R`))) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A`; `g:A->complex`] THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [USE_THEN "rep" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      TRANS_TAC EQ_TRANS
       `vsum R (\c:A. if c = rep(x:A) then (g:A->complex)(rep x)
                      else Cx(&0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        ASM_CASES_TAC `c:A = rep(x:A)` THENL
         [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "uniq" (MP_TAC o SPECL [`x:A`; `c:A`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_SMT_TAC[]];
        REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA] THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC(MESON[VSUM_EQ_0; COMPLEX_VEC_0]
       `(!c:A. c IN R ==> f c = Cx(&0)) ==> vsum R f = Cx(&0)`) THEN
      X_GEN_TAC `c:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "sub" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(c:A) IN R`))) THEN
      UNDISCH_TAC `~(lo < (nv:A->real) x /\ nv x <= hi)` THEN
      SUBGOAL_THEN `(nv:A->real) x = nv c` (fun th -> ASM_REWRITE_TAC[th])
      THEN MATCH_MP_TAC WCON_UNIT_COSET_VALUE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `q:real`] THEN ASM_REWRITE_TAC[]]]);;

(* Translation invariance of the integral; a function that a translation     *)
(* multiplies by c <> 1 has integral 0 (the local lemmas TF2_TR, TF2_ZERO    *)
(* of tatelocal_fourier.ml, for groups).                                     *)

let WCON_INTEGRAL_TRANSLATION = prove
 (`!(G:A group) (m:A measure_space) (f:A->complex) a.
        left_invariant_measure G m /\ a IN group_carrier G
        ==> measure_integral m (\x. f(group_mul G a x)) =
            measure_integral m f`,
  REWRITE_TAC[left_invariant_measure] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
  MP_TAC(ISPECL [`group_mul G (a:A)`; `group_carrier G:A->bool`;
    `m:A measure_space`; `f:A->complex`] MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_MUL; o_DEF; ETA_AX]);;

let WCON_INTEGRAL_EQ_0 = prove
 (`!(G:A group) (m:A measure_space) (g:A->complex) c a.
        left_invariant_measure G m /\ a IN group_carrier G /\
        ~(c = Cx(&1)) /\
        (!x. x IN group_carrier G ==> g(group_mul G a x) = c * g x)
        ==> measure_integral m g = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral m (\x. c * (g:A->complex) x) = measure_integral m g`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `measure_integral m (\x. (g:A->complex)(group_mul G a x))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`;
        `\x:A. (g:A->complex)(group_mul G a x)`;
        `\x:A. c * (g:A->complex) x`] MEASURE_INTEGRAL_EQ_ON) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC WCON_INTEGRAL_TRANSLATION THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `measure_integrable m (g:A->complex)` THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `g:A->complex`; `c:complex`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(c = Cx(&1))` THEN
    CONV_TAC COMPLEX_FIELD;
    ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]]);;

(* The Haar measure of a nonarchimedean local field: balls, the cosets of    *)
(* the unit group {u | nv(u - 1) <= q}.                                      *)

let WCON_FIELD_BALL_FINITE = prove
 (`!(k:A ring) nv mk R.
        field k /\ nonarchimedean_absolute_value k nv /\
        (!r. compact_in (mtopology(absolute_value_metric k nv))
                        {x | x IN ring_carrier k /\ nv x <= r}) /\
        haar_measure (ring_additive_group k)
                     (mtopology(absolute_value_metric k nv)) mk
        ==> {x | x IN ring_carrier k /\ nv x <= R} IN measure_finite mk`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  ASM_SIMP_TAC[]);;


let WCON_FIELD_UNITS_MEASURE = prove
 (`!(k:A ring) nv mk q.
        field k /\ nonarchimedean_absolute_value k nv /\
        (!r. compact_in (mtopology(absolute_value_metric k nv))
                        {x | x IN ring_carrier k /\ nv x <= r}) /\
        haar_measure (ring_additive_group k)
                     (mtopology(absolute_value_metric k nv)) mk /\
        &0 < q /\ q < &1
        ==> {u | u IN ring_carrier k /\
                 nv(ring_sub k u (ring_1 k)) <= q} IN measure_finite mk /\
            &0 < measure_value mk
                   {u | u IN ring_carrier k /\
                        nv(ring_sub k u (ring_1 k)) <= q}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `absolute_value (k:A ring) nv` ASSUME_TAC THENL
   [ASM_MESON_TAC[nonarchimedean_absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real)(ring_1 k) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. u IN mcball (absolute_value_metric k nv) (ring_1 k,q) <=>
          u IN ring_carrier k /\ nv(ring_sub k (ring_1 k) u) <= q`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[IN_MCBALL] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{u:A | u IN ring_carrier k /\ nv(ring_sub k u (ring_1 k)) <= q} =
    mcball (absolute_value_metric k nv) (ring_1 k,q)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `u:A` THEN
    ASM_CASES_TAC `(u:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `u:A`; `ring_1 k:A`]
      ABSOLUTE_VALUE_SUB) THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `compact_in (mtopology(absolute_value_metric k nv))
               (mcball (absolute_value_metric k nv) (ring_1 k:A,q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `{x:A | x IN ring_carrier k /\ nv x <= &1}` THEN
    ASM_REWRITE_TAC[CLOSED_IN_MCBALL; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `u:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `u:A = ring_sub k (ring_1 k) (ring_sub k (ring_1 k) u)`
    SUBST1_TAC THENL
     [WCON_RING_TAC [`(u:A) IN ring_carrier k`]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_1 k:A`;
                   `ring_sub k (ring_1 k) u:A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    UNDISCH_TAC `nv(ring_sub k (ring_1 k) u:A) <= q` THEN
    UNDISCH_TAC `q < &1` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN
   `mcball (absolute_value_metric k nv) (ring_1 k:A,q) IN measure_finite mk`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_additive_group (k:A ring)`;
                 `mtopology(absolute_value_metric (k:A ring) nv)`;
                 `mk:A measure_space`;
                 `mcball (absolute_value_metric k nv) (ring_1 k:A,q)`]
    HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[measure_null] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `ring_1 k:A` THEN
      ASM_SIMP_TAC[RING_1; RING_SUB_REFL; ABSOLUTE_VALUE_0;
                   REAL_LT_IMP_LE]];
    MP_TAC(ISPECL [`mk:A measure_space`;
                   `mcball (absolute_value_metric k nv) (ring_1 k:A,q)`]
      MEASURE_VALUE_POS) THEN
    REAL_ARITH_TAC]);;


let WCON_FIELD_UNIT_COSET_MEASURE = prove
 (`!(k:A ring) nv mk q c.
        field k /\ nonarchimedean_absolute_value k nv /\
        (!r. compact_in (mtopology(absolute_value_metric k nv))
                        {x | x IN ring_carrier k /\ nv x <= r}) /\
        haar_measure (ring_additive_group k)
                     (mtopology(absolute_value_metric k nv)) mk /\
        (!a s. a IN ring_carrier k /\ ~(a = ring_0 k) /\
               s IN measure_finite mk
               ==> IMAGE (ring_mul k a) s IN measure_finite mk /\
                   measure_value mk (IMAGE (ring_mul k a) s) =
                   nv a * measure_value mk s) /\
        &0 < q /\ q < &1 /\ c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> {x | x IN ring_carrier k /\
                 nv(ring_sub k x c) <= q * nv c} IN measure_finite mk /\
            measure_value mk
              {x | x IN ring_carrier k /\ nv(ring_sub k x c) <= q * nv c} =
            nv c *
            measure_value mk
              {u | u IN ring_carrier k /\ nv(ring_sub k u (ring_1 k)) <= q}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `absolute_value (k:A ring) nv` ASSUME_TAC THENL
   [ASM_SMT_TAC[nonarchimedean_absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:A | x IN ring_carrier k /\ nv(ring_sub k x c) <= q * nv c} =
    IMAGE (ring_mul k c)
          {u | u IN ring_carrier k /\ nv(ring_sub k u (ring_1 k)) <= q}`
  SUBST1_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `mk:A measure_space`; `q:real`]
      WCON_FIELD_UNITS_MEASURE) THEN
    ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `&0 < (nv:A->real) c` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. u IN ring_carrier k
          ==> nv(ring_sub k (ring_mul k c u) c) =
              nv c * nv(ring_sub k u (ring_1 k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k c u) c:A =
      ring_mul k c (ring_sub k u (ring_1 k))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_1; RING_RULE
       `ring_mul k c (ring_sub k u (ring_1 k)):A =
        ring_sub k (ring_mul k c u) c`];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_SUB; RING_1]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_mul k (ring_inv k c) x:A` THEN
    SUBGOAL_THEN `ring_inv k c:A IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k c (ring_mul k (ring_inv k c) x):A = x`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_LID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k (ring_inv k c) x:A`) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    DISCH_TAC THEN UNDISCH_TAC `nv(ring_sub k x c:A) <= q * nv c` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ];
    X_GEN_TAC `u:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]);;

(* The integral over k of a finite combination of indicators of cosets of    *)
(* the unit group.                                                           *)

let WCON_FIELD_COSET_SUM_INTEGRAL = prove
 (`!(k:A ring) nv mk q R (g:A->complex).
        field k /\ nonarchimedean_absolute_value k nv /\
        (!r. compact_in (mtopology(absolute_value_metric k nv))
                        {x | x IN ring_carrier k /\ nv x <= r}) /\
        haar_measure (ring_additive_group k)
                     (mtopology(absolute_value_metric k nv)) mk /\
        (!a s. a IN ring_carrier k /\ ~(a = ring_0 k) /\
               s IN measure_finite mk
               ==> IMAGE (ring_mul k a) s IN measure_finite mk /\
                   measure_value mk (IMAGE (ring_mul k a) s) =
                   nv a * measure_value mk s) /\
        &0 < q /\ q < &1 /\ FINITE R /\
        (!c. c IN R ==> c IN ring_carrier k /\ ~(c = ring_0 k))
        ==> measure_integrable mk
             (\x. vsum R (\c. if x IN ring_carrier k /\
                                 nv(ring_sub k x c) <= q * nv c
                              then g c else Cx(&0))) /\
            measure_integral mk
             (\x. vsum R (\c. if x IN ring_carrier k /\
                                 nv(ring_sub k x c) <= q * nv c
                              then g c else Cx(&0))) =
            Cx(measure_value mk
                {u | u IN ring_carrier k /\
                     nv(ring_sub k u (ring_1 k)) <= q}) *
            vsum R (\c. Cx(nv c) * g c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`mk:A measure_space`;
    `\(c:A) (x:A). if x IN ring_carrier k /\
                      nv(ring_sub k x c) <= q * nv c
                   then (g:A->complex) c else Cx(&0)`;
    `R:A->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c:A. c IN R
          ==> measure_integrable mk
               (\x. if x IN ring_carrier k /\
                       nv(ring_sub k x c) <= q * nv c
                    then (g:A->complex) c else Cx(&0)) /\
              measure_integral mk
               (\x. if x IN ring_carrier k /\
                       nv(ring_sub k x c) <= q * nv c
                    then (g:A->complex) c else Cx(&0)) =
              Cx(measure_value mk
                  {u | u IN ring_carrier k /\
                       nv(ring_sub k u (ring_1 k)) <= q}) *
              Cx(nv c) * g c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `mk:A measure_space`;
                   `q:real`; `c:A`] WCON_FIELD_UNIT_COSET_MEASURE) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`mk:A measure_space`;
      `{x:A | x IN ring_carrier k /\ nv(ring_sub k x c) <= q * nv c}`;
      `(g:A->complex) c`] MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0; COMPLEX_CMUL; CX_MUL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[VSUM_COMPLEX_LMUL]);;

let WCON_INTEGRAL_ZERO = prove
 (`!m:A measure_space. measure_integral m (\x. Cx(&0)) = Cx(&0)`,
  GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

let WCON_INTEGRAL_EQ = prove
 (`!m (f:A->complex) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `g:A->complex`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The basics of the datum.                                                  *)
(* ------------------------------------------------------------------------- *)

let WCON_DATUM_BASE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> field k /\ absolute_value k nv /\
            nonarchimedean_absolute_value k nv /\
            p0 IN ring_carrier k /\ ~(p0 = ring_0 k) /\
            &0 < nv p0 /\ nv p0 < &1 /\
            ring_homomorphism (k,l) h /\
            haar_measure (ring_additive_group l) top mu /\
            topological_group (ring_additive_group l) top /\
            topspace top = ring_carrier l /\
            measure_carrier mu = ring_carrier l /\
            (!j. compact_in top (weil_ball (k,l,h,nv,p0,psi,mu) j) /\
                 open_in top (weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> ?j:int. nv x = nv p0 zpow j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `absolute_value (k:A ring) nv` ASSUME_TAC THENL
   [ASM_SMT_TAC[nonarchimedean_absolute_value]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [left_invariant_measure]) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `&0 < (nv:A->real)(ring_0 k)` THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL]);;

let WCON_NV_POS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a. a IN ring_carrier k ==> &0 <= nv a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[]);;

(* The clauses of WEIL_NORM_TRACE one by one, with the values at 0 and 1     *)
(* and the trace of a difference.                                            *)

let WCON_NT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!x. x IN ring_carrier l
                 ==> algebra_norm (k,l) h x IN ring_carrier k) /\
            (!x. x IN ring_carrier l
                 ==> algebra_trace (k,l) h x IN ring_carrier k) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> algebra_norm (k,l) h (ring_mul l x y) =
                       ring_mul k (algebra_norm (k,l) h x)
                                  (algebra_norm (k,l) h y)) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> algebra_trace (k,l) h (ring_add l x y) =
                       ring_add k (algebra_trace (k,l) h x)
                                  (algebra_trace (k,l) h y)) /\
            (!a x. a IN ring_carrier k /\ x IN ring_carrier l
                   ==> algebra_norm (k,l) h (ring_mul l (h a) x) =
                       ring_mul k (ring_mul k a a)
                                  (algebra_norm (k,l) h x)) /\
            (!a x. a IN ring_carrier k /\ x IN ring_carrier l
                   ==> algebra_trace (k,l) h (ring_mul l (h a) x) =
                       ring_mul k a (algebra_trace (k,l) h x)) /\
            (!a. a IN ring_carrier k
                 ==> algebra_norm (k,l) h (h a) = ring_mul k a a) /\
            (!a. a IN ring_carrier k
                 ==> algebra_trace (k,l) h (h a) = ring_add k a a) /\
            (!x. x IN ring_carrier l
                 ==> ring_mul l x
                       (ring_sub l (h(algebra_trace (k,l) h x)) x) =
                     h(algebra_norm (k,l) h x)) /\
            (!x. x IN ring_carrier l
                 ==> (ring_unit l x <=>
                      ~(algebra_norm (k,l) h x = ring_0 k))) /\
            algebra_norm (k,l) h (ring_0 l) = ring_0 k /\
            algebra_trace (k,l) h (ring_0 l) = ring_0 k /\
            algebra_norm (k,l) h (ring_1 l) = ring_1 k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WEIL_NORM_TRACE) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 k:A` o check
     (fun th -> can (find_term (fun t -> t = `ring_add (k:A ring) a a`))
                    (concl th))) THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 k:A` o check
     (fun th -> can (find_term (fun t -> t = `ring_add (k:A ring) a a`))
                    (concl th))) THEN
    ASM_SIMP_TAC[RING_0; RING_ADD_LZERO];
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 k:A` o check
     (fun th -> can (find_term (fun t -> t = `ring_add (k:A ring) a a`))
                    (concl th))) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Idempotents and nilpotents.                                               *)
(* ------------------------------------------------------------------------- *)

let WCON_IDEMPOTENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> algebra_norm (k,l) h e = ring_0 k /\
            algebra_trace (k,l) h e = ring_1 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  MP_TAC(ISPECL [`l:B ring`; `e:B`] WCON_IDEMPOTENT_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f:B = ring_sub l (ring_1 l) e` THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebra_norm (k:A ring,l:B ring) h e = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `e:B`; `f:B`] WCON_ZERODIVISOR_NOT_UNIT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c:A = algebra_trace (k:A ring,l:B ring) h e` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `c:A = ring_1 k` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) c) e = e` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `e:B` o check
     (fun th -> can (find_term (fun t -> t = `ring_sub (l:B ring)`))
                    (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`(h:A->B) c`,`d:B`) THEN REPEAT STRIP_TAC THEN
    WCON_RING_TAC
     [`ring_mul l e (ring_sub l d e):B = ring_0 l`; `ring_mul l (e:B) e = e`;
      `(d:B) IN ring_carrier l`; `(e:B) IN ring_carrier l`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `ring_sub k c (ring_1 k):A`; `e:B`]
        WCON_SCALAR_CANCEL) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_sub l ((h:A->B) c) (ring_1 l)) e = ring_0 l`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul l ((h:A->B) c) e = e` THEN
    SPEC_TAC(`(h:A->B) c`,`d:B`) THEN REPEAT STRIP_TAC THEN
    WCON_RING_TAC
     [`ring_mul l (d:B) e = e`;
      `(d:B) IN ring_carrier l`; `(e:B) IN ring_carrier l`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_inv k (ring_sub k c (ring_1 k))) IN ring_carrier l`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC RING_INV THEN
    ASM_SIMP_TAC[RING_SUB; RING_1];
    ASM_SIMP_TAC[RING_MUL_RZERO]]);;

let WCON_DATUM_NONDEG = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x. x IN ring_carrier l /\
                (!y. y IN ring_carrier l
                     ==> weil_polar (k,l,h,nv,p0,psi,mu) x y = ring_0 k)
                ==> x = ring_0 l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* A nilpotent z (z z = 0) is 0: its trace and those of its multiples are    *)
(* 0, so it is orthogonal to everything for the polar form.                  *)

let WCON_NILPOTENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top z.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        z IN ring_carrier l /\ ring_mul l z z = ring_0 l
        ==> z = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  SUBGOAL_THEN
   `!w:B. w IN ring_carrier l /\ ring_mul l w w = ring_0 l
          ==> algebra_trace (k:A ring,l) h w = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `algebra_norm (k:A ring,l:B ring) h w = ring_0 k`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `algebra_norm (k:A ring,l:B ring) h w`;
                     `algebra_norm (k:A ring,l:B ring) h w`]
        FIELD_MUL_EQ_0) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_mul k (algebra_norm (k:A ring,l:B ring) h w)
                   (algebra_norm (k,l) h w) =
        algebra_norm (k,l) h (ring_mul l w w)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `algebra_trace (k:A ring,l:B ring) h w = ring_0 k` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `w:B = ring_0 l` (fun th -> ASM_SMT_TAC[th]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `algebra_trace (k:A ring,l:B ring) h w`; `w:B`]
          WCON_SCALAR_CANCEL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) (algebra_trace (k,l) h w)) w = ring_0 l`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `w:B` o check
       (fun th -> can (find_term (fun t -> t = `ring_sub (l:B ring)`))
                      (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->B) (algebra_trace (k,l) h w) IN ring_carrier l`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`(h:A->B) (algebra_trace (k,l) h w)`,`d:B`) THEN
      REPEAT STRIP_TAC THEN
      WCON_RING_TAC
       [`ring_mul l w (ring_sub l d w):B = ring_0 l`;
        `ring_mul l (w:B) w = ring_0 l`;
        `(d:B) IN ring_carrier l`; `(w:B) IN ring_carrier l`];
      MATCH_MP_TAC RING_MUL_RZERO THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_INV THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP WCON_DATUM_NONDEG) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  SUBGOAL_THEN
   `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) z y =
    ring_sub k (ring_mul k (algebra_trace (k,l) h z)
                           (algebra_trace (k,l) h y))
               (algebra_trace (k,l) h (ring_mul l z y))`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_trace (k:A ring,l:B ring) h z = ring_0 k /\
    algebra_trace (k:A ring,l:B ring) h (ring_mul l z y) = ring_0 k`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    WCON_RING_TAC
     [`ring_mul l (z:B) z = ring_0 l`; `(z:B) IN ring_carrier l`;
      `(y:B) IN ring_carrier l`];
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_REFL; RING_0]]);;

(* x e = h(Tr(x e)) e for an idempotent e other than 0, 1. *)

let WCON_IDEMPOTENT_LINE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e x.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        e IN ring_carrier l /\ ring_mul l e e = e /\
        ~(e = ring_0 l) /\ ~(e = ring_1 l) /\ x IN ring_carrier l
        ==> ring_mul l x e =
            ring_mul l (h(algebra_trace (k,l) h (ring_mul l x e))) e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WCON_IDEMPOTENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `e:B`] WCON_IDEMPOTENT_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c:A = algebra_trace (k:A ring,l:B ring) h (ring_mul l x e)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) c IN ring_carrier l /\ (h:A->B) (ring_neg k c) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
  ABBREV_TAC
   `z:B = ring_add l (ring_mul l x e)
                     (ring_mul l (h(ring_neg k (c:A))) e)` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `z:B = ring_0 l` MP_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    UNDISCH_TAC
     `ring_add l (ring_mul l x e) (ring_mul l ((h:A->B) (ring_neg k c)) e) =
      z` THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(h:A->B) c IN ring_carrier l` THEN
    SPEC_TAC(`(h:A->B) c`,`d:B`) THEN REPEAT STRIP_TAC THEN
    WCON_RING_TAC
     [`ring_add l (ring_mul l x e) (ring_mul l (ring_neg l d) e):B =
       ring_0 l`;
      `(d:B) IN ring_carrier l`; `(e:B) IN ring_carrier l`;
      `(x:B) IN ring_carrier l`]] THEN
  MATCH_MP_TAC WCON_NILPOTENT THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `h:A->B`; `nv:A->real`; `p0:A`; `psi:A->complex`;
    `mu:B measure_space`; `n:int`; `top:B topology`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `algebra_trace (k:A ring,l:B ring) h z = ring_0 k`
  ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    ASM_SIMP_TAC[RING_MUL; RING_NEG] THEN
    WCON_RING_TAC [`(c:A) IN ring_carrier k`];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebra_norm (k:A ring,l:B ring) h z = ring_0 k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `z:B`; `ring_sub l (ring_1 l) (e:B)`]
      WCON_ZERODIVISOR_NOT_UNIT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "z" THEN
    UNDISCH_TAC `(h:A->B) (ring_neg k c) IN ring_carrier l` THEN
    SPEC_TAC(`(h:A->B) (ring_neg k c)`,`d:B`) THEN REPEAT STRIP_TAC THEN
    WCON_RING_TAC
     [`ring_mul l (e:B) e = e`; `(d:B) IN ring_carrier l`;
      `(e:B) IN ring_carrier l`; `(x:B) IN ring_carrier l`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check
   (fun th -> can (find_term (fun t -> t = `ring_sub (l:B ring)`))
              (concl th) && is_forall(concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  WCON_RING_TAC
   [`ring_mul l z (ring_sub l (ring_0 l) z):B = ring_0 l`;
    `(z:B) IN ring_carrier l`]);;

(* ------------------------------------------------------------------------- *)
(* The split case: coordinates for an idempotent e other than 0, 1.          *)
(* ------------------------------------------------------------------------- *)

let WEIL_SPLIT_COORDINATES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e.
     weil_datum (k,l,h,nv,p0,psi,mu) n top /\ e IN ring_carrier l /\
     ring_mul l e e = e /\ ~(e = ring_0 l) /\ ~(e = ring_1 l)
     ==> (!x. x IN ring_carrier l
              ==> ?x1 x2. x1 IN ring_carrier k /\ x2 IN ring_carrier k /\
                          x = ring_add l (ring_mul l (h x1) e)
                                (ring_mul l (h x2)
                                   (ring_sub l (ring_1 l) e))) /\
         (!x1 x2 j. x1 IN ring_carrier k /\ x2 IN ring_carrier k
                    ==> algebra_norm (k,l) h
                          (ring_add l (ring_mul l (h x1) e)
                             (ring_mul l (h x2) (ring_sub l (ring_1 l) e))) =
                        ring_mul k x1 x2 /\
                        algebra_trace (k,l) h
                          (ring_add l (ring_mul l (h x1) e)
                             (ring_mul l (h x2) (ring_sub l (ring_1 l) e))) =
                        ring_add k x1 x2 /\
                        (ring_add l (ring_mul l (h x1) e)
                           (ring_mul l (h x2) (ring_sub l (ring_1 l) e)) IN
                         weil_ball (k,l,h,nv,p0,psi,mu) (j) <=>
                         nv x1 <= nv p0 zpow j /\ nv x2 <= nv p0 zpow j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  MP_TAC(ISPECL [`l:B ring`; `e:B`] WCON_IDEMPOTENT_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f:B = ring_sub l (ring_1 l) e` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`] WCON_IDEMPOTENT) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `e:B` th) THEN MP_TAC(SPEC `f:B` th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`algebra_trace (k:A ring,l:B ring) h (ring_mul l x e)`;
      `algebra_trace (k:A ring,l:B ring) h (ring_mul l x f)`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`] WCON_IDEMPOTENT_LINE) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`e:B`; `x:B`] th) THEN
      MP_TAC(SPECL [`f:B`; `x:B`] th)) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    WCON_RING_TAC
     [`ring_add l (e:B) f = ring_1 l`; `(f:B) IN ring_carrier l`;
      `(e:B) IN ring_carrier l`; `(x:B) IN ring_carrier l`];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x1:A`; `x2:A`; `j:int`] THEN STRIP_TAC THEN
  ABBREV_TAC `u:B = ring_mul l (h(x1:A)) e` THEN
  ABBREV_TAC `v:B = ring_mul l (h(x2:A)) f` THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier l /\ (v:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,l:B ring) h (ring_add l u v) =
    ring_mul k x1 x2 /\
    algebra_trace (k:A ring,l:B ring) h (ring_add l u v) =
    ring_add k x1 x2`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[weil_ball; IN_ELIM_THM; RING_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `x1:A`; `x2:A`;
                   `nv(p0:A) zpow j`] WCON_ULTRA_PRODUCT_SUM) THEN
    ASM_SIMP_TAC[REAL_ZPOW_LE; REAL_LT_IMP_LE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `nv(p0:A) zpow (&2 * j) = nv p0 zpow j * nv p0 zpow j`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[INT_ARITH `&2 * j:int = j + j`] THEN
    MATCH_MP_TAC REAL_ZPOW_ADD THEN ASM_REAL_ARITH_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[] THEN MAP_EVERY EXPAND_TAC ["u"; "v"] THEN
    ASM_SIMP_TAC[RING_MUL_RID]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,l:B ring) h (ring_add l u v) =
    ring_add k (ring_add k (algebra_norm (k,l) h u) (algebra_norm (k,l) h v))
               (weil_polar (k,l,h,nv,p0,psi,mu) u v)`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) f e = ring_1 k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) f e =
      ring_sub k (ring_mul k (algebra_trace (k,l) h f)
                             (algebra_trace (k,l) h e))
                 (algebra_trace (k,l) h (ring_mul l f e))`
    SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l f e:B = ring_0 l` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1; RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) u v = ring_mul k x1 x2`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "v"] THEN
    SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu)
        (ring_mul l (h x1) e) (ring_mul l (h x2) f) =
      ring_mul k x1 (weil_polar (k,l,h,nv,p0,psi,mu) e
                       (ring_mul l (h x2) f))`
    SUBST1_TAC THENL [ASM_SMT_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) e
        (ring_mul l (h x2) f) =
      weil_polar (k,l,h,nv,p0,psi,mu) (ring_mul l (h x2) f) e`
    SUBST1_TAC THENL [ASM_SMT_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu)
        (ring_mul l (h x2) f) e =
      ring_mul k x2 (weil_polar (k,l,h,nv,p0,psi,mu) f e)`
    SUBST1_TAC THENL [ASM_SMT_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["u"; "v"] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL; RING_ADD_LZERO; RING_0]);;

let WCON_SPLIT_POLAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e x1 x2 y1 y2.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ e IN ring_carrier l /\
        ring_mul l e e = e /\ ~(e = ring_0 l) /\ ~(e = ring_1 l) /\
        x1 IN ring_carrier k /\ x2 IN ring_carrier k /\
        y1 IN ring_carrier k /\ y2 IN ring_carrier k
        ==> weil_polar (k,l,h,nv,p0,psi,mu)
              (ring_add l (ring_mul l (h x1) e)
                 (ring_mul l (h x2) (ring_sub l (ring_1 l) e)))
              (ring_add l (ring_mul l (h y1) e)
                 (ring_mul l (h y2) (ring_sub l (ring_1 l) e))) =
            ring_add k (ring_mul k x1 y2) (ring_mul k x2 y1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WEIL_SPLIT_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`l:B ring`; `e:B`] WCON_IDEMPOTENT_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[weil_polar] THEN
  SUBGOAL_THEN
   `ring_add l (ring_add l (ring_mul l ((h:A->B) x1) e)
                           (ring_mul l (h x2) (ring_sub l (ring_1 l) e)))
               (ring_add l (ring_mul l (h y1) e)
                           (ring_mul l (h y2) (ring_sub l (ring_1 l) e))) =
    ring_add l (ring_mul l (h(ring_add k x1 y1)) e)
               (ring_mul l (h(ring_add k x2 y2)) (ring_sub l (ring_1 l) e))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(h:A->B) x1 IN ring_carrier l /\ (h:A->B) x2 IN ring_carrier l /\
      (h:A->B) y1 IN ring_carrier l /\ (h:A->B) y2 IN ring_carrier l`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY SPEC_TAC
     [`(h:A->B) x1`,`a1:B`; `(h:A->B) x2`,`a2:B`;
      `(h:A->B) y1`,`b1:B`; `(h:A->B) y2`,`b2:B`] THEN
    REPEAT STRIP_TAC THEN
    WCON_RING_TAC
     [`(a1:B) IN ring_carrier l`; `(a2:B) IN ring_carrier l`;
      `(b1:B) IN ring_carrier l`; `(b2:B) IN ring_carrier l`;
      `(e:B) IN ring_carrier l`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  WCON_RING_TAC
   [`(x1:A) IN ring_carrier k`; `(x2:A) IN ring_carrier k`;
    `(y1:A) IN ring_carrier k`; `(y2:A) IN ring_carrier k`]);;


let WCON_SPLIT_ETA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e a.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ e IN ring_carrier l /\
        ring_mul l e e = e /\ ~(e = ring_0 l) /\ ~(e = ring_1 l) /\
        a IN ring_carrier k /\ ~(a = ring_0 k)
        ==> weil_eta (k,l,h,nv,p0,psi,mu) a = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  MP_TAC(ISPECL [`l:B ring`; `e:B`] WCON_IDEMPOTENT_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[weil_eta] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WEIL_SPLIT_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `ring_1 k:A`; `&0:int`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring_add l (ring_mul l ((h:A->B) a) e)
               (ring_mul l (ring_1 l) (ring_sub l (ring_1 l) e))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add l (ring_mul l ((h:A->B) a) e)
               (ring_mul l (ring_1 l) (ring_sub l (ring_1 l) e)) IN
    ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;
let WCON_DATUM_PSI = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> psi(ring_add k x y) = psi x * psi y) /\
            (!x. x IN ring_carrier k ==> norm(psi x) = &1) /\
            (!x. x IN ring_carrier k /\ nv x <= nv p0 zpow (--n)
                 ==> psi x = Cx(&1)) /\
            (?x. x IN ring_carrier k /\ nv x <= nv p0 zpow (--(n + &1)) /\
                 ~(psi x = Cx(&1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ZPOW_NEG; GSYM REAL_ZPOW_INV] THEN
  ASM_REWRITE_TAC[]);;

let WCON_DATUM_CASES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (?e. e IN ring_carrier l /\ ring_mul l e e = e /\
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
                     ==> ?t. ring_unit l t /\ algebra_norm (k,l) h t = u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let WCON_DATUM_HAAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!r. compact_in (mtopology(absolute_value_metric k nv))
                            {x | x IN ring_carrier k /\ nv x <= r}) /\
            (?mk. haar_measure (ring_additive_group k)
                               (mtopology(absolute_value_metric k nv)) mk /\
                  !a s. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                        s IN measure_finite mk
                        ==> IMAGE (ring_mul k a) s IN measure_finite mk /\
                            measure_value mk (IMAGE (ring_mul k a) s) =
                            nv a * measure_value mk s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* The level of psi: psi(c x) = 1 for all x of absolute value at most r^j    *)
(* iff nv c <= r^(-n - j).                                                   *)

let WCON_PSI_LEVEL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top c j.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ c IN ring_carrier k
        ==> ((!x. x IN ring_carrier k /\ nv x <= nv p0 zpow j
                  ==> psi(ring_mul k c x) = Cx(&1)) <=>
             nv c <= nv p0 zpow (--n - j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_PSI) THEN
  SUBGOAL_THEN `~(nv(p0:A) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN DISCH_TAC THEN
    SUBGOAL_THEN `nv p0 zpow (--n - j - &1) <= (nv:A->real) c`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `c:A`;
                     `--n - j - &1:int`] WCON_VALUE_STEP) THEN
      ASM_REWRITE_TAC[INT_ARITH `--n - j - &1 + &1:int = --n - j`] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (nv:A->real) c` ASSUME_TAC THENL
     [TRANS_TAC REAL_LTE_TRANS `nv(p0:A) zpow (--n - j - &1)` THEN
      ASM_SIMP_TAC[REAL_ZPOW_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `&0 < (nv:A->real)(ring_0 k)` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul k (ring_inv k c) (x:A)` THEN
    SUBGOAL_THEN `ring_inv k (c:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_LID;
                 ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `nv(p0:A) zpow (--(n + &1))` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `nv(p0:A) zpow j * nv p0 zpow (--n - j - &1)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD] THEN
      REWRITE_TAC[INT_ARITH `j + --n - j - &1:int = --(n + &1)`] THEN
      REWRITE_TAC[REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_ZPOW_LE; REAL_LT_IMP_LE]];
    DISCH_TAC THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
    SUBGOAL_THEN
     `nv(p0:A) zpow (--n) = nv p0 zpow (--n - j) * nv p0 zpow j`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD] THEN AP_TERM_TAC THEN
      INT_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POS]]]);;

(* The dual of O_l is the ball of radius -n in the split case. *)

let WCON_SPLIT_DUAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ e IN ring_carrier l /\
        ring_mul l e e = e /\ ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> weil_dual (k,l,h,nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
            weil_ball (k,l,h,nv,p0,psi,mu) (--n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_PSI) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WEIL_SPLIT_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "co")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WCON_SPLIT_POLAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "po") THEN
  ABBREV_TAC `f:B = ring_sub l (ring_1 l) e` THEN
  REWRITE_TAC[EXTENSION; weil_dual; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
   [ALL_TAC; ASM_REWRITE_TAC[weil_ball; IN_ELIM_THM]] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ex" (MP_TAC o SPEC `y:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:A` (X_CHOOSE_THEN `y2:A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                     `psi:A->complex`; `mu:B measure_space`; `n:int`;
                     `top:B topology`; `y1:A`; `&0:int`] WCON_PSI_LEVEL) THEN
      ASM_REWRITE_TAC[INT_SUB_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `ring_add l (ring_mul l ((h:A->B) (ring_0 k)) e)
                   (ring_mul l (h(z:A)) f)`) THEN
      ASM_SIMP_TAC[RING_0] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_ZPOW_0; REAL_POS; RING_MUL_LZERO;
                   RING_ADD_LZERO; RING_MUL] THEN
      ASM_SMT_TAC[RING_MUL_SYM];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                     `psi:A->complex`; `mu:B measure_space`; `n:int`;
                     `top:B topology`; `y2:A`; `&0:int`] WCON_PSI_LEVEL) THEN
      ASM_REWRITE_TAC[INT_SUB_RZERO] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `ring_add l (ring_mul l ((h:A->B) z) e)
                   (ring_mul l (h(ring_0 k)) f)`) THEN
      ASM_SIMP_TAC[RING_0] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_ZPOW_0; REAL_POS; RING_MUL_LZERO;
                   RING_ADD_RZERO; RING_MUL] THEN
      ASM_SMT_TAC[RING_MUL_SYM]];
    STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)` THEN
      SIMP_TAC[weil_ball; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "ex" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `x2:A`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_add l (ring_mul l ((h:A->B) x1) e) (ring_mul l (h x2) f) IN
      weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)` THEN
    ASM_SIMP_TAC[REAL_ZPOW_0] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_mul k x1 y2:A`;
                   `ring_mul k x2 y1:A`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a <= r /\ b <= r ==> x <= max a b ==> x <= r`) THEN
    CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_POS]]);;

(* ------------------------------------------------------------------------- *)
(* Lattices between two balls; the Gauss integral on every large lattice;    *)
(* the scaling rule G(b N t) = G(b) / nv(N t).                               *)
(* ------------------------------------------------------------------------- *)

(* The clauses of WEIL_BALL_LATTICE that the proofs use, in a form that is   *)
(* safe as a set of assumptions (the clause on the basis and the value of    *)
(* the measure would rewrite every ball).                                    *)

let WCON_BALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!j. weil_ball (k,l,h,nv,p0,psi,mu) j subgroup_of
                 ring_additive_group l) /\
            (!j x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j
                   ==> x IN ring_carrier l) /\
            (!j. ring_0 l IN weil_ball (k,l,h,nv,p0,psi,mu) j) /\
            (!j x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j
                   ==> ring_neg l x IN weil_ball (k,l,h,nv,p0,psi,mu) j) /\
            (!j x y. x IN weil_ball (k,l,h,nv,p0,psi,mu) j /\
                     y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                     ==> ring_add l x y IN
                         weil_ball (k,l,h,nv,p0,psi,mu) j) /\
            (!i j. i <= j
                   ==> weil_ball (k,l,h,nv,p0,psi,mu) j SUBSET
                       weil_ball (k,l,h,nv,p0,psi,mu) i) /\
            (!x. x IN ring_carrier l
                 ==> ?j. x IN weil_ball (k,l,h,nv,p0,psi,mu) j) /\
            ring_1 l IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
            (!x y i j. x IN weil_ball (k,l,h,nv,p0,psi,mu) i /\
                       y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                       ==> ring_mul l x y IN
                           weil_ball (k,l,h,nv,p0,psi,mu) (i + j)) /\
            (!x y i j. x IN weil_ball (k,l,h,nv,p0,psi,mu) i /\
                       y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                       ==> nv(weil_polar (k,l,h,nv,p0,psi,mu) x y) <=
                           nv p0 zpow (i + j)) /\
            (!a x i j. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                       nv a = nv p0 zpow i /\ x IN ring_carrier l
                       ==> (ring_mul l (h a) x IN
                            weil_ball (k,l,h,nv,p0,psi,mu) (i + j) <=>
                            x IN weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
            (!j. weil_ball (k,l,h,nv,p0,psi,mu) j IN measure_finite mu)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun dth ->
    let ths = CONJUNCTS(MATCH_MP WEIL_BALL_LATTICE dth) in
    MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [0;1;2;4;5;6] THEN
    ASSUME_TAC(GEN `j:int` (CONJUNCT1(SPEC `j:int` (el 9 ths))))) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check
   (fun th -> can (find_term (fun t ->
                  t = `(subgroup_of):(B->bool)->B group->bool`))
                  (concl th))) THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET] THEN SIMP_TAC[]);;

let WCON_BALL_MEASURE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!j. measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j) =
                 nv p0 zpow (&2 * j) *
                 measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0))) /\
            &0 < measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WEIL_BALL_LATTICE) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    CONJ_TAC THENL
     [X_GEN_TAC `j:int` THEN
      ACCEPT_TAC(CONJUNCT2(SPEC `j:int` (el 9 ths)));
      ACCEPT_TAC(el 10 ths)]));;

(* A subgroup between two balls is compact and open. *)

let WCON_LATTICE_SANDWICH = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top M i j.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        M subgroup_of ring_additive_group l /\
        weil_ball (k,l,h,nv,p0,psi,mu) j SUBSET M /\
        M SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i
        ==> compact_in top M /\ open_in top M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  SUBGOAL_THEN `open_in top (M:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_SUBGROUP_NEIGHBOURHOOD THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group (l:B ring)`;
      `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
  EXISTS_TAC `ring_additive_group (l:B ring)` THEN
  ASM_REWRITE_TAC[]);;

(* The clauses of WEIL_POLAR_BILINEAR that are used, one by one (as          *)
(* assumptions the equations for the polar form would rewrite each other);   *)
(* the symmetry is WLAT_POLAR_SYM of weillattice.ml.                         *)

let WCON_POLAR_CARRIER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x y. x IN ring_carrier l /\ y IN ring_carrier l
                  ==> weil_polar (k,l,h,nv,p0,psi,mu) x y IN ring_carrier k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  SIMP_TAC[]);;

let WCON_POLAR_TRACE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x y. x IN ring_carrier l /\ y IN ring_carrier l
                  ==> weil_polar (k,l,h,nv,p0,psi,mu) x y =
                      ring_sub k (ring_mul k (algebra_trace (k,l) h x)
                                             (algebra_trace (k,l) h y))
                                 (algebra_trace (k,l) h (ring_mul l x y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:B` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `y:B` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2));;

let WCON_NORM_ADD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x y. x IN ring_carrier l /\ y IN ring_carrier l
                  ==> algebra_norm (k,l) h (ring_add l x y) =
                      ring_add k
                        (ring_add k (algebra_norm (k,l) h x)
                                    (algebra_norm (k,l) h y))
                        (weil_polar (k,l,h,nv,p0,psi,mu) x y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:B` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `y:B` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2));;

let WCON_POLAR_SCALAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a x y. a IN ring_carrier k /\ x IN ring_carrier l /\
                    y IN ring_carrier l
                    ==> weil_polar (k,l,h,nv,p0,psi,mu)
                          (ring_mul l (h a) x) y =
                        ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) x y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP WEIL_POLAR_BILINEAR));;

let WCON_POLAR_SCALAR_RIGHT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a x y. a IN ring_carrier k /\ x IN ring_carrier l /\
                    y IN ring_carrier l
                    ==> weil_polar (k,l,h,nv,p0,psi,mu) x
                          (ring_mul l (h a) y) =
                        ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) x y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) a) y IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    SUBST1_TAC(MATCH_MP (MATCH_MP WLAT_POLAR_SYM th)
     (CONJ (ASSUME `(x:B) IN ring_carrier l`)
           (ASSUME `ring_mul l ((h:A->B) a) y IN ring_carrier l`))) THEN
    SUBST1_TAC(MATCH_MP (MATCH_MP WLAT_POLAR_SYM th)
     (CONJ (ASSUME `(x:B) IN ring_carrier l`)
           (ASSUME `(y:B) IN ring_carrier l`))) THEN
    MATCH_MP_TAC(MATCH_MP WCON_POLAR_SCALAR th)) THEN
  ASM_REWRITE_TAC[]);;

(* The Gauss integral over every lattice that contains a large ball          *)
(* (WEIL_GAUSS_STABLE_RAW with WEIL_DUAL_BALL).                              *)

let WCON_GAUSS_STABLE_GEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> ?j0. !M. compact_in top M /\ open_in top M /\
                     M subgroup_of ring_additive_group l /\
                     weil_ball (k,l,h,nv,p0,psi,mu) (--j0) SUBSET M
                     ==> measure_integral mu
                           (\y. if y IN M
                                then psi(ring_mul k b
                                           (algebra_norm (k,l) h y))
                                else Cx(&0)) =
                         weil_gauss (k,l,h,nv,p0,psi,mu) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_POLAR_SCALAR) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num` (fun th ->
      ASSUME_TAC(GEN `j:int` (CONJUNCT1(CONJUNCT2(SPEC `j:int` th))))) o
    MATCH_MP WEIL_DUAL_BALL) THEN
  SUBGOAL_THEN `?i:int. (nv:A->real) b = nv p0 zpow i`
   (X_CHOOSE_TAC `i:int`)
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `j:int = abs(i + n)` THEN
  EXISTS_TAC `(i + j) + n + &c:int` THEN
  X_GEN_TAC `M:B->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC WEIL_GAUSS_STABLE_RAW THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`; `i:int`; `j:int`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXPAND_TAC "j" THEN INT_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC SUBSET_TRANS
   `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu)
              (--((i + j) + n + &c))` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC SUBSET_TRANS
   `weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu)
              (weil_ball (k,l,h,nv,p0,psi,mu) (i + j))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `i + j:int` o check
     (fun th -> can (find_term (fun t -> t = `&c:int`)) (concl th))) THEN
    REWRITE_TAC[INT_ARITH
     `--(i + j) - n - &c:int = --((i + j) + n + &c)`]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; weil_dual] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (b:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `x:B = ring_mul l (h(ring_inv k (b:A))) z` THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `z:B = ring_mul l (h(b:A)) x` SUBST_ALL_TAC THENL
   [EXPAND_TAC "x" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC WCON_SCALAR_CANCEL_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC
   `ring_mul l ((h:A->B) b) x IN
    weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (i + j)` THEN
  ASM_SIMP_TAC[]);;

let WCON_BALL_EXHAUST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top x.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ x IN ring_carrier l
        ==> ?c:int. &0 <= c /\ x IN weil_ball (k,l,h,nv,p0,psi,mu) (--c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  SUBGOAL_THEN
   `?j. (x:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`
   (X_CHOOSE_TAC `j:int`)
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `abs(j):int` THEN
  CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j SUBSET
    weil_ball (k,l,h,nv,p0,psi,mu) (--abs j)`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN INT_ARITH_TAC; ASM SET_TAC[]]);;

(* The indicator of a set inside a ball and stable under a ball is in        *)
(* S(l); so is the indicator of a subgroup between two balls, and psi(b N)   *)
(* on such a subgroup.                                                       *)

let WCON_SCHWARTZ_STABLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top s i j.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        s SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i /\
        (!x y. x IN s /\ y IN weil_ball (k,l,h,nv,p0,psi,mu) j
               ==> ring_add l x y IN s)
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
             (\y. if y IN s then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  REWRITE_TAC[weil_schwartz] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`--i:int`; `j:int`] THEN
  REWRITE_TAC[INT_NEG_NEG] THEN CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_add l x y IN s <=> (x:B) IN s`
   (fun th -> REWRITE_TAC[th]) THEN
  EQ_TAC THEN DISCH_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `x:B = ring_add l (ring_add l x y) (ring_neg l y)`
  SUBST1_TAC THENL
   [WCON_RING_TAC [`(y:B) IN ring_carrier l`; `(x:B) IN ring_carrier l`];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;


let WCON_SCHWARTZ_LATTICE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top M i j.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        M subgroup_of ring_additive_group l /\
        weil_ball (k,l,h,nv,p0,psi,mu) j SUBSET M /\
        M SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
             (\y. if y IN M then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WCON_SCHWARTZ_STABLE THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`; `i:int`; `j:int`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(M:B->bool) subgroup_of ring_additive_group l` THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

let WCON_SCHWARTZ_GAUSS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top M i j b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        M subgroup_of ring_additive_group l /\
        weil_ball (k,l,h,nv,p0,psi,mu) j SUBSET M /\
        M SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i /\
        b IN ring_carrier k
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
             (\y. if y IN M
                  then psi(ring_mul k b (algebra_norm (k,l) h y))
                  else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y:B. if y IN M
           then (psi:A->complex)(ring_mul k b (algebra_norm (k,l) h y))
           else Cx(&0)) =
    weil_n (k,l,h,nv,p0,psi,mu) b
      (\y. if y IN M then Cx(&1) else Cx(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; weil_n] THEN GEN_TAC THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`;
                 `\y:B. if y IN M then Cx(&1) else Cx(&0)`;
                 `\y:B. if y IN M then Cx(&1) else Cx(&0)`]
        WEIL_SCHWARTZ_OPERATORS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC WCON_SCHWARTZ_LATTICE THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`; `i:int`; `j:int`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `b:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

(* The scaling rule: G(b N t) = G(b) / nv(N t) for a unit t of l. *)

let WCON_GAUSS_SCALING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\ ring_unit l t
        ==> weil_gauss (k,l,h,nv,p0,psi,mu)
              (ring_mul k b (algebra_norm (k,l) h t)) =
            Cx(inv(nv(algebra_norm (k,l) h t))) *
            weil_gauss (k,l,h,nv,p0,psi,mu) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ABBREV_TAC `t':B = ring_inv l t` THEN
  SUBGOAL_THEN
   `(t':B) IN ring_carrier l /\ ring_mul l t t' = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t'" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  ABBREV_TAC `c:A = algebra_norm (k:A ring,l:B ring) h t` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ~(c = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k b c IN ring_carrier k /\ ~(ring_mul k b (c:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`] WCON_GAUSS_STABLE_GEN) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `ring_mul k b (c:A)` th) THEN MP_TAC(SPEC `b:A` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:int` (LABEL_TAC "g0")) THEN
  DISCH_THEN(X_CHOOSE_THEN `j1:int` (LABEL_TAC "g1")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`] WCON_BALL_EXHAUST) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `t':B` th) THEN MP_TAC(SPEC `t:B` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:int` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:int` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `J:int = abs j0 + abs j1 + c1` THEN
  SUBGOAL_THEN
   `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (--J) SUBSET
    ring_carrier l /\
    ring_0 l IN weil_ball (k,l,h,nv,p0,psi,mu) (--J) /\
    (!x. x IN weil_ball (k,l,h,nv,p0,psi,mu) (--J)
         ==> ring_neg l x IN weil_ball (k,l,h,nv,p0,psi,mu) (--J)) /\
    (!x y. x IN weil_ball (k,l,h,nv,p0,psi,mu) (--J) /\
           y IN weil_ball (k,l,h,nv,p0,psi,mu) (--J)
           ==> ring_add l x y IN weil_ball (k,l,h,nv,p0,psi,mu) (--J)) /\
    weil_ball (k,l,h,nv,p0,psi,mu) (--J) subgroup_of
    ring_additive_group l /\
    compact_in top (weil_ball (k,l,h,nv,p0,psi,mu) (--J)) /\
    open_in top (weil_ball (k,l,h,nv,p0,psi,mu) (--J)) /\
    weil_ball (k,l,h,nv,p0,psi,mu) (--j0) SUBSET
    weil_ball (k,l,h,nv,p0,psi,mu) (--J) /\
    weil_ball (k,l,h,nv,p0,psi,mu) (--j1) SUBSET
    weil_ball (k,l,h,nv,p0,psi,mu) (--J + c1)`
  MP_TAC THENL
   [ASM_SIMP_TAC[SUBSET] THEN REWRITE_TAC[GSYM SUBSET] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "J" THEN UNDISCH_TAC `&0 <= (c1:int)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `BJ = weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (--J)` THEN
  STRIP_TAC THEN
  ABBREV_TAC `M = {y:B | y IN ring_carrier l /\ ring_mul l y t IN BJ}` THEN
  SUBGOAL_THEN `(M:B->bool) subgroup_of ring_additive_group l`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN EXPAND_TAC "M" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_NEG; RING_ADD;
                 RING_MUL_LNEG; RING_ADD_RDISTRIB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (--J + c1) SUBSET M /\
    M SUBSET weil_ball (k,l,h,nv,p0,psi,mu) (--J + --c2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "BJ" THEN
      SUBGOAL_THEN `--J:int = (--J + c1) + --c1` SUBST1_TAC THENL
       [INT_ARITH_TAC; ASM_SIMP_TAC[]];
      SUBGOAL_THEN `y:B = ring_mul l (ring_mul l y t) t'` SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID];
        UNDISCH_TAC `ring_mul l (y:B) t IN BJ` THEN EXPAND_TAC "BJ" THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `M:B->bool`; `--J + --c2:int`;
                 `--J + c1:int`] WCON_LATTICE_SANDWICH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "g1" (MP_TAC o SPEC `M:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[SUBSET_TRANS]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REMOVE_THEN "g0" (MP_TAC o SPEC `BJ:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`;
                 `\y:B. if y IN BJ
                        then (psi:A->complex)
                               (ring_mul k b (algebra_norm (k,l) h y))
                        else Cx(&0)`] WEIL_INTEGRAL_SUBST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "BJ" THEN
    MATCH_MP_TAC WCON_SCHWARTZ_GAUSS THEN
    MAP_EVERY EXISTS_TAC
     [`n:int`; `top:B topology`; `--J:int`; `--J:int`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:B->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                         ==> measure_integral m f = measure_integral m g`)
  THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  EXPAND_TAC "M" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `algebra_norm (k:A ring,l:B ring) h y IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`algebra_norm (k:A ring,l:B ring) h y`,`d:A`) THEN
  REPEAT STRIP_TAC THEN
  WCON_RING_TAC
   [`(d:A) IN ring_carrier k`; `(c:A) IN ring_carrier k`;
    `(b:A) IN ring_carrier k`]);;

(* ------------------------------------------------------------------------- *)
(* The split case: G(b) = r^(-n) mu(O_l) / nv b, and the constants.          *)
(* ------------------------------------------------------------------------- *)

(* nv b = r^i with i + n even: psi(b N) is 1 on the ball j, 2 j = -i - n,    *)
(* and that ball contains its dual for psi(b B).                             *)

let WCON_SPLIT_GAUSS_EVEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e b i j.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ e IN ring_carrier l /\
        ring_mul l e e = e /\ ~(e = ring_0 l) /\ ~(e = ring_1 l) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        nv b = nv p0 zpow i /\ &2 * j + i + n = &0
        ==> weil_gauss (k,l,h,nv,p0,psi,mu) b =
            Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_PSI) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WEIL_SPLIT_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "co")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WCON_SPLIT_POLAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "po") THEN
  ABBREV_TAC `f:B = ring_sub l (ring_1 l) e` THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier k
          ==> (nv z <= nv p0 zpow j <=>
               nv(ring_mul k b z) <= nv p0 zpow (--n - j))`
  (LABEL_TAC "sc") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    SUBGOAL_THEN `nv(p0:A) zpow (--n - j) = nv p0 zpow i * nv p0 zpow j`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_LT_IMP_NZ] THEN
      AP_TERM_TAC THEN ASM_INT_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_ZPOW_LT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `b:A`; `i:int`; `j:int`;
                 `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`]
        WEIL_GAUSS_STABLE_RAW) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "du")) THEN
    USE_THEN "ex" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:A` (X_CHOOSE_THEN `y2:A`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                     `psi:A->complex`; `mu:B measure_space`; `n:int`;
                     `top:B topology`; `ring_mul k b y1:A`; `j:int`]
            WCON_PSI_LEVEL) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      REMOVE_THEN "du" (MP_TAC o SPEC
       `ring_add l (ring_mul l ((h:A->B) (ring_0 k)) e)
                   (ring_mul l (h(z:A)) f)`) THEN
      ASM_SIMP_TAC[RING_0] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_ZPOW_LE; REAL_LT_IMP_LE;
                   RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; ABSOLUTE_VALUE_0; REAL_ZPOW_LE;
                   REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
      WCON_RING_TAC
       [`(z:A) IN ring_carrier k`; `(y1:A) IN ring_carrier k`;
        `(b:A) IN ring_carrier k`];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                     `psi:A->complex`; `mu:B measure_space`; `n:int`;
                     `top:B topology`; `ring_mul k b y2:A`; `j:int`]
            WCON_PSI_LEVEL) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      REMOVE_THEN "du" (MP_TAC o SPEC
       `ring_add l (ring_mul l ((h:A->B) z) e)
                   (ring_mul l (h(ring_0 k)) f)`) THEN
      ASM_SIMP_TAC[RING_0] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_ZPOW_LE; REAL_LT_IMP_LE;
                   RING_MUL_LZERO; RING_ADD_RZERO; RING_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; ABSOLUTE_VALUE_0; REAL_ZPOW_LE;
                   REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN
      WCON_RING_TAC
       [`(z:A) IN ring_carrier k`; `(y2:A) IN ring_carrier k`;
        `(b:A) IN ring_carrier k`]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`mu:B measure_space`;
                 `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`; `Cx(&1)`]
    MEASURE_INTEGRAL_INDICATOR_CONST) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_CMUL; COMPLEX_MUL_RID] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC
   `(y:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j` THEN
  REWRITE_TAC[weil_ball; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
  SUBGOAL_THEN `nv(p0:A) zpow (--n) = nv p0 zpow i * nv p0 zpow (&2 * j)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_LT_IMP_NZ] THEN
    AP_TERM_TAC THEN ASM_INT_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_ZPOW_LT]]);;

(* In general: the odd case by the scaling rule with the unit                *)
(* p0 e + (1 - e) of norm p0.                                                *)

let WCON_SPLIT_GAUSS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ e IN ring_carrier l /\
        ring_mul l e e = e /\ ~(e = ring_0 l) /\ ~(e = ring_1 l)
        ==> !b i. b IN ring_carrier k /\ ~(b = ring_0 k) /\
                  nv b = nv p0 zpow i
                  ==> weil_gauss (k,l,h,nv,p0,psi,mu) b =
                      Cx(nv p0 zpow (--(i + n)) *
                         measure_value mu
                           (weil_ball (k,l,h,nv,p0,psi,mu) (&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  SUBGOAL_THEN
   `!b i j. b IN ring_carrier k /\ ~(b = ring_0 k) /\
            nv b = nv p0 zpow i /\ &2 * j + i + n = &0
            ==> weil_gauss (k:A ring,l:B ring,h,nv,p0,psi,mu) b =
                Cx(nv p0 zpow (--(i + n)) *
                   measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0)))`
  (LABEL_TAC "even") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `e:B`; `b:A`; `i:int`; `j:int`]
          WCON_SPLIT_GAUSS_EVEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> SUBST1_TAC(SPEC `j:int`
      (CONJUNCT1(MATCH_MP WCON_BALL_MEASURE th)))) THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `i:int`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`i + n:int`; `&2:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM] THEN
  ABBREV_TAC `qh:int = (i + n) div &2` THEN
  ABBREV_TAC `rr:int = (i + n) rem &2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `rr:int = &0 \/ rr = &1` DISJ_CASES_TAC THENL
   [ASM_INT_ARITH_TAC;
    REMOVE_THEN "even" MATCH_MP_TAC THEN EXISTS_TAC `--qh:int` THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WEIL_SPLIT_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`p0:A`; `ring_1 k:A`; `&0:int`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN
  MP_TAC(ISPECL [`l:B ring`; `e:B`] WCON_IDEMPOTENT_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `t:B = ring_add l (ring_mul l (h(p0:A)) e)
            (ring_mul l (ring_1 l) (ring_sub l (ring_1 l) e))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (t:B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (p0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `b':A = ring_mul k b (ring_inv k p0)` THEN
  SUBGOAL_THEN
   `(b':A) IN ring_carrier k /\ ~(b' = ring_0 k) /\
    nv b' = nv p0 zpow (i - &1) /\ ring_mul k b' p0 = b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b'" THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; FIELD_INV_EQ_0;
                 ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV;
                 GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_LT_IMP_NZ; REAL_ZPOW_1; real_div];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `b':A`; `t:B`] WCON_GAUSS_SCALING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "even" (MP_TAC o SPECL [`b':A`; `i - &1:int`; `--qh:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ; REAL_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_ZPOW_MINUS1] THEN
  ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_LT_IMP_NZ] THEN
  AP_TERM_TAC THEN ASM_INT_ARITH_TAC);;

let WEIL_SPLIT_CONSTANTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top e.
     weil_datum (k,l,h,nv,p0,psi,mu) n top /\
     weil_selfdual (k,l,h,nv,p0,psi,mu) /\ e IN ring_carrier l /\
     ring_mul l e e = e /\ ~(e = ring_0 l) /\ ~(e = ring_1 l)
     ==> weil_gamma (k,l,h,nv,p0,psi,mu) = Cx(&1) /\
         (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
              ==> weil_eta (k,l,h,nv,p0,psi,mu) a = Cx(&1)) /\
         weil_dual (k,l,h,nv,p0,psi,mu)
           (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
         weil_ball (k,l,h,nv,p0,psi,mu) (--n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WCON_SPLIT_DUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WCON_SPLIT_ETA THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`; `e:B`] THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[weil_gamma] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `e:B`] WCON_SPLIT_GAUSS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_1 k:A`; `&0:int`]) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; ABSOLUTE_VALUE_1; REAL_ZPOW_0] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CX_INJ; INT_ADD_LID] THEN
  UNDISCH_TAC `weil_selfdual (k:A ring,l:B ring,h,nv,p0,psi,mu)` THEN
  ASM_REWRITE_TAC[weil_selfdual] THEN
  FIRST_ASSUM(fun th ->
    SUBST1_TAC(SPEC `--n:int` (CONJUNCT1(MATCH_MP WCON_BALL_MEASURE th))) THEN
    MP_TAC(CONJUNCT2(MATCH_MP WCON_BALL_MEASURE th))) THEN
  SPEC_TAC(`measure_value mu
             (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0))`,
           `v:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * --n:int = --n + --n`] THEN
  SUBGOAL_THEN `~(nv(p0:A) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ZPOW_ADD] THEN
  SUBGOAL_THEN `&0 < nv(p0:A) zpow (--n)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_LT]; ALL_TAC] THEN
  SPEC_TAC(`nv(p0:A) zpow (--n)`,`s:real`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(s * v - &1) * (s * v + &1) = &0` MP_TAC THENL
   [UNDISCH_TAC `v * (s * s) * v = &1` THEN CONV_TAC REAL_RING;
    REWRITE_TAC[REAL_ENTIRE] THEN
    SUBGOAL_THEN `&0 < s * v` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL]; REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The norm group.                                                           *)
(* ------------------------------------------------------------------------- *)

let WCON_NORM_INV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top t.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ ring_unit l t
        ==> algebra_norm (k,l) h (ring_inv l t) =
            ring_inv k (algebra_norm (k,l) h t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_SIMP_TAC[RING_INV] THEN
  SUBGOAL_THEN
   `ring_mul k (algebra_norm (k:A ring,l:B ring) h t)
               (algebra_norm (k,l) h (ring_inv l t)) =
    algebra_norm (k,l) h (ring_mul l t (ring_inv l t))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ASM_SIMP_TAC[RING_MUL_RINV]]);;

(* The norms of the units of l are a subgroup of the units of k. *)

let WCON_NORM_SUBGROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> {a | ?t. ring_unit l t /\ algebra_norm (k,l) h t = a}
            subgroup_of unit_group k`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SMT_TAC[];
    EXISTS_TAC `ring_1 l:B` THEN ASM_REWRITE_TAC[RING_UNIT_1];
    X_GEN_TAC `a:A` THEN
    DISCH_THEN(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_inv l t:B` THEN ASM_SIMP_TAC[RING_UNIT_INV] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC WCON_NORM_INV THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul l s t:B` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* The field case: N x = 0 only for x = 0. Then clause W8 gives (F2) to      *)
(* (F4), the nonzero elements are units, the ball j is {nv(N x) <= r^(2j)}   *)
(* and nv o N is ultrametric.                                                *)
(* ------------------------------------------------------------------------- *)

let WCON_FIELD_KIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l)
        ==> (!x. x IN ring_carrier l /\ ~(x = ring_0 l) ==> ring_unit l x) /\
            (!x. x IN ring_carrier l /\ nv(algebra_norm (k,l) h x) <= &1
                 ==> x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)) /\
            (!a b. ring_unit k a /\ ring_unit k b /\
                   ~(?t. ring_unit l t /\ algebra_norm (k,l) h t = a) /\
                   ~(?t. ring_unit l t /\ algebra_norm (k,l) h t = b)
                   ==> ?t. ring_unit l t /\
                           algebra_norm (k,l) h t = ring_mul k a b) /\
            (?m. !u. u IN ring_carrier k /\
                     nv(ring_sub k u (ring_1 k)) <= nv p0 pow m
                     ==> ?t. ring_unit l t /\ algebra_norm (k,l) h t = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP WCON_DATUM_CASES) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `e:B`] WCON_IDEMPOTENT) THEN
    ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]]);;

(* In the field case the ball j is {x | nv(N x) <= r^(2j)}. *)

let WCON_FIELD_BALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top x j.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        x IN ring_carrier l
        ==> (x IN weil_ball (k,l,h,nv,p0,psi,mu) j <=>
             nv(algebra_norm (k,l) h x) <= nv p0 zpow (&2 * j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  EQ_TAC THENL [SIMP_TAC[weil_ball; IN_ELIM_THM]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`] WCON_FIELD_KIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `--j:int`]
    WLAT_UNIFORMIZER_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) a) x IN
    weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (--j + j)`
  MP_TAC THENL
   [REWRITE_TAC[INT_ADD_LINV] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
    SUBGOAL_THEN `&1 = (nv p0 zpow (--j) * nv(p0:A) zpow (--j)) *
                       nv p0 zpow (&2 * j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_LT_IMP_NZ] THEN
      REWRITE_TAC[INT_ARITH `(--j + --j) + &2 * j:int = &0`;
                  REAL_ZPOW_0];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_ZPOW_LE; REAL_LT_IMP_LE]];
    ASM_SMT_TAC[]]);;

(* nv o N is ultrametric in the field case. *)

let WCON_FIELD_NORM_ULTRA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top x y.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        x IN ring_carrier l /\ y IN ring_carrier l
        ==> nv(algebra_norm (k,l) h (ring_add l x y)) <=
            max (nv(algebra_norm (k,l) h x)) (nv(algebra_norm (k,l) h y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_NV_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`] WCON_FIELD_KIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "unit" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!u v:B. u IN ring_carrier l /\ v IN ring_carrier l /\
            nv(algebra_norm (k:A ring,l) h u) <= nv(algebra_norm (k,l) h v)
            ==> nv(algebra_norm (k,l) h (ring_add l u v)) <=
                nv(algebra_norm (k,l) h v)`
  ASSUME_TAC THENL
   [ALL_TAC;
    DISJ_CASES_TAC(REAL_ARITH
     `nv(algebra_norm (k:A ring,l:B ring) h x) <=
      nv(algebra_norm (k,l) h y) \/
      nv(algebra_norm (k,l) h y) <= nv(algebra_norm (k,l) h x)`)
    THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`]) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`y:B`; `x:B`]) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_add l y x:B = ring_add l x y` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_ADD_SYM]; REAL_ARITH_TAC]]] THEN
  MAP_EVERY X_GEN_TAC [`u:B`; `v:B`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `v:B = ring_0 l` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `ring_add l u (ring_0 l):B = u` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_RZERO THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (v:B)` ASSUME_TAC THENL
   [USE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (v:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `w:B = ring_mul l u (ring_inv l v)` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `u:B = ring_mul l v w` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MP_TAC(ISPECL [`l:B ring`; `v:B`] RING_MUL_RINV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_inv l (v:B) IN ring_carrier l` THEN
    SPEC_TAC(`ring_inv l (v:B)`,`v':B`) THEN REPEAT STRIP_TAC THEN
    WCON_RING_TAC
     [`ring_mul l (v:B) v' = ring_1 l`; `(v':B) IN ring_carrier l`;
      `(v:B) IN ring_carrier l`; `(u:B) IN ring_carrier l`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,l:B ring) h u IN ring_carrier k /\
    algebra_norm (k:A ring,l:B ring) h v IN ring_carrier k /\
    algebra_norm (k:A ring,l:B ring) h w IN ring_carrier k /\
    ~(algebra_norm (k:A ring,l:B ring) h v = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `ring_unit (l:B ring)`)) (concl th) &&
      can (find_term (fun t -> t = `algebra_norm (k:A ring,l:B ring) h`))
          (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < nv(algebra_norm (k:A ring,l:B ring) h v)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,l:B ring) h u =
    ring_mul k (algebra_norm (k,l) h v) (algebra_norm (k,l) h w)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `u:B = ring_mul l v w` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nv(algebra_norm (k:A ring,l:B ring) h w) <= &1`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `nv(algebra_norm (k:A ring,l:B ring) h u) <=
      nv(algebra_norm (k,l) h v)` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_1 l) w IN
    weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term (fun t -> t = `ring_add (l:B ring)`)) (concl th) &&
      can (find_term (fun t ->
             t = `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu)`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `w:B`; `&0:int`] WCON_FIELD_BALL) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; REAL_ZPOW_0] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[weil_ball; IN_ELIM_THM; INT_MUL_RZERO; REAL_ZPOW_0] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_add l u v:B = ring_mul l v (ring_add l (ring_1 l) w)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `u:B = ring_mul l v w` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
    WCON_RING_TAC
     [`(w:B) IN ring_carrier l`; `(v:B) IN ring_carrier l`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,l:B ring) h (ring_add l (ring_1 l) w) IN
    ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ]);;

(* N(-x) = N x. *)

let WCON_NORM_NEG = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top x.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ x IN ring_carrier l
        ==> algebra_norm (k,l) h (ring_neg l x) = algebra_norm (k,l) h x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  SUBGOAL_THEN
   `ring_neg l x:B = ring_mul l (h(ring_neg k (ring_1 k:A))) x`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(h:A->B)(ring_neg k (ring_1 k)) = ring_neg l (ring_1 l)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
    WCON_RING_TAC [`(x:B) IN ring_carrier l`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,l:B ring) h
      (ring_mul l (h(ring_neg k (ring_1 k))) x) =
    ring_mul k (ring_mul k (ring_neg k (ring_1 k)) (ring_neg k (ring_1 k)))
               (algebra_norm (k,l) h x)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebra_norm (k:A ring,l:B ring) h x IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`algebra_norm (k:A ring,l:B ring) h x`,`d:A`) THEN
  REPEAT STRIP_TAC THEN WCON_RING_TAC [`(d:A) IN ring_carrier k`]);;

(* The sets {y | nv(b N y) <= r^e} are subgroups between two balls.          *)

let WCON_FIELD_NORM_LATTICE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b e.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> {y | y IN ring_carrier l /\
                 nv(ring_mul k b (algebra_norm (k,l) h y)) <= nv p0 zpow e}
            subgroup_of ring_additive_group l /\
            (!j. nv b * nv p0 zpow (&2 * j) <= nv p0 zpow e
                 ==> weil_ball (k,l,h,nv,p0,psi,mu) j SUBSET
                     {y | y IN ring_carrier l /\
                          nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                          nv p0 zpow e}) /\
            (?i. {y | y IN ring_carrier l /\
                      nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                      nv p0 zpow e} SUBSET
                 weil_ball (k,l,h,nv,p0,psi,mu) i) /\
            (?j. weil_ball (k,l,h,nv,p0,psi,mu) j SUBSET
                 {y | y IN ring_carrier l /\
                      nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                      nv p0 zpow e})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_NV_POS) THEN
  SUBGOAL_THEN `?ib:int. (nv:A->real) b = nv p0 zpow ib`
   (X_CHOOSE_THEN `ib:int` (ASSUME_TAC o SYM))
  THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (nv:A->real) b /\ ~(nv(p0:A) = &0)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(nv:A->real) b`)) THEN
    ASM_SIMP_TAC[REAL_ZPOW_LT; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l
          ==> nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) =
              nv b * nv(algebra_norm (k,l) h y)`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `a /\ b /\ (b ==> d) /\ c ==> a /\ b /\ c /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      REWRITE_TAC[RING_0];
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC REAL_ZPOW_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `x:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_SIMP_TAC[RING_NEG] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                     `psi:A->complex`; `mu:B measure_space`; `n:int`;
                     `top:B topology`; `x:B`] WCON_NORM_NEG) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                     `psi:A->complex`; `mu:B measure_space`; `n:int`;
                     `top:B topology`; `x:B`; `y:B`]
            WCON_FIELD_NORM_ULTRA) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th; RING_ADD]) THEN
      REPEAT DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `nv(b:A) * max (nv(algebra_norm (k:A ring,l:B ring) h x))
                      (nv(algebra_norm (k,l) h y))` THEN
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN
      REWRITE_TAC[real_max] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; weil_ball; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `nv(b:A) * nv(p0:A) zpow (&2 * j)` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ];
    DISCH_THEN(fun th -> EXISTS_TAC `abs(e - ib):int` THEN
                         MATCH_MP_TAC th) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(nv:A->real) b`)) THEN
    ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_ZPOW_MONO_INV_LE_EQ] THEN
    INT_ARITH_TAC;
    EXISTS_TAC `--abs(e - ib):int` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `y:B`; `--abs(e - ib):int`]
          WCON_FIELD_BALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `nv(ring_mul k b (algebra_norm (k:A ring,l:B ring) h y)) <=
      nv p0 zpow e` THEN
    USE_THEN "mul" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(nv:A->real) b`)) THEN
    SUBGOAL_THEN
     `nv(p0:A) zpow e = nv p0 zpow ib * nv p0 zpow (e - ib)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD] THEN AP_TERM_TAC THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_ZPOW_LT] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    ASM_SIMP_TAC[REAL_ZPOW_MONO_INV_LE_EQ] THEN INT_ARITH_TAC]);;

(* The volume W(e) of {y | nv(b N y) <= r^e}: the indicator is in S(l),      *)
(* and W(e + 2) = r^2 W(e) (WEIL_INTEGRAL_SUBST with the unit h(1 / p0)).    *)

let WCON_FIELD_RADIAL_SCALE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b e.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
             (\y. if y IN ring_carrier l /\
                     nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                     nv p0 zpow e
                  then Cx(&1) else Cx(&0)) /\
            measure_integral mu
             (\y. if y IN ring_carrier l /\
                     nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                     nv p0 zpow (e + &2)
                  then Cx(&1) else Cx(&0)) =
            Cx(nv p0 pow 2) *
            measure_integral mu
             (\y. if y IN ring_carrier l /\
                     nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                     nv p0 zpow e
                  then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_NV_POS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `b:A`; `e:int`]
        WCON_FIELD_NORM_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `i:int`) (X_CHOOSE_TAC `j:int`)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`;
                 `{y:B | y IN ring_carrier l /\
                         nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
                         nv p0 zpow e}`; `i:int`; `j:int`]
        WCON_SCHWARTZ_LATTICE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`;
                 `\y:B. if y IN ring_carrier l /\
                           nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
                           nv p0 zpow e
                        then Cx(&1) else Cx(&0)`] WEIL_INTEGRAL_SUBST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_inv k (p0:A) IN ring_carrier k /\
                ~(ring_inv k (p0:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `t:B = (h:A->B) (ring_inv k p0)` THEN
  SUBGOAL_THEN
   `(t:B) IN ring_carrier l /\
    algebra_norm (k:A ring,l:B ring) h t =
    ring_mul k (ring_inv k p0) (ring_inv k p0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (t:B)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `t:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `ring_unit (l:B ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `inv(nv(ring_mul k (ring_inv k p0) (ring_inv k (p0:A)))) = nv p0 pow 2`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV] THEN
    REWRITE_TAC[REAL_INV_MUL; REAL_INV_INV; REAL_POW_2];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:B->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                         ==> measure_integral m f = measure_integral m g`)
  THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `nv(ring_mul k b
        (ring_mul k (algebra_norm (k:A ring,l:B ring) h y)
                    (ring_mul k (ring_inv k p0) (ring_inv k p0)))) <=
    nv p0 zpow e <=>
    nv(ring_mul k b (algebra_norm (k,l) h y)) <= nv p0 zpow (e + &2)`
   (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `algebra_norm (k:A ring,l:B ring) h y IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; RING_MUL] THEN
  SUBGOAL_THEN `~(nv(p0:A) = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < nv(p0:A)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `nv(p0:A) zpow (e + &2) = nv p0 zpow e * nv p0 * nv p0`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_ADD; REAL_ZPOW_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v z r w. &0 < r
              ==> (v * z * inv r * inv r <= w <=> v * z <= w * r * r)`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `v * z * inv r * inv r = (v * z) / (r * r)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_MUL]);;

(* The set {y | N y in c (1 + p^m)} is inside a ball and stable under a      *)
(* small ball: its indicator is in S(l).                                     *)

let WCON_FIELD_NORM_COSET_SCHWARTZ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top c m.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\ 1 <= m
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
             (\y. if y IN ring_carrier l /\
                     nv(ring_sub k (algebra_norm (k,l) h y) c) <=
                     nv p0 pow m * nv c
                  then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_POLAR_CARRIER) THEN
  SUBGOAL_THEN `?ic:int. (nv:A->real) c = nv p0 zpow ic`
   (X_CHOOSE_TAC `ic:int`)
  THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `nv(p0:A) pow m < &1 /\ &0 < nv p0 pow m /\ ~(nv p0 = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_IMP_NZ] THEN
    TRANS_TAC REAL_LET_TRANS `nv(p0:A) pow 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[REAL_POW_1]];
    ALL_TAC] THEN
  ABBREV_TAC `i:int = --abs(ic)` THEN
  ABBREV_TAC `j:int = &m + abs(ic) + abs(i)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`;
                 `{y:B | y IN ring_carrier l /\
                         nv(ring_sub k (algebra_norm (k:A ring,l) h y) c) <=
                         nv p0 pow m * nv c}`; `i:int`; `j:int`]
        WCON_SCHWARTZ_STABLE) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l /\
          nv(ring_sub k (algebra_norm (k:A ring,l) h y) c) <=
          nv p0 pow m * nv p0 zpow ic
          ==> y IN weil_ball (k,l,h,nv,p0,psi,mu) i`
  (LABEL_TAC "sub") THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `y:B`; `i:int`] WCON_FIELD_BALL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `nv(p0:A) pow m`;
                   `algebra_norm (k:A ring,l:B ring) h y`; `c:A`]
      WCON_UNIT_COSET_VALUE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    ASM_SIMP_TAC[REAL_ZPOW_MONO_INV_LE_EQ] THEN EXPAND_TAC "i" THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i`
  ASSUME_TAC THENL
   [USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `j:int` o check (fun th ->
      concl th =
      `!j x:B. x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j
               ==> x IN ring_carrier l`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  FIRST_ASSUM(fun th ->
    SUBST1_TAC(MATCH_MP (MATCH_MP WCON_NORM_ADD th)
     (CONJ (ASSUME `(y:B) IN ring_carrier l`)
           (ASSUME `(z:B) IN ring_carrier l`)))) THEN
  ABBREV_TAC `bv:A = weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) y z` THEN
  ABBREV_TAC `ny:A = algebra_norm (k:A ring,l:B ring) h y` THEN
  ABBREV_TAC `nz:A = algebra_norm (k:A ring,l:B ring) h z` THEN
  SUBGOAL_THEN
   `(bv:A) IN ring_carrier k /\ (ny:A) IN ring_carrier k /\
    (nz:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["bv"; "ny"; "nz"] THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nv(bv:A) <= nv p0 zpow (i + j) /\ nv(nz:A) <= nv p0 zpow (&2 * j)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["bv"; "nz"] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `(z:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j` THEN
      SIMP_TAC[weil_ball; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_add k (ring_add k ny nz) bv) c:A =
    ring_add k (ring_sub k ny c) (ring_add k nz bv)`
  SUBST1_TAC THENL
   [WCON_RING_TAC
     [`(bv:A) IN ring_carrier k`; `(ny:A) IN ring_carrier k`;
      `(nz:A) IN ring_carrier k`; `(c:A) IN ring_carrier k`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nv(p0:A) pow m * nv p0 zpow ic = nv p0 zpow (&m + ic)`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_ADD; REAL_ZPOW_NUM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `ring_sub k ny c:A`;
                 `ring_add k nz bv:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `nz:A`; `bv:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN
  SUBGOAL_THEN
   `nv(p0:A) zpow (&2 * j) <= nv p0 zpow (&m + ic) /\
    nv(p0:A) zpow (i + j) <= nv p0 zpow (&m + ic)`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_MONO_INV_LE_EQ] THEN
    MAP_EVERY EXPAND_TAC ["j"; "i"] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `nv(ring_sub k ny c:A) <= nv p0 zpow (&m + ic)` THEN
  UNDISCH_TAC `nv(bv:A) <= nv p0 zpow (i + j)` THEN
  UNDISCH_TAC `nv(nz:A) <= nv p0 zpow (&2 * j)` THEN
  REAL_ARITH_TAC);;

(* Its volume: nv(c) times the volume V of {y | N y in 1 + p^m} if c is a    *)
(* norm (the set is the image of that one under multiplication by t, N t =   *)
(* c: WEIL_INTEGRAL_SUBST), and 0 otherwise (1 + p^m consists of norms).     *)

let WCON_FIELD_NORM_COSET_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top c m.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        1 <= m /\
        (!u. u IN ring_carrier k /\
             nv(ring_sub k u (ring_1 k)) <= nv p0 pow m
             ==> ?t. ring_unit l t /\ algebra_norm (k,l) h t = u) /\
        c IN ring_carrier k /\ ~(c = ring_0 k)
        ==> measure_integral mu
              (\y. if y IN ring_carrier l /\
                      nv(ring_sub k (algebra_norm (k,l) h y) c) <=
                      nv p0 pow m * nv c
                   then Cx(&1) else Cx(&0)) =
            if ?t. ring_unit l t /\ algebra_norm (k,l) h t = c
            then Cx(nv c) *
                 measure_integral mu
                  (\y. if y IN ring_carrier l /\
                          nv(ring_sub k (algebra_norm (k,l) h y)
                                        (ring_1 k)) <= nv p0 pow m
                       then Cx(&1) else Cx(&0))
            else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  SUBGOAL_THEN `&0 < (nv:A->real) c` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (c:A) IN ring_carrier k /\
    ring_mul k c (ring_inv k c) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `nv(p0:A) pow m < &1` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `nv(p0:A) pow 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[REAL_POW_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:A. d IN ring_carrier k
          ==> (nv(ring_sub k d c) <= nv p0 pow m * nv c <=>
               nv(ring_sub k (ring_mul k d (ring_inv k c)) (ring_1 k)) <=
               nv p0 pow m)`
  (LABEL_TAC "cond") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k d (ring_inv k c)) (ring_1 k):A =
      ring_mul k (ring_sub k d c) (ring_inv k c)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul k c (ring_inv k c):A = ring_1 k` THEN
      UNDISCH_TAC `ring_inv k (c:A) IN ring_carrier k` THEN
      SPEC_TAC(`ring_inv k (c:A)`,`c':A`) THEN REPEAT STRIP_TAC THEN
      WCON_RING_TAC
       [`ring_mul k c c':A = ring_1 k`; `(c':A) IN ring_carrier k`;
        `(c:A) IN ring_carrier k`; `(d:A) IN ring_carrier k`];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; RING_SUB;
                   GSYM real_div; REAL_LE_LDIV_EQ]];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `ring_1 k:A`; `m:num`]
          WCON_FIELD_NORM_COSET_SCHWARTZ) THEN
    ASM_SIMP_TAC[RING_1; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL;
                 REAL_MUL_RID] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      WEIL_INTEGRAL_SUBST)) THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_inv l t:B` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_UNIT_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `t:B`] WCON_NORM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_INV; REAL_INV_INV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:B->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                           ==> measure_integral m f = measure_integral m g`)
    THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_inv l (t:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:B. if y IN ring_carrier l /\
              nv(ring_sub k (algebra_norm (k:A ring,l) h y) c) <=
              nv p0 pow m * nv c
           then Cx(&1) else Cx(&0)) = (\y. Cx(&0))`
   (fun th -> REWRITE_TAC[th; WCON_INTEGRAL_ZERO]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `d:A = algebra_norm (k:A ring,l:B ring) h y` THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real) d = nv c` ASSUME_TAC THENL
   [MATCH_MP_TAC WCON_UNIT_COSET_VALUE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `nv(p0:A) pow m`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(nv:A->real)(ring_0 k) = nv c` THEN
    UNDISCH_TAC `&0 < (nv:A->real) c` THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l (y:B)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `ring_unit (l:B ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k d (ring_inv k c):A` o check
   (fun th -> is_forall(concl th) &&
              can (find_term (fun t -> t = `nv(p0:A) pow m`)) (concl th) &&
              can (find_term (fun t -> t = `ring_unit (l:B ring)`))
                  (concl th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "cond" (MP_TAC o SPEC `d:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul l y (ring_inv l s):B` THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  SUBGOAL_THEN `(s:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,l:B ring) h (ring_mul l y (ring_inv l s)) =
    ring_mul k d (ring_inv k (ring_mul k d (ring_inv k c)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `algebra_norm (k:A ring,l:B ring) h (ring_mul l y (ring_inv l s)) =
      ring_mul k (algebra_norm (k,l) h y)
                 (algebra_norm (k,l) h (ring_inv l s))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `s:B`] WCON_NORM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e:A = ring_mul k d (ring_inv k c)` THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier k /\ ~(e = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (e:A) IN ring_carrier k /\
    ring_mul k e (ring_inv k e) = ring_1 k`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  EXPAND_TAC "e" THEN
  SPEC_TAC(`ring_inv k (ring_mul k d (ring_inv k c):A)`,`e':A`) THEN
  UNDISCH_TAC `ring_mul k c (ring_inv k c):A = ring_1 k` THEN
  UNDISCH_TAC `ring_inv k (c:A) IN ring_carrier k` THEN
  SPEC_TAC(`ring_inv k (c:A)`,`c':A`) THEN REPEAT STRIP_TAC THEN
  WCON_RING_TAC
   [`ring_mul k (ring_mul k d c') e':A = ring_1 k`;
    `ring_mul k c c':A = ring_1 k`; `(e':A) IN ring_carrier k`;
    `(c':A) IN ring_carrier k`; `(c:A) IN ring_carrier k`;
    `(d:A) IN ring_carrier k`]);;

(* The integral over l of a combination of indicators of the sets            *)
(* {y | b N y in c (1 + p^m)}, c in a finite set R.                          *)

let WCON_FIELD_COSET_SUM_NORM_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b m R (g:A->complex).
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        1 <= m /\
        (!u. u IN ring_carrier k /\
             nv(ring_sub k u (ring_1 k)) <= nv p0 pow m
             ==> ?t. ring_unit l t /\ algebra_norm (k,l) h t = u) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        FINITE R /\
        (!c. c IN R ==> c IN ring_carrier k /\ ~(c = ring_0 k))
        ==> measure_integrable mu
             (\y. if y IN ring_carrier l
                  then vsum R
                        (\c. if nv(ring_sub k
                                     (ring_mul k b (algebra_norm (k,l) h y))
                                     c) <= nv p0 pow m * nv c
                             then g c else Cx(&0))
                  else Cx(&0)) /\
            measure_integral mu
             (\y. if y IN ring_carrier l
                  then vsum R
                        (\c. if nv(ring_sub k
                                     (ring_mul k b (algebra_norm (k,l) h y))
                                     c) <= nv p0 pow m * nv c
                             then g c else Cx(&0))
                  else Cx(&0)) =
            measure_integral mu
             (\y. if y IN ring_carrier l /\
                     nv(ring_sub k (algebra_norm (k,l) h y) (ring_1 k)) <=
                     nv p0 pow m
                  then Cx(&1) else Cx(&0)) *
            vsum R
             (\c. if ?t. ring_unit l t /\
                         algebra_norm (k,l) h t =
                         ring_mul k c (ring_inv k b)
                  then Cx(nv c / nv b) * g c else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  SUBGOAL_THEN `&0 < (nv:A->real) b` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (b:A) IN ring_carrier k /\
    ring_mul k b (ring_inv k b) = ring_1 k /\
    ~(ring_inv k (b:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `V = measure_integral mu
         (\y:B. if y IN ring_carrier l /\
                   nv(ring_sub k (algebra_norm (k:A ring,l) h y) (ring_1 k)) <=
                   nv p0 pow m
                then Cx(&1) else Cx(&0))` THEN
  SUBGOAL_THEN
   `!c:A. c IN R
          ==> measure_integrable mu
               (\y:B. (g:A->complex) c *
                      (if y IN ring_carrier l /\
                          nv(ring_sub k (algebra_norm (k:A ring,l) h y)
                                        (ring_mul k c (ring_inv k b))) <=
                          nv p0 pow m * nv(ring_mul k c (ring_inv k b))
                       then Cx(&1) else Cx(&0))) /\
              measure_integral mu
               (\y:B. (g:A->complex) c *
                      (if y IN ring_carrier l /\
                          nv(ring_sub k (algebra_norm (k:A ring,l) h y)
                                        (ring_mul k c (ring_inv k b))) <=
                          nv p0 pow m * nv(ring_mul k c (ring_inv k b))
                       then Cx(&1) else Cx(&0))) =
              V * (if ?t. ring_unit l t /\
                          algebra_norm (k,l) h t =
                          ring_mul k c (ring_inv k b)
                   then Cx(nv c / nv b) * g c else Cx(&0))`
  (LABEL_TAC "each") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(c:A) IN R`))) THEN
    ABBREV_TAC `c':A = ring_mul k c (ring_inv k b)` THEN
    SUBGOAL_THEN `(c':A) IN ring_carrier k /\ ~(c' = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "c'" THEN ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `c':A`; `m:num`]
          WCON_FIELD_NORM_COSET_SCHWARTZ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `c':A`; `m:num`]
          WCON_FIELD_NORM_COSET_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      WEIL_INTEGRAL_SUBST)) THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP th o
      check (fun th -> can (find_term (fun t ->
               t = `weil_schwartz (k:A ring,l:B ring,h,nv,p0,psi,mu)`))
             (concl th)))) THEN
    DISCH_THEN(MP_TAC o SPEC `(g:A->complex) c` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(nv:A->real) c' = nv c / nv b` SUBST1_TAC THENL
     [EXPAND_TAC "c'" THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; real_div];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:B. if y IN ring_carrier l
           then vsum R
                 (\c:A. if nv(ring_sub k
                               (ring_mul k b (algebra_norm (k,l) h y))
                               c) <= nv p0 pow m * nv c
                        then (g:A->complex) c else Cx(&0))
           else Cx(&0)) =
    (\y. vsum R
          (\c. g c *
               (if y IN ring_carrier l /\
                   nv(ring_sub k (algebra_norm (k:A ring,l) h y)
                                 (ring_mul k c (ring_inv k b))) <=
                   nv p0 pow m * nv(ring_mul k c (ring_inv k b))
                then Cx(&1) else Cx(&0))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if concl th =
         `!c:A. c IN R ==> c IN ring_carrier k /\ ~(c = ring_0 k)`
      then STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(c:A) IN R`))
      else NO_TAC) THEN
    ABBREV_TAC `d:A = algebra_norm (k:A ring,l:B ring) h y` THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `c':A = ring_mul k c (ring_inv k b)` THEN
    SUBGOAL_THEN `(c':A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "c'" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k (ring_mul k b d) c:A = ring_mul k b (ring_sub k d c') /\
      c:A = ring_mul k b c'`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "c'" THEN
      UNDISCH_TAC `ring_mul k b (ring_inv k b):A = ring_1 k` THEN
      UNDISCH_TAC `ring_inv k (b:A) IN ring_carrier k` THEN
      SPEC_TAC(`ring_inv k (b:A)`,`b':A`) THEN REPEAT STRIP_TAC THEN
      WCON_RING_TAC
       [`ring_mul k b b':A = ring_1 k`; `(b':A) IN ring_carrier k`;
        `(d:A) IN ring_carrier k`; `(c:A) IN ring_carrier k`;
        `(b:A) IN ring_carrier k`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `nv(ring_sub k (ring_mul k b d) c:A) <= nv p0 pow m * nv c <=>
      nv(ring_sub k d c':A) <= nv p0 pow m * nv c'`
     (fun th -> REWRITE_TAC[th]) THENL
     [SUBGOAL_THEN
       `nv(ring_sub k (ring_mul k b d) c:A) = nv b * nv(ring_sub k d c') /\
        (nv:A->real) c = nv b * nv c'`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THENL
         [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
            is_eq(concl th) &&
            lhand(concl th) = `ring_sub k (ring_mul k b d) c:A`)) THEN
          MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN ASM_SIMP_TAC[RING_SUB];
          FIRST_X_ASSUM(fun th ->
            if is_eq(concl th) && lhand(concl th) = `c:A`
            then GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]
            else NO_TAC) THEN
          MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[REAL_ARITH `q * b * x:real = b * q * x`] THEN
        ASM_SIMP_TAC[REAL_LE_LMUL_EQ]];
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mu:B measure_space`;
    `\(c:A) (y:B).
        (g:A->complex) c *
        (if y IN ring_carrier l /\
            nv(ring_sub k (algebra_norm (k:A ring,l) h y)
                          (ring_mul k c (ring_inv k b))) <=
            nv p0 pow m * nv(ring_mul k c (ring_inv k b))
         then Cx(&1) else Cx(&0))`;
    `R:A->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "each" (fun th ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP th (ASSUME `(i:A) IN R`))));
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "each" (fun th ->
    ACCEPT_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(c:A) IN R`)))));;

(* Polar coordinates in a symmetric form. b is not a norm, U =               *)
(* {u | nv(u - 1) <= r^m} consists of norms, g is constant on the cosets c   *)
(* U inside the shell {lo < nv x <= hi}: the integrals over l of g(N y) on   *)
(* {N y in shell} and of g(b N y) on {b N y in shell}, the second times      *)
(* nv b, add up to V / mk(U) times the integral of g over the shell for the  *)
(* Haar measure mk of k (V = the volume of {y | N y in U}).                  *)

let WCON_FIELD_POLAR_COORDINATES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top mk b m lo hi
    (g:A->complex).
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        haar_measure (ring_additive_group k)
                     (mtopology(absolute_value_metric k nv)) mk /\
        (!a s. a IN ring_carrier k /\ ~(a = ring_0 k) /\
               s IN measure_finite mk
               ==> IMAGE (ring_mul k a) s IN measure_finite mk /\
                   measure_value mk (IMAGE (ring_mul k a) s) =
                   nv a * measure_value mk s) /\
        1 <= m /\
        (!u. u IN ring_carrier k /\
             nv(ring_sub k u (ring_1 k)) <= nv p0 pow m
             ==> ?t. ring_unit l t /\ algebra_norm (k,l) h t = u) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        ~(?t. ring_unit l t /\ algebra_norm (k,l) h t = b) /\
        &0 < lo /\
        (!x c. x IN ring_carrier k /\ c IN ring_carrier k /\
               lo < nv c /\ nv c <= hi /\
               nv(ring_sub k x c) <= nv p0 pow m * nv c
               ==> g x = g c)
        ==> measure_integrable mu
             (\y. if y IN ring_carrier l
                  then if lo < nv(ring_mul k (ring_1 k)
                                    (algebra_norm (k,l) h y)) /\
                          nv(ring_mul k (ring_1 k)
                               (algebra_norm (k,l) h y)) <= hi
                       then g(ring_mul k (ring_1 k) (algebra_norm (k,l) h y))
                       else Cx(&0)
                  else Cx(&0)) /\
            measure_integrable mu
             (\y. if y IN ring_carrier l
                  then if lo < nv(ring_mul k b (algebra_norm (k,l) h y)) /\
                          nv(ring_mul k b (algebra_norm (k,l) h y)) <= hi
                       then g(ring_mul k b (algebra_norm (k,l) h y))
                       else Cx(&0)
                  else Cx(&0)) /\
            measure_integrable mk
             (\x. if lo < nv x /\ nv x <= hi then g x else Cx(&0)) /\
            Cx(measure_value mk
                {u | u IN ring_carrier k /\
                     nv(ring_sub k u (ring_1 k)) <= nv p0 pow m}) *
            (measure_integral mu
              (\y. if y IN ring_carrier l
                   then if lo < nv(ring_mul k (ring_1 k)
                                     (algebra_norm (k,l) h y)) /\
                           nv(ring_mul k (ring_1 k)
                                (algebra_norm (k,l) h y)) <= hi
                        then g(ring_mul k (ring_1 k)
                                 (algebra_norm (k,l) h y))
                        else Cx(&0)
                   else Cx(&0)) +
             Cx(nv b) *
             measure_integral mu
              (\y. if y IN ring_carrier l
                   then if lo < nv(ring_mul k b (algebra_norm (k,l) h y)) /\
                           nv(ring_mul k b (algebra_norm (k,l) h y)) <= hi
                        then g(ring_mul k b (algebra_norm (k,l) h y))
                        else Cx(&0)
                   else Cx(&0))) =
            measure_integral mu
             (\y. if y IN ring_carrier l /\
                     nv(ring_sub k (algebra_norm (k,l) h y) (ring_1 k)) <=
                     nv p0 pow m
                  then Cx(&1) else Cx(&0)) *
            measure_integral mk
             (\x. if lo < nv x /\ nv x <= hi then g x else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP WCON_DATUM_HAAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`] WCON_FIELD_KIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "F3" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `&0 < nv(p0:A) pow m /\ nv p0 pow m < &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT] THEN
    TRANS_TAC REAL_LET_TRANS `nv(p0:A) pow 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[REAL_POW_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nv:A->real)(ring_1 k) = &1 /\ ~(ring_1 k:A = ring_0 k) /\
    &0 < (nv:A->real) b /\ ring_inv k (b:A) IN ring_carrier k /\
    ~(ring_inv k (b:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL; RING_INV;
                 FIELD_INV_EQ_0] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `nv(p0:A) pow m`; `lo:real`;
                 `hi:real`] WCON_SHELL_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:A->bool` (X_CHOOSE_THEN `rep:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Rp")
     (CONJUNCTS_THEN2 (LABEL_TAC "rep") (LABEL_TAC "pt")))))) THEN
  SUBGOAL_THEN `!c:A. c IN R ==> c IN ring_carrier k /\ ~(c = ring_0 k)`
  (LABEL_TAC "Rc") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "Rp" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(c:A) IN R`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> (if lo < nv x /\ nv x <= hi then (g:A->complex) x
               else Cx(&0)) =
              vsum R (\c. if nv(ring_sub k x c) <= nv p0 pow m * nv c
                          then g c else Cx(&0))`
  (LABEL_TAC "pt2") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "pt" (fun th ->
      MP_TAC(ISPEC `g:A->complex`
        (MATCH_MP th (ASSUME `(x:A) IN ring_carrier k`)))) THEN
    DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `g:A->complex`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b':A. b' IN ring_carrier k /\ ~(b' = ring_0 k)
           ==> measure_integrable mu
                (\y:B. if y IN ring_carrier l
                       then if lo < nv(ring_mul k b'
                                         (algebra_norm (k,l) h y)) /\
                               nv(ring_mul k b'
                                    (algebra_norm (k,l) h y)) <= hi
                            then (g:A->complex)
                                   (ring_mul k b' (algebra_norm (k,l) h y))
                            else Cx(&0)
                       else Cx(&0)) /\
               measure_integral mu
                (\y:B. if y IN ring_carrier l
                       then if lo < nv(ring_mul k b'
                                         (algebra_norm (k,l) h y)) /\
                               nv(ring_mul k b'
                                    (algebra_norm (k,l) h y)) <= hi
                            then (g:A->complex)
                                   (ring_mul k b' (algebra_norm (k,l) h y))
                            else Cx(&0)
                       else Cx(&0)) =
               measure_integral mu
                (\y. if y IN ring_carrier l /\
                        nv(ring_sub k (algebra_norm (k,l) h y) (ring_1 k)) <=
                        nv p0 pow m
                     then Cx(&1) else Cx(&0)) *
               vsum R
                (\c. if ?t. ring_unit l t /\
                            algebra_norm (k,l) h t =
                            ring_mul k c (ring_inv k b')
                     then Cx(nv c / nv b') * g c else Cx(&0))`
  (LABEL_TAC "lside") THENL
   [X_GEN_TAC `b':A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `b':A`; `m:num`; `R:A->bool`;
                   `g:A->complex`] WCON_FIELD_COSET_SUM_NORM_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "Rc" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN
    SUBGOAL_THEN
     `(\y:B. if y IN ring_carrier l
             then if lo < nv(ring_mul k b' (algebra_norm (k,l) h y)) /\
                     nv(ring_mul k b' (algebra_norm (k,l) h y)) <= hi
                  then (g:A->complex)
                         (ring_mul k b' (algebra_norm (k,l) h y))
                  else Cx(&0)
             else Cx(&0)) =
      (\y. if y IN ring_carrier l
           then vsum R
                 (\c. if nv(ring_sub k
                             (ring_mul k b' (algebra_norm (k:A ring,l) h y))
                             c) <= nv p0 pow m * nv c
                      then g c else Cx(&0))
           else Cx(&0))`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "pt2" MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "lside" (MP_TAC o SPEC `b:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "lside" (MP_TAC o SPEC `ring_1 k:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  ABBREV_TAC
   `V = measure_integral mu
         (\y:B. if y IN ring_carrier l /\
                   nv(ring_sub k (algebra_norm (k:A ring,l) h y) (ring_1 k)) <=
                   nv p0 pow m
                then Cx(&1) else Cx(&0))` THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `mk:A measure_space`;
                 `nv(p0:A) pow m`; `R:A->bool`; `g:A->complex`]
        WCON_FIELD_COSET_SUM_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "Rc" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`mk:A measure_space`;
    `\x:A. if lo < nv x /\ nv x <= hi then (g:A->complex) x else Cx(&0)`;
    `\x:A. vsum R (\c. if x IN ring_carrier k /\
                          nv(ring_sub k x c) <= nv p0 pow m * nv c
                       then (g:A->complex) c else Cx(&0))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `measure_carrier (mk:A measure_space) = ring_carrier k`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `haar_measure (ring_additive_group (k:A ring))
          (mtopology (absolute_value_metric k nv)) mk` THEN
      SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pt2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(s1:complex) + nb * sb = s
    ==> u * (v * s1 + nb * v * sb) = v * u * s`) THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "Rc" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(c:A) IN R`))) THEN
  ASM_SIMP_TAC[RING_INV_1; RING_MUL_RID; REAL_DIV_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`] WCON_NORM_SUBGROUP) THEN
  ASM_REWRITE_TAC[subgroup_of; UNIT_GROUP; IN_ELIM_THM; SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "Hinv") (LABEL_TAC "Hmul")))) THEN
  ASM_CASES_TAC
   `?t. ring_unit l t /\ algebra_norm (k:A ring,l:B ring) h t = c`
  THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `~(?t. ring_unit l t /\
            algebra_norm (k:A ring,l:B ring) h t =
            ring_mul k c (ring_inv k b))`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(?t. ring_unit l t /\ algebra_norm (k:A ring,l:B ring) h t = b)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `b:A = ring_mul k c (ring_inv k (ring_mul k c (ring_inv k b)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_INV_MUL; RING_INV_INV; RING_MUL_ASSOC; RING_INV;
                   FIELD_MUL_RINV; RING_MUL_LID; FIELD_UNIT];
      USE_THEN "Hmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "Hinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `?t. ring_unit l t /\
          algebra_norm (k:A ring,l:B ring) h t = ring_mul k c (ring_inv k b)`
     (fun th -> REWRITE_TAC[th; COMPLEX_ADD_LID]) THENL
     [REMOVE_THEN "F3" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `~(?t. ring_unit l t /\ algebra_norm (k:A ring,l:B ring) h t = b)`
      THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `b:A = ring_inv k (ring_inv k b)` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT];
        USE_THEN "Hinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[GSYM CX_MUL; COMPLEX_MUL_ASSOC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `&0 < (nv:A->real) b` THEN CONV_TAC REAL_FIELD]]);;

(* On k: the integral of psi over a ball on which it is not trivial is 0;    *)
(* cut into the ball of radius r^-n (psi = 1), the shell up to r^-J, and     *)
(* the ball r^-n into the ball r^(-n+2) and a second shell.                  *)

let WCON_FIELD_CHARACTER_SHELLS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top mk J.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        haar_measure (ring_additive_group k)
                     (mtopology(absolute_value_metric k nv)) mk /\
        (!a s. a IN ring_carrier k /\ ~(a = ring_0 k) /\
               s IN measure_finite mk
               ==> IMAGE (ring_mul k a) s IN measure_finite mk /\
                   measure_value mk (IMAGE (ring_mul k a) s) =
                   nv a * measure_value mk s) /\
        n + &1 <= J /\
        measure_integrable mk
         (\x. if nv p0 zpow (--n) < nv x /\ nv x <= nv p0 zpow (--J)
              then psi x else Cx(&0)) /\
        measure_integrable mk
         (\x. if nv p0 zpow (--n + &2) < nv x /\ nv x <= nv p0 zpow (--n)
              then Cx(&1) else Cx(&0))
        ==> Cx(&1 - nv p0 pow 2) *
            measure_integral mk
             (\x. if nv p0 zpow (--n) < nv x /\ nv x <= nv p0 zpow (--J)
                  then psi x else Cx(&0)) +
            measure_integral mk
             (\x. if nv p0 zpow (--n + &2) < nv x /\ nv x <= nv p0 zpow (--n)
                  then Cx(&1) else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_PSI) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP WCON_DATUM_HAAR) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_NV_POS) THEN
  SUBGOAL_THEN
   `measure_carrier (mk:A measure_space) = ring_carrier k /\
    left_invariant_measure (ring_additive_group (k:A ring)) mk`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (ring_additive_group (k:A ring))
        (mtopology (absolute_value_metric k nv)) mk` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nv(p0:A) = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < nv(p0:A)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `B0 = {x:A | x IN ring_carrier k /\ nv x <= nv p0 zpow (--n)}` THEN
  ABBREV_TAC
   `B2 = {x:A | x IN ring_carrier k /\ nv x <= nv p0 zpow (--n + &2)}` THEN
  SUBGOAL_THEN
   `(B0:A->bool) IN measure_finite mk /\ (B2:A->bool) IN measure_finite mk`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["B0"; "B2"] THEN CONJ_TAC THEN
    MATCH_MP_TAC WCON_FIELD_BALL_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_value mk (B2:A->bool) = nv(p0:A) pow 2 * measure_value mk B0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `B2 = IMAGE (ring_mul k (ring_mul k p0 p0:A)) B0`
    SUBST1_TAC THENL
     [ALL_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`ring_mul k p0 p0:A`; `B0:A->bool`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> t = `measure_finite (mk:A measure_space)`))
              (concl th))) THEN
      ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; ABSOLUTE_VALUE_MUL;
                   REAL_POW_2]] THEN
    MAP_EVERY EXPAND_TAC ["B0"; "B2"] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `nv(p0:A) zpow (--n + &2) = (nv p0 * nv p0) * nv p0 zpow (--n)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_ZPOW_ADD; REAL_ZPOW_2] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < nv(p0:A) * nv p0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      EXISTS_TAC
       `ring_mul k (ring_inv k (ring_mul k p0 p0)) (z:A)` THEN
      SUBGOAL_THEN
       `ring_mul k p0 p0:A IN ring_carrier k /\
        ~(ring_mul k p0 p0:A = ring_0 k)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_inv k (ring_mul k p0 p0:A) IN ring_carrier k`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_LID;
                   ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      UNDISCH_TAC
       `(nv:A->real) z <= (nv p0 * nv p0) * nv p0 zpow (--n)` THEN
      REAL_ARITH_TAC;
      X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; REAL_LE_LMUL_EQ]];
    ALL_TAC] THEN
  (* the integral of psi over the ball of radius r^-J is 0 *)
  SUBGOAL_THEN
   `measure_integral mk
     (\x:A. if x IN ring_carrier k /\ nv x <= nv p0 zpow (--J)
            then (psi:A->complex) x else Cx(&0)) = Cx(&0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC WCON_INTEGRAL_EQ_0 THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group (k:A ring)`; `(psi:A->complex) x`; `x:A`] THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN X_GEN_TAC `y:A` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    SUBGOAL_THEN `(nv:A->real) x <= nv p0 zpow (--J)` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `nv(p0:A) zpow (--(n + &1))` THEN
      ASM_SIMP_TAC[REAL_ZPOW_MONO_INV_LE_EQ] THEN
      UNDISCH_TAC `n + &1:int <= J` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(nv:A->real) y <= nv p0 zpow (--J)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THENL
     [SUBGOAL_THEN `nv(ring_add k x y:A) <= nv p0 zpow (--J)`
       (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `x:A`; `y:A`]
        NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(nv:A->real) x <= nv p0 zpow (--J)` THEN
      UNDISCH_TAC `(nv:A->real) y <= nv p0 zpow (--J)` THEN
      REAL_ARITH_TAC;
      SUBGOAL_THEN `~(nv(ring_add k x y:A) <= nv p0 zpow (--J))`
       (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `y:A`; `x:A`]
        NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(nv:A->real) x <= nv p0 zpow (--J)` THEN
        UNDISCH_TAC `~((nv:A->real) y <= nv p0 zpow (--J))` THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_add k y x:A = ring_add k x y` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_ADD_SYM]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the indicators of the two balls *)
  MP_TAC(ISPECL [`mk:A measure_space`; `B0:A->bool`; `Cx(&1)`]
    MEASURE_INTEGRAL_INDICATOR_CONST) THEN
  MP_TAC(ISPECL [`mk:A measure_space`; `B2:A->bool`; `Cx(&1)`]
    MEASURE_INTEGRAL_INDICATOR_CONST) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_CMUL; COMPLEX_MUL_RID] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nv(p0:A) zpow (--n) <= nv p0 zpow (--J) /\
                nv(p0:A) zpow (--n + &2) <= nv p0 zpow (--n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_MONO_INV_LE_EQ] THEN
    UNDISCH_TAC `n + &1:int <= J` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* first decomposition *)
  SUBGOAL_THEN
   `Cx(measure_value mk (B0:A->bool)) +
    measure_integral mk
     (\x:A. if nv p0 zpow (--n) < nv x /\ nv x <= nv p0 zpow (--J)
            then (psi:A->complex) x else Cx(&0)) = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`mk:A measure_space`;
      `\x:A. if x IN B0 then Cx(&1) else Cx(&0)`;
      `\x:A. if nv p0 zpow (--n) < nv x /\ nv x <= nv p0 zpow (--J)
             then (psi:A->complex) x else Cx(&0)`] MEASURE_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `Cx(&0)` &&
         can (find_term (fun t -> t = `ring_carrier (k:A ring)`)) (concl th)
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    MATCH_MP_TAC WCON_INTEGRAL_EQ THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    EXPAND_TAC "B0" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(nv:A->real) y <= nv p0 zpow (--n)` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `(nv:A->real) y <= nv p0 zpow (--J) /\
        ~(nv p0 zpow (--n) < (nv:A->real) y) /\
        (psi:A->complex) y = Cx(&1)`
       (fun th -> REWRITE_TAC[th; COMPLEX_ADD_RID]) THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(nv:A->real) y <= nv p0 zpow (--n)` THEN
      UNDISCH_TAC `nv(p0:A) zpow (--n) <= nv p0 zpow (--J)` THEN
      REAL_ARITH_TAC;
      SUBGOAL_THEN `nv(p0:A) zpow (--n) < (nv:A->real) y`
       (fun th -> REWRITE_TAC[th; COMPLEX_ADD_LID]) THEN
      UNDISCH_TAC `~((nv:A->real) y <= nv p0 zpow (--n))` THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* second decomposition *)
  SUBGOAL_THEN
   `Cx(measure_value mk (B2:A->bool)) +
    measure_integral mk
     (\x:A. if nv p0 zpow (--n + &2) < nv x /\ nv x <= nv p0 zpow (--n)
            then Cx(&1) else Cx(&0)) =
    Cx(measure_value mk (B0:A->bool))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`mk:A measure_space`;
      `\x:A. if x IN B2 then Cx(&1) else Cx(&0)`;
      `\x:A. if nv p0 zpow (--n + &2) < nv x /\ nv x <= nv p0 zpow (--n)
             then Cx(&1) else Cx(&0)`] MEASURE_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         rand(concl th) = `Cx(measure_value mk (B0:A->bool))`
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    MATCH_MP_TAC WCON_INTEGRAL_EQ THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["B0"; "B2"] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(nv:A->real) y <= nv p0 zpow (--n + &2)` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `(nv:A->real) y <= nv p0 zpow (--n) /\
        ~(nv p0 zpow (--n + &2) < (nv:A->real) y)`
       (fun th -> REWRITE_TAC[th; COMPLEX_ADD_RID]) THEN
      UNDISCH_TAC `(nv:A->real) y <= nv p0 zpow (--n + &2)` THEN
      UNDISCH_TAC `nv(p0:A) zpow (--n + &2) <= nv p0 zpow (--n)` THEN
      REAL_ARITH_TAC;
      SUBGOAL_THEN `nv(p0:A) zpow (--n + &2) < (nv:A->real) y`
       (fun th -> REWRITE_TAC[th; COMPLEX_ADD_LID]) THEN
      UNDISCH_TAC `~((nv:A->real) y <= nv p0 zpow (--n + &2))` THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `Cx(&0)` &&
    can (find_term (fun t -> t = `B0:A->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[CX_SUB; CX_MUL; CX_POW] THEN
  SPEC_TAC(`measure_integral mk
     (\x:A. if nv p0 zpow (--n) < nv x /\ nv x <= nv p0 zpow (--J)
            then (psi:A->complex) x else Cx(&0))`,`i1:complex`) THEN
  SPEC_TAC(`measure_integral mk
     (\x:A. if nv p0 zpow (--n + &2) < nv x /\ nv x <= nv p0 zpow (--n)
            then Cx(&1) else Cx(&0))`,`i2:complex`) THEN
  SPEC_TAC(`Cx(measure_value mk (B0:A->bool))`,`v0:complex`) THEN
  SPEC_TAC(`Cx(nv(p0:A))`,`rr:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* On l: for large J, G(b) is the volume of {nv(b N y) <= r^-n} plus the     *)
(* integral of psi(b N y) over the shell (r^-n, r^-J], and that volume       *)
(* times 1 - r^2 is the volume of the shell (r^(-n+2), r^-n].                *)

let WCON_FIELD_GAUSS_SHELLS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> ?J0. !J. J0 <= J /\
                     measure_integrable mu
                      (\y. if y IN ring_carrier l
                           then if nv p0 zpow (--n) <
                                   nv(ring_mul k b (algebra_norm (k,l) h y)) /\
                                   nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                                   nv p0 zpow (--J)
                                then psi(ring_mul k b
                                           (algebra_norm (k,l) h y))
                                else Cx(&0)
                           else Cx(&0)) /\
                     measure_integrable mu
                      (\y. if y IN ring_carrier l
                           then if nv p0 zpow (--n + &2) <
                                   nv(ring_mul k b (algebra_norm (k,l) h y)) /\
                                   nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                                   nv p0 zpow (--n)
                                then Cx(&1) else Cx(&0)
                           else Cx(&0))
                     ==> Cx(&1 - nv p0 pow 2) *
                         weil_gauss (k,l,h,nv,p0,psi,mu) b =
                         measure_integral mu
                          (\y. if y IN ring_carrier l
                               then if nv p0 zpow (--n + &2) <
                                       nv(ring_mul k b
                                            (algebra_norm (k,l) h y)) /\
                                       nv(ring_mul k b
                                            (algebra_norm (k,l) h y)) <=
                                       nv p0 zpow (--n)
                                    then Cx(&1) else Cx(&0)
                               else Cx(&0)) +
                         Cx(&1 - nv p0 pow 2) *
                         measure_integral mu
                          (\y. if y IN ring_carrier l
                               then if nv p0 zpow (--n) <
                                       nv(ring_mul k b
                                            (algebra_norm (k,l) h y)) /\
                                       nv(ring_mul k b
                                            (algebra_norm (k,l) h y)) <=
                                       nv p0 zpow (--J)
                                    then psi(ring_mul k b
                                               (algebra_norm (k,l) h y))
                                    else Cx(&0)
                               else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_PSI) THEN
  SUBGOAL_THEN `?ib:int. nv p0 zpow ib = (nv:A->real) b`
   (X_CHOOSE_TAC `ib:int`)
  THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `b:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `nv(p0:A) zpow j`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(nv(p0:A) = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < nv(p0:A)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `b:A`] WCON_GAUSS_STABLE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:int` (LABEL_TAC "stab")) THEN
  EXISTS_TAC `abs(n) + abs(&2 * j0 - ib):int` THEN
  X_GEN_TAC `J:int` THEN STRIP_TAC THEN
  ABBREV_TAC
   `M = \e:int. {y:B | y IN ring_carrier l /\
                      nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
                      nv p0 zpow e}` THEN
  SUBGOAL_THEN
   `!e y:B. y IN (M:int->B->bool) e <=>
            y IN ring_carrier l /\
            nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <= nv p0 zpow e`
  (LABEL_TAC "Mdef") THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  (* the Gauss integral over M(-J) *)
  SUBGOAL_THEN
   `measure_integral mu
     (\y:B. if y IN (M:int->B->bool)(--J)
            then (psi:A->complex)(ring_mul k b (algebra_norm (k,l) h y))
            else Cx(&0)) =
    weil_gauss (k,l,h,nv,p0,psi,mu) b`
  ASSUME_TAC THENL
   [USE_THEN "stab" (MP_TAC o SPEC `(M:int->B->bool)(--J)`) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `b:A`; `--J:int`]
          WCON_FIELD_NORM_LATTICE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{y:B | y IN ring_carrier l /\
             nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
             nv p0 zpow (--J)} = (M:int->B->bool)(--J)`
    SUBST1_TAC THENL [EXPAND_TAC "M" THEN REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (MP_TAC o SPEC `--j0:int`)
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `i1:int`) (X_CHOOSE_TAC `j1:int`)))) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `(nv:A->real) b`)) THEN
      ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_ZPOW_MONO_INV_LE_EQ] THEN
      UNDISCH_TAC `abs(n) + abs(&2 * j0 - ib):int <= J` THEN
      INT_ARITH_TAC;
      DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC WCON_LATTICE_SANDWICH THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
      `psi:A->complex`; `mu:B measure_space`; `n:int`; `i1:int`; `j1:int`]
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the volumes of M(-n) and M(-n+2) *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `b:A`] WCON_FIELD_RADIAL_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `--n + &2:int` th) THEN MP_TAC(SPEC `--n:int` th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `measure_integrable mu
     (\y:B. if y IN ring_carrier l /\
               nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
               nv p0 zpow (--n)
            then Cx(&1) else Cx(&0)) /\
    measure_integrable mu
     (\y:B. if y IN ring_carrier l /\
               nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
               nv p0 zpow (--n + &2)
            then Cx(&1) else Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      WEIL_INTEGRAL_SUBST)) THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP th));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nv(p0:A) zpow (--n) <= nv p0 zpow (--J) /\
    nv(p0:A) zpow (--n + &2) <= nv p0 zpow (--n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_MONO_INV_LE_EQ] THEN
    UNDISCH_TAC `abs(n) + abs(&2 * j0 - ib):int <= J` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  (* G(b) = W(-n) + S *)
  SUBGOAL_THEN
   `weil_gauss (k,l,h,nv,p0,psi,mu) b =
    measure_integral mu
     (\y:B. if y IN ring_carrier l /\
               nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
               nv p0 zpow (--n)
            then Cx(&1) else Cx(&0)) +
    measure_integral mu
     (\y:B. if y IN ring_carrier l
            then if nv p0 zpow (--n) <
                    nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) /\
                    nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                    nv p0 zpow (--J)
                 then (psi:A->complex)
                        (ring_mul k b (algebra_norm (k,l) h y))
                 else Cx(&0)
            else Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) =
      `weil_gauss (k:A ring,l:B ring,h,nv,p0,psi,mu) b`)) THEN
    MP_TAC(ISPECL
     [`mu:B measure_space`;
      `\y:B. if y IN ring_carrier l /\
                nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
                nv p0 zpow (--n)
             then Cx(&1) else Cx(&0)`;
      `\y:B. if y IN ring_carrier l
             then if nv p0 zpow (--n) <
                     nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) /\
                     nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                     nv p0 zpow (--J)
                  then (psi:A->complex)
                         (ring_mul k b (algebra_norm (k,l) h y))
                  else Cx(&0)
             else Cx(&0)`] MEASURE_INTEGRAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    USE_THEN "Mdef" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
    ABBREV_TAC
     `z:A = ring_mul k b (algebra_norm (k:A ring,l:B ring) h y)` THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(nv:A->real) z <= nv p0 zpow (--n)` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `(nv:A->real) z <= nv p0 zpow (--J) /\
        ~(nv p0 zpow (--n) < (nv:A->real) z) /\
        (psi:A->complex) z = Cx(&1)`
       (fun th -> REWRITE_TAC[th; COMPLEX_ADD_RID]) THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(nv:A->real) z <= nv p0 zpow (--n)` THEN
      UNDISCH_TAC `nv(p0:A) zpow (--n) <= nv p0 zpow (--J)` THEN
      REAL_ARITH_TAC;
      SUBGOAL_THEN `nv(p0:A) zpow (--n) < (nv:A->real) z`
       (fun th -> REWRITE_TAC[th; COMPLEX_ADD_LID]) THEN
      UNDISCH_TAC `~((nv:A->real) z <= nv p0 zpow (--n))` THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* W(-n) = W(-n+2) + T *)
  SUBGOAL_THEN
   `measure_integral mu
     (\y:B. if y IN ring_carrier l /\
               nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
               nv p0 zpow (--n)
            then Cx(&1) else Cx(&0)) =
    measure_integral mu
     (\y:B. if y IN ring_carrier l /\
               nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
               nv p0 zpow (--n + &2)
            then Cx(&1) else Cx(&0)) +
    measure_integral mu
     (\y:B. if y IN ring_carrier l
            then if nv p0 zpow (--n + &2) <
                    nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) /\
                    nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                    nv p0 zpow (--n)
                 then Cx(&1) else Cx(&0)
            else Cx(&0))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`mu:B measure_space`;
      `\y:B. if y IN ring_carrier l /\
                nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
                nv p0 zpow (--n + &2)
             then Cx(&1) else Cx(&0)`;
      `\y:B. if y IN ring_carrier l
             then if nv p0 zpow (--n + &2) <
                     nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) /\
                     nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                     nv p0 zpow (--n)
                  then Cx(&1) else Cx(&0)
             else Cx(&0)`] MEASURE_INTEGRAL_ADD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
    ABBREV_TAC
     `z:A = ring_mul k b (algebra_norm (k:A ring,l:B ring) h y)` THEN
    ASM_CASES_TAC `(nv:A->real) z <= nv p0 zpow (--n + &2)` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN
       `(nv:A->real) z <= nv p0 zpow (--n) /\
        ~(nv p0 zpow (--n + &2) < (nv:A->real) z)`
       (fun th -> REWRITE_TAC[th; COMPLEX_ADD_RID]) THEN
      UNDISCH_TAC `(nv:A->real) z <= nv p0 zpow (--n + &2)` THEN
      UNDISCH_TAC `nv(p0:A) zpow (--n + &2) <= nv p0 zpow (--n)` THEN
      REAL_ARITH_TAC;
      SUBGOAL_THEN `nv(p0:A) zpow (--n + &2) < (nv:A->real) z`
       (fun th -> REWRITE_TAC[th; COMPLEX_ADD_LID]) THEN
      UNDISCH_TAC `~((nv:A->real) z <= nv p0 zpow (--n + &2))` THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CX_SUB; CX_POW] THEN
  SPEC_TAC(`measure_integral mu
     (\y:B. if y IN ring_carrier l /\
               nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) <=
               nv p0 zpow (--n)
            then Cx(&1) else Cx(&0))`,`w0:complex`) THEN
  SPEC_TAC(`measure_integral mu
     (\y:B. if y IN ring_carrier l
            then if nv p0 zpow (--n + &2) <
                    nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) /\
                    nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                    nv p0 zpow (--n)
                 then Cx(&1) else Cx(&0)
            else Cx(&0))`,`tt:complex`) THEN
  SPEC_TAC(`measure_integral mu
     (\y:B. if y IN ring_carrier l
            then if nv p0 zpow (--n) <
                    nv(ring_mul k b (algebra_norm (k:A ring,l) h y)) /\
                    nv(ring_mul k b (algebra_norm (k,l) h y)) <=
                    nv p0 zpow (--J)
                 then (psi:A->complex)
                        (ring_mul k b (algebra_norm (k,l) h y))
                 else Cx(&0)
            else Cx(&0))`,`sv:complex`) THEN
  SPEC_TAC(`Cx(nv(p0:A))`,`rr:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* Generalize the integrals and Gauss values of the goal (for the final      *)
(* field arithmetic).                                                        *)

let WCON_GEN_INTEGRALS_TAC : tactic = fun (asl,w) ->
  let tms = find_terms (fun t ->
    is_comb t && type_of t = `:complex` &&
    (let hd,_ = strip_comb t in
     is_const hd &&
     (let n = fst(dest_const hd) in
      n = "measure_integral" || n = "weil_gauss"))) w in
  MAP_EVERY (fun t -> SPEC_TAC(t,genvar(type_of t))) (setify Term.(<=) tms) (asl,w);;

(* For b not a norm: G(1) + nv(b) G(b) = 0. *)

let WCON_FIELD_NONNORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        ~(?t. ring_unit l t /\ algebra_norm (k,l) h t = b)
        ==> weil_gauss (k,l,h,nv,p0,psi,mu) (ring_1 k) +
            Cx(nv b) * weil_gauss (k,l,h,nv,p0,psi,mu) b = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_PSI) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_NV_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP WCON_DATUM_HAAR) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `mk:A measure_space` STRIP_ASSUME_TAC o
    CONJUNCT2 o MATCH_MP WCON_DATUM_HAAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`] WCON_FIELD_KIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:num` (LABEL_TAC "F4") o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(nv:A->real)(ring_1 k) = &1 /\ ~(ring_1 k:A = ring_0 k) /\
    &0 < (nv:A->real) b /\ ~(nv(p0:A) = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `&0 < nv(p0:A)` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`] WCON_FIELD_GAUSS_SHELLS) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `b:A` th) THEN MP_TAC(SPEC `ring_1 k:A` th)) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `J1:int` (LABEL_TAC "gs1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `Jb:int` (LABEL_TAC "gsb")) THEN
  ABBREV_TAC `J:int = abs J1 + abs Jb + abs(n + &1)` THEN
  ABBREV_TAC `m = m0 + 1 + num_of_int(abs(J - n))` THEN
  SUBGOAL_THEN `J1:int <= J /\ Jb <= J /\ n + &1 <= J /\ J - n <= &m`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "J"] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m /\ m0 <= m` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. u IN ring_carrier k /\
          nv(ring_sub k u (ring_1 k)) <= nv p0 pow m
          ==> ?t:B. ring_unit l t /\ algebra_norm (k,l) h t = u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "F4" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `nv(p0:A) pow m` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  (* polar coordinates for psi on the first shell *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `mk:A measure_space`; `b:A`; `m:num`;
                 `nv(p0:A) zpow (--n)`; `nv(p0:A) zpow (--J)`;
                 `psi:A->complex`] WCON_FIELD_POLAR_COORDINATES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_LT] THEN
    MAP_EVERY X_GEN_TAC [`y:A`; `c:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `y:A = ring_add k c (ring_sub k y c)` SUBST1_TAC THENL
     [WCON_RING_TAC [`(y:A) IN ring_carrier k`; `(c:A) IN ring_carrier k`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN `(psi:A->complex)(ring_sub k y c) = Cx(&1)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RID]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
    TRANS_TAC REAL_LE_TRANS `nv(p0:A) pow m * nv(c:A)` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `nv(p0:A) pow m * nv p0 zpow (--J)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
      REWRITE_TAC[GSYM REAL_ZPOW_NUM] THEN
      ASM_SIMP_TAC[GSYM REAL_ZPOW_ADD; REAL_ZPOW_MONO_INV_LE_EQ] THEN
      UNDISCH_TAC `J - n:int <= &m` THEN INT_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pc1"))))] THEN
  (* polar coordinates for 1 on the second shell *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `mk:A measure_space`; `b:A`; `m:num`;
                 `nv(p0:A) zpow (--n + &2)`; `nv(p0:A) zpow (--n)`;
                 `\x:A. Cx(&1)`] WCON_FIELD_POLAR_COORDINATES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ZPOW_LT];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pc2"))))] THEN
  (* the two Gauss integrals *)
  REMOVE_THEN "gs1" (MP_TAC o SPEC `J:int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REMOVE_THEN "gsb" (MP_TAC o SPEC `J:int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the integral over k *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `mk:A measure_space`; `J:int`]
        WCON_FIELD_CHARACTER_SHELLS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `mk:A measure_space`;
                 `nv(p0:A) pow m`] WCON_FIELD_UNITS_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT] THEN
    TRANS_TAC REAL_LET_TRANS `nv(p0:A) pow 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REWRITE_TAC[REAL_POW_1]];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN `~(Cx(&1 - nv(p0:A) pow 2) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_SUB_0] THEN
    MATCH_MP_TAC(REAL_ARITH `x < &1 ==> ~(&1 = x)`) THEN
    REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REMOVE_THEN "pc1" MP_TAC THEN REMOVE_THEN "pc2" MP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> t = `Cx(&1 - nv(p0:A) pow 2)`)) (concl th))))
  THEN
  SPEC_TAC(`Cx(&1 - nv(p0:A) pow 2)`,`cv:complex`) THEN
  GEN_TAC THEN WCON_GEN_INTEGRALS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`] THEN
  REWRITE_TAC[GSYM CX_INJ] THEN
  SPEC_TAC(`Cx(measure_value mk
         {u:A | u IN ring_carrier k /\
                nv(ring_sub k u (ring_1 k)) <= nv p0 pow m})`,
           `uu:complex`) THEN
  SPEC_TAC(`Cx(nv(b:A))`,`bv:complex`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    free_in `cv:complex` (concl th) || free_in `uu:complex` (concl th))))
  THEN CONV_TAC COMPLEX_FIELD);;

(* The field case: G(b) = gamma eta(b) / nv b. *)

let WCON_FIELD_GAUSS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> weil_gauss (k,l,h,nv,p0,psi,mu) b =
            Cx(inv(nv b)) * weil_gamma (k,l,h,nv,p0,psi,mu) *
            weil_eta (k,l,h,nv,p0,psi,mu) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  REWRITE_TAC[weil_gamma; weil_eta] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `ring_1 k:A`; `t:B`]
          WCON_GAUSS_SCALING) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_MUL_LID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `b:A`] WCON_FIELD_NONNORM) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(Cx((nv:A->real) b) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[CX_INV] THEN
    SPEC_TAC(`Cx((nv:A->real) b)`,`bv:complex`) THEN
    SPEC_TAC(`weil_gauss (k:A ring,l:B ring,h,nv,p0,psi,mu) b`,
             `gb:complex`) THEN
    SPEC_TAC(`weil_gauss (k:A ring,l:B ring,h,nv,p0,psi,mu) (ring_1 k)`,
             `g1:complex`) THEN
    CONV_TAC COMPLEX_FIELD]);;

(* eta is multiplicative on k^x (trivial in the split case; index at most    *)
(* 2 in the field case).                                                     *)

let WCON_ETA_MUL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top a b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> weil_eta (k,l,h,nv,p0,psi,mu) (ring_mul k a b) =
            weil_eta (k,l,h,nv,p0,psi,mu) a *
            weil_eta (k,l,h,nv,p0,psi,mu) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP WCON_DATUM_CASES) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `e:B`] WCON_SPLIT_ETA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`unit_group (k:A ring)`;
    `{a:A | ?t:B. ring_unit l t /\ algebra_norm (k,l) h t = a}`]
   WCON_INDEX_TWO_CHARACTER) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC WCON_NORM_SUBGROUP THEN ASM_SMT_TAC[];
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`a:A`; `b:A`]) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; weil_eta] THEN
    ASM_SIMP_TAC[FIELD_UNIT]]);;

(* ------------------------------------------------------------------------- *)
(* G(b) = gamma eta(b) / nv b in both cases (no self-duality needed), and    *)
(* the statements on gamma and eta.                                          *)
(* ------------------------------------------------------------------------- *)

let WCON_GAUSS_ETA_GEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> weil_gauss (k,l,h,nv,p0,psi,mu) b =
            Cx(inv(nv b)) * weil_gamma (k,l,h,nv,p0,psi,mu) *
            weil_eta (k,l,h,nv,p0,psi,mu) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP WCON_DATUM_CASES) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `e:B`] WCON_SPLIT_GAUSS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `weil_eta (k:A ring,l:B ring,h,nv,p0,psi,mu) b = Cx(&1)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC WCON_SPLIT_ETA THEN
      MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`; `e:B`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?i:int. (nv:A->real) b = nv p0 zpow i`
     (X_CHOOSE_TAC `i:int`)
    THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[weil_gamma] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`b:A`; `i:int`] th) THEN
      MP_TAC(SPECL [`ring_1 k:A`; `&0:int`] th)) THEN
    ASM_SIMP_TAC[RING_1; REAL_ZPOW_0; ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[GSYM CX_MUL; COMPLEX_MUL_RID; CX_INJ; INT_ADD_LID] THEN
    REWRITE_TAC[INT_NEG_ADD] THEN
    SUBGOAL_THEN `~(nv(p0:A) = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ZPOW_ADD; REAL_ZPOW_NEG] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC WCON_FIELD_GAUSS THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`] THEN
    ASM_REWRITE_TAC[]]);;

let WEIL_GAUSS_ETA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b.
     weil_datum (k,l,h,nv,p0,psi,mu) n top /\
     weil_selfdual (k,l,h,nv,p0,psi,mu) /\
     b IN ring_carrier k /\ ~(b = ring_0 k)
     ==> weil_gauss (k,l,h,nv,p0,psi,mu) b =
         Cx(inv(nv b)) * weil_gamma (k,l,h,nv,p0,psi,mu) *
         weil_eta (k,l,h,nv,p0,psi,mu) b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WCON_GAUSS_ETA_GEN THEN
  MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`] THEN
  ASM_REWRITE_TAC[]);;

let WEIL_GAMMA_ETA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
     weil_datum (k,l,h,nv,p0,psi,mu) n top /\
     weil_selfdual (k,l,h,nv,p0,psi,mu)
     ==> norm(weil_gamma (k,l,h,nv,p0,psi,mu)) = &1 /\
         weil_gamma (k,l,h,nv,p0,psi,mu) pow 2 =
         weil_eta (k,l,h,nv,p0,psi,mu) (ring_neg k (ring_1 k)) /\
         (!a b. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                b IN ring_carrier k /\ ~(b = ring_0 k)
                ==> weil_eta (k,l,h,nv,p0,psi,mu) (ring_mul k a b) =
                    weil_eta (k,l,h,nv,p0,psi,mu) a *
                    weil_eta (k,l,h,nv,p0,psi,mu) b) /\
         (!t. ring_unit l t
              ==> weil_eta (k,l,h,nv,p0,psi,mu) (algebra_norm (k,l) h t) =
                  Cx(&1)) /\
         (!a. weil_eta (k,l,h,nv,p0,psi,mu) a = Cx(&1) \/
              weil_eta (k,l,h,nv,p0,psi,mu) a = --Cx(&1)) /\
         (?m. !u. u IN ring_carrier k /\
                  nv(ring_sub k u (ring_1 k)) <= nv p0 pow m
                  ==> weil_eta (k,l,h,nv,p0,psi,mu) u = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  SUBGOAL_THEN
   `~(ring_1 k:A = ring_0 k) /\ (nv:A->real)(ring_1 k) = &1 /\
    ring_neg k (ring_1 k):A IN ring_carrier k /\
    nv(ring_neg k (ring_1 k):A) = &1 /\
    ~(ring_neg k (ring_1 k):A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `a /\ (a ==> b) /\ c /\ (b ==> d) /\ (d ==> e)
      ==> a /\ b /\ c /\ d /\ e`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_1];
      SIMP_TAC[RING_NEG; RING_1];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; RING_1];
      REPEAT STRIP_TAC THEN
      UNDISCH_TAC `nv(ring_neg k (ring_1 k):A) = &1` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `n:int`;
                 `top:B topology`; `ring_1 k:A`] WEIL_GAUSS_NORM) THEN
  ASM_REWRITE_TAC[RING_1; GSYM weil_gamma; REAL_INV_1] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a. weil_eta (k:A ring,l:B ring,h,nv,p0,psi,mu) a = Cx(&1) \/
        weil_eta (k,l,h,nv,p0,psi,mu) a = --Cx(&1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[weil_eta] THEN COND_CASES_TAC THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `ring_neg k (ring_1 k):A`]
          WCON_GAUSS_ETA_GEN) THEN
    ASM_REWRITE_TAC[REAL_INV_1; COMPLEX_MUL_LID] THEN DISCH_TAC THEN
    MP_TAC(SPEC `weil_gamma (k:A ring,l:B ring,h,nv,p0,psi,mu)`
      COMPLEX_MUL_CNJ) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o SPEC `ring_neg k (ring_1 k):A`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC WCON_ETA_MUL THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`] THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[weil_eta] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP WCON_DATUM_CASES) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `1` THEN X_GEN_TAC `u:A` THEN
    REWRITE_TAC[REAL_POW_1] THEN STRIP_TAC THEN
    MATCH_MP_TAC WCON_SPLIT_ETA THEN
    MAP_EVERY EXISTS_TAC [`n:int`; `top:B topology`; `e:B`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `nv(ring_sub k (ring_0 k) (ring_1 k):A) <= nv(p0:A)` THEN
    ASM_SIMP_TAC[ring_sub; RING_ADD_LZERO; RING_NEG; RING_1] THEN
    ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC))) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `u:A` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[weil_eta] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The unramified constants (level 0, the dual of O_l is O_l).               *)
(* ------------------------------------------------------------------------- *)

(* G(a) = mu(O_l) for a unit a of O. *)

let WCON_UNRAMIFIED_GAUSS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top a.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        weil_dual (k,l,h,nv,p0,psi,mu)
          (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
        weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        a IN ring_carrier k /\ nv a = &1
        ==> weil_gauss (k,l,h,nv,p0,psi,mu) a =
            Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_PSI) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_POLAR_SCALAR_RIGHT) THEN
  SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `&0:int`;
                 `top:B topology`; `a:A`; `&0:int`; `&0:int`;
                 `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)`]
        WEIL_GAUSS_STABLE_RAW) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_0] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) a) y IN
      weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu)
        (weil_ball (k,l,h,nv,p0,psi,mu) (&0))`
    MP_TAC THENL
     [REWRITE_TAC[weil_dual; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0:int = &0 + &0`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th])
      THENL [INT_ARITH_TAC; ASM_SIMP_TAC[REAL_ZPOW_0]]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`mu:B measure_space`;
                 `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)`;
                 `Cx(&1)`]
    MEASURE_INTEGRAL_INDICATOR_CONST) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_CMUL; COMPLEX_MUL_RID] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC
   `(y:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)` THEN
  REWRITE_TAC[weil_ball; IN_ELIM_THM; INT_MUL_RZERO; REAL_ZPOW_0;
              INT_NEG_0] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; REAL_MUL_LID]);;

(* The inert facts: in the field case an integer of norm in p has trace      *)
(* in p.                                                                     *)

let WCON_UNRAMIFIED_TRACE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top w.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        w IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        nv(algebra_norm (k,l) h w) < &1
        ==> nv(algebra_trace (k,l) h w) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  UNDISCH_TAC
   `(w:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)` THEN
  REWRITE_TAC[weil_ball; IN_ELIM_THM; INT_MUL_RZERO; REAL_ZPOW_0] THEN
  STRIP_TAC THEN
  ABBREV_TAC `c:A = algebra_trace (k:A ring,l:B ring) h w` THEN
  ABBREV_TAC `d:A = algebra_norm (k:A ring,l:B ring) h w` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(nv:A->real) c = &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real) d <= nv p0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`; `d:A`; `&0:int`]
      WCON_VALUE_STEP) THEN
    ASM_REWRITE_TAC[REAL_ZPOW_0; INT_ADD_LID; REAL_ZPOW_1] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN ring_carrier l /\
          nv(algebra_norm (k:A ring,l) h z) <= nv p0 * nv p0
          ==> z IN weil_ball (k,l,h,nv,p0,psi,mu) (&1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `n:int`;
                   `top:B topology`; `z:B`; `&1:int`] WCON_FIELD_BALL) THEN
    ASM_REWRITE_TAC[INT_MUL_RID; REAL_ZPOW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l w w IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&1) /\
    (h:A->B) d IN weil_ball (k,l,h,nv,p0,psi,mu) (&1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) c) w IN
    weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0 + &1)`
  MP_TAC THENL
   [REWRITE_TAC[INT_ADD_LID] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) c) w = ring_add l (ring_mul l w w) (h d)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `w:B` o check
       (fun th -> can (find_term (fun t -> t = `ring_sub (l:B ring)`))
                  (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(h:A->B) c IN ring_carrier l /\ (h:A->B) d IN ring_carrier l`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY SPEC_TAC [`(h:A->B) c`,`hc:B`; `(h:A->B) d`,`hd:B`] THEN
      REPEAT STRIP_TAC THEN
      WCON_RING_TAC
       [`ring_mul l w (ring_sub l hc w):B = hd`;
        `(hc:B) IN ring_carrier l`; `(hd:B) IN ring_carrier l`;
        `(w:B) IN ring_carrier l`];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) c) w IN
    weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0 + &1) <=>
    w IN weil_ball (k,l,h,nv,p0,psi,mu) (&1)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_ZPOW_0];
    ALL_TAC] THEN
  REWRITE_TAC[weil_ball; IN_ELIM_THM] THEN ASM_REWRITE_TAC[REAL_ZPOW_1] THEN
  ASM_REAL_ARITH_TAC);;

(* ... and is in p0 O_l: x / p0 is in the dual of O_l. *)

let WCON_UNRAMIFIED_BALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top x.
        weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
        weil_dual (k,l,h,nv,p0,psi,mu)
          (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
        weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        (!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
             ==> x = ring_0 l) /\
        x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
        nv(algebra_norm (k,l) h x) < &1
        ==> x IN weil_ball (k,l,h,nv,p0,psi,mu) (&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_PSI) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_BALL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_POLAR_SCALAR_RIGHT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_POLAR_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WCON_NV_POS) THEN
  SUBGOAL_THEN
   `!z:B. z IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)
          ==> z IN ring_carrier l /\
              nv(algebra_norm (k,l) h z) <= &1 /\
              nv(algebra_trace (k,l) h z) <= &1`
  (LABEL_TAC "ol") THENL
   [SIMP_TAC[weil_ball; IN_ELIM_THM; INT_MUL_RZERO; REAL_ZPOW_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0) /\
          nv(algebra_norm (k,l) h z) < &1
          ==> nv(algebra_trace (k,l) h z) <= nv p0`
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `&0:int`;
                   `top:B topology`; `z:B`] WCON_UNRAMIFIED_TRACE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`; `p0:A`;
                   `algebra_trace (k:A ring,l:B ring) h z`; `&0:int`]
      WCON_VALUE_STEP) THEN
    ASM_SIMP_TAC[REAL_ZPOW_0; INT_ADD_LID; REAL_ZPOW_1] THEN
    USE_THEN "ol" (MP_TAC o SPEC `z:B`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ol" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_inv k (p0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `z:B = ring_mul l (h(ring_inv k (p0:A))) x` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `x:B = ring_mul l (h(p0:A)) z` SUBST1_TAC THENL
   [EXPAND_TAC "z" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC WCON_SCALAR_CANCEL_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) p0) z IN
    weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&1 + &0)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[INT_ADD_RID]] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) p0) z IN
    weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&1 + &0) <=>
    z IN weil_ball (k,l,h,nv,p0,psi,mu) (&0)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_ZPOW_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  REWRITE_TAC[weil_dual; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  USE_THEN "ol" (MP_TAC o SPEC `y:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `Cx(&1)`)) (concl th))) THEN
  REWRITE_TAC[INT_NEG_0; REAL_ZPOW_0] THEN
  EXPAND_TAC "z" THEN
  SUBGOAL_THEN
   `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) y x IN ring_carrier k /\
    nv(weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) y x) <= nv p0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      SUBST1_TAC(MATCH_MP (MATCH_MP WCON_POLAR_TRACE th)
       (CONJ (ASSUME `(y:B) IN ring_carrier l`)
             (ASSUME `(x:B) IN ring_carrier l`)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `nv:A->real`;
      `ring_mul k (algebra_trace (k:A ring,l:B ring) h y)
                  (algebra_trace (k,l) h x)`;
      `algebra_trace (k:A ring,l:B ring) h (ring_mul l y x)`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
    SUBGOAL_THEN
     `nv(algebra_trace (k:A ring,l:B ring) h x) <= nv p0 /\
      nv(algebra_trace (k:A ring,l:B ring) h (ring_mul l y x)) <= nv p0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "tr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `&0:int = &0 + &0`
         (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
        THENL [INT_ARITH_TAC; ASM_SIMP_TAC[]];
        ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
        MATCH_MP_TAC(REAL_ARITH
         `&0 <= a /\ a <= &1 /\ &0 <= b /\ b < &1 /\ a * b <= &1 * b
          ==> a * b < &1`) THEN
        ASM_SIMP_TAC[REAL_LE_RMUL]];
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a * b <= r /\ c <= r ==> x <= max (a * b) c ==> x <= r`) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID]);;

let WEIL_UNRAMIFIED_CONSTANTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu top.
     weil_datum (k,l,h,nv,p0,psi,mu) (&0) top /\
     weil_selfdual (k,l,h,nv,p0,psi,mu) /\
     weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) =
     weil_ball (k,l,h,nv,p0,psi,mu) (&0)
     ==> weil_gamma (k,l,h,nv,p0,psi,mu) = Cx(&1) /\
         measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (&0)) = &1 /\
         (!a. a IN ring_carrier k /\ nv a = &1
              ==> weil_eta (k,l,h,nv,p0,psi,mu) a = Cx(&1) /\
                  ?t. t IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                      algebra_norm (k,l) h t = a) /\
         ((!x. x IN ring_carrier l /\ algebra_norm (k,l) h x = ring_0 k
               ==> x = ring_0 l)
          ==> weil_eta (k,l,h,nv,p0,psi,mu) p0 = --Cx(&1) /\
              !x. x IN weil_ball (k,l,h,nv,p0,psi,mu) (&0) /\
                  nv(algebra_norm (k,l) h x) < &1
                  ==> x IN weil_ball (k,l,h,nv,p0,psi,mu) (&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_DATUM_BASE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WCON_NT) THEN
  SUBGOAL_THEN
   `measure_value mu (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)) =
    &1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `weil_selfdual (k:A ring,l:B ring,h,nv,p0,psi,mu)` THEN
    ASM_REWRITE_TAC[weil_selfdual] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP WCON_BALL_MEASURE) THEN
    SPEC_TAC(`measure_value mu
               (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0))`,
             `v:real`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ARITH `v * v = &1 <=> (v - &1) * (v + &1) = &0`] THEN
    REWRITE_TAC[REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k /\ nv a = &1
          ==> weil_gauss (k,l:B ring,h,nv,p0,psi,mu) a = Cx(&1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`;
                   `top:B topology`; `a:A`] WCON_UNRAMIFIED_GAUSS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real)(ring_1 k) = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `weil_gamma (k:A ring,l:B ring,h,nv,p0,psi,mu) = Cx(&1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[weil_gamma] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(nv:A->real)(ring_0 k) = &1` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                   `psi:A->complex`; `mu:B measure_space`; `&0:int`;
                   `top:B topology`; `a:A`] WCON_GAUSS_ETA_GEN) THEN
    ASM_SIMP_TAC[REAL_INV_1; COMPLEX_MUL_LID] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(DISJ_CASES_TAC o MATCH_MP WCON_DATUM_CASES) THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                     `psi:A->complex`; `mu:B measure_space`; `&0:int`;
                     `top:B topology`; `e:B`] WEIL_SPLIT_COORDINATES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`a:A`; `ring_1 k:A`; `&0:int`] o
        CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_RID; REAL_ZPOW_0; REAL_LE_REFL] THEN
      STRIP_TAC THEN
      EXISTS_TAC
       `ring_add l (ring_mul l ((h:A->B) a) e)
          (ring_mul l (ring_1 l) (ring_sub l (ring_1 l) e))` THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
      UNDISCH_TAC
       `weil_eta (k:A ring,l:B ring,h,nv,p0,psi,mu) a = Cx(&1)` THEN
      REWRITE_TAC[weil_eta] THEN COND_CASES_TAC THENL
       [DISCH_THEN(K ALL_TAC) THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; REAL_LE_REFL];
        REWRITE_TAC[COMPLEX_RING `~(--Cx(&1) = Cx(&1))`]]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC WCON_UNRAMIFIED_BALL THEN
    EXISTS_TAC `top:B topology` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  REWRITE_TAC[weil_eta] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                 `psi:A->complex`; `mu:B measure_space`; `&0:int`;
                 `top:B topology`] WCON_FIELD_KIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:B` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:B` o check (fun th ->
    can (find_term (fun t -> t = `&1:int`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[weil_ball; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[INT_MUL_RID; REAL_ZPOW_2] THEN
  MATCH_MP_TAC(TAUT `~a ==> a /\ b ==> c`) THEN
  REWRITE_TAC[REAL_NOT_LE] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ]);;

the_interface := weilconst_saved_interface;;
