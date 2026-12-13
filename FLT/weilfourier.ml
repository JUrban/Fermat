(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the Weil     *)
(* representation of a quadratic algebra over a nonarchimedean local         *)
(* field, part 2: integration over the algebra, the Schwartz-Bruhat space    *)
(* S(l), the Fourier transform for the norm form, and the Gauss integral     *)
(* in raw form.                                                              *)
(*                                                                           *)
(* Setting and notation as in FLT/weildatum.ml: D = (k,l,h,nv,p0,psi,        *)
(* mu), weil_datum D n top; N = algebra_norm (k,l) h, B = weil_polar D, the  *)
(* balls weil_ball D j = p0^j O_l, the dual weil_dual D s of a set s for     *)
(* the pairing psi o B, the space S(l) = weil_schwartz D, the operators      *)
(* weil_n, weil_d, weil_w, weil_torus, the Gauss integral weil_gauss D b     *)
(* and the Weil constant weil_gamma D = weil_gauss D 1. A "lattice" is a     *)
(* compact open subgroup of the additive group of l. Every function of S(l)  *)
(* is a finite combination of indicators of cosets of balls and every        *)
(* integral below is a finite sum: no limit and no theorem of Fubini type    *)
(* is used. weil_selfdual D (mu(O_l) mu(dual of O_l) = 1) is assumed only    *)
(* in WEIL_FOURIER_INVERSION and WEIL_GAUSS_NORM.                            *)
(*                                                                           *)
(* The statements:                                                           *)
(*  WEIL_INTEGRAL_COSETS  for i <= j there is a finite transversal of ball i *)
(*     modulo ball j; a function that vanishes off ball i and is periodic    *)
(*     under ball j is integrable with integral mu(ball j) times its sum     *)
(*     over any such transversal.                                            *)
(*  WEIL_SCHWARTZ_BRUHAT  weil_schwartz D f iff schwartz_bruhat top f and f  *)
(*     is 0 off the carrier of l.                                            *)
(*  WEIL_SCHWARTZ_INDICATOR  the indicators of the balls and of the cosets   *)
(*     a + ball j are in S(l).                                               *)
(*  WEIL_SCHWARTZ_SPAN  f in S(l) is the sum over a finite set t of f a      *)
(*     times the indicator of a + ball j.                                    *)
(*  WEIL_INTEGRAL_SUBST  f in S(l) is integrable; x |-> x t for a unit t of  *)
(*     l divides the integral by nv(N t); translations do not change it.     *)
(*  WEIL_CHARACTER_INTEGRAL  the integral over a lattice M of a character    *)
(*     of M is mu(M) if the character is trivial and 0 otherwise.            *)
(*  WEIL_SCHWARTZ_OPERATORS  n(b), d(a), w, L(t) and linear combinations     *)
(*     preserve S(l); w is linear.                                           *)
(*  WEIL_COSET_TRANSFORM  w of the indicator of a + ball j is gamma mu(ball  *)
(*     j) psi(B(x,a)) on the dual of ball j and 0 off it.                    *)
(*  WEIL_FOURIER_INVERSION  w(w f)(x) = gamma^2 f(-x) for x in l (mu         *)
(*     self-dual).                                                           *)
(*  WEIL_GAUSS_STABLE_RAW  for nv b = nv p0 ^ i and 2j + i + n >= 0 the      *)
(*     integral of psi(b N y) over every lattice that contains the dual of   *)
(*     ball j for the pairing psi(b B) is weil_gauss D b.                    *)
(*  WEIL_GAUSS_NORM  |G(b)| = 1 / nv b and G(-b) = cnj G(b) (mu self-dual).  *)
(*  WEIL_GAUSS_OPERATOR_RAW  for f in S(l), b in k^x, x in l: the integral   *)
(*     over y of psi(b N y) (integral of f(z) psi(B(y,z)) dz) psi(B(x,y)) is *)
(*     G(b) times the integral of f(z) psi(-N(x+z)/b) dz.                    *)
(*                                                                           *)
(* Further theorems (prefix WFOU_), among them:                              *)
(*  WFOU_SCHWARTZ_COSETS  the working form of f in S(l): f vanishes off a    *)
(*     ball i and, for every j from some j0 on, is periodic under ball j,    *)
(*     is the combination of the indicators of the cosets of a transversal   *)
(*     t of ball i modulo ball j, and has the integral mu(ball j) * sum.     *)
(*  WFOU_CHARACTER_INTEGRAL  WEIL_CHARACTER_INTEGRAL for a compact subgroup  *)
(*     and any character of it (no ball on which it is trivial is needed).   *)
(*  WFOU_INTEGRAL_COSET_SUM  the integral of a function that is constant on  *)
(*     finitely many disjoint cosets of a set of finite measure and 0 off    *)
(*     them.                                                                 *)
(*  WFOU_SCHWARTZ_N, _D, _W, _TORUS, _LINEAR, _POLAR, WFOU_W_LINEAR,         *)
(*     WFOU_W_VSUM  the clauses of WEIL_SCHWARTZ_OPERATORS one by one, the   *)
(*     product with psi(B(x,.)), and w of a finite combination.              *)
(*  WFOU_TRANSFORM_FORMULA  the integral of f(z) psi(B(y,z)) as a sum over   *)
(*     a transversal, for y in the dual of the ball of periods, and 0 off    *)
(*     that dual (WFOU_TRANSFORM_SUPPORT).                                   *)
(*  WFOU_GAUSS_SUM  the integral of psi(b N) over a subgroup M that contains *)
(*     ball j is mu(ball j) times the sum of psi(b N a) over the a in a      *)
(*     transversal of M modulo ball j that lie in the dual of ball (i + j).  *)
(*  WFOU_GAUSS_NORM_SQ  G(b) cnj G(b) = mu(ball j) mu(dual of ball (i + j)), *)
(*     without self-duality.                                                 *)
(*  WFOU_QUAD_COMPLETE  completing the square: psi(b N(y + u/b))             *)
(*     psi(-N u / b) = psi(b N y) psi(B(u,y)).                               *)
(*  General lemmas (first section; none mentions the datum):                 *)
(*     WFOU_MEASURE_INTEGRAL_TRANSLATE (translation invariance of the        *)
(*     integral for a left invariant measure), _STEP (the integral of a      *)
(*     finite combination of indicators of sets of finite measure),          *)
(*     _COMPLEX_LMUL (scalar multiples, without a hypothesis of              *)
(*     integrability), _TWIST_ZERO (a function that a translation            *)
(*     multiplies by c <> 1 has integral 0), WFOU_TRANSVERSAL (a compact     *)
(*     set has a finite transversal modulo an open additive subgroup),       *)
(*     WFOU_CHARACTER_SUM (the sum of a character over a finite group) and   *)
(*     WFOU_FINITE_GAUSS_SUM (the Gauss sum of a nondegenerate quadratic     *)
(*     character on a finite group has absolute value sqrt(order)); the      *)
(*     last two are not used below: the absolute value of the Gauss          *)
(*     integral is computed with integrals in place of sums.                 *)
(*                                                                           *)
(* Route. (a) A compact set is covered by finitely many cosets of the open   *)
(* subgroup ball j, and a select gives one representative for each coset     *)
(* (WFOU_TRANSVERSAL). A function that is constant on the cosets a + s, a    *)
(* in t, and 0 off them is on the carrier the sum of f a times the           *)
(* indicators, so its integral is a finite sum of measures of cosets         *)
(* (MEASURE_INTEGRAL_VSUM, MEASURE_INTEGRAL_INDICATOR_CONST, LEFT_INVARIANT_ *)
(* MEASURE_TRANSLATE of FLT/measureintegral.ml, haarmeasure.ml). For         *)
(* schwartz_bruhat: the preimages are unions of cosets, the support is       *)
(* closed inside a compact ball; conversely the compact closure of the       *)
(* support lies in a ball (the balls are open and increasing) and local      *)
(* constancy is uniform on a compact ball (a finite subcover by cosets x +   *)
(* ball (j x)). Units: the images of the cosets under multiplication by the  *)
(* inverse unit, by clause W7 of weil_datum. Characters: translate by an     *)
(* element where the character is not 1 (WFOU_MEASURE_INTEGRAL_TWIST_ZERO;   *)
(* a function that is not integrable has integral 0 by definition). (b) w f  *)
(* is periodic under ball (-i - n) if f vanishes off ball i (psi(B(u,y)) =   *)
(* 1 there) and vanishes off the dual of a ball of periods of f              *)
(* (WFOU_TRANSFORM_SUPPORT, by the character argument), which lies in a      *)
(* ball by WEIL_DUAL_BALL. The coset transform: translate by a, then the     *)
(* character integral over ball j. The inversion: by WFOU_W_VSUM for the     *)
(* indicators of cosets, where w w is the character integral over the dual   *)
(* of ball j, with (M^)^ = M and mu(M) mu(M^) = 1. (c) With M1 = ball j and  *)
(* M1b = the dual of ball (i + j) = the dual of M1 for psi(b B)              *)
(* (WFOU_GAUSS_SETUP): psi(b N) is 1 on M1, and on a coset a + M1 its        *)
(* integral is mu(M1) psi(b N a) if a is in M1b and 0 otherwise              *)
(* (WFOU_GAUSS_PIECE). So the integral over every lattice M that contains    *)
(* M1b is the integral over M1b (WFOU_GAUSS_INDEP); the balls -j' for large  *)
(* j' are such M, which identifies the select in weil_gauss. For the         *)
(* absolute value, G cnj G is written with one integral and one sum over a   *)
(* transversal t of M1b modulo M1: G = psi(b N z) * the integral over u in   *)
(* M1b of psi(b N u) psi(b B(z,u)) for z in t (translation by z), and the    *)
(* sum over z in t of psi(b B(z,u)) is mu(M1b) / mu(M1) for u in M1 and 0    *)
(* otherwise (WFOU_GAUSS_ORTHO, again a character integral); no quotient     *)
(* group and no reindexing of a transversal is needed. The Gauss identity:   *)
(* f is periodic under every small ball j, so j can be taken so large that   *)
(* the dual md of ball j contains M1b and the points (x + a) / b for the a   *)
(* of the transversal; the inner integral is then [y in md] mu(ball j) *     *)
(* the sum of f a psi(B(y,a)) (WFOU_TRANSFORM_FORMULA), the square is        *)
(* completed, and each term is a translate of the Gauss integral over md.    *)
(* The right side is a sum over the same transversal (WFOU_QUAD_PERIODIC).   *)
(* No exchange of integrals occurs.                                          *)
(*                                                                           *)
(* Of FLT/weillattice.ml the theorems WEIL_NORM_TRACE,                       *)
(* WEIL_POLAR_BILINEAR, WEIL_BALL_LATTICE, WEIL_DUAL_BALL, WLAT_IN_DUAL,     *)
(* WLAT_BALL_SCALE and WLAT_POLAR_SYM are used.                              *)
(*                                                                           *)
(* Loading: the two needs lines below; the file sets its numeral priorities  *)
(* and restores the interface at its end.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 72 of the 76 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weilfourier_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/weillattice.ml";;
type_invention_error := weilfourier_saved_tie;;

let weilfourier_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* tactics for a theorem th of the form "weil_datum D n top ==> ...": with
   the datum among the assumptions, strip the facts, use the conclusion
   backwards, or hand the instance to a theorem tactic *)

let WFOU_FACTS_TAC th = FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th);;

let WFOU_USE_TAC th = FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP th);;

let WFOU_HAVE_TAC th ttac = FIRST_ASSUM(ttac o MATCH_MP th);;

(* ASM_SIMP_TAC with the side conditions proved to depth 6 instead of 3
   (membership in the carriers of sums of products of norms needs it) *)

let WFOU_SIMP_TAC thl =
  ASM (fun ths -> CONV_TAC(GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 6
                             ths)) thl;;

(* ------------------------------------------------------------------------- *)
(* General lemmas: finite sums; the integral for a measure space             *)
(* (translations, finite combinations of indicators, scalar multiples, the   *)
(* character argument); additive subgroups of a ring and their cosets, a     *)
(* finite transversal of a compact set modulo an open subgroup; sums over a  *)
(* finite group (a character sum, the Gauss sum of a nondegenerate quadratic *)
(* character).                                                               *)
(* ------------------------------------------------------------------------- *)

let WFOU_MUL_INDICATOR = prove
 (`(!z p. z * (if p then Cx(&1) else Cx(&0)) = if p then z else Cx(&0)) /\
   (!z p. (if p then Cx(&1) else Cx(&0)) * z = if p then z else Cx(&0))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_LID; COMPLEX_MUL_RZERO;
              COMPLEX_MUL_LZERO]);;

let WFOU_VSUM_UNIQUE = prove
 (`!(t:A->bool) (p:A->bool) (f:A->complex) a0.
        FINITE t /\ a0 IN t /\ p a0 /\ (!a. a IN t /\ p a ==> a = a0)
        ==> vsum t (\a. if p a then f a else Cx(&0)) = f a0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\a:A. if p a then (f:A->complex) a else Cx(&0)`;
                 `t:A->bool`; `a0:A`] VSUM_SING_GEN) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let WFOU_VSUM_NONE = prove
 (`!(t:A->bool) (p:A->bool) (f:A->complex).
        (!a. a IN t ==> ~p a)
        ==> vsum t (\a. if p a then f a else Cx(&0)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN ASM_SIMP_TAC[]);;

(* translation invariance of the integral for a left invariant measure *)

let WFOU_MEASURE_INTEGRAL_TRANSLATE = prove
 (`!G (m:A measure_space) a (f:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. f(group_mul G a x)) <=>
             measure_integrable m f) /\
            measure_integral m (\x. f(group_mul G a x)) =
            measure_integral m f`,
  REWRITE_TAC[left_invariant_measure] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`group_mul G (a:A)`; `group_carrier G:A->bool`;
                 `m:A measure_space`; `f:A->real^N`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  REWRITE_TAC[o_DEF] THEN MESON_TAC[]);;

(* the integral of a finite combination of indicators *)

let WFOU_MEASURE_INTEGRAL_STEP = prove
 (`!(m:A measure_space) (t:K->bool) (s:K->A->bool) (c:K->real^N).
        FINITE t /\ (!a. a IN t ==> s a IN measure_finite m)
        ==> measure_integrable m
              (\x. vsum t (\a. if x IN s a then c a else vec 0)) /\
            measure_integral m
              (\x. vsum t (\a. if x IN s a then c a else vec 0)) =
            vsum t (\a. measure_value m (s a) % c a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`;
                 `\(a:K) (x:A). if x IN s a then (c:K->real^N) a else vec 0`;
                 `t:K->bool`] MEASURE_INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_INDICATOR_CONST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_INDICATOR_CONST]);;

let WFOU_MEASURE_INTEGRAL_STEP_COMPLEX = prove
 (`!(m:A measure_space) (t:K->bool) (s:K->A->bool) (c:K->complex).
        FINITE t /\ (!a. a IN t ==> s a IN measure_finite m)
        ==> measure_integrable m
              (\x. vsum t (\a. if x IN s a then c a else Cx(&0))) /\
            measure_integral m
              (\x. vsum t (\a. if x IN s a then c a else Cx(&0))) =
            vsum t (\a. Cx(measure_value m (s a)) * c a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM COMPLEX_CMUL] THEN
  MATCH_ACCEPT_TAC WFOU_MEASURE_INTEGRAL_STEP);;

(* scalar multiples, without a hypothesis of integrability *)

let WFOU_MEASURE_INTEGRAL_COMPLEX_LMUL = prove
 (`!(m:A measure_space) (g:A->complex) c.
        measure_integral m (\x. c * g x) = c * measure_integral m g`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  ASM_CASES_TAC `measure_integrable m (g:A->complex)` THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `~measure_integrable m (\x:A. c * (g:A->complex) x)`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `inv c:complex` o
      MATCH_MP MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX];
    ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

(* the integral of a function that a translation multiplies by c <> 1 *)

let WFOU_MEASURE_INTEGRAL_TWIST_ZERO = prove
 (`!G (m:A measure_space) a (g:A->complex) c.
        left_invariant_measure G m /\ a IN group_carrier G /\
        ~(c = Cx(&1)) /\
        (!x. x IN group_carrier G ==> g(group_mul G a x) = c * g x)
        ==> measure_integral m g = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral m (\x:A. (g:A->complex)(group_mul G a x)) =
    measure_integral m (\x:A. c * g x)`
  MP_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:A->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                           ==> measure_integral m f = measure_integral m g`)
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `g:A->complex`]
    WFOU_MEASURE_INTEGRAL_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[WFOU_MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  UNDISCH_TAC `~(c = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD);;

let WFOU_SUBGROUP = prove
 (`!(l:B ring) s.
        s subgroup_of ring_additive_group l
        ==> (!x. x IN s ==> x IN ring_carrier l) /\
            ring_0 l IN s /\
            (!x. x IN s ==> ring_neg l x IN s) /\
            (!x y. x IN s /\ y IN s ==> ring_add l x y IN s) /\
            (!x y. x IN s /\ y IN s ==> ring_sub l x y IN s) /\
            (!x y. x IN ring_carrier l /\ y IN s
                   ==> (ring_add l x y IN s <=> x IN s)) /\
            (!x y. x IN s /\ y IN ring_carrier l
                   ==> (ring_add l x y IN s <=> y IN s)) /\
            (!x y. x IN ring_carrier l /\ y IN s
                   ==> (ring_sub l x y IN s <=> x IN s))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[subgroup_of; RING_ADDITIVE_GROUP; SUBSET]) THEN
  ASM_SIMP_TAC[ring_sub] THEN
  MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `s:B->bool`]
    IN_SUBGROUP_MUL_CANCEL) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  ASM_MESON_TAC[RING_NEG]);;

let WFOU_COSET = prove
 (`!(l:B ring) s a.
        s SUBSET ring_carrier l /\ a IN ring_carrier l
        ==> {x | x IN ring_carrier l /\ ring_sub l x a IN s} =
            left_coset (ring_additive_group l) a s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN
  ASM_SIMP_TAC[IN_RING_COSET_SUB] THEN
  ASM_MESON_TAC[RING_COSET; SUBSET]);;

(* a compact set has a finite transversal modulo an open subgroup *)

let WFOU_TRANSVERSAL = prove
 (`!(l:B ring) top s m.
        topological_group (ring_additive_group l) top /\
        m subgroup_of ring_additive_group l /\ open_in top m /\
        compact_in top s
        ==> ?t. FINITE t /\ t SUBSET s /\
                !x. x IN s ==> ?!a. a IN t /\ ring_sub l x a IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WFOU_SUBGROUP) THEN
  SUBGOAL_THEN `topspace top = ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> x IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN ring_carrier (l:B ring) ==> ring_sub l x x IN m) /\
    (!x y:B. x IN ring_carrier l /\ y IN ring_carrier l /\
             ring_sub l x y IN m
             ==> ring_sub l y x IN m) /\
    (!x y z:B. x IN ring_carrier l /\ y IN ring_carrier l /\
               z IN ring_carrier l /\
               ring_sub l x y IN m /\ ring_sub l y z IN m
               ==> ring_sub l x z IN m)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_REFL];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_sub (l:B ring) y x:B = ring_neg l (ring_sub l x y)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE
         `ring_neg (l:B ring) (ring_sub l x y) = ring_sub l y x:B`];
        ASM_SIMP_TAC[]];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_sub (l:B ring) x z:B = ring_add l (ring_sub l x y) (ring_sub l y
           z)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE
         `ring_add (l:B ring) (ring_sub l x y) (ring_sub l y z) = ring_sub l x
             z:B`];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `IMAGE (\a:B. {x | x IN ring_carrier (l:B ring) /\ ring_sub l x a IN m}) s`
       o
   CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `m:B->bool`; `a:B`] WFOU_COSET) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[SUBSET]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `top:B topology`;
                     `a:B`; `m:B->bool`]
        OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
      ASM_SIMP_TAC[RING_ADDITIVE_GROUP];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXISTS_TAC `x:B` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(B->bool)->bool` MP_TAC) THEN
  REWRITE_TAC[CONJ_ASSOC; FINITE_SUBSET_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t0:B->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  SUBGOAL_THEN `!x:B. x IN t0 ==> x IN s /\ x IN ring_carrier (l:B ring)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `r = \b:B. @a. a IN t0 /\ ring_sub (l:B ring) b a IN (m:B->bool)` THEN
  SUBGOAL_THEN
   `!b:B. b IN s
          ==> (r:B->B) b IN t0 /\ r b IN s /\ r b IN ring_carrier (l:B ring) /\
              ring_sub l b (r b) IN m`
  (LABEL_TAC "r") THENL
   [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r:B->B) b IN t0 /\ ring_sub (l:B ring) b (r b) IN m`
     (fun th -> ASM_SMT_TAC[th]) THEN
    EXPAND_TAC "r" THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b c:B. b IN s /\ c IN s /\ ring_sub (l:B ring) b c IN m ==> (r:B->B) b = r
       c`
  (LABEL_TAC "rr") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "r" THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:B` THEN
    ASM_CASES_TAC `(a:B) IN t0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(a:B) IN ring_carrier (l:B ring) /\ b IN ring_carrier l /\
      c IN ring_carrier l /\ ring_sub l c b IN m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (r:B->B) t0` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; IN_IMAGE] THEN CONJ_TAC THENL
   [REMOVE_THEN "cov" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(b0:B) IN s /\ b0 IN ring_carrier (l:B ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "r" (MP_TAC o SPEC `b0:B`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN EXISTS_TAC `(r:B->B) b0` THEN
    CONJ_TAC THENL [EXISTS_TAC `b0:B` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`a:B`; `a':B`] THEN
    DISCH_THEN(fun th ->
      let th1,th2 = CONJ_PAIR th in
      ASSUME_TAC(CONJUNCT2 th1) THEN ASSUME_TAC(CONJUNCT2 th2) THEN
      X_CHOOSE_THEN `b1:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)
        (CONJUNCT1 th1) THEN
      X_CHOOSE_THEN `b2:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)
        (CONJUNCT1 th2)) THEN
    SUBGOAL_THEN
     `(b1:B) IN s /\ b1 IN ring_carrier (l:B ring) /\
      (b2:B) IN s /\ b2 IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "r" (fun th ->
      MP_TAC(SPEC `b1:B` th) THEN MP_TAC(SPEC `b2:B` th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    USE_THEN "rr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub (l:B ring) (b1:B) x IN m /\ ring_sub l x (b2:B) IN m`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The datum: membership in balls, the measure and the topology, the field   *)
(* and its absolute value, the character psi, units; integrals of functions  *)
(* that are constant on cosets, characters of compact subgroups,             *)
(* translations (no statement of weillattice.ml is used here).               *)
(* ------------------------------------------------------------------------- *)

let WFOU_IN_BALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu j x.
        x IN weil_ball (k,l,h,nv,p0,psi,mu) j <=>
        x IN ring_carrier l /\ nv(algebra_norm (k,l) h x) <= nv p0 zpow (&2 *
            j) /\
        nv(algebra_trace (k,l) h x) <= nv p0 zpow j`,
  REWRITE_TAC[weil_ball; IN_ELIM_THM]);;

let WFOU_HAAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> haar_measure (ring_additive_group l) top mu /\
            topological_group (ring_additive_group l) top /\
            left_invariant_measure (ring_additive_group l) mu /\
            topspace top = ring_carrier l /\
            measure_carrier mu = ring_carrier l /\
            (!s. compact_in top s ==> s IN measure_finite mu) /\
            (!j. compact_in top (weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
            (!j. open_in top (weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
            (!u. open_in top u /\ ring_0 l IN u ==> ?j. weil_ball
                (k,l,h,nv,p0,psi,mu) j SUBSET u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_ADDITIVE_GROUP]) THEN
  ASM_REWRITE_TAC[]);;

let WFOU_BALL_BASE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !u. open_in top u /\ ring_0 l IN u ==> ?j. weil_ball
            (k,l,h,nv,p0,psi,mu) j SUBSET u`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN WFOU_FACTS_TAC WFOU_HAAR THEN
  FIRST_ASSUM MATCH_ACCEPT_TAC);;

let WFOU_FIELD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> field k /\ absolute_value k nv /\
            nonarchimedean_absolute_value k nv /\
            p0 IN ring_carrier k /\ ~(p0 = ring_0 k) /\
            &0 < nv p0 /\ nv p0 < &1 /\ nv p0 <= &1 /\ ~(nv p0 = &0) /\
            ring_homomorphism (k,l) h /\
            (!a. a IN ring_carrier k ==> h a IN ring_carrier l) /\
            (!x. x IN ring_carrier k ==> &0 <= nv x) /\
            (!j:int. &0 < nv p0 zpow j) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k) ==> ?j:int. nv x = nv
                p0 zpow j) /\
            (!x. x IN ring_carrier k ==> ?j:int. nv x <= nv p0 zpow j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `absolute_value k (nv:A->real)` ASSUME_TAC THENL
   [ASM_SMT_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_IMP_NZ; REAL_ZPOW_LT] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&0 < (nv:A->real) p0` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL];
    UNDISCH_TAC `ring_homomorphism (k:A ring,l:B ring) h` THEN
    REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `x:A = ring_0 (k:A ring)` THENL
     [EXISTS_TAC `&0:int` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_ZPOW_0; REAL_POS];
      ASM_SMT_TAC[REAL_LE_REFL]]]);;

let WFOU_PSI = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> psi(ring_0 k) = Cx(&1) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> psi(ring_add k x y) = psi x * psi y) /\
            (!x. x IN ring_carrier k ==> norm(psi x) = &1) /\
            (!x. x IN ring_carrier k ==> psi(ring_neg k x) = cnj(psi x)) /\
            (!x. x IN ring_carrier k ==> cnj(psi x) * psi x = Cx(&1)) /\
            (!x e. x IN ring_carrier k /\ nv x <= nv p0 zpow e /\ --n <= e
                   ==> psi x = Cx(&1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WFOU_FIELD) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weil_datum]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x e. x IN ring_carrier (k:A ring) /\ (nv:A->real) x <= nv p0 zpow e /\ --n
       <= e
          ==> (psi:A->complex) x = Cx(&1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `!x. x IN ring_carrier (k:A ring) /\ (nv:A->real) x <= inv(nv p0) zpow n
          ==> (psi:A->complex) x = Cx(&1)` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(nv:A->real) p0 zpow e` THEN
    ASM_REWRITE_TAC[REAL_ZPOW_INV; GSYM REAL_ZPOW_NEG] THEN
    MATCH_MP_TAC REAL_ZPOW_MONO_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(psi:A->complex)(ring_0 (k:A ring)) = Cx(&1)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `--n:int` THEN
    ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0; INT_LE_REFL; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (k:A ring)
        ==> cnj((psi:A->complex) x) * psi x = Cx(&1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_CNJ] THEN
    REWRITE_TAC[COMPLEX_POW_ONE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(psi:A->complex) x * psi(ring_neg (k:A ring) x) = Cx(&1) /\
    cnj(psi x) * psi x = Cx(&1)`
  MP_TAC THENL
   [ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(psi:A->complex) x * psi(ring_neg (k:A ring) x) = psi(ring_add k x
         (ring_neg k x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_NEG]; ASM_SIMP_TAC[RING_ADD_RNEG]];
    CONV_TAC COMPLEX_FIELD]);;

let WFOU_PSI_SMALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b z i e.
                b IN ring_carrier k /\ z IN ring_carrier k /\
                nv b <= nv p0 zpow i /\ nv z <= nv p0 zpow e /\ --n <= i + e
                ==> psi(ring_mul k b z) = Cx(&1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WFOU_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WFOU_PSI) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `i + e:int` THEN
  ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; REAL_ZPOW_ADD] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[]);;

let WFOU_HINV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b. b IN ring_carrier k /\ ~(b = ring_0 k)
                ==> ring_inv k b IN ring_carrier k /\ ~(ring_inv k b = ring_0
                    k) /\
                    ring_mul k b (ring_inv k b) = ring_1 k /\
                    ring_mul k (ring_inv k b) b = ring_1 k /\
                    h b IN ring_carrier l /\ h(ring_inv k b) IN ring_carrier l
                        /\
                    ring_mul l (h b) (h(ring_inv k b)) = ring_1 l /\
                    ring_mul l (h(ring_inv k b)) (h b) = ring_1 l /\
                    (!i. nv b = nv p0 zpow i
                         ==> nv(ring_inv k b) = nv p0 zpow (--i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_FIELD THEN
  SUBGOAL_THEN
   `ring_inv k (b:A) IN ring_carrier (k:A ring) /\
    ring_mul k b (ring_inv k b) = ring_1 k /\
    ring_mul k (ring_inv k b) b = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [WFOU_SIMP_TAC[RING_INV; FIELD_MUL_LINV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real)(ring_1 (k:A ring)) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_SMT_TAC[field]; ALL_TAC] THEN
  SUBGOAL_THEN `(nv:A->real) b * nv(ring_inv (k:A ring) b) = &1` ASSUME_TAC
      THENL
   [SUBGOAL_THEN
     `(nv:A->real) b * nv(ring_inv (k:A ring) b) = nv(ring_mul k b (ring_inv k
         b))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  WFOU_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `(nv:A->real) b * nv(ring_inv (k:A ring) b) = &1` THEN
    WFOU_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `ring_mul (l:B ring) ((h:A->B) b) (h(ring_inv (k:A ring) b)) =
      h(ring_mul k b (ring_inv k b))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
      ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
    SUBGOAL_THEN
     `ring_mul (l:B ring) ((h:A->B)(ring_inv (k:A ring) b)) (h b) =
      h(ring_mul k (ring_inv k b) b)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
      ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
    X_GEN_TAC `i:int` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ZPOW_NEG] THEN
    MATCH_MP_TAC(REAL_FIELD `x * y = &1 ==> y = inv x`) THEN
    ASM_SMT_TAC[]]);;

let WFOU_COSET_MEASURE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !s a. s SUBSET ring_carrier l /\ s IN measure_finite mu /\ a IN
            ring_carrier l
                  ==> {x | x IN ring_carrier l /\ ring_sub l x a IN s} IN
                      measure_finite mu /\
                      measure_value mu
                        {x | x IN ring_carrier l /\ ring_sub l x a IN s} =
                      measure_value mu s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WFOU_HAAR) THEN
  ASM_SIMP_TAC[WFOU_COSET] THEN
  MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `mu:B measure_space`;
                 `a:B`; `s:B->bool`] LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN SIMP_TAC[]);;

let WFOU_UNIT_SCALE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !t s. ring_unit l t /\ s IN measure_finite mu
                  ==> IMAGE (ring_mul l t) s IN measure_finite mu /\
                      measure_value mu (IMAGE (ring_mul l t) s) =
                      nv(algebra_norm (k,l) h t) * measure_value mu s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM MATCH_ACCEPT_TAC);;

(* translations and units *)

let WFOU_INTEGRAL_TRANSLATE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex) z.
                z IN ring_carrier l
                ==> (measure_integrable mu (\x. f(ring_add l z x)) <=>
                     measure_integrable mu f) /\
                    measure_integral mu (\x. f(ring_add l z x)) =
                    measure_integral mu f /\
                    (measure_integrable mu (\x. f(ring_add l x z)) <=>
                     measure_integrable mu f) /\
                    measure_integral mu (\x. f(ring_add l x z)) =
                    measure_integral mu f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN
  MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `mu:B measure_space`;
                 `z:B`; `f:B->complex`] WFOU_MEASURE_INTEGRAL_TRANSLATE) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`mu:B measure_space`;
                 `\x:B. (f:B->complex)(ring_add (l:B ring) x z)`;
                 `\x:B. (f:B->complex)(ring_add (l:B ring) z x)`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_ADD_SYM THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* the integral of a character over a compact subgroup *)

let WFOU_CHARACTER_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !M (c:B->complex).
                compact_in top M /\ M subgroup_of ring_additive_group l /\
                (!x y. x IN M /\ y IN M ==> c(ring_add l x y) = c x * c y)
                ==> measure_integral mu
                      (\x. if x IN M then c x else Cx(&0)) =
                    if !x. x IN M ==> c x = Cx(&1)
                    then Cx(measure_value mu M) else Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WFOU_SUBGROUP) THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `(\x:B. if x IN M then (c:B->complex) x else Cx(&0)) =
      (\x. if x IN M then Cx(&1) else vec 0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[MEASURE_INTEGRAL_INDICATOR_CONST; COMPLEX_CMUL;
                   COMPLEX_MUL_RID]];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC WFOU_MEASURE_INTEGRAL_TWIST_ZERO THEN
    MAP_EVERY EXISTS_TAC
     [`ring_additive_group (l:B ring)`; `x0:B`; `(c:B->complex) x0`] THEN
    ASM_SIMP_TAC[RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:B) IN M` THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

let WFOU_INTEGRAL_COSET_SUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !s t (f:B->complex).
                s SUBSET ring_carrier l /\ s IN measure_finite mu /\
                FINITE t /\ t SUBSET ring_carrier l /\
                (!a b x. a IN t /\ b IN t /\ x IN ring_carrier l /\
                         ring_sub l x a IN s /\ ring_sub l x b IN s
                         ==> a = b) /\
                (!a x. a IN t /\ x IN ring_carrier l /\ ring_sub l x a IN s
                       ==> f x = f a) /\
                (!x. x IN ring_carrier l /\ (!a. a IN t ==> ~(ring_sub l x a IN
                    s))
                     ==> f x = Cx(&0))
                ==> measure_integrable mu f /\
                    measure_integral mu f =
                    Cx(measure_value mu s) * vsum t f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INTRO_TAC "!s t f; ssub sfin fin tsub uniq const zero" THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier mu
        ==> (f:B->complex) x =
            vsum t (\a. if x IN {x | x IN ring_carrier (l:B ring) /\ ring_sub l
                x a IN s}
                        then f a else Cx(&0))`
  (LABEL_TAC "pt") THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `?a:B. a IN t /\ ring_sub (l:B ring) x a IN s` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC) THEN
      TRANS_TAC EQ_TRANS `(f:B->complex) a0` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`t:B->bool`; `\a:B. ring_sub (l:B ring) x a IN
          (s:B->bool)`;
                     `f:B->complex`; `a0:B`] WFOU_VSUM_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
      MP_TAC(ISPECL [`t:B->bool`; `\a:B. ring_sub (l:B ring) x a IN
          (s:B->bool)`;
                     `f:B->complex`] WFOU_VSUM_NONE) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "uniq" (K ALL_TAC) THEN REMOVE_THEN "const" (K ALL_TAC) THEN
  REMOVE_THEN "zero" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!a. a IN t
        ==> {x | x IN ring_carrier (l:B ring) /\ ring_sub l x a IN s} IN
            measure_finite mu /\
            measure_value mu {x | x IN ring_carrier (l:B ring) /\ ring_sub l x
                a IN s} =
            measure_value mu s`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN WFOU_USE_TAC WFOU_COSET_MEASURE THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mu:B measure_space`; `t:B->bool`;
                 `\a:B. {x:B | x IN ring_carrier (l:B ring) /\ ring_sub l x a
                     IN s}`;
                 `f:B->complex`] WFOU_MEASURE_INTEGRAL_STEP_COMPLEX) THEN
  ASM_SIMP_TAC[] THEN
  REMOVE_THEN "pt" (fun th ->
    REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_ON th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statements of weillattice.ml in working form: norm, balls, the polar  *)
(* form.                                                                     *)
(* ------------------------------------------------------------------------- *)

(* the clauses of WEIL_NORM_TRACE that are used as rewrite rules *)

let WFOU_NT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!x. x IN ring_carrier l ==> algebra_norm (k,l) h x IN ring_carrier
            k) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> algebra_norm (k,l) h (ring_mul l x y) =
                       ring_mul k (algebra_norm (k,l) h x) (algebra_norm (k,l)
                           h y)) /\
            (!a x. a IN ring_carrier k /\ x IN ring_carrier l
                   ==> algebra_norm (k,l) h (ring_mul l (h a) x) =
                       ring_mul k (ring_mul k a a) (algebra_norm (k,l) h x)) /\
            (!a. a IN ring_carrier k ==> algebra_norm (k,l) h (h a) = ring_mul
                k a a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP WEIL_NORM_TRACE) THEN
  ASM_SIMP_TAC[]);;

let WFOU_BALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!j. weil_ball (k,l,h,nv,p0,psi,mu) j subgroup_of
            ring_additive_group l) /\
            (!j x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j ==> x IN ring_carrier
                l) /\
            (!j. ring_0 l IN weil_ball (k,l,h,nv,p0,psi,mu) j) /\
            (!j x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j ==> ring_neg l x IN
                weil_ball (k,l,h,nv,p0,psi,mu) j) /\
            (!j x y. x IN weil_ball (k,l,h,nv,p0,psi,mu) j /\ y IN weil_ball
                (k,l,h,nv,p0,psi,mu) j
                     ==> ring_add l x y IN weil_ball (k,l,h,nv,p0,psi,mu) j) /\
            (!j x y. x IN weil_ball (k,l,h,nv,p0,psi,mu) j /\ y IN weil_ball
                (k,l,h,nv,p0,psi,mu) j
                     ==> ring_sub l x y IN weil_ball (k,l,h,nv,p0,psi,mu) j) /\
            (!j x y. x IN ring_carrier l /\ y IN weil_ball (k,l,h,nv,p0,psi,mu)
                j
                     ==> (ring_add l x y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                         <=> x IN weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
            (!j x y. x IN ring_carrier l /\ y IN weil_ball (k,l,h,nv,p0,psi,mu)
                j
                     ==> (ring_sub l x y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                         <=> x IN weil_ball (k,l,h,nv,p0,psi,mu) j)) /\
            (!i j x. i <= j /\ x IN weil_ball (k,l,h,nv,p0,psi,mu) j ==> x IN
                weil_ball (k,l,h,nv,p0,psi,mu) i) /\
            (!x. x IN ring_carrier l ==> ?j. x IN weil_ball
                (k,l,h,nv,p0,psi,mu) j) /\
            (!j x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j ==> nv(algebra_norm
                (k,l) h x) <= nv p0 zpow (&2 * j)) /\
            (!i j x y. x IN weil_ball (k,l,h,nv,p0,psi,mu) i /\ y IN weil_ball
                (k,l,h,nv,p0,psi,mu) j
                       ==> ring_mul l x y IN weil_ball (k,l,h,nv,p0,psi,mu) (i
                           + j)) /\
            (!i j x y. x IN weil_ball (k,l,h,nv,p0,psi,mu) i /\ y IN weil_ball
                (k,l,h,nv,p0,psi,mu) j
                       ==> nv(weil_polar (k,l,h,nv,p0,psi,mu) x y) <= nv p0
                           zpow (i + j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP WEIL_BALL_LATTICE th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 5 ths]) THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(GEN `j:int` (MATCH_MP WFOU_SUBGROUP (SPEC `j:int` th)))) THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SUBSET];
    SIMP_TAC[WFOU_IN_BALL];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let WFOU_BALL_SCALE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !j. measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j) =
                nv p0 zpow (&2 * j) * measure_value mu (weil_ball
                    (k,l,h,nv,p0,psi,mu) (&0))`,
  SMT_TAC[WEIL_BALL_LATTICE]);;

let WFOU_BALL_MEASURE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!j. weil_ball (k,l,h,nv,p0,psi,mu) j IN measure_finite mu) /\
            (!j. &0 < measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  WFOU_FACTS_TAC WFOU_FIELD THEN
  CONJ_TAC THENL [ASM_SMT_TAC[WEIL_BALL_LATTICE]; ALL_TAC] THEN
  X_GEN_TAC `j:int` THEN
  WFOU_HAVE_TAC WFOU_BALL_SCALE (fun th -> SUBST1_TAC(SPEC `j:int` th)) THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[WEIL_BALL_LATTICE]);;

let WFOU_POLAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> (!x y. x IN ring_carrier l /\ y IN ring_carrier l ==> weil_polar
            (k,l,h,nv,p0,psi,mu) x y IN ring_carrier k) /\
            (!x y z. x IN ring_carrier l /\ y IN ring_carrier l /\ z IN
                ring_carrier l
                     ==> weil_polar (k,l,h,nv,p0,psi,mu) (ring_add l x y) z =
                         ring_add k (weil_polar (k,l,h,nv,p0,psi,mu) x z)
                             (weil_polar (k,l,h,nv,p0,psi,mu) y z)) /\
            (!x y z. x IN ring_carrier l /\ y IN ring_carrier l /\ z IN
                ring_carrier l
                     ==> weil_polar (k,l,h,nv,p0,psi,mu) x (ring_add l y z) =
                         ring_add k (weil_polar (k,l,h,nv,p0,psi,mu) x y)
                             (weil_polar (k,l,h,nv,p0,psi,mu) x z)) /\
            (!a x y. a IN ring_carrier k /\ x IN ring_carrier l /\ y IN
                ring_carrier l
                     ==> weil_polar (k,l,h,nv,p0,psi,mu) (ring_mul l (h a) x) y
                         =
                         ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) x y)) /\
            (!a x y. a IN ring_carrier k /\ x IN ring_carrier l /\ y IN
                ring_carrier l
                     ==> weil_polar (k,l,h,nv,p0,psi,mu) x (ring_mul l (h a) y)
                         =
                         ring_mul k a (weil_polar (k,l,h,nv,p0,psi,mu) x y)) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> algebra_norm (k,l) h (ring_add l x y) =
                       ring_add k (ring_add k (algebra_norm (k,l) h x)
                           (algebra_norm (k,l) h y)) (weil_polar
                           (k,l,h,nv,p0,psi,mu) x y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WFOU_FIELD) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) x (ring_add l y z) =
         weil_polar (k,l,h,nv,p0,psi,mu) (ring_add l y z) x /\
      weil_polar (k,l,h,nv,p0,psi,mu) x y = weil_polar (k,l,h,nv,p0,psi,mu) y x
          /\ weil_polar (k,l,h,nv,p0,psi,mu) x z = weil_polar
          (k,l,h,nv,p0,psi,mu) z x`
     (fun th -> REWRITE_TAC[th])
    THENL [ASM_SMT_TAC[RING_ADD]; ASM_SMT_TAC[]];
    ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) x (ring_mul l (h a) y) =
         weil_polar (k,l,h,nv,p0,psi,mu) (ring_mul l (h a) y) x /\
      weil_polar (k,l,h,nv,p0,psi,mu) x y = weil_polar (k,l,h,nv,p0,psi,mu) y
          x`
     (fun th -> REWRITE_TAC[th])
    THENL [ASM_SMT_TAC[RING_MUL]; ASM_SMT_TAC[]];
    ASM_SMT_TAC[]]);;

let WFOU_UNIT_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !t. ring_unit l t
                ==> t IN ring_carrier l /\ ring_inv l t IN ring_carrier l /\
                    ring_unit l (ring_inv l t) /\
                    ring_mul l t (ring_inv l t) = ring_1 l /\
                    ring_mul l (ring_inv l t) t = ring_1 l /\
                    algebra_norm (k,l) h t IN ring_carrier k /\ algebra_norm
                        (k,l) h (ring_inv l t) IN ring_carrier k /\
                    ring_mul k (algebra_norm (k,l) h t) (algebra_norm (k,l) h
                        (ring_inv l t)) = ring_1 k /\
                    nv(algebra_norm (k,l) h (ring_inv l t)) =
                        inv(nv(algebra_norm (k,l) h t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  WFOU_FACTS_TAC WFOU_FIELD THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  SUBGOAL_THEN
   `(t:B) IN ring_carrier (l:B ring) /\ ring_inv l t IN ring_carrier (l:B ring)
       /\
    ring_unit l (ring_inv l t) /\
    ring_mul l t (ring_inv l t) = ring_1 l /\
    ring_mul l (ring_inv l t) t = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV; RING_MUL_LINV] THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul k (algebra_norm (k:A ring,l:B ring) h t) (algebra_norm (k,l) h
       (ring_inv l t)) = ring_1 k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul k (algebra_norm (k:A ring,l:B ring) h t) (algebra_norm (k,l) h
         (ring_inv l t)) =
      algebra_norm (k,l) h (ring_mul l t (ring_inv l t))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_1 (l:B ring):B = h(ring_1 (k:A ring):A)` SUBST1_TAC
        THENL
     [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_FIELD `x * y = &1 ==> y = inv x`) THEN
  SUBGOAL_THEN
   `(nv:A->real)(algebra_norm (k:A ring,l:B ring) h t) * nv(algebra_norm (k,l)
       h (ring_inv l t)) =
    nv(ring_mul k (algebra_norm (k,l) h t) (algebra_norm (k,l) h (ring_inv l
        t)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN
    ASM_SMT_TAC[field]]);;

(* ------------------------------------------------------------------------- *)
(* Cosets of balls and the space S(l): transversals, integrals as finite     *)
(* sums, indicators, the span, schwartz_bruhat, substitutions.               *)
(* ------------------------------------------------------------------------- *)

let WFOU_SCHWARTZ_INTRO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex) i j.
                (!x. ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) i) ==> f x = Cx(&0))
                    /\
                (!x y. x IN weil_ball (k,l,h,nv,p0,psi,mu) i /\ y IN weil_ball
                    (k,l,h,nv,p0,psi,mu) j
                       ==> f(ring_add l x y) = f x)
                ==> weil_schwartz (k,l,h,nv,p0,psi,mu) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_BALL THEN
  REWRITE_TAC[weil_schwartz] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`--i:int`; `abs i + abs j:int`] THEN
  REWRITE_TAC[INT_NEG_NEG] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i /\ y IN
      weil_ball (k,l,h,nv,p0,psi,mu) j` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_ARITH
     `i:int <= abs i + abs j /\ j <= abs i + abs j`];
    ALL_TAC] THEN
  ASM_CASES_TAC `x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i` THENL
      [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add l x y IN weil_ball (k:A ring,l:B
      ring,h,nv,p0,psi,mu) i)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ASM_SIMP_TAC[]]);;

let WFOU_SCHWARTZ_ELIM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex).
                weil_schwartz (k,l,h,nv,p0,psi,mu) f
                ==> ?i j0. (!x. ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) i) ==> f
                    x = Cx(&0)) /\
                           (!j. j0 <= j
                                ==> i <= j /\
                                    !x y. x IN ring_carrier l /\ y IN weil_ball
                                        (k,l,h,nv,p0,psi,mu) j
                                          ==> f(ring_add l x y) = f x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[weil_schwartz] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "per")))) THEN
  WFOU_FACTS_TAC WFOU_BALL THEN
  MAP_EVERY EXISTS_TAC [`--i:int`; `abs i + abs j:int`] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `j':int` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  REMOVE_THEN "per" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `j:int <= j'` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ASM_SMT_TAC[]]);;

let WFOU_COSETS_TRANSVERSAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !s j. compact_in top s
                  ==> ?t. FINITE t /\ t SUBSET s /\
                          !x. x IN s
                              ==> ?!a. a IN t /\ ring_sub l x a IN weil_ball
                                  (k,l,h,nv,p0,psi,mu) j`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_BALL THEN
  MATCH_MP_TAC WFOU_TRANSVERSAL THEN EXISTS_TAC `top:B topology` THEN
  ASM_REWRITE_TAC[]);;

let WFOU_INTEGRAL_COSETS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !i j (f:B->complex) t.
                i <= j /\
                (!x. ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) i) ==> f x = Cx(&0))
                    /\
                (!x y. x IN ring_carrier l /\ y IN weil_ball
                    (k,l,h,nv,p0,psi,mu) j
                       ==> f(ring_add l x y) = f x) /\
                FINITE t /\ t SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i /\
                (!x. x IN weil_ball (k,l,h,nv,p0,psi,mu) i
                     ==> ?!a. a IN t /\ ring_sub l x a IN weil_ball
                         (k,l,h,nv,p0,psi,mu) j)
                ==> measure_integrable mu f /\
                    measure_integral mu f =
                    Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j)) *
                        vsum t f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_BALL_MEASURE THEN
  WFOU_USE_TAC WFOU_INTEGRAL_COSET_SUM THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!a:B. a IN t ==> a IN weil_ball (k:A ring,l:B
      ring,h,nv,p0,psi,mu) i /\ a IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x:B. a IN t /\ x IN ring_carrier (l:B ring) /\ ring_sub l x a IN
       weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j
            ==> x IN weil_ball (k,l,h,nv,p0,psi,mu) i /\ ring_add l a (ring_sub
                l x a) = x`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_RULE `ring_add (l:B ring) a (ring_sub l x a) = x:B`];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SUBSET];
    ASM_SMT_TAC[SUBSET];
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`a:B`; `x:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:B`; `x:B`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM(CONJUNCT2 th)]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_neg o lhand o snd o dest_forall o
      concl)) THEN
    ASM_SMT_TAC[]]);;

let WEIL_INTEGRAL_COSETS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top i j.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\ i <= j
   ==> (?t. FINITE t /\ t SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i /\
            !x. x IN weil_ball (k,l,h,nv,p0,psi,mu) i ==> ?!a. a IN t /\
                ring_sub l x a IN weil_ball (k,l,h,nv,p0,psi,mu) j) /\
       (!(f:B->complex) t.
            (!x. ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) i) ==> f x = Cx(&0)) /\
            (!x y. x IN ring_carrier l /\ y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                ==> f(ring_add l x y) = f x) /\
            FINITE t /\ t SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i /\
            (!x. x IN weil_ball (k,l,h,nv,p0,psi,mu) i ==> ?!a. a IN t /\
                ring_sub l x a IN weil_ball (k,l,h,nv,p0,psi,mu) j)
            ==> measure_integrable mu f /\
                measure_integral mu f =
                Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j)) * vsum
                    t f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [WFOU_USE_TAC WFOU_COSETS_TRANSVERSAL THEN
    WFOU_FACTS_TAC WFOU_HAAR THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    WFOU_USE_TAC WFOU_INTEGRAL_COSETS THEN
    EXISTS_TAC `i:int` THEN ASM_REWRITE_TAC[]]);;

let WFOU_COSET_OPEN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a j. a IN ring_carrier l
                  ==> open_in top
                        {x | x IN ring_carrier l /\ ring_sub l x a IN weil_ball
                            (k,l,h,nv,p0,psi,mu) j}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_BALL THEN
  MP_TAC(ISPECL [`l:B ring`; `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`;
      `a:B`] WFOU_COSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `top:B topology`;
                 `a:B`; `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`]
                     OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP]);;

let WFOU_COSET_IN_BALL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !i j a x.
                i <= j /\ a IN weil_ball (k,l,h,nv,p0,psi,mu) i /\ x IN
                    ring_carrier l /\
                ring_sub l x a IN weil_ball (k,l,h,nv,p0,psi,mu) j
                ==> x IN weil_ball (k,l,h,nv,p0,psi,mu) i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_BALL THEN
  SUBGOAL_THEN `x:B = ring_add (l:B ring) a (ring_sub l x a)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE `ring_add (l:B ring) a (ring_sub l x a) = x:B`) THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let WEIL_SCHWARTZ_INDICATOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
   weil_datum (k,l,h,nv,p0,psi,mu) n top
   ==> (!j. weil_schwartz (k,l,h,nv,p0,psi,mu) (\x. if x IN weil_ball
       (k,l,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0))) /\
       (!a j. a IN ring_carrier l ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (\x.
           if x IN ring_carrier l /\ ring_sub l x a IN weil_ball
           (k,l,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN WFOU_FACTS_TAC WFOU_BALL THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:int` THEN WFOU_USE_TAC WFOU_SCHWARTZ_INTRO THEN
    MAP_EVERY EXISTS_TAC [`j:int`; `j:int`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `j:int`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?i0. a IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i0`
      (X_CHOOSE_TAC `i0:int`) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  WFOU_USE_TAC WFOU_SCHWARTZ_INTRO THEN
  MAP_EVERY EXISTS_TAC [`--(abs i0 + abs j):int`; `j:int`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `--(abs i0 + abs j):int <= j /\ a IN weil_ball (k:A ring,l:B
       ring,h,nv,p0,psi,mu) (--(abs i0 + abs j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[INT_ARITH `--(abs i0 + abs j):int <= i0`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    WFOU_USE_TAC WFOU_COSET_IN_BALL THEN
    MAP_EVERY EXISTS_TAC [`j:int`; `a:B`] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring) /\ y IN ring_carrier (l:B
        ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_RULE
     `ring_sub (l:B ring) (ring_add l x y) a =
      ring_add l (ring_sub l x a) y:B`]]);;

let WFOU_COSET_DECOMP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !i j (f:B->complex) t.
                i <= j /\
                (!x. ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) i) ==> f x = Cx(&0))
                    /\
                (!x y. x IN ring_carrier l /\ y IN weil_ball
                    (k,l,h,nv,p0,psi,mu) j
                       ==> f(ring_add l x y) = f x) /\
                FINITE t /\ t SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i /\
                (!x. x IN weil_ball (k,l,h,nv,p0,psi,mu) i
                     ==> ?!a. a IN t /\ ring_sub l x a IN weil_ball
                         (k,l,h,nv,p0,psi,mu) j)
                ==> !x. vsum t (\a. if x IN ring_carrier l /\ ring_sub l x a IN
                    weil_ball (k,l,h,nv,p0,psi,mu) j
                                    then f a else Cx(&0)) = f x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INTRO_TAC "!i j f t; le zero per fin sub tr" THEN
  WFOU_FACTS_TAC WFOU_BALL THEN X_GEN_TAC `x:B` THEN
  SUBGOAL_THEN `!a:B. a IN t ==> a IN weil_ball (k:A ring,l:B
      ring,h,nv,p0,psi,mu) i /\ a IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_CASES_TAC `x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i` THENL
   [REMOVE_THEN "tr" (MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:B`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "uniq"))) THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`t:B->bool`; `\a:B. x IN ring_carrier (l:B ring) /\ ring_sub l x a IN
         weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`;
      `f:B->complex`; `a0:B`] WFOU_VSUM_UNIQUE) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "uniq" (K ALL_TAC) THEN
    SUBGOAL_THEN `x:B = ring_add (l:B ring) a0 (ring_sub l x a0)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th])
    THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE `ring_add (l:B ring) a (ring_sub l x a) = x:B`)
          THEN
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[]];
    MP_TAC(ISPECL
     [`t:B->bool`; `\a:B. x IN ring_carrier (l:B ring) /\ ring_sub l x a IN
         weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`;
      `f:B->complex`] WFOU_VSUM_NONE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `a:B` THEN DISCH_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC `~(x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i)` THEN
          REWRITE_TAC[] THEN
      WFOU_USE_TAC WFOU_COSET_IN_BALL THEN
      MAP_EVERY EXISTS_TAC [`j:int`; `a:B`] THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]]);;

(* f in S(l) in a form with a transversal: f vanishes off ball i and,   *)

(* for every j from some j0 on, is periodic under ball j, is the sum    *)

(* over a transversal t of ball i modulo ball j of f a times the        *)

(* indicator of a + ball j, and has the integral mu(ball j) * sum.      *)

let WFOU_SCHWARTZ_COSETS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex).
                weil_schwartz (k,l,h,nv,p0,psi,mu) f
                ==> ?i j0.
                      (!x. ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) i) ==> f x =
                          Cx(&0)) /\
                      !j. j0 <= j
                          ==> i <= j /\
                              (!x y. x IN ring_carrier l /\ y IN weil_ball
                                  (k,l,h,nv,p0,psi,mu) j
                                     ==> f(ring_add l x y) = f x) /\
                              ?t. FINITE t /\ t SUBSET weil_ball
                                  (k,l,h,nv,p0,psi,mu) i /\
                                  (!x. x IN weil_ball (k,l,h,nv,p0,psi,mu) i
                                       ==> ?!a. a IN t /\
                                                ring_sub l x a IN weil_ball
                                                    (k,l,h,nv,p0,psi,mu) j) /\
                                  (!x. vsum t
                                        (\a. if x IN ring_carrier l /\
                                                ring_sub l x a IN weil_ball
                                                    (k,l,h,nv,p0,psi,mu) j
                                             then f a else Cx(&0)) = f x) /\
                                  measure_integrable mu f /\
                                  measure_integral mu f =
                                  Cx(measure_value mu (weil_ball
                                      (k,l,h,nv,p0,psi,mu) j)) * vsum t f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_ELIM (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j0:int` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  WFOU_HAVE_TAC WFOU_COSETS_TRANSVERSAL
   (MP_TAC o SPECL [`weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i`; `j:int`])
       THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [WFOU_USE_TAC WFOU_COSET_DECOMP THEN EXISTS_TAC `i:int` THEN
    ASM_REWRITE_TAC[];
    WFOU_USE_TAC WFOU_INTEGRAL_COSETS THEN EXISTS_TAC `i:int` THEN
    ASM_REWRITE_TAC[]]);;

let WEIL_SCHWARTZ_SPAN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\ weil_schwartz (k,l,h,nv,p0,psi,mu)
       f
   ==> ?j t. FINITE t /\ t SUBSET ring_carrier l /\
             !x. f x = vsum t (\a. f a * (\x. if x IN ring_carrier l /\
                 ring_sub l x a IN weil_ball (k,l,h,nv,p0,psi,mu) j then Cx(&1)
                 else Cx(&0)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_COSETS (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (MP_TAC o SPEC `j:int` o CONJUNCT2))) THEN
  REWRITE_TAC[INT_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`j:int`; `t:B->bool`] THEN
  ASM_REWRITE_TAC[WFOU_MUL_INDICATOR] THEN ASM_SMT_TAC[SUBSET]);;

let WFOU_SCHWARTZ_INTEGRABLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top ==> !(f:B->complex).
            weil_schwartz (k,l,h,nv,p0,psi,mu) f ==> measure_integrable mu f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_COSETS (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (MP_TAC o SPEC `j:int` o CONJUNCT2))) THEN
  REWRITE_TAC[INT_LE_REFL] THEN SMT_TAC[]);;

(* S(l) and schwartz_bruhat *)

let WFOU_SCHWARTZ_IMP_BRUHAT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top ==> !(f:B->complex).
            weil_schwartz (k,l,h,nv,p0,psi,mu) f ==> schwartz_bruhat top f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_ELIM (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `j:int`)))) THEN
  REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. open_in top {x | x IN ring_carrier (l:B ring) /\ (f:B->complex) x IN
       s}`
  ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    X_GEN_TAC `x:B` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    EXISTS_TAC `{z | z IN ring_carrier (l:B ring) /\ ring_sub l z x IN
        weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j}` THEN
    REPEAT CONJ_TAC THENL
     [WFOU_USE_TAC WFOU_COSET_OPEN THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB_REFL];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:B` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(f:B->complex) z = f x`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `z:B = ring_add (l:B ring) x (ring_sub l z x)` SUBST1_TAC
          THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(RING_RULE `ring_add (l:B ring) a (ring_sub l x a) = x:B`)
            THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[schwartz_bruhat] THEN
  SUBGOAL_THEN
   `closed_in top {x | x IN ring_carrier (l:B ring) /\ ~((f:B->complex) x =
       Cx(&0))}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[closed_in] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier (l:B ring) DIFF {x | x IN ring_carrier (l:B ring) /\
         ~((f:B->complex) x = Cx(&0))} =
      {x | x IN ring_carrier (l:B ring) /\ f x IN {Cx(&0)}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[IN_SING] THEN SET_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CLOSURE_OF_CLOSED_IN] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `weil_ball (k:A ring,l:B
      ring,h,nv,p0,psi,mu) i` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let WFOU_BRUHAT_IMP_SCHWARTZ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex).
                schwartz_bruhat top f /\
                (!x. ~(x IN ring_carrier l) ==> f x = Cx(&0))
                ==> weil_schwartz (k,l,h,nv,p0,psi,mu) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_BALL THEN
  (* a ball that contains the support *)
  SUBGOAL_THEN `?i. !x:B. ~(x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu)
      i) ==> (f:B->complex) x = Cx(&0)`
   (X_CHOOSE_TAC `i:int`)
  THENL
   [FIRST_ASSUM(MP_TAC o SPEC `IMAGE (\j:int. weil_ball (k:A ring,l:B
       ring,h,nv,p0,psi,mu) j) (:int)` o
      CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV; SUBSET; UNIONS_IMAGE;
                  IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[CLOSURE_OF_SUBSET_TOPSPACE; SUBSET];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:(B->bool)->bool` MP_TAC) THEN
    REWRITE_TAC[CONJ_ASSOC; FINITE_SUBSET_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `jj:int->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
    ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\j:int. --j`; `jj:int->bool`]
      UPPER_BOUND_FINITE_SET_INT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:int`) THEN
    EXISTS_TAC `--b:int` THEN X_GEN_TAC `x:B` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:B) IN top closure_of
               {x | x IN ring_carrier (l:B ring) /\ ~((f:B->complex) x =
                   Cx(&0))}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`top:B topology`;
        `{x:B | x IN ring_carrier (l:B ring) /\ ~((f:B->complex) x = Cx(&0))}`]
       CLOSURE_OF_SUBSET) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `--b:int <= j` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  (* local constancy at each point *)
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier (l:B ring)
          ==> ?j. !y. y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j
                      ==> (f:B->complex)(ring_add l x y) = f x`
  MP_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `open_in top
        {y | y IN ring_carrier (l:B ring) /\ (f:B->complex)(ring_add l x y) = f
            x}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `{y | y IN ring_carrier (l:B ring) /\ (f:B->complex)(ring_add l x y) = f
           x} =
        {y | y IN topspace top /\
             ring_add l x y IN
             {z | z IN topspace top /\ f z IN {f x}}}`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `y:B` THEN ASM_CASES_TAC `(y:B) IN ring_carrier (l:B ring)`
            THEN
        ASM_SIMP_TAC[RING_ADD];
        ALL_TAC] THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `top:B topology` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC] THEN
      MP_TAC(ISPECL [`ring_additive_group (l:B ring)`; `top:B topology`;
                     `x:B`] TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; ETA_AX] THEN
      MESON_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      ALL_TAC] THEN
    WFOU_HAVE_TAC WFOU_BALL_BASE
     (MP_TAC o SPEC
       `{y | y IN ring_carrier (l:B ring) /\ (f:B->complex)(ring_add l x y) = f
           x}`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM; RING_0; RING_ADD_RZERO]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:int` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `jx:B->int`) THEN
  (* uniformly on the ball *)
  FIRST_ASSUM(MP_TAC o SPEC
   `IMAGE (\a:B. {z | z IN ring_carrier (l:B ring) /\ ring_sub l z a IN
       weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (jx a)})
          (weil_ball (k,l,h,nv,p0,psi,mu) i)` o
   CONJUNCT2 o GEN_REWRITE_RULE I [compact_in] o SPEC `i:int`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      WFOU_USE_TAC WFOU_COSET_OPEN THEN ASM_SMT_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXISTS_TAC `x:B` THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[RING_SUB_REFL]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(B->bool)->bool` MP_TAC) THEN
  REWRITE_TAC[CONJ_ASSOC; FINITE_SUBSET_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t0:B->bool` STRIP_ASSUME_TAC) MP_TAC) THEN
  ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "cov") THEN
  MP_TAC(ISPECL [`jx:B->int`; `t0:B->bool`] UPPER_BOUND_FINITE_SET_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:int` (LABEL_TAC "bd"))
      THEN
  WFOU_USE_TAC WFOU_SCHWARTZ_INTRO THEN
  MAP_EVERY EXISTS_TAC [`i:int`; `abs b + abs i:int`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  REMOVE_THEN "cov" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier (l:B ring) /\ y IN ring_carrier (l:B
      ring) /\ (jx:B->int) a <= abs b + abs i`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ASM_SMT_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "bd" (MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu)
      (jx(a:B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x:B = ring_add (l:B ring) a (ring_sub l x a) /\
    ring_add l x y = ring_add l a (ring_add l (ring_sub l x a) y)`
   (CONJUNCTS_THEN2
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) SUBST1_TAC)
  THENL
   [CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE `ring_add (l:B ring) a (ring_sub l x a) = x:B`);
      MATCH_MP_TAC(RING_RULE
       `ring_add (l:B ring) x y =
        ring_add l a (ring_add l (ring_sub l x a) y):B`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let WEIL_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
   weil_datum (k,l,h,nv,p0,psi,mu) n top
   ==> (weil_schwartz (k,l,h,nv,p0,psi,mu) f <=>
        schwartz_bruhat top f /\ !x. ~(x IN ring_carrier l) ==> f x = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [WFOU_HAVE_TAC WFOU_SCHWARTZ_IMP_BRUHAT MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `weil_schwartz (k:A ring,l:B ring,h,nv,p0,psi,mu)
          (f:B->complex)` THEN SIMP_TAC[weil_schwartz]];
    DISCH_TAC THEN WFOU_USE_TAC WFOU_BRUHAT_IMP_SCHWARTZ THEN
    ASM_REWRITE_TAC[]]);;

let WEIL_INTEGRAL_SUBST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\ weil_schwartz (k,l,h,nv,p0,psi,mu)
       f
   ==> measure_integrable mu f /\
       (!t. ring_unit l t
            ==> measure_integral mu (\x. f(ring_mul l x t)) =
                Cx(inv(nv(algebra_norm (k,l) h t))) * measure_integral mu f) /\
       (!z. z IN ring_carrier l
            ==> measure_integral mu (\x. f(ring_add l x z)) =
                measure_integral mu f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_FACTS_TAC WFOU_BALL_MEASURE THEN
  CONJ_TAC THENL
   [WFOU_HAVE_TAC WFOU_SCHWARTZ_INTEGRABLE MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    WFOU_HAVE_TAC WFOU_INTEGRAL_TRANSLATE
     (MP_TAC o SPECL [`f:B->complex`; `z:B`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:B` THEN DISCH_TAC THEN
  WFOU_HAVE_TAC WFOU_UNIT_NORM (MP_TAC o SPEC `u:B`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_COSETS (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (MP_TAC o SPEC `j:int` o CONJUNCT2))) THEN
  REWRITE_TAC[INT_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!a:B. a IN t ==> a IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `u' = ring_inv (l:B ring) (u:B)` THEN
  ABBREV_TAC
   `cs = \a:B. IMAGE (ring_mul l u')
                 {z:B | z IN ring_carrier (l:B ring) /\ ring_sub l z a IN
                     weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j}` THEN
  SUBGOAL_THEN
   `!a:B. a IN t
          ==> cs a IN measure_finite mu /\
              measure_value mu (cs a) =
              inv(nv(algebra_norm (k:A ring,l:B ring) h u)) * measure_value mu
                  (weil_ball (k,l,h,nv,p0,psi,mu) j)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN EXPAND_TAC "cs" THEN
    REWRITE_TAC[] THEN
    WFOU_HAVE_TAC WFOU_COSET_MEASURE
     (MP_TAC o SPECL [`weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`; `a:B`])
         THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET] THEN ASM_MESON_TAC[]; STRIP_TAC] THEN
    WFOU_HAVE_TAC WFOU_UNIT_SCALE
     (MP_TAC o SPECL
       [`u':B`; `{z:B | z IN ring_carrier (l:B ring) /\ ring_sub l z a IN
           weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j}`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mu:B measure_space`; `t:B->bool`; `cs:B->B->bool`;
                 `f:B->complex`] WFOU_MEASURE_INTEGRAL_STEP_COMPLEX) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!x. x IN measure_carrier mu
        ==> (f:B->complex)(ring_mul (l:B ring) x u) =
            vsum t (\a. if x IN cs a then f a else Cx(&0))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "cs" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `ring_mul (l:B ring) x u:B` THEN
         ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (l:B ring) u' u = ring_1 l
        ==> ring_mul l u' (ring_mul l x u) = x:B`)) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `ring_mul (l:B ring) x u:B = z` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
         `ring_mul (l:B ring) u' u = ring_1 l
          ==> ring_mul l (ring_mul l u' z) u = z:B`)) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP MEASURE_INTEGRAL_EQ_ON th]) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The operators on S(l) and the Fourier transform w: closure, linearity,    *)
(* the transform of a coset, inversion.                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)

(* The operators on S(l).                                                    *)

(* ------------------------------------------------------------------------- *)

let WFOU_SCHWARTZ_N = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex) b. weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ b IN
            ring_carrier k ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (weil_n
            (k,l,h,nv,p0,psi,mu) b f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_FIELD THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_ELIM (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j0:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "per")))) THEN
  SUBGOAL_THEN `?ib. (nv:A->real) b <= nv p0 zpow ib`
   (X_CHOOSE_TAC `ib:int`) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `j:int = abs j0 + abs i + abs ib + abs n` THEN
  REMOVE_THEN "per" (MP_TAC o SPEC `j:int`) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  WFOU_USE_TAC WFOU_SCHWARTZ_INTRO THEN
  MAP_EVERY EXISTS_TAC [`i:int`; `j:int`] THEN
  REWRITE_TAC[weil_n] THEN CONJ_TAC THENL
   [WFOU_SIMP_TAC[COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring) /\ y IN ring_carrier (l:B
      ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:A->complex)(ring_mul k b (algebra_norm (k,l) h (y:B))) = Cx(&1) /\
    psi(ring_mul k b (weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) x y)) =
        Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN WFOU_USE_TAC WFOU_PSI_SMALL THENL
     [MAP_EVERY EXISTS_TAC [`ib:int`; `&2 * j:int`];
      MAP_EVERY EXISTS_TAC [`ib:int`; `i + j:int`]] THEN
    WFOU_SIMP_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  WFOU_SIMP_TAC[RING_ADD_LDISTRIB; RING_ADD; RING_MUL; COMPLEX_MUL_RID]);;

let WFOU_SCHWARTZ_POLAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex) x.
                weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ x IN ring_carrier l ==>
                    weil_schwartz (k,l,h,nv,p0,psi,mu) (\y. f y *
                    psi(weil_polar (k,l,h,nv,p0,psi,mu) x y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_FIELD THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_ELIM (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j0:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "per")))) THEN
  SUBGOAL_THEN `?ix. x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) ix`
      (X_CHOOSE_TAC `ix:int`) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `j:int = abs j0 + abs ix + abs n` THEN
  REMOVE_THEN "per" (MP_TAC o SPEC `j:int`) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
  WFOU_USE_TAC WFOU_SCHWARTZ_INTRO THEN
  MAP_EVERY EXISTS_TAC [`i:int`; `j:int`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [WFOU_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier (l:B ring) /\ z IN ring_carrier (l:B
      ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(psi:A->complex)(weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu)
      x z) = Cx(&1)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `ix + j:int` THEN
    WFOU_SIMP_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  WFOU_SIMP_TAC[COMPLEX_MUL_RID]);;

let WFOU_SCHWARTZ_D = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex) a.
                weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ a IN ring_carrier k /\
                    ~(a = ring_0 k) ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                    (weil_d (k,l,h,nv,p0,psi,mu) a f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_FIELD THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_ELIM (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `j:int`)))) THEN
  REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ia. (nv:A->real) a = nv p0 zpow ia`
   (X_CHOOSE_TAC `ia:int`) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e x:B. x IN ring_carrier (l:B ring)
            ==> (ring_mul l (h(a:A)) x IN weil_ball (k:A ring,l:B
                ring,h,nv,p0,psi,mu) e <=> x IN weil_ball (k,l,h,nv,p0,psi,mu)
                (e - ia))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    WFOU_HAVE_TAC WLAT_BALL_SCALE
     (MP_TAC o SPECL [`a:A`; `x:B`; `ia:int`; `e - ia:int`]) THEN
    ASM_REWRITE_TAC[INT_ARITH `ia + e - ia:int = e`];
    ALL_TAC] THEN
  WFOU_USE_TAC WFOU_SCHWARTZ_INTRO THEN
  MAP_EVERY EXISTS_TAC [`i - ia:int`; `j - ia:int`] THEN
  REWRITE_TAC[weil_d] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:B->complex)(ring_mul (l:B ring) (h(a:A)) x) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring) /\ y IN ring_carrier (l:B
        ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    WFOU_SIMP_TAC[RING_ADD; RING_ADD_LDISTRIB; RING_MUL]]);;

let WFOU_SCHWARTZ_TORUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex) t.
                weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ ring_unit l t ==>
                    weil_schwartz (k,l,h,nv,p0,psi,mu) (weil_torus
                    (k,l,h,nv,p0,psi,mu) t f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_HAVE_TAC WFOU_UNIT_NORM (MP_TAC o SPEC `t:B`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_ELIM (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `j:int`)))) THEN
  REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i1. (t:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i1`
      (X_CHOOSE_TAC `i1:int`) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?i2. ring_inv l (t:B) IN weil_ball (k:A ring,l:B
      ring,h,nv,p0,psi,mu) i2`
   (X_CHOOSE_TAC `i2:int`) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  WFOU_USE_TAC WFOU_SCHWARTZ_INTRO THEN
  MAP_EVERY EXISTS_TAC [`i + i2:int`; `j - i1:int`] THEN
  REWRITE_TAC[weil_torus] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:B->complex)(ring_mul (l:B ring) x t) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((x:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (i +
        i2))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `x:B = ring_mul (l:B ring) (ring_mul l x t) (ring_inv l t)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (l:B ring) t t' = ring_1 l
        ==> ring_mul l (ring_mul l x t) t' = x:B`)) THEN
      ASM_REWRITE_TAC[];
      WFOU_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring) /\ y IN ring_carrier (l:B
        ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (y:B) t IN weil_ball (k:A ring,l:B
        ring,h,nv,p0,psi,mu) j` ASSUME_TAC THENL
     [SUBGOAL_THEN `j:int = (j - i1) + i1` SUBST1_TAC THENL
       [INT_ARITH_TAC; WFOU_SIMP_TAC[]];
      ALL_TAC] THEN
    WFOU_SIMP_TAC[RING_ADD; RING_ADD_RDISTRIB; RING_MUL]]);;

let WFOU_SCHWARTZ_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex) f' c.
                weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ weil_schwartz
                    (k,l,h,nv,p0,psi,mu) f' ==> weil_schwartz
                    (k,l,h,nv,p0,psi,mu) (\x. c * f x + f' x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_ELIM (MP_TAC o SPEC `f':B->complex`) THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_ELIM (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "per")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `i':int` (X_CHOOSE_THEN `j':int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "per'")))) THEN
  REMOVE_THEN "per" (MP_TAC o SPEC `abs j + abs j':int`) THEN
  REMOVE_THEN "per'" (MP_TAC o SPEC `abs j + abs j':int`) THEN
  REWRITE_TAC[INT_ARITH `j':int <= abs j + abs j' /\ j <= abs j + abs j'`] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  WFOU_USE_TAC WFOU_SCHWARTZ_INTRO THEN
  MAP_EVERY EXISTS_TAC
   [`--(abs i + abs i'):int`; `abs j + abs j':int`] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:B. ~(x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (--(abs i + abs
       i')))
          ==> ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) i) /\ ~(x IN weil_ball
              (k,l,h,nv,p0,psi,mu) i')`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_ARITH
     `--(abs i + abs i'):int <= i /\ --(abs i + abs i') <= i'`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [WFOU_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; WFOU_SIMP_TAC[]]]);;

(* the raw transform vanishes off the dual of a ball of periods *)

let WFOU_TRANSFORM_SUPPORT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex) j x.
                (!y z. y IN ring_carrier l /\ z IN weil_ball
                    (k,l,h,nv,p0,psi,mu) j
                       ==> f(ring_add l y z) = f y) /\
                x IN ring_carrier l /\ ~(x IN weil_dual (k,l,h,nv,p0,psi,mu)
                    (weil_ball (k,l,h,nv,p0,psi,mu) j))
                ==> measure_integral mu (\y. f y * psi(weil_polar
                    (k,l,h,nv,p0,psi,mu) x y)) = Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [WLAT_IN_DUAL]) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y0:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) x y0 = weil_polar
      (k,l,h,nv,p0,psi,mu) y0 x` ASSUME_TAC THENL
   [WFOU_USE_TAC WLAT_POLAR_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC WFOU_MEASURE_INTEGRAL_TWIST_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`ring_additive_group (l:B ring)`; `y0:B`;
    `(psi:A->complex)(weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) y0 x)`]
        THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_add (l:B ring) y0 y:B = ring_add l y y0` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  WFOU_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let WFOU_SCHWARTZ_W = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top ==> !(f:B->complex).
            weil_schwartz (k,l,h,nv,p0,psi,mu) f ==> weil_schwartz
            (k,l,h,nv,p0,psi,mu) (weil_w (k,l,h,nv,p0,psi,mu) f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_ELIM (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `j:int`)))) THEN
  REWRITE_TAC[INT_LE_REFL] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c:num` o MATCH_MP WEIL_DUAL_BALL) THEN
  WFOU_USE_TAC WFOU_SCHWARTZ_INTRO THEN
  MAP_EVERY EXISTS_TAC [`--j - n - &c:int`; `--i - n:int`] THEN
  REWRITE_TAC[weil_w] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `measure_integral mu (\y. (f:B->complex) y * psi(weil_polar (k:A ring,l:B
         ring,h,nv,p0,psi,mu) x y)) = Cx(&0)`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    WFOU_USE_TAC WFOU_TRANSFORM_SUPPORT THEN EXISTS_TAC `j:int` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:int`) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `u:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring) /\ u IN ring_carrier (l:B
      ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  WFOU_SIMP_TAC[RING_ADD] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!m (f:B->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                         ==> measure_integral m f = measure_integral m g`)
  THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i` THENL
   [ALL_TAC; WFOU_SIMP_TAC[COMPLEX_MUL_LZERO]] THEN
  SUBGOAL_THEN `(psi:A->complex)(weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu)
      u y) = Cx(&1)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `(--i - n) + i:int` THEN
    WFOU_SIMP_TAC[] THEN INT_ARITH_TAC;
    WFOU_SIMP_TAC[COMPLEX_MUL_RID]]);;

let WFOU_W_LINEAR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(f:B->complex) f' c.
                weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ weil_schwartz
                    (k,l,h,nv,p0,psi,mu) f'
                ==> weil_w (k,l,h,nv,p0,psi,mu) (\x. c * f x + f' x) =
                    (\x. c * weil_w (k,l,h,nv,p0,psi,mu) f x + weil_w
                        (k,l,h,nv,p0,psi,mu) f' x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; weil_w] THEN X_GEN_TAC `x:B` THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID] THEN
  SUBGOAL_THEN
   `measure_integrable mu (\y. (f:B->complex) y * psi(weil_polar (k:A ring,l:B
       ring,h,nv,p0,psi,mu) x y)) /\
    measure_integrable mu (\y. (f':B->complex) y * psi(weil_polar (k:A ring,l:B
        ring,h,nv,p0,psi,mu) x y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN WFOU_HAVE_TAC WFOU_SCHWARTZ_INTEGRABLE MATCH_MP_TAC THEN
    WFOU_USE_TAC WFOU_SCHWARTZ_POLAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. (c * (f:B->complex) y + f' y) * psi(weil_polar (k:A ring,l:B
       ring,h,nv,p0,psi,mu) x y)) =
    (\y. (\y. c * f y * psi(weil_polar (k,l,h,nv,p0,psi,mu) x y)) y + (\y. f' y
        * psi(weil_polar (k,l,h,nv,p0,psi,mu) x y)) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`mu:B measure_space`;
                 `\y. (f:B->complex) y * psi(weil_polar (k:A ring,l:B
                     ring,h,nv,p0,psi,mu) x y)`; `c:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  WFOU_SIMP_TAC[MEASURE_INTEGRAL_ADD] THEN CONV_TAC COMPLEX_RING);;

let WEIL_SCHWARTZ_OPERATORS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f f'.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\ weil_schwartz (k,l,h,nv,p0,psi,mu)
       f /\ weil_schwartz (k,l,h,nv,p0,psi,mu) f'
   ==> (!b. b IN ring_carrier k ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (weil_n
       (k,l,h,nv,p0,psi,mu) b f)) /\
       (!a. a IN ring_carrier k /\ ~(a = ring_0 k) ==> weil_schwartz
           (k,l,h,nv,p0,psi,mu) (weil_d (k,l,h,nv,p0,psi,mu) a f)) /\
       weil_schwartz (k,l,h,nv,p0,psi,mu) (weil_w (k,l,h,nv,p0,psi,mu) f) /\
       (!t. ring_unit l t ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (weil_torus
           (k,l,h,nv,p0,psi,mu) t f)) /\
       (!c. weil_schwartz (k,l,h,nv,p0,psi,mu) (\x. c * f x + f' x)) /\
       (!c. weil_w (k,l,h,nv,p0,psi,mu) (\x. c * f x + f' x) =
            (\x. c * weil_w (k,l,h,nv,p0,psi,mu) f x + weil_w
                (k,l,h,nv,p0,psi,mu) f' x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN WFOU_USE_TAC WFOU_SCHWARTZ_N THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN WFOU_USE_TAC WFOU_SCHWARTZ_D THEN
    ASM_REWRITE_TAC[];
    WFOU_USE_TAC WFOU_SCHWARTZ_W THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN WFOU_USE_TAC WFOU_SCHWARTZ_TORUS THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN WFOU_USE_TAC WFOU_SCHWARTZ_LINEAR THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN WFOU_USE_TAC WFOU_W_LINEAR THEN ASM_REWRITE_TAC[]]);;

(* the raw transform of the indicator of a coset *)

let WFOU_COSET_TRANSFORM_RAW = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a j x.
                a IN ring_carrier l /\ x IN ring_carrier l
                ==> measure_integral mu (\y. (\x. if x IN ring_carrier l /\
                    ring_sub l x a IN weil_ball (k,l,h,nv,p0,psi,mu) j then
                    Cx(&1) else Cx(&0)) y * psi(weil_polar (k,l,h,nv,p0,psi,mu)
                    x y)) =
                    if x IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                        (k,l,h,nv,p0,psi,mu) j)
                    then Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu)
                        j)) * psi(weil_polar (k,l,h,nv,p0,psi,mu) x a)
                    else Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_HAVE_TAC WFOU_INTEGRAL_TRANSLATE
   (MP_TAC o SPECL [`\y. (\x. if x IN ring_carrier (l:B ring) /\ ring_sub l x a
       IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j then Cx(&1) else
       Cx(&0)) y * (psi:A->complex)(weil_polar (k,l,h,nv,p0,psi,mu) x y)`;
       `a:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_integral mu
      (\y. (if ring_add l a y IN ring_carrier (l:B ring) /\
               ring_sub l (ring_add l a y) a IN weil_ball (k,l,h,nv,p0,psi,mu)
                   j
            then Cx(&1) else Cx(&0)) *
           (psi:A->complex)(weil_polar (k,l,h,nv,p0,psi,mu) x (ring_add l a
               y))) =
    measure_integral mu
      (\y. psi(weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) x a) *
           (if y IN weil_ball (k,l,h,nv,p0,psi,mu) j then (\y. psi(weil_polar
               (k,l,h,nv,p0,psi,mu) x y)) y else Cx(&0)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:B->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                           ==> measure_integral m f = measure_integral m g`)
    THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    WFOU_SIMP_TAC[RING_ADD; RING_RULE
     `ring_sub (l:B ring) (ring_add l a y) a = y:B`] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[WFOU_MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  WFOU_HAVE_TAC WFOU_CHARACTER_INTEGRAL
   (MP_TAC o REWRITE_RULE[] o SPECL [`weil_ball (k:A ring,l:B
       ring,h,nv,p0,psi,mu) j`; `\y. (psi:A->complex)(weil_polar (k:A ring,l:B
       ring,h,nv,p0,psi,mu) x y)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x':B) IN ring_carrier (l:B ring) /\ (y:B) IN ring_carrier
        (l:B ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; WFOU_SIMP_TAC[]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `x IN weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
       (k,l,h,nv,p0,psi,mu) j) <=>
    !y. y IN weil_ball (k,l,h,nv,p0,psi,mu) j ==> (psi:A->complex)(weil_polar
        (k,l,h,nv,p0,psi,mu) x y) = Cx(&1)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[WLAT_IN_DUAL] THEN
    SUBGOAL_THEN `!y:B. y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j ==>
        weil_polar (k,l,h,nv,p0,psi,mu) y x = weil_polar (k,l,h,nv,p0,psi,mu) x
        y`
     (fun th -> SIMP_TAC[th]) THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    WFOU_USE_TAC WLAT_POLAR_SYM THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN CONV_TAC COMPLEX_RING);;

let WEIL_COSET_TRANSFORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top a j.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\ a IN ring_carrier l
   ==> weil_w (k,l,h,nv,p0,psi,mu) (\x. if x IN ring_carrier l /\ ring_sub l x
       a IN weil_ball (k,l,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0)) =
       (\x. if x IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
           (k,l,h,nv,p0,psi,mu) j)
            then weil_gamma (k,l,h,nv,p0,psi,mu) * Cx(measure_value mu
                (weil_ball (k,l,h,nv,p0,psi,mu) j)) * psi(weil_polar
                (k,l,h,nv,p0,psi,mu) x a)
            else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; weil_w] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier (l:B ring)` THEN ASM_REWRITE_TAC[] THENL
   [WFOU_HAVE_TAC WFOU_COSET_TRANSFORM_RAW
     (MP_TAC o SPECL [`a:B`; `j:int`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO];
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WLAT_IN_DUAL]) THEN
    ASM_REWRITE_TAC[]]);;

(* w of a finite combination *)

let WFOU_W_VSUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !(t:C->bool) (c:C->complex) (g:C->B->complex).
                FINITE t /\ (!a. a IN t ==> weil_schwartz (k,l,h,nv,p0,psi,mu)
                    (g a))
                ==> weil_w (k,l,h,nv,p0,psi,mu) (\x. vsum t (\a. c a * g a x))
                    =
                    (\x. vsum t (\a. c a * weil_w (k,l,h,nv,p0,psi,mu) (g a)
                        x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; weil_w] THEN X_GEN_TAC `x:B` THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  SUBGOAL_THEN
   `!a:C. a IN t
          ==> measure_integrable mu
                (\y. c a * (g:C->B->complex) a y * psi(weil_polar (k:A ring,l:B
                    ring,h,nv,p0,psi,mu) x y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_COMPLEX_LMUL]
     `measure_integrable m (f:B->complex)
      ==> measure_integrable m (\x. a * f x)`) THEN
    WFOU_HAVE_TAC WFOU_SCHWARTZ_INTEGRABLE MATCH_MP_TAC THEN
    WFOU_USE_TAC WFOU_SCHWARTZ_POLAR THEN WFOU_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. vsum t (\a:C. c a * (g:C->B->complex) a y) * psi(weil_polar (k:A
       ring,l:B ring,h,nv,p0,psi,mu) x y)) =
    (\y. vsum t (\a. (\a y. c a * g a y * psi(weil_polar (k,l,h,nv,p0,psi,mu) x
        y)) a y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    WFOU_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mu:B measure_space`;
                 `\(a:C) y. c a * (g:C->B->complex) a y * psi(weil_polar (k:A
                     ring,l:B ring,h,nv,p0,psi,mu) x y)`;
                 `t:C->bool`] MEASURE_INTEGRAL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[WFOU_MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  WFOU_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

let WFOU_INVERSION_COSET = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !a j x.
                weil_selfdual (k,l,h,nv,p0,psi,mu) /\ a IN ring_carrier l /\ x
                    IN ring_carrier l
                ==> weil_w (k,l,h,nv,p0,psi,mu) (weil_w (k,l,h,nv,p0,psi,mu)
                    (\x. if x IN ring_carrier l /\ ring_sub l x a IN weil_ball
                    (k,l,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0))) x =
                    weil_gamma (k,l,h,nv,p0,psi,mu) pow 2 * (\x. if x IN
                        ring_carrier l /\ ring_sub l x a IN weil_ball
                        (k,l,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0))
                        (ring_neg l x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num` (STRIP_ASSUME_TAC o SPEC `j:int`) o
    MATCH_MP WEIL_DUAL_BALL) THEN
  MP_TAC(ISPECL [`l:B ring`; `weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu)
      (weil_ball (k,l,h,nv,p0,psi,mu) j)`] WFOU_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                `psi:A->complex`; `mu:B measure_space`; `n:int`;
                `top:B topology`; `a:B`; `j:int`] WEIL_COSET_TRANSFORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [weil_w] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\y. (if y IN weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
       (k,l,h,nv,p0,psi,mu) j)
          then weil_gamma (k,l,h,nv,p0,psi,mu) * Cx(measure_value mu (weil_ball
              (k,l,h,nv,p0,psi,mu) j)) * psi(weil_polar (k,l,h,nv,p0,psi,mu) y
              a)
          else Cx(&0)) * (psi:A->complex)(weil_polar (k,l,h,nv,p0,psi,mu) x y))
              =
    (\y. (weil_gamma (k,l,h,nv,p0,psi,mu) * Cx(measure_value mu (weil_ball
        (k,l,h,nv,p0,psi,mu) j))) *
         (if y IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
             (k,l,h,nv,p0,psi,mu) j)
          then (\y. psi(weil_polar (k,l,h,nv,p0,psi,mu) y (ring_add l a x))) y
              else Cx(&0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) x y =
        weil_polar (k,l,h,nv,p0,psi,mu) y x` SUBST1_TAC THENL
     [WFOU_USE_TAC WLAT_POLAR_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    WFOU_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[WFOU_MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  WFOU_HAVE_TAC WFOU_CHARACTER_INTEGRAL
   (MP_TAC o REWRITE_RULE[] o SPECL
     [`weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
         (k,l,h,nv,p0,psi,mu) j)`; `\y. (psi:A->complex)(weil_polar (k:A
         ring,l:B ring,h,nv,p0,psi,mu) y (ring_add l a x))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x':B) IN ring_carrier (l:B ring) /\ (y:B) IN ring_carrier
        (l:B ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; WFOU_SIMP_TAC[RING_ADD]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `(!y. y IN weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
       (k,l,h,nv,p0,psi,mu) j)
         ==> (psi:A->complex)(weil_polar (k,l,h,nv,p0,psi,mu) y (ring_add l a
             x)) = Cx(&1)) <=>
    ring_sub l (ring_neg l x) a IN weil_ball (k,l,h,nv,p0,psi,mu) j`
  SUBST1_TAC THENL
   [REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `ring_add l a x IN weil_dual (k:A ring,l:B
        ring,h,nv,p0,psi,mu) (weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
        (k,l,h,nv,p0,psi,mu) j))` THEN
    CONJ_TAC THENL
     [WFOU_SIMP_TAC[WLAT_IN_DUAL; RING_ADD]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub (l:B ring) (ring_neg l x) a:B = ring_neg l (ring_add l a x)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (l:B ring) (ring_neg l x) a:B = ring_neg l (ring_add l a x)`)
           THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EQ_TAC THENL [WFOU_SIMP_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_add (l:B ring) a x:B = ring_neg l (ring_neg l (ring_add l a x))`
    SUBST1_TAC THENL
     [WFOU_SIMP_TAC[RING_NEG_NEG; RING_ADD]; WFOU_SIMP_TAC[]];
    ALL_TAC] THEN
  WFOU_SIMP_TAC[RING_NEG] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  SUBGOAL_THEN
   `Cx(measure_value mu (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j)) *
    Cx(measure_value mu (weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
        (k,l,h,nv,p0,psi,mu) j))) = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `weil_selfdual (k:A ring,l:B ring,h,nv,p0,psi,mu)` THEN
        ASM_REWRITE_TAC[weil_selfdual];
    CONV_TAC COMPLEX_RING]);;

let WEIL_FOURIER_INVERSION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f x.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\ weil_selfdual (k,l,h,nv,p0,psi,mu)
       /\ weil_schwartz (k,l,h,nv,p0,psi,mu) f /\ x IN ring_carrier l
   ==> weil_w (k,l,h,nv,p0,psi,mu) (weil_w (k,l,h,nv,p0,psi,mu) f) x =
       weil_gamma (k,l,h,nv,p0,psi,mu) pow 2 * f(ring_neg l x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_BALL THEN
  MP_TAC(SPEC_ALL WEIL_SCHWARTZ_INDICATOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_COSETS (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j:int`
   (MP_TAC o SPEC `j:int` o CONJUNCT2))) THEN
  REWRITE_TAC[INT_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `!a:B. a IN t ==> a IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN t ==> weil_schwartz (k:A ring,l:B ring,h,nv,p0,psi,mu) (\x. if x
       IN ring_carrier l /\ ring_sub l x a IN weil_ball (k,l,h,nv,p0,psi,mu) j
       then Cx(&1) else Cx(&0)) /\ weil_schwartz (k,l,h,nv,p0,psi,mu) (weil_w
       (k,l,h,nv,p0,psi,mu) (\x. if x IN ring_carrier l /\ ring_sub l x a IN
       weil_ball (k,l,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [WFOU_SIMP_TAC[];
      DISCH_TAC THEN WFOU_USE_TAC WFOU_SCHWARTZ_W THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_w (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_w (k,l,h,nv,p0,psi,mu)
       (f:B->complex)) =
    (\x. vsum t (\a. f a * weil_w (k,l,h,nv,p0,psi,mu) (weil_w
        (k,l,h,nv,p0,psi,mu) (\x. if x IN ring_carrier l /\ ring_sub l x a IN
        weil_ball (k,l,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0))) x))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [SUBGOAL_THEN
     `(f:B->complex) = (\x. vsum t (\a. f a * (\x. if x IN ring_carrier (l:B
         ring) /\ ring_sub l x a IN weil_ball (k:A ring,l:B
         ring,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0)) x))`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th])
    THENL
     [REWRITE_TAC[FUN_EQ_THM; WFOU_MUL_INDICATOR] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    WFOU_HAVE_TAC WFOU_W_VSUM (fun th ->
      MP_TAC(REWRITE_RULE[]
       (ISPECL [`t:B->bool`; `f:B->complex`; `\a:B. (\x. if x IN ring_carrier
           (l:B ring) /\ ring_sub l x a IN weil_ball (k:A ring,l:B
           ring,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0))`] th)) THEN
      MP_TAC(REWRITE_RULE[]
       (ISPECL [`t:B->bool`; `f:B->complex`;
                `\a:B. weil_w (k:A ring,l:B ring,h,nv,p0,psi,mu) (\x. if x IN
                    ring_carrier l /\ ring_sub l x a IN weil_ball
                    (k,l,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0))`] th)))
                    THEN
    WFOU_SIMP_TAC[] THEN
    DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 -> REWRITE_TAC[th1; th2]));
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum t (\a. weil_gamma (k:A ring,l:B ring,h,nv,p0,psi,mu) pow 2 *
                (if ring_neg l x IN ring_carrier l /\
                    ring_sub l (ring_neg l x) a IN weil_ball
                        (k,l,h,nv,p0,psi,mu) j
                 then (f:B->complex) a else Cx(&0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    WFOU_HAVE_TAC WFOU_INVERSION_COSET
     (MP_TAC o SPECL [`a:B`; `j:int`; `x:B`]) THEN
    WFOU_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    WFOU_SIMP_TAC[VSUM_COMPLEX_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss integral: the stable value and its absolute value.              *)
(* ------------------------------------------------------------------------- *)

let WFOU_GAUSS_SETUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b i j.
                b IN ring_carrier k /\ ~(b = ring_0 k) /\ nv b = nv p0 zpow i
                    /\
                &0 <= &2 * j + i + n
                ==> (!y. y IN weil_ball (k,l,h,nv,p0,psi,mu) j
                         ==> psi(ring_mul k b (algebra_norm (k,l) h y)) =
                             Cx(&1)) /\
                    (!x y. x IN weil_ball (k,l,h,nv,p0,psi,mu) j /\ y IN
                        weil_ball (k,l,h,nv,p0,psi,mu) j
                           ==> psi(ring_mul k b (weil_polar
                               (k,l,h,nv,p0,psi,mu) x y)) = Cx(&1)) /\
                    {y | y IN ring_carrier l /\
                         !x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j
                             ==> psi(ring_mul k b (weil_polar
                                 (k,l,h,nv,p0,psi,mu) x y)) = Cx(&1)} =
                    weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                        (k,l,h,nv,p0,psi,mu) (i + j)) /\
                    (!x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j ==> x IN
                        weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                        (k,l,h,nv,p0,psi,mu) (i + j)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_FIELD THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  WFOU_HAVE_TAC WFOU_HINV (MP_TAC o SPEC `b:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j ==> psi(ring_mul k
       b (algebra_norm (k,l) h y)) = Cx(&1)) /\
    (!x y. x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j /\ y IN
        weil_ball (k,l,h,nv,p0,psi,mu) j
           ==> psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) x y)) =
               Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `(y:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      WFOU_USE_TAC WFOU_PSI_SMALL THEN
      MAP_EVERY EXISTS_TAC [`i:int`; `&2 * j:int`];
      SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring) /\ (y:B) IN ring_carrier
          (l:B ring)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      WFOU_USE_TAC WFOU_PSI_SMALL THEN
      MAP_EVERY EXISTS_TAC [`i:int`; `j + j:int`]] THEN
    WFOU_SIMP_TAC[REAL_LE_REFL] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[]] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; WLAT_IN_DUAL] THEN
  X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN ring_carrier (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?x:B. x IN ring_carrier (l:B ring) /\ z = ring_mul l (h(b:A))
        x`
     (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)
    THENL
     [EXISTS_TAC `ring_mul (l:B ring) (h(ring_inv (k:A ring) (b:A))) z:B` THEN
      WFOU_SIMP_TAC[RING_MUL] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul (l:B ring) hb hb' = ring_1 l
        ==> ring_mul l hb (ring_mul l hb' z) = z:B`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`
        ASSUME_TAC THENL
     [WFOU_HAVE_TAC WLAT_BALL_SCALE
       (MP_TAC o SPECL [`b:A`; `x:B`; `i:int`; `j:int`]) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      WFOU_SIMP_TAC[]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (h(b:A)) x IN weil_ball (k:A ring,l:B
        ring,h,nv,p0,psi,mu) (i + j)` ASSUME_TAC THENL
     [WFOU_HAVE_TAC WLAT_BALL_SCALE
       (MP_TAC o SPECL [`b:A`; `x:B`; `i:int`; `j:int`]) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (l:B ring) (h(b:A)) x:B`) THEN
      WFOU_SIMP_TAC[]]]);;

let WFOU_GAUSS_PIECE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b i j a.
                b IN ring_carrier k /\ ~(b = ring_0 k) /\ nv b = nv p0 zpow i
                    /\
                &0 <= &2 * j + i + n /\ a IN ring_carrier l
                ==> measure_integrable mu
                      (\y. if y IN ring_carrier l /\ ring_sub l y a IN
                          weil_ball (k,l,h,nv,p0,psi,mu) j
                           then psi(ring_mul k b (algebra_norm (k,l) h y)) else
                               Cx(&0)) /\
                    measure_integral mu
                      (\y. if y IN ring_carrier l /\ ring_sub l y a IN
                          weil_ball (k,l,h,nv,p0,psi,mu) j
                           then psi(ring_mul k b (algebra_norm (k,l) h y)) else
                               Cx(&0)) =
                    if a IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                        (k,l,h,nv,p0,psi,mu) (i + j))
                    then Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu)
                        j)) *
                         psi(ring_mul k b (algebra_norm (k,l) h a))
                    else Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  WFOU_HAVE_TAC WFOU_GAUSS_SETUP
   (MP_TAC o SPECL [`b:A`; `i:int`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\y. if y IN ring_carrier (l:B ring) /\ ring_sub l y a IN weil_ball (k:A
         ring,l:B ring,h,nv,p0,psi,mu) j
           then (psi:A->complex)(ring_mul k b (algebra_norm (k,l) h y)) else
               Cx(&0)) =
      weil_n (k,l,h,nv,p0,psi,mu) b (\x. if x IN ring_carrier l /\ ring_sub l x
          a IN weil_ball (k,l,h,nv,p0,psi,mu) j then Cx(&1) else Cx(&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; weil_n; WFOU_MUL_INDICATOR]; ALL_TAC] THEN
    WFOU_HAVE_TAC WFOU_SCHWARTZ_INTEGRABLE MATCH_MP_TAC THEN
    WFOU_USE_TAC WFOU_SCHWARTZ_N THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL WEIL_SCHWARTZ_INDICATOR) THEN WFOU_SIMP_TAC[];
    ALL_TAC] THEN
  WFOU_HAVE_TAC WFOU_INTEGRAL_TRANSLATE
   (MP_TAC o SPECL
     [`\y. if y IN ring_carrier (l:B ring) /\ ring_sub l y a IN weil_ball (k:A
         ring,l:B ring,h,nv,p0,psi,mu) j
           then (psi:A->complex)(ring_mul k b (algebra_norm (k,l) h y)) else
               Cx(&0)`;
      `a:B`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_integral mu
      (\y. if ring_add l a y IN ring_carrier (l:B ring) /\
              ring_sub l (ring_add l a y) a IN weil_ball (k,l,h,nv,p0,psi,mu) j
           then (psi:A->complex)(ring_mul k b (algebra_norm (k,l) h (ring_add l
               a y)))
           else Cx(&0)) =
    measure_integral mu
      (\y. psi(ring_mul k b (algebra_norm (k:A ring,l:B ring) h a)) *
           (if y IN weil_ball (k,l,h,nv,p0,psi,mu) j
            then (\y. psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) a y)))
                y else Cx(&0)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:B->complex) g. (!x. x IN measure_carrier m ==> f x = g x)
                           ==> measure_integral m f = measure_integral m g`)
    THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    WFOU_SIMP_TAC[RING_ADD; RING_RULE
     `ring_sub (l:B ring) (ring_add l a y) a = y:B`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    WFOU_SIMP_TAC[RING_ADD_LDISTRIB; RING_ADD; RING_MUL;
                 COMPLEX_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[WFOU_MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  WFOU_HAVE_TAC WFOU_CHARACTER_INTEGRAL
   (MP_TAC o REWRITE_RULE[] o SPECL
     [`weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`; `\y.
         (psi:A->complex)(ring_mul k b (weil_polar (k:A ring,l:B
         ring,h,nv,p0,psi,mu) a y))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring) /\ (y:B) IN ring_carrier
        (l:B ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      WFOU_SIMP_TAC[RING_ADD_LDISTRIB; RING_ADD; RING_MUL]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `(!y. y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j
         ==> (psi:A->complex)(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) a
             y)) = Cx(&1)) <=>
    a IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball (k,l,h,nv,p0,psi,mu) (i +
        j))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `!y:B. y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j ==>
        weil_polar (k,l,h,nv,p0,psi,mu) y a = weil_polar (k,l,h,nv,p0,psi,mu) a
        y`
     (fun th -> SIMP_TAC[th]) THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    WFOU_USE_TAC WLAT_POLAR_SYM THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_SYM]);;

let WFOU_GAUSS_SUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b i j M t.
                b IN ring_carrier k /\ ~(b = ring_0 k) /\ nv b = nv p0 zpow i
                    /\
                &0 <= &2 * j + i + n /\
                M subgroup_of ring_additive_group l /\ weil_ball
                    (k,l,h,nv,p0,psi,mu) j SUBSET M /\
                FINITE t /\ t SUBSET M /\
                (!x. x IN M ==> ?!a. a IN t /\ ring_sub l x a IN weil_ball
                    (k,l,h,nv,p0,psi,mu) j)
                ==> measure_integrable mu
                      (\y. if y IN M then psi(ring_mul k b (algebra_norm (k,l)
                          h y))
                           else Cx(&0)) /\
                    measure_integral mu
                      (\y. if y IN M then psi(ring_mul k b (algebra_norm (k,l)
                          h y))
                           else Cx(&0)) =
                    Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j)) *
                    vsum t (\a. if a IN weil_dual (k,l,h,nv,p0,psi,mu)
                        (weil_ball (k,l,h,nv,p0,psi,mu) (i + j))
                                then psi(ring_mul k b (algebra_norm (k,l) h a))
                                else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INTRO_TAC "!b i j M t; b b0 nvb le sub bm fin tm tr" THEN
  WFOU_FACTS_TAC WFOU_BALL THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WFOU_SUBGROUP) THEN
  SUBGOAL_THEN `!a:B. a IN t ==> a IN M /\ a IN ring_carrier (l:B ring)`
      ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. if y IN M then (psi:A->complex)(ring_mul k b (algebra_norm (k:A
       ring,l:B ring) h y))
         else Cx(&0)) =
    (\y. vsum t (\a. (\a y. if y IN ring_carrier (l:B ring) /\ ring_sub l y a
        IN weil_ball (k,l,h,nv,p0,psi,mu) j
                            then psi(ring_mul k b (algebra_norm (k,l) h y))
                                else Cx(&0))
                     a y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    CONV_TAC SYM_CONV THEN COND_CASES_TAC THENL
     [REMOVE_THEN "tr" (MP_TAC o SPEC `y:B`) THEN
      ASM_REWRITE_TAC[EXISTS_UNIQUE] THEN
      DISCH_THEN(X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`t:B->bool`; `\a:B. y IN ring_carrier (l:B ring) /\ ring_sub l y a IN
           weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`;
        `\a:B. (psi:A->complex)(ring_mul k b (algebra_norm (k:A ring,l:B ring)
            h (y:B)))`; `a0:B`]
       WFOU_VSUM_UNIQUE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      MP_TAC(ISPECL
       [`t:B->bool`; `\a:B. y IN ring_carrier (l:B ring) /\ ring_sub l y a IN
           weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`;
        `\a:B. (psi:A->complex)(ring_mul k b (algebra_norm (k:A ring,l:B ring)
            h (y:B)))`]
       WFOU_VSUM_NONE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC `~((y:B) IN M)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `y:B = ring_add (l:B ring) a (ring_sub l y a)` SUBST1_TAC
          THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(RING_RULE `ring_add (l:B ring) a (ring_sub l x a) = x:B`)
            THEN
        WFOU_SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN WFOU_SIMP_TAC[] THEN
        ASM SET_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN t
          ==> measure_integrable mu
               (\y. if y IN ring_carrier (l:B ring) /\ ring_sub l y a IN
                   weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j
                    then (psi:A->complex)(ring_mul k b (algebra_norm (k,l) h
                        y))
                    else Cx(&0)) /\
              measure_integral mu
               (\y. if y IN ring_carrier (l:B ring) /\ ring_sub l y a IN
                   weil_ball (k,l,h,nv,p0,psi,mu) j
                    then (psi:A->complex)(ring_mul k b (algebra_norm (k,l) h
                        y))
                    else Cx(&0)) =
              if a IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                  (k,l,h,nv,p0,psi,mu) (i + j))
              then Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j)) *
                   psi(ring_mul k b (algebra_norm (k,l) h a))
              else Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN WFOU_USE_TAC WFOU_GAUSS_PIECE THEN
    WFOU_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mu:B measure_space`;
    `\(a:B) y. if y IN ring_carrier (l:B ring) /\ ring_sub l y a IN weil_ball
        (k:A ring,l:B ring,h,nv,p0,psi,mu) j
               then (psi:A->complex)(ring_mul k b (algebra_norm (k,l) h y))
                   else Cx(&0)`;
    `t:B->bool`] MEASURE_INTEGRAL_VSUM) THEN
  WFOU_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  WFOU_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  WFOU_SIMP_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO]);;

let WFOU_GAUSS_INDEP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b i j M.
                b IN ring_carrier k /\ ~(b = ring_0 k) /\ nv b = nv p0 zpow i
                    /\
                &0 <= &2 * j + i + n /\
                compact_in top M /\ M subgroup_of ring_additive_group l /\
                weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball (k,l,h,nv,p0,psi,mu)
                    (i + j)) SUBSET M
                ==> measure_integral mu
                      (\y. if y IN M then psi(ring_mul k b (algebra_norm (k,l)
                          h y))
                           else Cx(&0)) =
                    measure_integral mu
                      (\y. if y IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                          (k,l,h,nv,p0,psi,mu) (i + j))
                           then psi(ring_mul k b (algebra_norm (k,l) h y)) else
                               Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_HAVE_TAC WFOU_GAUSS_SETUP
   (MP_TAC o SPECL [`b:A`; `i:int`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num`
    (STRIP_ASSUME_TAC o SPEC `i + j:int`) o MATCH_MP WEIL_DUAL_BALL) THEN
  ABBREV_TAC `md = weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
      (k,l,h,nv,p0,psi,mu) (i + j))` THEN
  WFOU_HAVE_TAC WFOU_COSETS_TRANSVERSAL
   (MP_TAC o SPECL [`M:B->bool`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tr")))) THEN
  SUBGOAL_THEN `!x:B. x IN M ==> x IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[WFOU_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN md ==> x IN M) /\ (!x:B. x IN weil_ball (k:A ring,l:B
       ring,h,nv,p0,psi,mu) j ==> x IN M)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  WFOU_HAVE_TAC WFOU_GAUSS_SUM
   (fun th ->
     MP_TAC(SPECL [`b:A`; `i:int`; `j:int`; `M:B->bool`; `t:B->bool`] th) THEN
     MP_TAC(SPECL [`b:A`; `i:int`; `j:int`; `md:B->bool`;
                   `{a:B | a IN t /\ a IN md}`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [WFOU_SIMP_TAC[SUBSET; FINITE_RESTRICT; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REMOVE_THEN "tr" (MP_TAC o SPEC `x:B`) THEN
    WFOU_SIMP_TAC[EXISTS_UNIQUE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "uniq")) THEN
    SUBGOAL_THEN `(a:B) IN md` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_sub (l:B ring) x (ring_sub l x a) IN (md:B->bool)`
      MP_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `md:B->bool`] WFOU_SUBGROUP) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
        ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN `ring_sub (l:B ring) x (ring_sub l x a):B = a`
         (fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC(RING_RULE `ring_sub (l:B ring) x (ring_sub l x a) = a:B`)
            THEN
        ASM_SMT_TAC[SUBSET]];
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN AP_TERM_TAC THEN
  REWRITE_TAC[VSUM_RESTRICT_SET; COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let WEIL_GAUSS_STABLE_RAW = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b i j M.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\ b IN ring_carrier k /\ ~(b = ring_0
       k) /\ nv b = nv p0 zpow i /\
   &0 <= &2 * j + i + n /\ compact_in top M /\ open_in top M /\
   M subgroup_of ring_additive_group l /\
   {y | y IN ring_carrier l /\
        !x. x IN weil_ball (k,l,h,nv,p0,psi,mu) j
            ==> psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) x y)) =
                Cx(&1)} SUBSET M
   ==> measure_integral mu
         (\y. if y IN M then psi(ring_mul k b (algebra_norm (k,l) h y)) else
             Cx(&0)) =
       weil_gauss (k,l,h,nv,p0,psi,mu) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_HAVE_TAC WFOU_GAUSS_SETUP
   (MP_TAC o SPECL [`b:A`; `i:int`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num`
    (STRIP_ASSUME_TAC o SPEC `i + j:int`) o MATCH_MP WEIL_DUAL_BALL) THEN
  SUBGOAL_THEN
   `!M. compact_in top M /\ M subgroup_of ring_additive_group (l:B ring) /\
        weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
            (k,l,h,nv,p0,psi,mu) (i + j)) SUBSET M
        ==> measure_integral mu
              (\y. if y IN M then (psi:A->complex)(ring_mul k b (algebra_norm
                  (k,l) h y))
                   else Cx(&0)) =
            measure_integral mu
              (\y. if y IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                  (k,l,h,nv,p0,psi,mu) (i + j))
                   then psi(ring_mul k b (algebra_norm (k,l) h y)) else
                       Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN WFOU_USE_TAC WFOU_GAUSS_INDEP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j'. i + j + n + &c <= j'
         ==> measure_integral mu
              (\y. if y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (--j')
                   then (psi:A->complex)(ring_mul k b (algebra_norm (k,l) h y))
                   else Cx(&0)) =
             measure_integral mu
              (\y. if y IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                  (k,l,h,nv,p0,psi,mu) (i + j))
                   then psi(ring_mul k b (algebra_norm (k,l) h y)) else
                       Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (--(i + j)
        - n - &c)` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `--j':int <= --(i + j) - n - &c` MP_TAC THENL
     [ASM_INT_ARITH_TAC; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  WFOU_SIMP_TAC[] THEN REWRITE_TAC[weil_gauss] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `j0:int`
     (MP_TAC o SPEC `abs j0 + abs(i + j + n + &c):int`)) THEN
    ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `i + j + n + &c:int` THEN
    ASM_REWRITE_TAC[]]);;

(* the function psi(b N) on the lattice md = dual of ball (i + j), shifted
   by an element z of md *)

let WFOU_GAUSS_SHIFT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b i j z u.
                b IN ring_carrier k /\ ~(b = ring_0 k) /\ nv b = nv p0 zpow i
                    /\
                &0 <= &2 * j + i + n /\
                z IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                    (k,l,h,nv,p0,psi,mu) (i + j)) /\ u IN ring_carrier l
                ==> (if ring_add l z u IN weil_dual (k,l,h,nv,p0,psi,mu)
                    (weil_ball (k,l,h,nv,p0,psi,mu) (i + j))
                     then psi(ring_mul k b (algebra_norm (k,l) h (ring_add l z
                         u)))
                     else Cx(&0)) =
                    psi(ring_mul k b (algebra_norm (k,l) h z)) *
                    (if u IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                        (k,l,h,nv,p0,psi,mu) (i + j))
                     then psi(ring_mul k b (algebra_norm (k,l) h u)) *
                          psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) z
                              u))
                     else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_PSI THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num`
    (STRIP_ASSUME_TAC o SPEC `i + j:int`) o MATCH_MP WEIL_DUAL_BALL) THEN
  MP_TAC(ISPECL [`l:B ring`; `weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu)
      (weil_ball (k,l,h,nv,p0,psi,mu) (i + j))`] WFOU_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  WFOU_SIMP_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  WFOU_SIMP_TAC[RING_ADD_LDISTRIB; RING_ADD; RING_MUL;
               COMPLEX_MUL_ASSOC]);;

(* orthogonality: the sum over a transversal t of md modulo ball j of the
   characters z |-> psi(b B(z,u)) *)

let WFOU_GAUSS_ORTHO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b i j t u.
                b IN ring_carrier k /\ ~(b = ring_0 k) /\ nv b = nv p0 zpow i
                    /\
                &0 <= &2 * j + i + n /\
                FINITE t /\ t SUBSET weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                    (k,l,h,nv,p0,psi,mu) (i + j)) /\
                (!x. x IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                    (k,l,h,nv,p0,psi,mu) (i + j))
                     ==> ?!a. a IN t /\ ring_sub l x a IN weil_ball
                         (k,l,h,nv,p0,psi,mu) j) /\
                u IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                    (k,l,h,nv,p0,psi,mu) (i + j))
                ==> Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j)) *
                    vsum t (\z. psi(ring_mul k b (weil_polar
                        (k,l,h,nv,p0,psi,mu) z u))) =
                    if u IN weil_ball (k,l,h,nv,p0,psi,mu) j
                    then Cx(measure_value mu (weil_dual (k,l,h,nv,p0,psi,mu)
                        (weil_ball (k,l,h,nv,p0,psi,mu) (i + j))))
                    else Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INTRO_TAC "!b i j t u; b b0 nvb le fin sub tr u" THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_FIELD THEN
  WFOU_FACTS_TAC WFOU_PSI THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_FACTS_TAC WFOU_BALL_MEASURE THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_HAVE_TAC WFOU_GAUSS_SETUP
   (MP_TAC o SPECL [`b:A`; `i:int`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "set") ASSUME_TAC))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num`
    (STRIP_ASSUME_TAC o SPEC `i + j:int`) o MATCH_MP WEIL_DUAL_BALL) THEN
  ABBREV_TAC `md = weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
      (k,l,h,nv,p0,psi,mu) (i + j))` THEN
  MP_TAC(ISPECL [`l:B ring`; `md:B->bool`] WFOU_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:B. a IN t ==> a IN md /\ a IN ring_carrier (l:B ring)`
      ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  (* u pairs trivially with ball j *)
  SUBGOAL_THEN
   `!y. y IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j
        ==> (psi:A->complex)(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) y
            u)) = Cx(&1)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(u:B) IN md` THEN
    USE_THEN "set" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM th]) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  (* the sum is an integral over md *)
  SUBGOAL_THEN
   `Cx(measure_value mu (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j)) *
    vsum t (\z. (psi:A->complex)(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu)
        z u))) =
    measure_integral mu
      (\z. if z IN md then (\z. psi(ring_mul k b (weil_polar
          (k,l,h,nv,p0,psi,mu) z u))) z
           else Cx(&0))`
  SUBST1_TAC THENL
   [WFOU_HAVE_TAC WFOU_INTEGRAL_COSET_SUM
     (MP_TAC o SPECL
       [`weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j`; `t:B->bool`;
        `\z. if z IN md
             then (psi:A->complex)(ring_mul k b (weil_polar (k:A ring,l:B
                 ring,h,nv,p0,psi,mu) z u))
             else Cx(&0)`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!a x:B. a IN t /\ x IN ring_carrier (l:B ring) /\ ring_sub l x a IN
           weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j
                ==> x IN md /\ ring_add l a (ring_sub l x a) = x`
      (LABEL_TAC "help") THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN
        MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
         [MATCH_MP_TAC(RING_RULE `ring_add (l:B ring) a (ring_sub l x a) =
             x:B`) THEN
          WFOU_SIMP_TAC[];
          DISCH_THEN(SUBST1_TAC o SYM) THEN
          FIRST_ASSUM(MATCH_MP_TAC o el 3 o CONJUNCTS o
            MATCH_MP WFOU_SUBGROUP) THEN
          CONJ_TAC THENL
           [ASM_SIMP_TAC[];
            UNDISCH_TAC `!x:B. x IN weil_ball (k:A ring,l:B
                ring,h,nv,p0,psi,mu) j ==> x IN md` THEN
            DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN GEN_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
        REWRITE_TAC[SUBSET] THEN WFOU_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`a:B`; `a':B`; `x:B`] THEN STRIP_TAC THEN
        USE_THEN "help" (MP_TAC o SPECL [`a:B`; `x:B`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
        REMOVE_THEN "tr" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`a:B`; `x:B`] THEN STRIP_TAC THEN
        USE_THEN "help" (MP_TAC o SPECL [`a:B`; `x:B`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))] THEN
        WFOU_SIMP_TAC[] THEN
        REMOVE_THEN "eq" (fun th -> GEN_REWRITE_TAC
          (LAND_CONV o RAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
        WFOU_SIMP_TAC[RING_SUB; RING_ADD_LDISTRIB; RING_ADD; RING_MUL;
                      COMPLEX_MUL_RID];
        X_GEN_TAC `x:B` THEN STRIP_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        REMOVE_THEN "tr" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC o CONJUNCT1) THEN
        UNDISCH_TAC
         `!a:B. a IN t ==> ~(ring_sub l x a IN weil_ball (k:A ring,l:B
             ring,h,nv,p0,psi,mu) j)` THEN
        DISCH_THEN(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN AP_TERM_TAC THEN
      MATCH_MP_TAC VSUM_EQ THEN WFOU_SIMP_TAC[]];
    ALL_TAC] THEN
  WFOU_HAVE_TAC WFOU_CHARACTER_INTEGRAL
   (MP_TAC o REWRITE_RULE[] o SPECL
     [`md:B->bool`; `\z. (psi:A->complex)(ring_mul k b (weil_polar (k:A
         ring,l:B ring,h,nv,p0,psi,mu) z u))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier (l:B ring) /\ (y:B) IN ring_carrier
        (l:B ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      WFOU_SIMP_TAC[RING_ADD_LDISTRIB; RING_ADD; RING_MUL]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[] THEN
  WFOU_HAVE_TAC WLAT_BALL_SCALE
   (MP_TAC o SPECL [`b:A`; `u:B`; `i:int`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (i + j) =
      weil_dual (k,l,h,nv,p0,psi,mu) md` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[WLAT_IN_DUAL] THEN WFOU_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `!z:B. z IN md
          ==> (psi:A->complex)(weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) z
              (ring_mul l (h b) u)) =
              psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) z u))`
   (fun th -> SIMP_TAC[th]) THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; WFOU_SIMP_TAC[]]);;

let WFOU_GAUSS_NORM_SQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b i j.
                b IN ring_carrier k /\ ~(b = ring_0 k) /\ nv b = nv p0 zpow i
                    /\
                &0 <= &2 * j + i + n
                ==> weil_gauss (k,l,h,nv,p0,psi,mu) b * cnj(weil_gauss
                    (k,l,h,nv,p0,psi,mu) b) =
                    Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j) *
                       measure_value mu (weil_dual (k,l,h,nv,p0,psi,mu)
                           (weil_ball (k,l,h,nv,p0,psi,mu) (i + j))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_BALL_MEASURE THEN
  WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  WFOU_HAVE_TAC WFOU_GAUSS_SETUP
   (MP_TAC o SPECL [`b:A`; `i:int`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "set") ASSUME_TAC))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num`
    (STRIP_ASSUME_TAC o SPEC `i + j:int`) o MATCH_MP WEIL_DUAL_BALL) THEN
  ABBREV_TAC `md = weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
      (k,l,h,nv,p0,psi,mu) (i + j))` THEN
  MP_TAC(ISPECL [`l:B ring`; `md:B->bool`] WFOU_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `gm = \y. if y IN md then (psi:A->complex)(ring_mul k b (algebra_norm (k:A
       ring,l:B ring) h (y:B)))
             else Cx(&0)` THEN
  WFOU_HAVE_TAC WFOU_COSETS_TRANSVERSAL
   (MP_TAC o SPECL [`md:B->bool`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!a:B. a IN t ==> a IN md /\ a IN ring_carrier (l:B ring)`
      ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  (* the Gauss integral is the integral of gm *)
  SUBGOAL_THEN `weil_gauss (k:A ring,l:B ring,h,nv,p0,psi,mu) b =
      measure_integral mu (gm:B->complex)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [EXPAND_TAC "gm" THEN CONV_TAC SYM_CONV THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                  `psi:A->complex`; `mu:B measure_space`; `n:int`;
                  `top:B topology`; `b:A`; `i:int`; `j:int`; `md:B->bool`]
      WEIL_GAUSS_STABLE_RAW) THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  (* and mu(ball j) times the sum of gm over t *)
  WFOU_HAVE_TAC WFOU_GAUSS_SUM
   (MP_TAC o SPECL [`b:A`; `i:int`; `j:int`; `md:B->bool`; `t:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sum" o SYM)) THEN
  (* G = psi(b N z) * J z for z in t *)
  ABBREV_TAC
   `jz = \z:B. measure_integral mu
                (\u. if u IN md
                     then (psi:A->complex)(ring_mul k b (algebra_norm (k:A
                         ring,l:B ring) h u)) *
                          psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) z
                              u))
                     else Cx(&0))` THEN
  SUBGOAL_THEN
   `!z:B. z IN t
          ==> measure_integrable mu
               (\u. if u IN md
                    then (psi:A->complex)(ring_mul k b (algebra_norm (k:A
                        ring,l:B ring) h u)) *
                         psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) z
                             u))
                    else Cx(&0)) /\
              measure_integral mu (gm:B->complex) =
              psi(ring_mul k b (algebra_norm (k,l) h z)) * jz z`
  (LABEL_TAC "perz") THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!u. u IN measure_carrier mu
          ==> (gm:B->complex)(ring_add l z u) =
              psi(ring_mul k b (algebra_norm (k:A ring,l:B ring) h z)) *
              (\u. if u IN md
                   then psi(ring_mul k b (algebra_norm (k,l) h u)) *
                        psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) z u))
                   else Cx(&0)) u`
    (MP_TAC o MATCH_MP MEASURE_INTEGRAL_EQ_ON) THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:B` THEN DISCH_TAC THEN
      EXPAND_TAC "gm" THEN EXPAND_TAC "md" THEN
      WFOU_USE_TAC WFOU_GAUSS_SHIFT THEN WFOU_SIMP_TAC[];
      ALL_TAC] THEN
    WFOU_HAVE_TAC WFOU_INTEGRAL_TRANSLATE
     (MP_TAC o SPECL [`gm:B->complex`; `z:B`]) THEN
    WFOU_SIMP_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)])
    THEN REWRITE_TAC[WFOU_MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
    EXPAND_TAC "jz" THEN REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\u. if u IN md
           then (psi:A->complex)(ring_mul k b (algebra_norm (k:A ring,l:B ring)
               h u)) *
                psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) z u))
           else Cx(&0)) =
      (\u. cnj(psi(ring_mul k b (algebra_norm (k,l) h z))) *
           (\u. psi(ring_mul k b (algebra_norm (k,l) h z)) *
                (if u IN md
                 then psi(ring_mul k b (algebra_norm (k,l) h u)) *
                      psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) z u))
                 else Cx(&0))) u)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_ASSOC] THEN
      WFOU_SIMP_TAC[RING_MUL; COMPLEX_MUL_LID];
      MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_COMPLEX_LMUL]
       `measure_integrable m (f:B->complex)
        ==> measure_integrable m (\x. a * f x)`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* G * cnj G = mu(ball j) * sum of the J z *)
  SUBGOAL_THEN
   `measure_integral mu (gm:B->complex) *
    cnj(measure_integral mu gm) =
    Cx(measure_value mu (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j)) *
        vsum t (jz:B->complex)`
  SUBST1_TAC THENL
   [REMOVE_THEN "sum" (fun th -> GEN_REWRITE_TAC
      (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
    WFOU_SIMP_TAC[CNJ_MUL; CNJ_CX; CNJ_VSUM] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `s * g = r ==> g * c * s = c * r:complex`) THEN
    WFOU_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "perz" (MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN EXPAND_TAC "gm" THEN
    WFOU_SIMP_TAC[COMPLEX_MUL_ASSOC; RING_MUL; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  (* exchange the sum with the integral, then orthogonality *)
  MP_TAC(ISPECL
   [`mu:B measure_space`;
    `\(z:B) u. if u IN md
               then (psi:A->complex)(ring_mul k b (algebra_norm (k:A ring,l:B
                   ring) h u)) *
                    psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu) z u))
               else Cx(&0)`;
    `t:B->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [WFOU_SIMP_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `vsum t (\z:B. measure_integral mu
                   (\u. if u IN md
                        then (psi:A->complex)(ring_mul k b (algebra_norm (k:A
                            ring,l:B ring) h u)) *
                             psi(ring_mul k b (weil_polar (k,l,h,nv,p0,psi,mu)
                                 z u))
                        else Cx(&0))) =
    vsum t (jz:B->complex)`
  SUBST1_TAC THENL
   [EXPAND_TAC "jz" THEN REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM WFOU_MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  SUBGOAL_THEN
   `!u. u IN measure_carrier mu
        ==> Cx(measure_value mu (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu)
            j)) *
            vsum t (\z:B. if u IN md
                          then (psi:A->complex)(ring_mul k b (algebra_norm (k:A
                              ring,l:B ring) h u)) *
                               psi(ring_mul k b (weil_polar
                                   (k,l,h,nv,p0,psi,mu) z u))
                          else Cx(&0)) =
            (\u. if u IN weil_ball (k,l,h,nv,p0,psi,mu) j then Cx(measure_value
                mu md)
                 else vec 0) u`
  (SUBST1_TAC o CONJUNCT2 o MATCH_MP MEASURE_INTEGRAL_EQ_ON) THENL
   [ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN X_GEN_TAC `u:B` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(u:B) IN md` THEN ASM_REWRITE_TAC[] THENL
     [WFOU_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
      SUBGOAL_THEN
       `Cx(measure_value mu (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j)) *
        vsum t (\z:B. (psi:A->complex)(ring_mul k b (weil_polar
            (k,l,h,nv,p0,psi,mu) z u))) =
        if u IN weil_ball (k,l,h,nv,p0,psi,mu) j then Cx(measure_value mu
            (md:B->bool))
        else Cx(&0)`
      MP_TAC THENL
       [EXPAND_TAC "md" THEN WFOU_USE_TAC WFOU_GAUSS_ORTHO THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN
         `(psi:A->complex)(ring_mul k b (algebra_norm (k:A ring,l:B ring) h
             (u:B))) = Cx(&1)`
        SUBST1_TAC THENL [WFOU_SIMP_TAC[]; CONV_TAC COMPLEX_RING];
        CONV_TAC COMPLEX_RING];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  WFOU_SIMP_TAC[MEASURE_INTEGRAL_INDICATOR_CONST; COMPLEX_CMUL; CX_MUL]);;

let WEIL_GAUSS_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top b.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\ weil_selfdual (k,l,h,nv,p0,psi,mu)
       /\ b IN ring_carrier k /\ ~(b = ring_0 k)
   ==> norm(weil_gauss (k,l,h,nv,p0,psi,mu) b) = inv(nv b) /\
       weil_gauss (k,l,h,nv,p0,psi,mu) (ring_neg k b) = cnj(weil_gauss
           (k,l,h,nv,p0,psi,mu) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_FIELD THEN
  WFOU_FACTS_TAC WFOU_PSI THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  SUBGOAL_THEN `?i. (nv:A->real) b = nv p0 zpow i`
   (X_CHOOSE_TAC `i:int`) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `j:int = abs i + abs n` THEN
  SUBGOAL_THEN `&0:int <= &2 * j + i + n` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num`
    (STRIP_ASSUME_TAC o SPEC `i + j:int`) o MATCH_MP WEIL_DUAL_BALL) THEN
  CONJ_TAC THENL
   [WFOU_HAVE_TAC WFOU_GAUSS_NORM_SQ
     (MP_TAC o SPECL [`b:A`; `i:int`; `j:int`]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] THEN
    SUBGOAL_THEN
     `measure_value mu (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j) *
         measure_value mu (weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
         (k,l,h,nv,p0,psi,mu) (i + j))) =
      inv((nv:A->real) p0 zpow i) pow 2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `weil_selfdual (k:A ring,l:B ring,h,nv,p0,psi,mu)` THEN
         REWRITE_TAC[weil_selfdual] THEN
      SUBGOAL_THEN
       `measure_value mu (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (&0)) *
           measure_value mu (weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
           (k,l,h,nv,p0,psi,mu) (&0))) =
        measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) (i + j)) *
            measure_value mu (weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
            (k,l,h,nv,p0,psi,mu) (i + j)))`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      WFOU_HAVE_TAC WFOU_BALL_SCALE
       (fun th -> SUBST1_TAC(SPEC `j:int` th) THEN
                  SUBST1_TAC(SPEC `i + j:int` th)) THEN
      SUBGOAL_THEN
       `(nv:A->real) p0 zpow (&2 * (i + j)) =
        nv p0 zpow (&2 * j) * nv p0 zpow i * nv p0 zpow i`
      SUBST1_TAC THENL
       [WFOU_SIMP_TAC[GSYM REAL_ZPOW_ADD] THEN AP_TERM_TAC THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (nv:A->real) p0 zpow i` MP_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= x /\ &0 <= y /\ abs x = abs y ==> x = y`) THEN
    WFOU_SIMP_TAC[NORM_POS_LE; REAL_LE_INV_EQ; REAL_LT_IMP_LE;
                 REAL_EQ_SQUARE_ABS];
    ALL_TAC] THEN
  (* the value at -b *)
  WFOU_HAVE_TAC WFOU_GAUSS_SETUP
   (fun th ->
      MP_TAC(SPECL [`b:A`; `i:int`; `j:int`] th) THEN
      MP_TAC(SPECL [`ring_neg (k:A ring) b:A`; `i:int`; `j:int`] th)) THEN
  WFOU_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; ABSOLUTE_VALUE_NEG] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `md = weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
      (k,l,h,nv,p0,psi,mu) (i + j))` THEN
  WFOU_HAVE_TAC WFOU_COSETS_TRANSVERSAL
   (MP_TAC o SPECL [`md:B->bool`; `j:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                `psi:A->complex`; `mu:B measure_space`; `n:int`;
                `top:B topology`; `ring_neg (k:A ring) b:A`; `i:int`; `j:int`;
                `md:B->bool`] WEIL_GAUSS_STABLE_RAW) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                `psi:A->complex`; `mu:B measure_space`; `n:int`;
                `top:B topology`; `b:A`; `i:int`; `j:int`; `md:B->bool`]
    WEIL_GAUSS_STABLE_RAW) THEN
  WFOU_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; ABSOLUTE_VALUE_NEG; SUBSET_REFL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  WFOU_HAVE_TAC WFOU_GAUSS_SUM
   (fun th ->
      MP_TAC(SPECL [`b:A`; `i:int`; `j:int`; `md:B->bool`; `t:B->bool`]
        th) THEN
      MP_TAC(SPECL [`ring_neg (k:A ring) b:A`; `i:int`; `j:int`; `md:B->bool`;
                    `t:B->bool`] th)) THEN
  WFOU_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; ABSOLUTE_VALUE_NEG] THEN
  SUBGOAL_THEN `weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j SUBSET md`
      ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  WFOU_SIMP_TAC[CNJ_MUL; CNJ_CX; CNJ_VSUM] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[WFOU_SUBGROUP]; ALL_TAC] THEN
  WFOU_SIMP_TAC[RING_MUL_LNEG; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss identity in raw form.                                           *)
(* ------------------------------------------------------------------------- *)

(* the raw transform of f in terms of a transversal *)

let WFOU_TRANSFORM_FORMULA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !i j (f:B->complex) t y.
                i <= j /\
                (!x. ~(x IN weil_ball (k,l,h,nv,p0,psi,mu) i) ==> f x = Cx(&0))
                    /\
                (!x z. x IN ring_carrier l /\ z IN weil_ball
                    (k,l,h,nv,p0,psi,mu) j
                       ==> f(ring_add l x z) = f x) /\
                FINITE t /\ t SUBSET weil_ball (k,l,h,nv,p0,psi,mu) i /\
                (!x. x IN weil_ball (k,l,h,nv,p0,psi,mu) i
                     ==> ?!a. a IN t /\ ring_sub l x a IN weil_ball
                         (k,l,h,nv,p0,psi,mu) j) /\
                y IN ring_carrier l
                ==> measure_integral mu (\z. f z * psi(weil_polar
                    (k,l,h,nv,p0,psi,mu) y z)) =
                    if y IN weil_dual (k,l,h,nv,p0,psi,mu) (weil_ball
                        (k,l,h,nv,p0,psi,mu) j)
                    then Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu)
                        j)) *
                         vsum t (\a. f a * psi(weil_polar (k,l,h,nv,p0,psi,mu)
                             y a))
                    else Cx(&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  INTRO_TAC "!i j f t y; le zero per fin sub tr y" THEN
  WFOU_FACTS_TAC WFOU_PSI THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_FACTS_TAC WFOU_POLAR THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    WFOU_USE_TAC WFOU_TRANSFORM_SUPPORT THEN EXISTS_TAC `j:int` THEN
    ASM_REWRITE_TAC[]] THEN
  WFOU_HAVE_TAC WFOU_INTEGRAL_COSETS
   (MP_TAC o SPECL
     [`i:int`; `j:int`; `\z. (f:B->complex) z * psi(weil_polar (k:A ring,l:B
         ring,h,nv,p0,psi,mu) y z)`;
      `t:B->bool`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [WFOU_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `u:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(psi:A->complex)(weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu)
      y u) = Cx(&1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) y u =
       weil_polar (k,l,h,nv,p0,psi,mu) u y` SUBST1_TAC THENL
     [WFOU_USE_TAC WLAT_POLAR_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `y IN weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
        (k,l,h,nv,p0,psi,mu) j)` THEN REWRITE_TAC[WLAT_IN_DUAL] THEN
    WFOU_SIMP_TAC[];
    WFOU_SIMP_TAC[COMPLEX_MUL_RID]]);;

(* completing the square *)

let WFOU_QUAD_COMPLETE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b u y.
                b IN ring_carrier k /\ ~(b = ring_0 k) /\ u IN ring_carrier l
                    /\ y IN ring_carrier l
                ==> psi(ring_mul k b
                          (algebra_norm (k,l) h (ring_add l (ring_mul l
                              (h(ring_inv k b)) u)
                                           y))) *
                    psi(ring_neg k (ring_div k (algebra_norm (k,l) h u) b)) =
                    psi(ring_mul k b (algebra_norm (k,l) h y)) * psi(weil_polar
                        (k,l,h,nv,p0,psi,mu) u y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_FIELD THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  WFOU_HAVE_TAC WFOU_HINV (MP_TAC o SPEC `b:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `b' = ring_inv (k:A ring) (b:A)` THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,l:B ring) h (u:B) IN ring_carrier (k:A ring) /\
       algebra_norm (k:A ring,l:B ring) h (y:B) IN ring_carrier (k:A ring) /\
       weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) u y IN ring_carrier (k:A
       ring)`
  STRIP_ASSUME_TAC THENL [WFOU_SIMP_TAC[]; ALL_TAC] THEN
  WFOU_SIMP_TAC[RING_MUL; ring_div] THEN
  SUBGOAL_THEN
   `ring_mul k b
      (ring_add k
        (ring_add k (ring_mul k (ring_mul k b' b') (algebra_norm (k:A ring,l:B
            ring) h (u:B)))
                    (algebra_norm (k,l) h (y:B)))
        (ring_mul k b' (weil_polar (k,l,h,nv,p0,psi,mu) u y))) =
    ring_add k
      (ring_add k (ring_mul k b' (algebra_norm (k,l) h u)) (ring_mul k b
          (algebra_norm (k,l) h y)))
      (weil_polar (k,l,h,nv,p0,psi,mu) u y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (k:A ring) b b' = ring_1 k
      ==> ring_mul k b
           (ring_add k (ring_add k (ring_mul k (ring_mul k b' b') nu) ny)
                       (ring_mul k b' buy)) =
          ring_add k (ring_add k (ring_mul k b' nu) (ring_mul k b ny))
                     buy:A`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (algebra_norm (k:A ring,l:B ring) h (u:B)) b' = ring_mul k b'
       (algebra_norm (k,l) h u)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  WFOU_SIMP_TAC[RING_ADD; RING_MUL] THEN
  SUBGOAL_THEN
   `cnj((psi:A->complex)(ring_mul k b' (algebra_norm (k:A ring,l:B ring) h
       (u:B)))) *
    psi(ring_mul k b' (algebra_norm (k,l) h u)) = Cx(&1)`
  MP_TAC THENL [WFOU_SIMP_TAC[RING_MUL]; CONV_TAC COMPLEX_RING]);;

(* psi(-N(w + u)/b) does not depend on a small u *)

let WFOU_QUAD_PERIODIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !b ib m j w u.
                b IN ring_carrier k /\ ~(b = ring_0 k) /\ nv b = nv p0 zpow ib
                    /\
                w IN weil_ball (k,l,h,nv,p0,psi,mu) m /\ u IN weil_ball
                    (k,l,h,nv,p0,psi,mu) j /\
                --n <= --ib + &2 * j /\ --n <= --ib + (m + j)
                ==> psi(ring_neg k
                          (ring_div k (algebra_norm (k,l) h (ring_add l w u))
                              b)) =
                    psi(ring_neg k (ring_div k (algebra_norm (k,l) h w) b))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_FIELD THEN WFOU_FACTS_TAC WFOU_PSI THEN
  WFOU_FACTS_TAC WFOU_BALL THEN WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  WFOU_HAVE_TAC WFOU_HINV (MP_TAC o SPEC `b:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ib:int`) THEN REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ABBREV_TAC `b' = ring_inv (k:A ring) (b:A)` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier (l:B ring) /\ (u:B) IN ring_carrier (l:B
      ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_norm (k:A ring,l:B ring) h (w:B) IN ring_carrier (k:A ring) /\
       algebra_norm (k:A ring,l:B ring) h (u:B) IN ring_carrier (k:A ring) /\
       weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) w u IN ring_carrier (k:A
       ring)`
  STRIP_ASSUME_TAC THENL [WFOU_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:A->complex)(ring_mul k b' (algebra_norm (k:A ring,l:B ring) h (u:B)))
       = Cx(&1) /\
    psi(ring_mul k b' (weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) w u)) =
        Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN WFOU_USE_TAC WFOU_PSI_SMALL THENL
     [MAP_EVERY EXISTS_TAC [`--ib:int`; `&2 * j:int`];
      MAP_EVERY EXISTS_TAC [`--ib:int`; `m + j:int`]] THEN
    WFOU_SIMP_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  WFOU_SIMP_TAC[ring_div; RING_ADD_RDISTRIB; RING_ADD; RING_MUL;
               RING_NEG_ADD; RING_NEG] THEN
  SUBGOAL_THEN
   `ring_mul k (algebra_norm (k:A ring,l:B ring) h (u:B)) b' = ring_mul k b'
       (algebra_norm (k,l) h u) /\
    ring_mul k (weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) w u) b' =
        ring_mul k b' (weil_polar (k,l,h,nv,p0,psi,mu) w u)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    WFOU_SIMP_TAC[RING_MUL; CNJ_CX; COMPLEX_MUL_RID]]);;

let WEIL_GAUSS_OPERATOR_RAW = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f b x.
   weil_datum (k,l,h,nv,p0,psi,mu) n top /\ weil_schwartz (k,l,h,nv,p0,psi,mu)
       f /\ b IN ring_carrier k /\ ~(b = ring_0 k) /\ x IN ring_carrier l
   ==> measure_integral mu
         (\y. psi(ring_mul k b (algebra_norm (k,l) h y)) *
              measure_integral mu (\z. f z * psi(weil_polar
                  (k,l,h,nv,p0,psi,mu) y z)) *
              psi(weil_polar (k,l,h,nv,p0,psi,mu) x y)) =
       weil_gauss (k,l,h,nv,p0,psi,mu) b *
       measure_integral mu
         (\z. f z * psi(ring_neg k
                         (ring_div k (algebra_norm (k,l) h (ring_add l x z))
                             b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFOU_FACTS_TAC WFOU_HAAR THEN WFOU_FACTS_TAC WFOU_FIELD THEN
  WFOU_FACTS_TAC WFOU_PSI THEN WFOU_FACTS_TAC WFOU_BALL THEN
  WFOU_FACTS_TAC WFOU_POLAR THEN
  WFOU_FACTS_TAC WFOU_NT THEN
  WFOU_HAVE_TAC WFOU_HINV (MP_TAC o SPEC `b:A`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ib. (nv:A->real) b = nv p0 zpow ib`
   (X_CHOOSE_TAC `ib:int`) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ib:int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?ix. x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) ix`
      (X_CHOOSE_TAC `ix:int`) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  WFOU_HAVE_TAC WFOU_SCHWARTZ_COSETS (MP_TAC o SPEC `f:B->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:int` (X_CHOOSE_THEN `j0:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "all")))) THEN
  ABBREV_TAC `m:int = --(abs i + abs ix)` THEN
  ABBREV_TAC `jg:int = abs ib + abs n` THEN
  ABBREV_TAC
   `j:int = abs j0 + abs i + abs ix + &2 * abs ib + &2 * abs n` THEN
  REMOVE_THEN "all" (MP_TAC o SPEC `j:int`) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `!a:B. a IN t ==> a IN weil_ball (k:A ring,l:B
      ring,h,nv,p0,psi,mu) i /\ a IN ring_carrier (l:B ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:num` (LABEL_TAC "dual") o
    MATCH_MP WEIL_DUAL_BALL) THEN
  USE_THEN "dual" (STRIP_ASSUME_TAC o SPEC `j:int`) THEN
  ABBREV_TAC `md = weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
      (k,l,h,nv,p0,psi,mu) j)` THEN
  MP_TAC(ISPECL [`l:B ring`; `md:B->bool`] WFOU_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `gm = \y. if y IN md then (psi:A->complex)(ring_mul k b (algebra_norm (k:A
       ring,l:B ring) h (y:B)))
             else Cx(&0)` THEN
  (* the Gauss integral over md *)
  SUBGOAL_THEN
   `measure_integrable mu (gm:B->complex) /\
    measure_integral mu gm = weil_gauss (k:A ring,l:B ring,h,nv,p0,psi,mu) b`
  STRIP_ASSUME_TAC THENL
   [WFOU_HAVE_TAC WFOU_GAUSS_SETUP
     (MP_TAC o SPECL [`b:A`; `ib:int`; `jg:int`]) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `weil_dual (k:A ring,l:B ring,h,nv,p0,psi,mu) (weil_ball
        (k,l,h,nv,p0,psi,mu) (ib + jg)) SUBSET md` ASSUME_TAC THENL
     [EXPAND_TAC "md" THEN REWRITE_TAC[SUBSET; WLAT_IN_DUAL] THEN
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `ib + jg:int <= j` MP_TAC THENL
       [ASM_INT_ARITH_TAC; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [WFOU_HAVE_TAC WFOU_COSETS_TRANSVERSAL
       (MP_TAC o SPECL [`md:B->bool`; `jg:int`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t2:B->bool` STRIP_ASSUME_TAC) THEN
      WFOU_HAVE_TAC WFOU_GAUSS_SUM
       (MP_TAC o SPECL [`b:A`; `ib:int`; `jg:int`; `md:B->bool`;
                        `t2:B->bool`]) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_INT_ARITH_TAC; ASM SET_TAC[]];
        EXPAND_TAC "gm" THEN SIMP_TAC[]];
      EXPAND_TAC "gm" THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
                    `psi:A->complex`; `mu:B measure_space`; `n:int`;
                    `top:B topology`; `b:A`; `ib:int`; `jg:int`;
                    `md:B->bool`] WEIL_GAUSS_STABLE_RAW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  (* the right side *)
  SUBGOAL_THEN
   `measure_integral mu
     (\z. (f:B->complex) z *
          psi(ring_neg k (ring_div k (algebra_norm (k:A ring,l:B ring) h
              (ring_add l x z)) b))) =
    Cx(measure_value mu (weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) j)) *
    vsum t (\a. f a * psi(ring_neg k (ring_div k (algebra_norm (k,l) h
        (ring_add l x a)) b)))`
  SUBST1_TAC THENL
   [WFOU_HAVE_TAC WFOU_INTEGRAL_COSETS
     (MP_TAC o SPECL
       [`i:int`; `j:int`;
        `\z. (f:B->complex) z *
             psi(ring_neg k (ring_div k (algebra_norm (k:A ring,l:B ring) h
                 (ring_add l x z)) b))`;
        `t:B->bool`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [WFOU_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z:B`; `u:B`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `z IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i` THENL
     [ALL_TAC; WFOU_SIMP_TAC[COMPLEX_MUL_LZERO]] THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier (l:B ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (l:B ring) x (ring_add l z u):B = ring_add l (ring_add l x z) u`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_ASSOC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(psi:A->complex)
        (ring_neg k (ring_div k (algebra_norm (k:A ring,l:B ring) h (ring_add l
            (ring_add l x z) u)) b)) =
      psi(ring_neg k (ring_div k (algebra_norm (k,l) h (ring_add l x z)) b))`
    SUBST1_TAC THENL
     [WFOU_USE_TAC WFOU_QUAD_PERIODIC THEN
      MAP_EVERY EXISTS_TAC [`ib:int`; `m:int`; `j:int`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `x IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) m /\ z
           IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) m` MP_TAC THENL
         [SUBGOAL_THEN `m:int <= ix /\ m <= i` MP_TAC THENL
           [ASM_INT_ARITH_TAC; ASM_SMT_TAC[]];
          WFOU_SIMP_TAC[]];
        ASM_INT_ARITH_TAC;
        ASM_INT_ARITH_TAC];
      WFOU_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the left side: the integrand on the carrier *)
  SUBGOAL_THEN
   `!y. y IN measure_carrier mu
        ==> (psi:A->complex)(ring_mul k b (algebra_norm (k:A ring,l:B ring) h
            y)) *
            measure_integral mu (\z. (f:B->complex) z * psi(weil_polar
                (k,l,h,nv,p0,psi,mu) y z)) *
            psi(weil_polar (k,l,h,nv,p0,psi,mu) x y) =
            vsum t (\a. (\a y. (Cx(measure_value mu (weil_ball
                (k,l,h,nv,p0,psi,mu) j)) * f a *
                                psi(ring_neg k
                                  (ring_div k (algebra_norm (k,l) h (ring_add l
                                      x a)) b))) *
                               gm(ring_add l
                                   (ring_mul l (h(ring_inv k b))
                                               (ring_add l x a)) y))
                        a y)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    WFOU_HAVE_TAC WFOU_TRANSFORM_FORMULA
     (MP_TAC o SPECL
       [`i:int`; `j:int`; `f:B->complex`; `t:B->bool`; `y:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `!a:B. a IN t
            ==> ring_mul (l:B ring) (h(ring_inv (k:A ring) (b:A))) (ring_add l
                x a) IN md`
    ASSUME_TAC THENL
     [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_add l x a IN weil_ball (k:A ring,l:B
          ring,h,nv,p0,psi,mu) m` ASSUME_TAC THENL
       [SUBGOAL_THEN `m:int <= ix /\ m <= i` MP_TAC THENL
         [ASM_INT_ARITH_TAC; ASM_MESON_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l (h(ring_inv k (b:A))) (ring_add l x a) IN
        weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) (--ib + m)`
      ASSUME_TAC THENL
       [WFOU_HAVE_TAC WLAT_BALL_SCALE
         (MP_TAC o SPECL [`ring_inv (k:A ring) (b:A)`; `ring_add (l:B ring) x
             a:B`;
                          `--ib:int`; `m:int`]) THEN
        WFOU_SIMP_TAC[RING_ADD];
        ALL_TAC] THEN
      SUBGOAL_THEN `--j - n:int <= --ib + m` ASSUME_TAC THENL
       [ASM_INT_ARITH_TAC; ASM_MESON_TAC[SUBSET]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN EXPAND_TAC "gm" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [TRANS_TAC EQ_TRANS
       `vsum t (\a. (psi:A->complex)(ring_mul k b (algebra_norm (k:A ring,l:B
           ring) h (y:B))) *
                    (Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j)) *
                     (f:B->complex) a * psi(weil_polar (k,l,h,nv,p0,psi,mu) y
                         a)) *
                    psi(weil_polar (k,l,h,nv,p0,psi,mu) x y))` THEN
      CONJ_TAC THENL
       [WFOU_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL];
        ALL_TAC] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_add (l:B ring) (ring_mul l (h(ring_inv (k:A ring) (b:A)))
           (ring_add l x a)) y
        IN md`
       (fun th -> REWRITE_TAC[th])
      THENL [WFOU_SIMP_TAC[]; ALL_TAC] THEN
      WFOU_HAVE_TAC WFOU_QUAD_COMPLETE
       (MP_TAC o SPECL [`b:A`; `ring_add (l:B ring) x a:B`; `y:B`]) THEN
      WFOU_SIMP_TAC[RING_ADD] THEN
      SUBGOAL_THEN `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) a y =
          weil_polar (k,l,h,nv,p0,psi,mu) y a` SUBST1_TAC THENL
       [WFOU_USE_TAC WLAT_POLAR_SYM THEN WFOU_SIMP_TAC[]; ALL_TAC] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0] THEN
      SUBGOAL_THEN
       `~(ring_add (l:B ring) (ring_mul l (h(ring_inv (k:A ring) (b:A)))
           (ring_add l x a)) y
          IN md)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT2 o MATCH_MP MEASURE_INTEGRAL_EQ_ON) THEN
  SUBGOAL_THEN
   `!a:B. a IN t
          ==> ring_mul l (h(ring_inv (k:A ring) (b:A))) (ring_add l x a) IN
              ring_carrier (l:B ring)`
  ASSUME_TAC THENL [WFOU_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN t
          ==> measure_integrable mu
               (\y. (gm:B->complex)
                    (ring_add l (ring_mul l (h(ring_inv k (b:A)))
                                            (ring_add l x a)) y)) /\
              measure_integral mu
               (\y. gm(ring_add l (ring_mul l (h(ring_inv k b))
                                              (ring_add l x a)) y)) =
              weil_gauss (k:A ring,l:B ring,h,nv,p0,psi,mu) b`
  (LABEL_TAC "trl") THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    WFOU_HAVE_TAC WFOU_INTEGRAL_TRANSLATE
     (MP_TAC o SPECL
       [`gm:B->complex`;
        `ring_mul (l:B ring) (h(ring_inv (k:A ring) (b:A))) (ring_add l x
            a):B`]) THEN
    WFOU_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mu:B measure_space`;
    `\(a:B) y. (Cx(measure_value mu (weil_ball (k:A ring,l:B
        ring,h,nv,p0,psi,mu) j)) * (f:B->complex) a *
                psi(ring_neg k (ring_div k (algebra_norm (k,l) h (ring_add l x
                    a)) b))) *
               (gm:B->complex)
               (ring_add l (ring_mul l (h(ring_inv k b)) (ring_add l x a))
                           y)`;
    `t:B->bool`] MEASURE_INTEGRAL_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_COMPLEX_LMUL]
     `measure_integrable m (f:B->complex)
      ==> measure_integrable m (\x. a * f x)`) THEN
    WFOU_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[WFOU_MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  TRANS_TAC EQ_TRANS
   `vsum t (\a:B. weil_gauss (k:A ring,l:B ring,h,nv,p0,psi,mu) b *
                  Cx(measure_value mu (weil_ball (k,l,h,nv,p0,psi,mu) j)) *
                  (f:B->complex) a *
                  psi(ring_neg k
                       (ring_div k (algebra_norm (k,l) h (ring_add l x a))
                           b)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "trl" (MP_TAC o SPEC `a:B`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL]]);;

the_interface := weilfourier_saved_interface;;
