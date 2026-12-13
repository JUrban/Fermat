(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the concrete *)
(* theta kernel datum, part 9: Poisson summation on the adeles of the        *)
(* quadratic extension and Weil's argument; the tuple of the constants of    *)
(* FLT/thetakernel.ml is a theta kernel datum.                               *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k (the     *)
(* inclusion is I), k without real embedding, chi a Hecke character of m of  *)
(* finite order. Notation of this header: A = adele_ring k, A_m =            *)
(* adele_ring m, S, act, ev, eps = theta_weil_space (k,m), theta_weil_act    *)
(* (k,m), theta_weil_ev (k,m), theta_weil_eps (k,m); T(f) = theta_sum m f,   *)
(* the sum of f over the principal adeles of m; Nm = idelic_norm (k,m) I, j  *)
(* = adele_transport (k,m) I, Tr = adelic_trace (k,m) I, psi =               *)
(* standard_adelic_character k; n(b) = [1 b; 0 1], d(u) = [u 0; 0 1 / u],    *)
(* w = [0 1; -1 0], dg(t) = [t 0; 0 1]; a matrix g over k acts through the   *)
(* pair (g,1) with the entries taken by adele_map k.                         *)
(*                                                                           *)
(* The four statements:                                                      *)
(* THETA_WEIL_WEYL_CONSTANT                                                  *)
(*     There is a constant c, not 0, with T(ev (act (w,1) v)) = c * T(ev v)  *)
(*     for all v in S.                                                       *)
(* THETA_WEIL_K6_RATIONAL                                                    *)
(*     T(ev (act p v)) = T(ev v) for the rational pairs p (clause K6 of the  *)
(*     datum, second half).                                                  *)
(* THETA_WEIL_K5_PRINCIPAL                                                   *)
(*     eps is 1 at the principal ideles of k (the third conjunct of clause   *)
(*     K5).                                                                  *)
(* THETA_KERNEL_DATUM_EXISTS                                                 *)
(*     (S,act,ev,eps,theta_weil_vector (k,m) chi,theta_weil_level (k,m) chi, *)
(*     theta_weil_bad (k,m) chi) is a theta_kernel_datum (k,m) chi.          *)
(*                                                                           *)
(* Further theorems (all under the standing hypotheses):                     *)
(* TPSN_THETA_SUM_UNIPOTENT, TPSN_EV_DIAGONAL, TPSN_THETA_SUM_DIAGONAL,      *)
(* TPSN_THETA_SUM_TORUS                                                      *)
(*     T is invariant under n(b), b in k (K2: psi is 1 on k); for an idele z *)
(*     of k, ev (act (d(z),1) v) x = eps(1 / z) * sqrt |j z| * ev v (x *     *)
(*     j z) ((d(z),1) = (sc(1 / z),j(1 / z))                                 *)
(*     (dg(z z),j z), K1, K4, K3); so T(ev (act (d(u),1) v)) = eps(1 / u) *  *)
(*     T(ev v) for u in k^x; T(ev (act (dg(N y),y) v)) = T(ev v) for y in    *)
(*     m^x (K3: the idele norm of a principal idele is 1, and x |-> x y      *)
(*     permutes m).                                                          *)
(* TPSN_POSITIVE_VECTOR                                                      *)
(*     There is v in S with T(ev v) not 0: the Gaussian (0,1,1) at every     *)
(*     place and the indicator of the integers at every prime; its values    *)
(*     are real and not negative, and positive at 1.                         *)
(* TPSN_MULTIPLIER_MUL, _GENERATORS, _BRUHAT, _WEYL_UNIPOTENT_WEYL           *)
(*     "c is a multiplier of g in SL2(k)": T(ev (act (g,1) v)) = c * T(ev v) *)
(*     for all v in S. Multipliers multiply (K1); n(b) has 1, d(u) has       *)
(*     eps(1 / u), w has kw if (W): T(ev (act (w,1) v)) = kw * T(ev v) for   *)
(*     all v in S; by the Bruhat normal form [a b; c d] has eps(1 / a) if c  *)
(*     = 0 and eps(-c) * kw otherwise; w n(u) w = [-1 0; u -1] has kw * kw.  *)
(* TPSN_WEIL_ARGUMENT                                                        *)
(*     Under (W) with kw not 0: kw = 1 and eps = 1 at the principal ideles   *)
(*     of k (the two multipliers of [-1 0; -a -1] at the vector of TPSN_     *)
(*     POSITIVE_VECTOR give kw = eps(a) for every a in k^x; a = 1).          *)
(* TPSN_THETA_SUM_SL2, TPSN_THETA_SUM_RATIONAL                               *)
(*     Under (W) with kw not 0, T is invariant under SL2(k) and under the    *)
(*     rational pairs ((c,y) = (dg(N y),y) (dg(N y)^-1 c,1)).                *)
(* TPSN_EPS_PRINCIPAL, TPSN_THETA_SUM_WEYL, TPSN_THETA_SUM_RATIONAL_PAIRS    *)
(*     Without (W) and without chi (by THETA_WEIL_WEYL_CONSTANT): eps is 1   *)
(*     at the principal ideles of k, T(ev (act (w,1) v)) = T(ev v), and T    *)
(*     is invariant under the rational pairs.                                *)
(* TPSN_ADELIC_TRACE_INFINITE_COMPONENT, _FINITE_COMPONENT                   *)
(*     The components of Tr y: the sum of the two components of y above an   *)
(*     infinite place; at a prime the trace of the completion fibre.         *)
(* TPSN_ADELIC_POLAR_TRACE                                                   *)
(*     For adeles x, x', y of m with x + x' = j(Tr x) (x' is the conjugate   *)
(*     of x): Nm(x + y) - Nm x - Nm y = Tr(x' * y): the polar form of the    *)
(*     norm form is the trace form.                                          *)
(* TPSN_ADELIC_TRACE_BASECHANGE, TPSN_TRACE_CHARACTER                        *)
(*     Tr(j u) = u + u for an adele u of k; z |-> psi(Tr z) is an adelic     *)
(*     additive character of m, and not trivial (every adele of k is u + u,  *)
(*     TPSN_ADELE_HALF).                                                     *)
(* General lemmas (the first section; no theta notion): TPSN_CPRODUCT_CX (a  *)
(* product of real numbers; the product of zeros and ones is in              *)
(* Multivariate/complex_algebra.ml);                                         *)
(* TPSN_USUM_RE_LOWER_BOUND (an unordered sum of numbers with real parts     *)
(* not negative has real part at least that of each term);                   *)
(* TPSN_MAT2_WEYL_UNIPOTENT_WEYL, TPSN_FIELD_INV_NEG_INV_NEG; TPSN_ADELE_    *)
(* EQ_COMPONENTS (two adeles with the same components at the chosen          *)
(* embeddings of the infinite places and at the primes are equal); and, in   *)
(* their sections, TPSN_TRACE_NORM_IN_CARRIER, TPSN_RING_HALF, TPSN_ADELE_   *)
(* HALF, TPSN_QUADRATIC_CONJ_INVOLUTION (x |-> x - Tr x is an involution of  *)
(* a quadratic extension of number fields), TPSN_WEIL_POLAR_CONJ (the polar  *)
(* form of the norm of the Weil datum as a trace form).                      *)
(*                                                                           *)
(* Route of THETA_WEIL_WEYL_CONSTANT. Let mu be a Haar measure of A_m with   *)
(* mu(adelic box) = 1 (ADELIC_BOX_HAAR_MEASURE_NORMALIZED, FLT/              *)
(* adelicpoisson.ml) and c the constant of THETA_WEIL_WEYL_TRANSFORM for     *)
(* mu: ev (act (w,1) v) x = c * the integral of ev v y * psi(Nm(x + y) - Nm  *)
(* x - Nm y). At the principal adele of x in m the integrand is Psi(-(y *    *)
(* x1)) * ev v y with Psi = psi o Tr and x1 the principal adele of x - Tr x  *)
(* (TPSN_ADELIC_POLAR_TRACE); x |-> x - Tr x permutes m; so T(ev (act (w,1)  *)
(* v)) is c times the sum over m of the Fourier transform of ev v for Psi,   *)
(* which is T(ev v) by ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION              *)
(* (FLT/adelicpoissonsb.ml) for the field m (ev v is an adelic pure          *)
(* tensor: THETA_WEIL_EV_PURE_TENSOR).                                       *)
(*                                                                           *)
(* The statements of the other files of the datum and of the local theory    *)
(* are used (see the loading lines below); those with the hypothesis on chi  *)
(* are taken at the trivial character (HECKE_CHARACTER_TRIVIAL,              *)
(* FLT/heckechar.ml) where chi does not occur in the conclusion              *)
(* (TPSN_K1 to TPSN_K6_SUMMABLE).                                            *)
(*                                                                           *)
(* Ingredients of the tree. FLT/thetalift.ml: THLF_IN_PAIRS, THLF_           *)
(* SCALAR_PAIR, THLF_ADELE_MAP_FACTS, THLF_MATRIX_MAP_FACTS, THLF_IDELIC_    *)
(* NORM_FACTS, THLF_DIAG_MAP, THLF_GL_RULE, USUM_COMPLEX_LMUL_EQ; FLT/       *)
(* weilrep.ml: WREP_SL2_BRUHAT (the Bruhat normal form of SL2 of a field);   *)
(* FLT/                                                                      *)
(* quadideles.ml: IDELE_BASECHANGE, IDELIC_NORM_BASECHANGE_QUADRATIC,        *)
(* NUMBER_FIELD_QUADRATIC_EXTENSION_GALOIS; FLT/first_inequality.ml:         *)
(* ADELE_BASECHANGE; FLT/adelictrace.ml: ADELIC_TRACE_ADD, _PRINCIPAL,       *)
(* _CONTINUOUS; FLT/adelicfourier.ml: ADELIC_ADDITIVE_CHARACTER_             *)
(* STANDARD; FLT/adelicpoissonsb.ml: USUM_FIELD_MUL_REINDEX, APSB_USUM_      *)
(* EQ, APSB_USUM_CMUL; Multivariate/family_sums.ml: FAMILY_SUM_REINDEX;      *)
(* FLT/mf_analysis.ml: USUMS_USUM;                                           *)
(* FLT/haarmeasure.ml: MEASURE_INTEGRAL_EQ_ON; ANT/ring_of_integers.ml:      *)
(* RING_OF_INTEGERS_FREE; Library/ring_det.ml and Library/fieldtheory.ml:    *)
(* ALGEBRA_TRACE_SUB, ALGEBRA_TRACE_SCALAR, ALGEBRA_TRACE_NORM_BASE;         *)
(* Library/matrix_groups.ml; Library/ringtheory.ml: RING_RULE, FIELD_TAC.    *)
(*                                                                           *)
(* Loading: the needs lines below in this order (thetalift.ml first: its     *)
(* chain has FLT/thetasum.ml and with it 100/fourier.ml, which loads         *)
(* only early in a chain), each with type_invention_error off; the file sets *)
(* its numeral priorities and restores the interface and the flag at its     *)
(* end.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 47 of the 48 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetapoisson_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetalift.ml";;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weillattice.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilfibre.ml";;
type_invention_error := false;;
needs "FLT/thetaplaces.ml";;
type_invention_error := false;;
needs "FLT/thetainfinite.ml";;
type_invention_error := false;;
needs "FLT/thetaaction.ml";;
type_invention_error := false;;
needs "FLT/thetalevel.ml";;
type_invention_error := false;;
needs "FLT/thetalocalhecke.ml";;
type_invention_error := false;;
needs "FLT/thetabounds.ml";;
type_invention_error := false;;
needs "FLT/thetaweyl.ml";;
type_invention_error := thetapoisson_saved_tie;;

let thetapoisson_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The type of an adele of a field on the type A and the type of the vectors *)
(* of FLT/thetakernel.ml (abbreviations for this file only: they are         *)
(* removed at the end).                                                      *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("tpsn_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

new_type_abbrev("tpsn_vec",
 `:((A->real)->complex#real#real)#
   ((A->bool)->
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`);;

(* ------------------------------------------------------------------------- *)
(* Helper tactics and rules.                                                 *)
(*   TPSN_ANTS_TAC: the antecedent of the goal a ==> b is proved by          *)
(*   rewriting with the assumptions (it fails if that does not prove it).    *)
(*   TPSN_USE_TAC th, for th = |- p ==> q: p is proved in the same way and   *)
(*   q is stripped into the assumptions.                                     *)
(*   tpsn_head s tm: the term tm is an application of the constant s.        *)
(*   tpsn_local th: a theorem !k l h nv p0 psi mu. ... on the Weil datum of  *)
(*   FLT/weildatum.ml at the components of theta_weil_local (k,m) P          *)
(*   (variables of these names), with the tuple folded.                      *)
(*   TPSN_MAT2_MUL_TAC: the products of explicit 2 x 2 matrices in the goal  *)
(*   are multiplied out (RING_MATRIX_MUL_MAT2), innermost first; the entries *)
(*   are in the carrier by RING_CARRIER_TAC.                                 *)
(* ------------------------------------------------------------------------- *)

let TPSN_ANTS_TAC : tactic =
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; ALL_TAC];;

let TPSN_USE_TAC (th:thm) : tactic =
  MP_TAC th THEN TPSN_ANTS_TAC THEN STRIP_TAC;;

let tpsn_head (s:string) (tm:term) =
  try fst(dest_const(fst(strip_comb tm))) = s with Failure _ -> false;;

let tpsn_local =
  let def = SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] theta_weil_local in
  let comps = striplist dest_pair (rand(concl def)) in
  fun th -> GEN_REWRITE_RULE ONCE_DEPTH_CONV [SYM def] (ISPECL comps th);;

let TPSN_MAT2_MUL_TAC : tactic =
  REPEAT(fun (asl,w as gl) ->
    let tm = find_term (can (PART_MATCH (lhs o rand) RING_MATRIX_MUL_MAT2))
                       w in
    (MP_TAC(PART_MATCH (lhs o rand) RING_MATRIX_MUL_MAT2 tm) THEN
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN NO_TAC;
       DISCH_THEN SUBST1_TAC]) gl);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A product of real numbers as a product of complex numbers.                *)
(* ------------------------------------------------------------------------- *)

let TPSN_CPRODUCT_CX = prove
 (`!(f:K->real) s.
        FINITE s ==> cproduct s (\x. Cx(f x)) = Cx(product s f)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[CPRODUCT_CLAUSES; PRODUCT_CLAUSES; CX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Unordered sums of complex numbers with real parts that are not negative:  *)
(* the real part of the sum is at least the real part of each term.          *)
(* (THWH_USUM_REAL_NONNEG of FLT/thetawhittaker.ml has this with more        *)
(* conclusions.)                                                             *)
(* ------------------------------------------------------------------------- *)

let TPSN_USUM_RE_LOWER_BOUND = prove
 (`!(s:K->bool) (f:K->complex) a.
        family_summable s f /\ (!x. x IN s ==> &0 <= Re(f x)) /\ a IN s
        ==> Re(f a) <= Re(family_sum s f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP USUMS_USUM) THEN
  SPEC_TAC(`family_sum s (f:K->complex)`,`l:complex`) THEN GEN_TAC THEN
  REWRITE_TAC[family_sums] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Re((f:K->complex) a) - Re l`) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:K->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a:K) INSERT t`) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET; NOT_IMP] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[dist; REAL_NOT_LT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(Re(vsum ((a:K) INSERT t) (f:K->complex) - l))` THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN REWRITE_TAC[RE_SUB] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= s ==> a - l <= abs(s - l)`) THEN
  ASM_SIMP_TAC[RE_VSUM; FINITE_INSERT] THEN
  MP_TAC(ISPECL [`{a:K}`; `(a:K) INSERT t`; `\x. Re((f:K->complex) x)`]
    SUM_SUBSET_SIMPLE) THEN
  ASM_REWRITE_TAC[SUM_SING; FINITE_INSERT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_DIFF; IN_INSERT] THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices: an identity of inverses in a field; the product w n(u) w  *)
(* with n(u) = [1 u; 0 1] and w = [0 1; -1 0]. (The Bruhat normal form of    *)
(* SL2 over a field, [a b; 0 d] = n(a b) d(a) and, for c not 0, [a b; c d] = *)
(* n(a / c) d(-1 / c) w n(d / c) with d(u) = [u 0; 0 1 / u], is              *)
(* WREP_SL2_BRUHAT of FLT/weilrep.ml.)                                       *)
(* ------------------------------------------------------------------------- *)

let TPSN_FIELD_INV_NEG_INV_NEG = prove
 (`!f a:A.
        field f /\ a IN ring_carrier f /\ ~(a = ring_0 f)
        ==> ring_inv f (ring_neg f (ring_inv f (ring_neg f a))) = a`,
  FIELD_TAC);;

let TPSN_MAT2_WEYL_UNIPOTENT_WEYL = prove
 (`!(r:A ring) u.
        u IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_0 r) (ring_1 r) (ring_neg r (ring_1 r))
                         (ring_0 r))
              (ring_matrix_mul r
                 (ring_mat2 (ring_1 r) u (ring_0 r) (ring_1 r))
                 (ring_mat2 (ring_0 r) (ring_1 r) (ring_neg r (ring_1 r))
                            (ring_0 r))) =
            ring_mat2 (ring_neg r (ring_1 r)) (ring_0 r) u
                      (ring_neg r (ring_1 r)) /\
            ring_mat2 (ring_neg r (ring_1 r)) (ring_0 r) u
                      (ring_neg r (ring_1 r)) IN
            group_carrier(special_linear_group r)`,
  REPEAT STRIP_TAC THENL
   [TPSN_MAT2_MUL_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG] THEN RING_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Adeles: two adeles of k with the same components at the chosen embedding  *)
(* of every infinite place and at every prime are equal (the component at    *)
(* the conjugate embedding is the conjugate).                                *)
(* ------------------------------------------------------------------------- *)

let TPSN_ADELE_EQ_COMPONENTS = prove
 (`!(k:A ring) (y:tpsn_adele) y'.
        y IN ring_carrier(adele_ring k) /\
        y' IN ring_carrier(adele_ring k) /\
        (!v. v IN infinite_places k
             ==> FST y (infinite_place_embedding k v) =
                 FST y' (infinite_place_embedding k v)) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> SND y P = SND y' P)
        ==> y = y'`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS; PAIR_EQ;
              FST; SND] THEN
  REWRITE_TAC[INFINITE_ADELE_RING; FINITE_ADELE_RING; IN_ELIM_THM;
              RING_OF_INTEGERS] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(A->complex)->complex`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `z':(A->complex)->complex`;
    `a':(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`complex_embeddings (k:A ring)`; `\g:A->complex. (:complex)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((g:A->complex) x)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[infinite_places; IN_IMAGE] THEN
      EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->complex`]
      INFINITE_PLACE_EMBEDDING_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[CNJ_INJ];
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\
            ~(P = {ring_0 k})}`;
      `\P. ring_carrier(fraction_ring
             (adic_completion_ring (ring_of_integers (k:A ring)) P))`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Number fields k inside m: the adelic trace and the norm form map adeles   *)
(* of m to adeles of k; every adele of k is twice an adele (2 is a unit).    *)
(* ------------------------------------------------------------------------- *)

let TPSN_TRACE_NORM_IN_CARRIER = prove
 (`!(k:A ring) (m:A ring) (y:tpsn_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        y IN ring_carrier(adele_ring m)
        ==> adelic_trace (k,m) I y IN ring_carrier(adele_ring k) /\
            idelic_norm (k,m) I y IN ring_carrier(adele_ring k)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      ADELIC_TRACE_CONTINUOUS) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      CONTINUOUS_MAP_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[continuous_map] THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let TPSN_RING_HALF = prove
 (`!(r:A ring) hh.
        hh IN ring_carrier r /\ ring_mul r (ring_of_num r 2) hh = ring_1 r
        ==> ring_add r hh hh = ring_1 r`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_1; RING_MUL_LID]);;

let TPSN_ADELE_HALF = prove
 (`!(k:A ring) (w:tpsn_adele).
        number_field k /\ w IN ring_carrier(adele_ring k)
        ==> ?w2. w2 IN ring_carrier(adele_ring k) /\
                 ring_add (adele_ring k) w2 w2 = w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit k (ring_of_num k 2:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD; RING_OF_NUM;
                 NUMBER_FIELD_RING_OF_NUM_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `hh:A = ring_inv k (ring_of_num k 2)` THEN
  SUBGOAL_THEN `(hh:A) IN ring_carrier k /\ ring_add k hh hh = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "hh" THEN SIMP_TAC[RING_INV; RING_OF_NUM]; DISCH_TAC] THEN
    MATCH_MP_TAC TPSN_RING_HALF THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "hh" THEN MATCH_MP_TAC RING_MUL_RINV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TPSN_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  SUBGOAL_THEN `adele_map k (hh:A) IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul (adele_ring k) (adele_map k (hh:A)) w` THEN
  ASM_SIMP_TAC[RING_MUL; GSYM RING_ADD_RDISTRIB] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th)]) THEN
  ASM_SIMP_TAC[RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The map x |-> x - Tr x on m (minus the conjugation) is an involution.     *)
(* ------------------------------------------------------------------------- *)

let TPSN_QUADRATIC_CONJ_INVOLUTION = prove
 (`!(k:A ring) (m:A ring) x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ x IN ring_carrier m
        ==> algebra_trace (k,m) I x IN ring_carrier m /\
            ring_sub m x (algebra_trace (k,m) I x) IN ring_carrier m /\
            ring_sub m (ring_sub m x (algebra_trace (k,m) I x))
                       (algebra_trace (k,m) I
                          (ring_sub m x (algebra_trace (k,m) I x))) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `t = algebra_trace (k:A ring,m:A ring) I x` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier m` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `t:A`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  SUBGOAL_THEN `field_extension (k:A ring,m:A ring) I` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      NUMBER_FIELD_QUADRATIC_EXTENSION_GALOIS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_trace (k:A ring,m:A ring) I (ring_sub m x t) =
    ring_sub m t (ring_add m t t)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ALGEBRA_TRACE_SUB] THEN
    MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `m:A ring`; `t:A`]
      ALGEBRA_TRACE_NORM_BASE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `ring_mul k (ring_of_num k 2) (t:A) = ring_add k t t`
    SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `2 = 1 + 1`; RING_OF_NUM_ADD;
                  RING_OF_NUM_1] THEN
      ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_1; RING_MUL_LID];
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[RING_ADD;
          REWRITE_RULE[I_THM] (MATCH_MP RING_HOMOMORPHISM_SUB th);
          REWRITE_RULE[I_THM] (MATCH_MP RING_HOMOMORPHISM_ADD th)])];
    MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_sub r x t) (ring_sub r t (ring_add r t t)) =
      (x:A)`) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The clause statements of the other files of the datum without the Hecke   *)
(* character (at the trivial character).                                     *)
(* ========================================================================= *)

let TPSN_TRIVIAL_CHARACTER = prove
 (`!(m:A ring). finite_order_hecke_character m (\x:tpsn_adele. Cx(&1))`,
  GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; HECKE_CHARACTER_TRIVIAL] THEN
  EXISTS_TAC `1` THEN REWRITE_TAC[ARITH_EQ; COMPLEX_POW_1]);;

let tpsn_nochi th =
  let th1 = ISPECL [`k:A ring`; `m:A ring`; `\x:tpsn_adele. Cx(&1)`] th in
  let cjs = conjuncts(lhand(concl th1)) in
  let hypr = list_mk_conj(butlast cjs) in
  let th2 = MP th1 (end_itlist CONJ
              (CONJUNCTS(ASSUME hypr) @
               [ISPEC `m:A ring` TPSN_TRIVIAL_CHARACTER])) in
  GENL [`k:A ring`; `m:A ring`] (DISCH hypr th2);;

let TPSN_K1 = tpsn_nochi THETA_WEIL_K1;;
let TPSN_K2 = tpsn_nochi THETA_WEIL_K2;;
let TPSN_K3 = tpsn_nochi THETA_WEIL_K3;;
let TPSN_K4 = tpsn_nochi THETA_WEIL_K4;;
let TPSN_K5 = tpsn_nochi THETA_WEIL_K5;;
let TPSN_K6_SUMMABLE = tpsn_nochi THETA_WEIL_K6_SUMMABLE;;

(* ========================================================================= *)
(* a. The pairs (g,1) for g in SL2(k); the unipotent and the diagonal        *)
(* elements.                                                                 *)
(* ========================================================================= *)

let TPSN_SL2_PAIR = prove
 (`!(k:A ring) (m:A ring) (g:A^2^2).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        g IN group_carrier(special_linear_group k)
        ==> g IN group_carrier(general_linear_group k) /\
            ring_matrix_det k g = ring_1 k /\
            (ring_matrix_map (adele_map k) g,ring_1(adele_ring m)) IN
            theta_pairs (k,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:A^2^2) IN group_carrier(general_linear_group k) /\
    ring_matrix_det k g = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(g:A^2^2) IN group_carrier(special_linear_group k)` THEN
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[THLF_IN_PAIRS; RING_UNIT_1] THEN
  TPSN_USE_TAC(ISPEC `k:A ring` THLF_MATRIX_MAP_FACTS) THEN
  TPSN_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  TPSN_USE_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  ASM_SIMP_TAC[]);;

let TPSN_SL2_ACT_MUL = prove
 (`!(k:A ring) (m:A ring) (g:A^2^2) (g':A^2^2) (v:tpsn_vec).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        g IN group_carrier(special_linear_group k) /\
        g' IN group_carrier(special_linear_group k) /\
        v IN theta_weil_space (k,m)
        ==> theta_weil_act (k,m)
              (ring_matrix_map (adele_map k) g',ring_1(adele_ring m)) v IN
            theta_weil_space (k,m) /\
            theta_weil_act (k,m)
              (ring_matrix_map (adele_map k) (ring_matrix_mul k g g'),
               ring_1(adele_ring m)) v =
            theta_weil_act (k,m)
              (ring_matrix_map (adele_map k) g,ring_1(adele_ring m))
              (theta_weil_act (k,m)
                 (ring_matrix_map (adele_map k) g',ring_1(adele_ring m)) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K1) THEN TPSN_ANTS_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k1a") (LABEL_TAC "k1b")) THEN
  TPSN_USE_TAC(ISPECL [`k:A ring`; `m:A ring`; `g:A^2^2`] TPSN_SL2_PAIR) THEN
  TPSN_USE_TAC(ISPECL [`k:A ring`; `m:A ring`; `g':A^2^2`] TPSN_SL2_PAIR) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "k1a" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "k1b" (MP_TAC o SPECL
   [`(ring_matrix_map (adele_map (k:A ring)) (g:A^2^2),
      ring_1(adele_ring (m:A ring)))`;
    `(ring_matrix_map (adele_map (k:A ring)) (g':A^2^2),
      ring_1(adele_ring (m:A ring)))`;
    `v:tpsn_vec`]) THEN
  TPSN_ANTS_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[theta_pair_mul] THEN
  TPSN_USE_TAC(ISPEC `k:A ring` THLF_MATRIX_MAP_FACTS) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The matrices n(b), w and d(u) over k as matrices over the adeles, and as  *)
(* elements of SL2(k).                                                       *)
(* ------------------------------------------------------------------------- *)

let TPSN_MATRIX_MAP_GENERATORS = prove
 (`!(k:A ring).
        number_field k
        ==> (!b. b IN ring_carrier k
                 ==> ring_matrix_map (adele_map k)
                       (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)) =
                     ring_mat2 (ring_1(adele_ring k)) (adele_map k b)
                               (ring_0(adele_ring k))
                               (ring_1(adele_ring k))) /\
            ring_matrix_map (adele_map k)
              (ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k))
                         (ring_0 k)) =
            ring_mat2 (ring_0(adele_ring k)) (ring_1(adele_ring k))
                      (ring_neg (adele_ring k) (ring_1(adele_ring k)))
                      (ring_0(adele_ring k)) /\
            (!u. ring_unit k u
                 ==> ring_matrix_map (adele_map k)
                       (ring_mat2 u (ring_0 k) (ring_0 k) (ring_inv k u)) =
                     ring_mat2 (adele_map k u) (ring_0(adele_ring k))
                               (ring_0(adele_ring k))
                               (ring_inv (adele_ring k) (adele_map k u)))`,
  GEN_TAC THEN DISCH_TAC THEN
  TPSN_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN ASM_SIMP_TAC[RING_1]);;

let TPSN_SL2_GENERATORS = prove
 (`!(k:A ring).
        (!b. b IN ring_carrier k
             ==> ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k) IN
                 group_carrier(special_linear_group k)) /\
        ring_mat2 (ring_0 k) (ring_1 k) (ring_neg k (ring_1 k))
                  (ring_0 k) IN
        group_carrier(special_linear_group k) /\
        (!u. ring_unit k u
             ==> ring_mat2 u (ring_0 k) (ring_0 k) (ring_inv k u) IN
                 group_carrier(special_linear_group k)) /\
        (!g g':A^2^2.
            g IN group_carrier(special_linear_group k) /\
            g' IN group_carrier(special_linear_group k)
            ==> ring_matrix_mul k g g' IN
                group_carrier(special_linear_group k))`,
  GEN_TAC THEN REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_0; RING_1] THEN
    RING_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_0; RING_1; RING_NEG] THEN RING_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_0; RING_INV; RING_MUL_RINV; RING_MUL_RZERO;
                 RING_SUB_RZERO; RING_1];
    REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_DET_MUL; RING_MUL_LID; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* The unipotent elements: clause K2 at a principal adele.                   *)
(* ------------------------------------------------------------------------- *)

let TPSN_THETA_SUM_UNIPOTENT = prove
 (`!(k:A ring) (m:A ring) b (v:tpsn_vec).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        b IN ring_carrier k /\ v IN theta_weil_space (k,m)
        ==> theta_sum m
              (theta_weil_ev (k,m)
                 (theta_weil_act (k,m)
                    (ring_matrix_map (adele_map k)
                       (ring_mat2 (ring_1 k) b (ring_0 k) (ring_1 k)),
                     ring_1(adele_ring m)) v)) =
            theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_sum] THEN
  MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TPSN_USE_TAC(ISPEC `k:A ring` TPSN_MATRIX_MAP_GENERATORS) THEN
  ASM_SIMP_TAC[] THEN
  TPSN_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  TPSN_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  TPSN_USE_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K2) THEN TPSN_ANTS_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`adele_map (k:A ring) b`; `v:tpsn_vec`; `adele_map (m:A ring) x`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (adele_map k b)
      (adele_map k (algebra_norm (k,m) I (x:A))) =
    adele_map k (ring_mul k b (algebra_norm (k,m) I x))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[adelic_additive_character] THEN
  DISCH_THEN(MP_TAC o
    SPEC `ring_mul k b (algebra_norm (k:A ring,m:A ring) I x)` o
    el 2 o CONJUNCTS o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The diagonal elements: for an idele w of k,                               *)
(* (d(w),1) = (sc(1 / w),j(1 / w)) (dg(Nm(j w)),j w), so by K1, K4, K3       *)
(*   ev (act (d(w),1) v) x = eps(1 / w) * sqrt |j w| * ev v (x * j w).       *)
(* ------------------------------------------------------------------------- *)

let TPSN_EV_DIAGONAL = prove
 (`!(k:A ring) (m:A ring) w (v:tpsn_vec) x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        ring_unit (adele_ring k) w /\ v IN theta_weil_space (k,m) /\
        x IN ring_carrier(adele_ring m)
        ==> theta_weil_ev (k,m)
              (theta_weil_act (k,m)
                 (ring_mat2 w (ring_0(adele_ring k)) (ring_0(adele_ring k))
                            (ring_inv (adele_ring k) w),
                  ring_1(adele_ring m)) v) x =
            theta_weil_eps (k,m) (ring_inv (adele_ring k) w) *
            Cx(sqrt(idele_norm m (adele_transport (k,m) I w))) *
            theta_weil_ev (k,m) v
              (ring_mul (adele_ring m) x (adele_transport (k,m) I w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (ring_inv (adele_ring k) w) /\
    w IN ring_carrier(adele_ring k) /\
    ring_inv (adele_ring k) w IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_INV; RING_UNIT_IN_CARRIER; RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] IDELE_BASECHANGE) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `w:tpsn_adele` (CONJUNCT1(CONJUNCT2 th))) THEN
    MP_TAC(SPEC `w:tpsn_adele` (CONJUNCT1 th))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = ring_inv (adele_ring (k:A ring)) w` THEN
  ABBREV_TAC `h = adele_transport (k:A ring,m:A ring) I w` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `z:tpsn_adele`] THLF_SCALAR_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TPSN_USE_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  SUBGOAL_THEN
   `(ring_mat2 (idelic_norm (k,m) I h) (ring_0(adele_ring k))
               (ring_0(adele_ring k)) (ring_1(adele_ring k)),
     (h:tpsn_adele)) IN theta_pairs (k:A ring,m:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[THLF_IN_PAIRS] THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`;
                   `idelic_norm (k:A ring,m:A ring) I h`]
      IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K1) THEN TPSN_ANTS_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k1a") (LABEL_TAC "k1b")) THEN
  SUBGOAL_THEN
   `theta_pair_mul (k:A ring,m:A ring)
      (ring_matrix_scalar (adele_ring k) z,ring_inv (adele_ring m) h)
      (ring_mat2 (idelic_norm (k,m) I h) (ring_0(adele_ring k))
                 (ring_0(adele_ring k)) (ring_1(adele_ring k)),h) =
    (ring_mat2 w (ring_0(adele_ring k)) (ring_0(adele_ring k)) z,
     ring_1(adele_ring m))`
  ASSUME_TAC THENL
   [REWRITE_TAC[theta_pair_mul; PAIR_EQ; RING_MATRIX_SCALAR_EQ_MAT2] THEN
    ASM_SIMP_TAC[RING_MUL_LINV] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `w:tpsn_adele`]
      IDELIC_NORM_BASECHANGE_QUADRATIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL] THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL_RID; RING_0; RING_1; RING_MUL] THEN
    EXPAND_TAC "z" THEN MATCH_MP_TAC RING_MUL_LINV_LCANCEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "k1b" (MP_TAC o SPECL
   [`(ring_matrix_scalar (adele_ring (k:A ring)) z,
      ring_inv (adele_ring (m:A ring)) h):tpsn_adele^2^2#tpsn_adele`;
    `(ring_mat2 (idelic_norm (k:A ring,m:A ring) I h)
                (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k)),
      (h:tpsn_adele))`;
    `v:tpsn_vec`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K4) THEN TPSN_ANTS_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`z:tpsn_adele`;
    `theta_weil_act (k:A ring,m:A ring)
       (ring_mat2 (idelic_norm (k,m) I h) (ring_0(adele_ring k))
                  (ring_0(adele_ring k)) (ring_1(adele_ring k)),
        (h:tpsn_adele)) (v:tpsn_vec)`;
    `x:tpsn_adele`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REMOVE_THEN "k1a" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K3) THEN TPSN_ANTS_TAC THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let TPSN_THETA_SUM_DIAGONAL = prove
 (`!(k:A ring) (m:A ring) u (v:tpsn_vec).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        ring_unit k u /\ v IN theta_weil_space (k,m)
        ==> theta_sum m
              (theta_weil_ev (k,m)
                 (theta_weil_act (k,m)
                    (ring_matrix_map (adele_map k)
                       (ring_mat2 u (ring_0 k) (ring_0 k) (ring_inv k u)),
                     ring_1(adele_ring m)) v)) =
            theta_weil_eps (k,m) (adele_map k (ring_inv k u)) *
            theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_sum] THEN
  TPSN_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  TPSN_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit m (u:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `u:A`]
      RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_transport (k,m) I (adele_map k u) = adele_map m (u:A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] ADELE_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `u:A` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (m:A ring) /\ (u:A) IN ring_carrier m /\
                ~(u = ring_0 m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MP_TAC(ISPECL [`m:A ring`; `u:A`] FIELD_UNIT) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K6_SUMMABLE) THEN
  TPSN_ANTS_TAC THEN DISCH_THEN(MP_TAC o SPEC `v:tpsn_vec`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`m:A ring`; `u:A`;
    `\x:A. theta_weil_ev (k:A ring,m:A ring) (v:tpsn_vec) (adele_map m x)`]
   USUM_FIELD_MUL_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC USUM_COMPLEX_LMUL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring m) (adele_map m x)
      (adele_transport (k,m) I (adele_map k u)) =
    adele_map m (ring_mul m (u:A) x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `adele_map (k:A ring) u`; `v:tpsn_vec`;
    `adele_map (m:A ring) x`] TPSN_EV_DIAGONAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TPSN_USE_TAC(ISPEC `k:A ring` TPSN_MATRIX_MAP_GENERATORS) THEN
  ASM_SIMP_TAC[SQRT_1; COMPLEX_MUL_LID]);;

(* ========================================================================= *)
(* The vector v+: the parameter (0,1,1) at every place and the indicator of  *)
(* the integers at every prime. Its values are real and not negative, and    *)
(* positive at 1; so its theta sum is not 0.                                 *)
(* ========================================================================= *)

let TPSN_PAR_EV_GAUSSIAN = prove
 (`!(k:A ring) (m:A ring) z.
        FINITE(infinite_places k)
        ==> ?r. &0 < r /\
                theta_weil_par_ev (k,m) (\v:A->real. (Cx(&0),&1,&1)) z =
                Cx r`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `product (infinite_places (k:A ring))
      (\v. exp(--(&2 * pi *
                  (norm((z:(A->complex)->complex)
                          (theta_weil_emb1 (k,m:A ring) v)) pow 2 +
                   norm(z(theta_weil_emb2 (k,m) v)) pow 2))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TPSN_CPRODUCT_CX] THEN
  REWRITE_TAC[theta_weil_par_ev] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  REWRITE_TAC[weil_arch_gauss; weil_arch_psi; FST; SND] THEN
  REWRITE_TAC[REAL_MUL_LID; SQRT_1; COMPLEX_MUL_LZERO; CNJ_CX;
              COMPLEX_ADD_LID; COMPLEX_MUL_RZERO; CEXP_0;
              COMPLEX_MUL_LID] THEN
  REWRITE_TAC[GSYM CX_NEG; GSYM CX_EXP]);;

let TPSN_FAM_EV_INDICATOR = prove
 (`!(k:A ring) (m:A ring) (x:tpsn_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        x IN ring_carrier(adele_ring m)
        ==> theta_weil_fam_ev (k,m) (\P. theta_weil_ind (k,m) P) x =
            if !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                   ==> semilocal_idele (k,m) I P x IN
                       weil_ball (theta_weil_local (k,m) P) (&0)
            then Cx(&1) else Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_weil_fam_ev; theta_weil_ind] THEN
  MP_TAC(ISPECL
   [`\P. semilocal_idele (k:A ring,m:A ring) I P (x:tpsn_adele) IN
         weil_ball (theta_weil_local (k,m) P) (&0)`;
    `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
          ~(P = {ring_0 k})}`]
   CPRODUCT_INDICATOR) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_COMPONENTS_INTEGRAL) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `x:tpsn_adele` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

let TPSN_POSITIVE_EV = prove
 (`!(k:A ring) (m:A ring) (y:tpsn_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        y IN ring_carrier(adele_ring m)
        ==> ?r. &0 < r /\
                theta_weil_ev (k,m)
                  ((\v:A->real. (Cx(&0),&1,&1)),
                   (\P. theta_weil_ind (k,m) P)) y =
                Cx r *
                (if !P. prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k})
                        ==> semilocal_idele (k,m) I P y IN
                            weil_ball (theta_weil_local (k,m) P) (&0)
                 then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_weil_ev] THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `FST(y:tpsn_adele)`]
    TPSN_PAR_EV_GAUSSIAN) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `r:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC TPSN_FAM_EV_INDICATOR THEN
  ASM_REWRITE_TAC[]);;

let TPSN_POSITIVE_VECTOR = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {}
        ==> ?v:tpsn_vec.
                v IN theta_weil_space (k,m) /\
                ~(theta_sum m (theta_weil_ev (k,m) v) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `((\v:A->real. (Cx(&0),&1,&1)),
     (\P:A->bool. theta_weil_ind (k:A ring,m:A ring) P)):tpsn_vec` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC[FST; SND; REAL_LT_01; EMPTY_GSPEC; FINITE_EMPTY] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_LOCAL_DATUM) THEN
    TPSN_ANTS_TAC THEN DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (tpsn_local WEIL_SCHWARTZ_INDICATOR)) THEN
    DISCH_THEN(MP_TAC o SPEC `&0:int` o CONJUNCT1) THEN
    REWRITE_TAC[theta_weil_ind];
    ALL_TAC] THEN
  ABBREV_TAC
   `vp:tpsn_vec =
    ((\v:A->real. (Cx(&0),&1,&1)),
     (\P:A->bool. theta_weil_ind (k:A ring,m:A ring) P))` THEN
  DISCH_TAC THEN
  TPSN_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> semilocal_idele (k,m) I P (ring_1(adele_ring m)) IN
            weil_ball (theta_weil_local (k:A ring,m:A ring) P) (&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_COMPONENTS_FINITE) THEN
    TPSN_ANTS_TAC THEN DISCH_THEN(SUBST1_TAC o el 4 o CONJUNCTS) THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_LOCAL_DATUM) THEN
    TPSN_ANTS_TAC THEN DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
    DISCH_THEN(ACCEPT_TAC o el 4 o CONJUNCTS o
      MATCH_MP (tpsn_local WEIL_BALL_LATTICE));
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K6_SUMMABLE) THEN
  TPSN_ANTS_TAC THEN DISCH_THEN(MP_TAC o SPEC `vp:tpsn_vec`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[theta_sum] THEN
  MP_TAC(ISPECL
   [`ring_carrier (m:A ring)`;
    `\x:A. theta_weil_ev (k:A ring,m:A ring) (vp:tpsn_vec) (adele_map m x)`;
    `ring_1 m:A`] TPSN_USUM_RE_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[RING_1] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `adele_map (m:A ring) x`]
      TPSN_POSITIVE_EV) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[RE_MUL_CX; RE_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `ring_1(adele_ring (m:A ring))`]
    TPSN_POSITIVE_EV) THEN
  ASM_SIMP_TAC[RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[RE_MUL_CX; RE_CX] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN REWRITE_TAC[RE_CX] THEN
  ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* c, d. Multipliers. For g in SL2(k) a complex number c is a multiplier of  *)
(* g if theta_sum m (ev (act (g,1) v)) = c * theta_sum m (ev v) for all v in *)
(* S. Multipliers multiply (K1); n(b) has the multiplier 1, d(u) has         *)
(* eps(1 / u), and the Weyl element has kw by the hypothesis (W) of the      *)
(* theorems below (the statement THETA_WEIL_WEYL_CONSTANT for one constant   *)
(* kw). The Bruhat normal form gives a multiplier of every g.                *)
(* ========================================================================= *)

let TPSN_MULTIPLIER_MUL = prove
 (`!(k:A ring) (m:A ring) (g:A^2^2) (g':A^2^2) c c'.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        g IN group_carrier(special_linear_group k) /\
        g' IN group_carrier(special_linear_group k) /\
        (!v:tpsn_vec.
            v IN theta_weil_space (k,m)
            ==> theta_sum m
                  (theta_weil_ev (k,m)
                     (theta_weil_act (k,m)
                        (ring_matrix_map (adele_map k) g,
                         ring_1(adele_ring m)) v)) =
                c * theta_sum m (theta_weil_ev (k,m) v)) /\
        (!v:tpsn_vec.
            v IN theta_weil_space (k,m)
            ==> theta_sum m
                  (theta_weil_ev (k,m)
                     (theta_weil_act (k,m)
                        (ring_matrix_map (adele_map k) g',
                         ring_1(adele_ring m)) v)) =
                c' * theta_sum m (theta_weil_ev (k,m) v))
        ==> !v:tpsn_vec.
                v IN theta_weil_space (k,m)
                ==> theta_sum m
                      (theta_weil_ev (k,m)
                         (theta_weil_act (k,m)
                            (ring_matrix_map (adele_map k)
                               (ring_matrix_mul k g g'),
                             ring_1(adele_ring m)) v)) =
                    (c * c') * theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `g:A^2^2`; `g':A^2^2`;
                 `v:tpsn_vec`] TPSN_SL2_ACT_MUL) THEN
  TPSN_ANTS_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_ASSOC]);;

let TPSN_MULTIPLIER_GENERATORS = prove
 (`!(k:A ring) (m:A ring) kw.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (!v:tpsn_vec.
            v IN theta_weil_space (k,m)
            ==> theta_sum m
                  (theta_weil_ev (k,m)
                     (theta_weil_act (k,m)
                        (ring_mat2 (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))
                                   (ring_neg (adele_ring k)
                                             (ring_1(adele_ring k)))
                                   (ring_0(adele_ring k)),
                         ring_1(adele_ring m)) v)) =
                kw * theta_sum m (theta_weil_ev (k,m) v))
        ==> (!b. b IN ring_carrier k
                 ==> !v:tpsn_vec.
                        v IN theta_weil_space (k,m)
                        ==> theta_sum m
                              (theta_weil_ev (k,m)
                                 (theta_weil_act (k,m)
                                    (ring_matrix_map (adele_map k)
                                       (ring_mat2 (ring_1 k) b (ring_0 k)
                                                  (ring_1 k)),
                                     ring_1(adele_ring m)) v)) =
                            Cx(&1) * theta_sum m (theta_weil_ev (k,m) v)) /\
            (!u. ring_unit k u
                 ==> !v:tpsn_vec.
                        v IN theta_weil_space (k,m)
                        ==> theta_sum m
                              (theta_weil_ev (k,m)
                                 (theta_weil_act (k,m)
                                    (ring_matrix_map (adele_map k)
                                       (ring_mat2 u (ring_0 k) (ring_0 k)
                                                  (ring_inv k u)),
                                     ring_1(adele_ring m)) v)) =
                            theta_weil_eps (k,m)
                              (adele_map k (ring_inv k u)) *
                            theta_sum m (theta_weil_ev (k,m) v)) /\
            (!v:tpsn_vec.
                v IN theta_weil_space (k,m)
                ==> theta_sum m
                      (theta_weil_ev (k,m)
                         (theta_weil_act (k,m)
                            (ring_matrix_map (adele_map k)
                               (ring_mat2 (ring_0 k) (ring_1 k)
                                          (ring_neg k (ring_1 k))
                                          (ring_0 k)),
                             ring_1(adele_ring m)) v)) =
                    kw * theta_sum m (theta_weil_ev (k,m) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC TPSN_THETA_SUM_UNIPOTENT THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TPSN_THETA_SUM_DIAGONAL THEN
    ASM_REWRITE_TAC[];
    TPSN_USE_TAC(ISPEC `k:A ring` TPSN_MATRIX_MAP_GENERATORS) THEN
    ASM_REWRITE_TAC[]]);;

let TPSN_MULTIPLIER_BRUHAT = prove
 (`!(k:A ring) (m:A ring) kw a b c d.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (!v:tpsn_vec.
            v IN theta_weil_space (k,m)
            ==> theta_sum m
                  (theta_weil_ev (k,m)
                     (theta_weil_act (k,m)
                        (ring_mat2 (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))
                                   (ring_neg (adele_ring k)
                                             (ring_1(adele_ring k)))
                                   (ring_0(adele_ring k)),
                         ring_1(adele_ring m)) v)) =
                kw * theta_sum m (theta_weil_ev (k,m) v)) /\
        ring_mat2 a b c d IN group_carrier(special_linear_group k)
        ==> (c = ring_0 k ==> ring_unit k a) /\
            (~(c = ring_0 k) ==> ring_unit k (ring_neg k (ring_inv k c))) /\
            !v:tpsn_vec.
                v IN theta_weil_space (k,m)
                ==> theta_sum m
                      (theta_weil_ev (k,m)
                         (theta_weil_act (k,m)
                            (ring_matrix_map (adele_map k)
                               (ring_mat2 a b c d),
                             ring_1(adele_ring m)) v)) =
                    (if c = ring_0 k
                     then theta_weil_eps (k,m) (adele_map k (ring_inv k a))
                     else theta_weil_eps (k,m)
                            (adele_map k
                               (ring_inv k (ring_neg k (ring_inv k c)))) *
                          kw) *
                    theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `d:A`]
    WREP_SL2_BRUHAT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "up") (LABEL_TAC "lo")) THEN
  UNDISCH_TAC
   `ring_mat2 a b c d IN group_carrier(special_linear_group (k:A ring))` THEN
  REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` TPSN_SL2_GENERATORS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gn") (CONJUNCTS_THEN2
    (LABEL_TAC "gw") (CONJUNCTS_THEN2 (LABEL_TAC "gd")
      (LABEL_TAC "gm")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `kw:complex`]
    TPSN_MULTIPLIER_GENERATORS) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mn") (CONJUNCTS_THEN2
    (LABEL_TAC "md") (LABEL_TAC "mw"))) THEN
  ASM_CASES_TAC `c:A = ring_0 k` THENL
   [(* upper triangular: n(a b) d(a) *)
    SUBGOAL_THEN `ring_unit k (a:A)` ASSUME_TAC THENL
     [REWRITE_TAC[ring_unit] THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `d:A` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      UNDISCH_TAC
       `ring_sub k (ring_mul k a d) (ring_mul k b c) = ring_1 k:A` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "up" (fun th ->
      SUBST1_TAC(MP th (ASSUME `c:A = ring_0 k`))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `ring_mat2 (ring_1 k) (ring_mul k a b) (ring_0 k) (ring_1 k):A^2^2`;
      `ring_mat2 a (ring_0 k) (ring_0 k) (ring_inv k a):A^2^2`;
      `Cx(&1)`;
      `theta_weil_eps (k:A ring,m:A ring) (adele_map k (ring_inv k a))`]
     TPSN_MULTIPLIER_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [USE_THEN "gn" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
        USE_THEN "gd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "mn" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
        USE_THEN "md" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[COMPLEX_MUL_LID]];
    (* c not 0: n(a / c) d(-1 / c) w n(d / c) *)
    SUBGOAL_THEN
     `ring_unit k (ring_neg k (ring_inv k c):A) /\
      ring_div k a c IN ring_carrier k /\
      ring_div k d c IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; FIELD_UNIT; RING_NEG; RING_INV;
                   RING_NEG_EQ_0; FIELD_INV_EQ_0];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "lo" (fun th ->
      SUBST1_TAC(MP th (ASSUME `~(c:A = ring_0 k)`))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `theta_weil_eps (k:A ring,m:A ring)
        (adele_map k (ring_inv k (ring_neg k (ring_inv k c)))) * kw =
      Cx(&1) *
      theta_weil_eps (k,m)
        (adele_map k (ring_inv k (ring_neg k (ring_inv k c)))) *
      kw * Cx(&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_RID]; ALL_TAC] THEN
    MATCH_MP_TAC TPSN_MULTIPLIER_MUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "gn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "gm" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "gd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "gm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "gn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      USE_THEN "mn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC TPSN_MULTIPLIER_MUL THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "gd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "gm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "gn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "md" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC TPSN_MULTIPLIER_MUL THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [USE_THEN "gn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "mn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]]);;

(* ------------------------------------------------------------------------- *)
(* The matrix w n(u) w = [-1 0; u -1] has the multiplier kw * kw.            *)
(* ------------------------------------------------------------------------- *)

let TPSN_MULTIPLIER_WEYL_UNIPOTENT_WEYL = prove
 (`!(k:A ring) (m:A ring) kw u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (!v:tpsn_vec.
            v IN theta_weil_space (k,m)
            ==> theta_sum m
                  (theta_weil_ev (k,m)
                     (theta_weil_act (k,m)
                        (ring_mat2 (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))
                                   (ring_neg (adele_ring k)
                                             (ring_1(adele_ring k)))
                                   (ring_0(adele_ring k)),
                         ring_1(adele_ring m)) v)) =
                kw * theta_sum m (theta_weil_ev (k,m) v)) /\
        u IN ring_carrier k
        ==> !v:tpsn_vec.
                v IN theta_weil_space (k,m)
                ==> theta_sum m
                      (theta_weil_ev (k,m)
                         (theta_weil_act (k,m)
                            (ring_matrix_map (adele_map k)
                               (ring_mat2 (ring_neg k (ring_1 k)) (ring_0 k)
                                          u (ring_neg k (ring_1 k))),
                             ring_1(adele_ring m)) v)) =
                    (kw * kw) * theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` TPSN_SL2_GENERATORS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gn") (CONJUNCTS_THEN2
    (LABEL_TAC "gw") (CONJUNCTS_THEN2 (LABEL_TAC "gd")
      (LABEL_TAC "gm")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `kw:complex`]
    TPSN_MULTIPLIER_GENERATORS) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mn") (CONJUNCTS_THEN2
    (LABEL_TAC "md") (LABEL_TAC "mw"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A`] TPSN_MAT2_WEYL_UNIPOTENT_WEYL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  SUBGOAL_THEN `kw * kw = kw * Cx(&1) * kw` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC TPSN_MULTIPLIER_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [USE_THEN "gm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TPSN_MULTIPLIER_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [USE_THEN "gn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "mn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Weil's argument: the two multipliers of w n(-a) w, at a vector whose      *)
(* theta sum is not 0, give kw = eps(a) for every a in k^x; a = 1 gives      *)
(* kw = 1.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TPSN_WEIL_ARGUMENT = prove
 (`!(k:A ring) (m:A ring) kw.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        ~(kw = Cx(&0)) /\
        (!v:tpsn_vec.
            v IN theta_weil_space (k,m)
            ==> theta_sum m
                  (theta_weil_ev (k,m)
                     (theta_weil_act (k,m)
                        (ring_mat2 (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))
                                   (ring_neg (adele_ring k)
                                             (ring_1(adele_ring k)))
                                   (ring_0(adele_ring k)),
                         ring_1(adele_ring m)) v)) =
                kw * theta_sum m (theta_weil_ev (k,m) v))
        ==> kw = Cx(&1) /\
            !a. ring_unit k a
                ==> theta_weil_eps (k,m) (adele_map k a) = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. ring_unit k a
        ==> theta_weil_eps (k:A ring,m:A ring) (adele_map k a) = kw`
  (LABEL_TAC "st") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ ~(a = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a:A`] FIELD_UNIT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_neg k (a:A) IN ring_carrier k /\ ~(ring_neg k a = ring_0 k) /\
      ring_inv k (ring_neg k (ring_inv k (ring_neg k a))) = a`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; TPSN_FIELD_INV_NEG_INV_NEG];
      ALL_TAC] THEN
    ABBREV_TAC `be = ring_neg k (a:A)` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `kw:complex`; `ring_neg k (ring_1 k):A`;
      `ring_0 k:A`; `be:A`; `ring_neg k (ring_1 k):A`]
     TPSN_MULTIPLIER_BRUHAT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `be:A`] TPSN_MAT2_WEYL_UNIPOTENT_WEYL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "m1" o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `kw:complex`; `be:A`]
      TPSN_MULTIPLIER_WEYL_UNIPOTENT_WEYL) THEN
    TPSN_ANTS_TAC THEN DISCH_THEN(LABEL_TAC "m2") THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_POSITIVE_VECTOR) THEN
    TPSN_ANTS_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `vp:tpsn_vec` STRIP_ASSUME_TAC) THEN
    USE_THEN "m1" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(vp:tpsn_vec) IN theta_weil_space (k:A ring,m:A ring)`))) THEN
    USE_THEN "m2" (fun th -> SUBST1_TAC(MATCH_MP th
      (ASSUME `(vp:tpsn_vec) IN theta_weil_space (k:A ring,m:A ring)`))) THEN
    ASM_REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL] THEN
    UNDISCH_TAC `~(kw = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [TPSN_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
    USE_THEN "st" (fun th ->
      MP_TAC(MATCH_MP th (ISPEC `k:A ring` RING_UNIT_1))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K5) THEN TPSN_ANTS_TAC THEN
    DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP (CONJUNCT1 th)
        (ISPEC `adele_ring (k:A ring)` RING_UNIT_1)) THEN
      MP_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2 th))
        (CONJ (ISPEC `adele_ring (k:A ring)` RING_UNIT_1)
              (ISPEC `adele_ring (k:A ring)` RING_UNIT_1)))) THEN
    REWRITE_TAC[MATCH_MP RING_MUL_LID
      (ISPEC `adele_ring (k:A ring)` RING_1)] THEN
    CONV_TAC COMPLEX_RING;
    DISCH_THEN(fun th -> ASM_SIMP_TAC[] THEN REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Invariance under SL2(k): the multiplier of the Bruhat normal form is 1.   *)
(* ------------------------------------------------------------------------- *)

let TPSN_THETA_SUM_SL2 = prove
 (`!(k:A ring) (m:A ring) kw.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        ~(kw = Cx(&0)) /\
        (!v:tpsn_vec.
            v IN theta_weil_space (k,m)
            ==> theta_sum m
                  (theta_weil_ev (k,m)
                     (theta_weil_act (k,m)
                        (ring_mat2 (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))
                                   (ring_neg (adele_ring k)
                                             (ring_1(adele_ring k)))
                                   (ring_0(adele_ring k)),
                         ring_1(adele_ring m)) v)) =
                kw * theta_sum m (theta_weil_ev (k,m) v))
        ==> !(g:A^2^2) (v:tpsn_vec).
                g IN group_carrier(special_linear_group k) /\
                v IN theta_weil_space (k,m)
                ==> theta_sum m
                      (theta_weil_ev (k,m)
                         (theta_weil_act (k,m)
                            (ring_matrix_map (adele_map k) g,
                             ring_1(adele_ring m)) v)) =
                    theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `kw:complex`]
    TPSN_WEIL_ARGUMENT) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "eps")) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `Cx(&1)`; `(g:A^2^2)$1$1`; `(g:A^2^2)$1$2`;
    `(g:A^2^2)$2$1`; `(g:A^2^2)$2$2`] TPSN_MULTIPLIER_BRUHAT) THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN TPSN_ANTS_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `v:tpsn_vec`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_INV; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The torus: clause K3 at a principal idele y of m (its idele norm is 1,    *)
(* and x |-> x y permutes m).                                                *)
(* ------------------------------------------------------------------------- *)

let TPSN_THETA_SUM_TORUS = prove
 (`!(k:A ring) (m:A ring) y t (v:tpsn_vec).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        ring_unit m y /\ algebra_norm (k,m) I y = t /\
        v IN theta_weil_space (k,m)
        ==> theta_sum m
              (theta_weil_ev (k,m)
                 (theta_weil_act (k,m)
                    (ring_mat2 (adele_map k t)
                               (ring_0(adele_ring k)) (ring_0(adele_ring k))
                               (ring_1(adele_ring k)),
                     adele_map m y) v)) =
            theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_sum] THEN
  TPSN_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  TPSN_USE_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  SUBGOAL_THEN `field (m:A ring) /\ (y:A) IN ring_carrier m /\
                ~(y = ring_0 m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MP_TAC(ISPECL [`m:A ring`; `y:A`] FIELD_UNIT) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idelic_norm (k,m) I (adele_map m (y:A)) = adele_map k (t:A)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A ring`; `y:A`;
    `\x:A. theta_weil_ev (k:A ring,m:A ring) (v:tpsn_vec) (adele_map m x)`]
   USUM_FIELD_MUL_REINDEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K3) THEN TPSN_ANTS_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`adele_map (m:A ring) y`; `v:tpsn_vec`; `adele_map (m:A ring) x`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring m) (adele_map m x) (adele_map m y) =
    adele_map m (ring_mul m (y:A) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_1; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The rational pairs: (c,y) = (dg(N y),y) (dg(N y)^-1 c,1), the second      *)
(* factor in SL2(k).                                                         *)
(* ------------------------------------------------------------------------- *)

let TPSN_THETA_SUM_RATIONAL = prove
 (`!(k:A ring) (m:A ring) kw.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        ~(kw = Cx(&0)) /\
        (!v:tpsn_vec.
            v IN theta_weil_space (k,m)
            ==> theta_sum m
                  (theta_weil_ev (k,m)
                     (theta_weil_act (k,m)
                        (ring_mat2 (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))
                                   (ring_neg (adele_ring k)
                                             (ring_1(adele_ring k)))
                                   (ring_0(adele_ring k)),
                         ring_1(adele_ring m)) v)) =
                kw * theta_sum m (theta_weil_ev (k,m) v))
        ==> !p (v:tpsn_vec).
                p IN theta_rational_pairs (k,m) /\
                v IN theta_weil_space (k,m)
                ==> theta_sum m
                      (theta_weil_ev (k,m) (theta_weil_act (k,m) p v)) =
                    theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `kw:complex`]
    TPSN_THETA_SUM_SL2) THEN
  TPSN_ANTS_TAC THEN DISCH_THEN(LABEL_TAC "sl2") THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_rational_pairs; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:A^2^2` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))
   ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)))) THEN
  ABBREV_TAC `t = ring_matrix_det k (c:A^2^2)` THEN
  SUBGOAL_THEN `ring_unit k (t:A) /\ ring_matrix k (c:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_inv k t) (ring_0 k) (ring_0 k) (ring_1 k) IN
    group_carrier(general_linear_group (k:A ring)) /\
    ring_matrix_det k
      (ring_mat2 (ring_inv k t) (ring_0 k) (ring_0 k) (ring_1 k):A^2^2) =
    ring_inv k t`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC IN_GENERAL_LINEAR_GROUP_MAT2_DIAG THEN
    ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul k
      (ring_mat2 (ring_inv k t) (ring_0 k) (ring_0 k) (ring_1 k)) c IN
    group_carrier(special_linear_group (k:A ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SPECIAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_MUL] THEN
    SUBGOAL_THEN
     `ring_matrix k
        (ring_mat2 (ring_inv k t) (ring_0 k) (ring_0 k) (ring_1 k):A^2^2)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MUL_LINV];
    ALL_TAC] THEN
  TPSN_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  TPSN_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  TPSN_USE_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  TPSN_USE_TAC(ISPEC `k:A ring` THLF_MATRIX_MAP_FACTS) THEN
  TPSN_USE_TAC(ISPECL [`k:A ring`; `t:A`] THLF_DIAG_MAP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
    `ring_matrix_mul k
      (ring_mat2 (ring_inv k t) (ring_0 k) (ring_0 k) (ring_1 k))
      (c:A^2^2)`] TPSN_SL2_PAIR) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `(ring_mat2 (adele_map k t)
               (ring_0(adele_ring k)) (ring_0(adele_ring k))
               (ring_1(adele_ring k)),
     adele_map m (y:A)) IN theta_pairs (k:A ring,m:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[THLF_IN_PAIRS] THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_pair_mul (k:A ring,m:A ring)
     (ring_mat2 (adele_map k t)
                (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k)),
      adele_map m (y:A))
     (ring_matrix_map (adele_map k)
        (ring_matrix_mul k
           (ring_mat2 (ring_inv k t) (ring_0 k) (ring_0 k) (ring_1 k)) c),
      ring_1(adele_ring m)) =
    (ring_matrix_map (adele_map k) (c:A^2^2),adele_map m y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[theta_pair_mul; PAIR_EQ] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(THLF_GL_RULE
       `group_mul G x (group_mul G (group_inv G x) y) = (y:A^2^2)`) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_K1) THEN TPSN_ANTS_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k1a") (MP_TAC o SPECL
   [`(ring_mat2 (adele_map (k:A ring) t)
                (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k)),
      adele_map (m:A ring) (y:A))`;
    `(ring_matrix_map (adele_map (k:A ring))
        (ring_matrix_mul k
           (ring_mat2 (ring_inv k t) (ring_0 k) (ring_0 k) (ring_1 k))
           (c:A^2^2)),
      ring_1(adele_ring (m:A ring)))`;
    `v:tpsn_vec`])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `theta_sum m
     (theta_weil_ev (k:A ring,m:A ring)
        (theta_weil_act (k,m)
           (ring_matrix_map (adele_map k)
              (ring_matrix_mul k
                 (ring_mat2 (ring_inv k t) (ring_0 k) (ring_0 k) (ring_1 k))
                 (c:A^2^2)),
            ring_1(adele_ring m)) (v:tpsn_vec)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TPSN_THETA_SUM_TORUS THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "k1a" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "sl2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* b. The Weyl element. Psi = psi o Tr, psi = standard_adelic_character k    *)
(* and Tr = adelic_trace (k,m) I, is a nontrivial adelic additive character  *)
(* of m. The polar form of the norm form is the trace form: for adeles x,    *)
(* x', y of m with x + x' = j(Tr x) (x' the conjugate of x)                  *)
(*   psi(Nm(x + y) - Nm x - Nm y) = Psi(x' * y),                             *)
(* place by place. So the Weyl transform of ev v at a principal adele is a   *)
(* Fourier transform for Psi, and Poisson summation for the field m gives    *)
(* the constant.                                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The components of the adelic trace.                                       *)
(* ------------------------------------------------------------------------- *)

let TPSN_ADELIC_TRACE_INFINITE_COMPONENT = prove
 (`!(k:A ring) (m:A ring) v (y:tpsn_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        v IN infinite_places k
        ==> FST(adelic_trace (k,m) I y) (infinite_place_embedding k v) =
            FST y (theta_weil_emb1 (k,m) v) +
            FST y (theta_weil_emb2 (k,m) v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 4 cs) THEN
    ASSUME_TAC(el 5 cs)) THEN
  SUBST1_TAC(SYM(ISPEC `y:tpsn_adele` PAIR)) THEN
  REWRITE_TAC[adelic_trace; FST] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; VECTOR_ADD_RID]);;

let TPSN_ADELIC_TRACE_FINITE_COMPONENT = prove
 (`!(k:A ring) (m:A ring) P (y:tpsn_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        y IN ring_carrier(adele_ring m)
        ==> SND(adelic_trace (k,m) I y) P =
            algebra_trace
              (fraction_ring(adic_completion_ring (ring_of_integers k) P),
               completion_fibre (k,m) I P)
              (completion_fibre_hom (k,m) I P)
              (semilocal_idele (k,m) I P y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 3 cs) THEN MP_TAC(el 4 cs)) THEN
  REWRITE_TAC[theta_weil_local; weil_datum] THEN
  DISCH_THEN(ASSUME_TAC o find (tpsn_head "haar_measure" o concl) o
    CONJUNCTS) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `y:tpsn_adele` o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`; `theta_weil_unif (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`]
   WEIL_DATUM_COMPLETION_FIBRE) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(MP_TAC o
    SPEC `semilocal_idele (k:A ring,m:A ring) I P (y:tpsn_adele)` o
    last o CONJUNCTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBST1_TAC(SYM(ISPEC `y:tpsn_adele` PAIR)) THEN
  REWRITE_TAC[adelic_trace; semilocal_idele; SND; prime_fibre] THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The polar form of the norm of a quadratic algebra as a trace form: for    *)
(* x + x' = h(Tr x) (x' the conjugate of x), B(x,y) = Tr(x' * y). (For the   *)
(* Weil datum of FLT/weildatum.ml; from WEIL_POLAR_BILINEAR.)                *)
(* ------------------------------------------------------------------------- *)

let TPSN_WEIL_POLAR_CONJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !x x' y.
                x IN ring_carrier l /\ x' IN ring_carrier l /\
                y IN ring_carrier l /\
                ring_add l x x' = h(algebra_trace (k,l) h x)
                ==> weil_polar (k,l,h,nv,p0,psi,mu) x y =
                    algebra_trace (k,l) h (ring_mul l x' y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [FIRST_ASSUM MP_TAC THEN REWRITE_TAC[weil_datum] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "pol" o CONJUNCT1 o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  REPEAT STRIP_TAC THEN
  USE_THEN "pol" (fun th ->
    SUBST1_TAC(el 2 (CONJUNCTS(MATCH_MP th
      (CONJ (ASSUME `(x:B) IN ring_carrier l`)
            (ASSUME `(y:B) IN ring_carrier l`)))))) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `algebra_trace (k,l) (h:A->B) x`;
    `y:B`] ALGEBRA_TRACE_SCALAR) THEN
  ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && tpsn_head "ring_add" (lhs(concl th)))) THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB; ALGEBRA_TRACE_ADD; RING_MUL] THEN
  MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r a b) a = (b:A)`) THEN
  REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The polar form of the norm form on the adeles of m is the trace form:     *)
(* Nm(x + y) - Nm x - Nm y = Tr(x' * y) for x + x' = j(Tr x).                *)
(* ------------------------------------------------------------------------- *)

let TPSN_ADELIC_POLAR_TRACE = prove
 (`!(k:A ring) (m:A ring) (x:tpsn_adele) x' y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        x IN ring_carrier(adele_ring m) /\
        x' IN ring_carrier(adele_ring m) /\
        y IN ring_carrier(adele_ring m) /\
        ring_add (adele_ring m) x x' =
        adele_transport (k,m) I (adelic_trace (k,m) I x)
        ==> ring_sub (adele_ring k)
              (ring_sub (adele_ring k)
                 (idelic_norm (k,m) I (ring_add (adele_ring m) x y))
                 (idelic_norm (k,m) I x))
              (idelic_norm (k,m) I y) =
            adelic_trace (k,m) I (ring_mul (adele_ring m) x' y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_add (adele_ring m) x y IN ring_carrier(adele_ring (m:A ring)) /\
    ring_mul (adele_ring m) x' y IN ring_carrier(adele_ring m)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(adele_ring (m:A ring))
        ==> adelic_trace (k,m) I z IN ring_carrier(adele_ring (k:A ring)) /\
            idelic_norm (k,m) I z IN ring_carrier(adele_ring k)`
  (LABEL_TAC "car") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `z:tpsn_adele`]
      TPSN_TRACE_NORM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adelic_trace (k,m) I x IN ring_carrier(adele_ring (k:A ring)) /\
    adelic_trace (k,m) I (ring_mul (adele_ring m) x' y) IN
    ring_carrier(adele_ring k) /\
    idelic_norm (k,m) I (ring_add (adele_ring m) x y) IN
    ring_carrier(adele_ring k) /\
    idelic_norm (k,m) I x IN ring_carrier(adele_ring k) /\
    idelic_norm (k,m) I y IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TPSN_ADELE_EQ_COMPONENTS THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  CONJ_TAC THENL
   [(* the infinite places *)
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!z:tpsn_adele.
        FST(adelic_trace (k:A ring,m:A ring) I z)
           (infinite_place_embedding k v) =
        FST z (theta_weil_emb1 (k,m) v) + FST z (theta_weil_emb2 (k,m) v)`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC TPSN_ADELIC_TRACE_INFINITE_COMPONENT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && tpsn_head "ring_add" (lhs(concl th)) then
        MP_TAC(AP_TERM
          `\z:tpsn_adele. FST z (theta_weil_emb1 (k:A ring,m:A ring) v)` th)
        THEN
        MP_TAC(AP_TERM
          `\z:tpsn_adele. FST z (theta_weil_emb2 (k:A ring,m:A ring) v)` th)
      else failwith "not the hypothesis") THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
      THETA_WEIL_COMPONENTS_INFINITE) THEN
    TPSN_ANTS_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      ASM_SIMP_TAC[el 8 cs; el 9 cs; el 13 cs; el 16 cs; RING_SUB]) THEN
    CONV_TAC COMPLEX_RING;
    (* the primes *)
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:tpsn_adele.
        z IN ring_carrier(adele_ring m)
        ==> SND(adelic_trace (k:A ring,m:A ring) I z) P =
            algebra_trace
              (fraction_ring(adic_completion_ring (ring_of_integers k) P),
               completion_fibre (k,m) I P)
              (completion_fibre_hom (k,m) I P)
              (semilocal_idele (k,m) I P z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC TPSN_ADELIC_TRACE_FINITE_COMPONENT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && tpsn_head "ring_add" (lhs(concl th)) then
        MP_TAC(AP_TERM
          `\z:tpsn_adele. semilocal_idele (k:A ring,m:A ring) I P z` th)
      else failwith "not the hypothesis") THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_LOCAL_DATUM) THEN
    TPSN_ANTS_TAC THEN DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`semilocal_idele (k:A ring,m:A ring) I P (x:tpsn_adele)`;
      `semilocal_idele (k:A ring,m:A ring) I P (x':tpsn_adele)`;
      `semilocal_idele (k:A ring,m:A ring) I P (y:tpsn_adele)`] o
     MATCH_MP (tpsn_local TPSN_WEIL_POLAR_CONJ)) THEN
    REWRITE_TAC[theta_weil_local; weil_polar] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_COMPONENTS_FINITE) THEN
    TPSN_ANTS_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      ASM_SIMP_TAC[el 2 cs; el 3 cs; el 7 cs; el 11 cs; RING_SUB]) THEN
    CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* Tr(j u) = u + u; psi o Tr is a nontrivial adelic additive character of m. *)
(* ------------------------------------------------------------------------- *)

let TPSN_ADELIC_TRACE_BASECHANGE = prove
 (`!(k:A ring) (m:A ring) (u:tpsn_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        u IN ring_carrier(adele_ring k)
        ==> adele_transport (k,m) I u IN ring_carrier(adele_ring m) /\
            adelic_trace (k,m) I (adele_transport (k,m) I u) =
            ring_add (adele_ring k) u u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] ADELE_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      CONJUNCT1) THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`;
                 `adele_transport (k:A ring,m:A ring) I u`]
    TPSN_TRACE_NORM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC TPSN_ADELE_EQ_COMPONENTS THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`;
                   `adele_transport (k:A ring,m:A ring) I u`]
      TPSN_ADELIC_TRACE_INFINITE_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
      THETA_WEIL_COMPONENTS_INFINITE) THEN
    TPSN_ANTS_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MP_TAC(SPECL [`u:tpsn_adele`; `u:tpsn_adele`] (el 13 cs)) THEN
      MP_TAC(SPEC `u:tpsn_adele` (el 16 cs))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                   `adele_transport (k:A ring,m:A ring) I u`]
      TPSN_ADELIC_TRACE_FINITE_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_COMPONENTS_FINITE) THEN
    TPSN_ANTS_TAC THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      MP_TAC(SPECL [`u:tpsn_adele`; `u:tpsn_adele`] (el 7 cs)) THEN
      MP_TAC(SPEC `u:tpsn_adele` (el 6 cs)) THEN
      MP_TAC(SPEC `u:tpsn_adele` (el 11 cs))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_LOCAL_DATUM) THEN
    TPSN_ANTS_TAC THEN DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o el 3 o CONJUNCTS o
      MATCH_MP (tpsn_local WEIL_NORM_TRACE)) THEN
    ASM_SIMP_TAC[]]);;

let TPSN_TRACE_CHARACTER = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {}
        ==> adelic_additive_character m
              (\z. standard_adelic_character k (adelic_trace (k,m) I z)) /\
            ~(!z. z IN ring_carrier(adele_ring m)
                  ==> standard_adelic_character k (adelic_trace (k,m) I z) =
                      Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[adelic_additive_character] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "zero")
     (CONJUNCTS_THEN2 (LABEL_TAC "prin") (LABEL_TAC "cont"))))
   (X_CHOOSE_THEN `w:tpsn_adele` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(adele_ring (m:A ring))
        ==> adelic_trace (k,m) I z IN ring_carrier(adele_ring (k:A ring))`
  (LABEL_TAC "car") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `z:tpsn_adele`]
      TPSN_TRACE_NORM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TPSN_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier m
        ==> standard_adelic_character k
              (adelic_trace (k:A ring,m:A ring) I (adele_map m a)) = Cx(&1)`
  (LABEL_TAC "pm") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_TRACE_PRINCIPAL] THEN
    USE_THEN "prin" MATCH_MP_TAC THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:tpsn_adele`; `y:tpsn_adele`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_TRACE_ADD] THEN
      USE_THEN "add" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "pm" (fun th ->
        MP_TAC(MATCH_MP th (ISPEC `m:A ring` RING_0))) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "pm" MATCH_ACCEPT_TAC;
      MP_TAC(ISPECL
       [`adele_topology (m:A ring)`; `adele_topology (k:A ring)`;
        `euclidean:complex topology`;
        `adelic_trace (k:A ring,m:A ring) I`;
        `standard_adelic_character (k:A ring)`] CONTINUOUS_MAP_COMPOSE) THEN
      ASM_SIMP_TAC[ADELIC_TRACE_CONTINUOUS; o_DEF]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:tpsn_adele`] TPSN_ADELE_HALF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w2:tpsn_adele` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `adele_transport (k:A ring,m:A ring) I w2`) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `w2:tpsn_adele`]
    TPSN_ADELIC_TRACE_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THETA_WEIL_WEYL_CONSTANT: Poisson summation for the field m, a Haar       *)
(* measure mu of its adeles with mu(adelic box) = 1 and the character psi o  *)
(* Tr. With c the constant of THETA_WEIL_WEYL_TRANSFORM for mu: at the       *)
(* principal adele of x the transform of ev v is c times the Fourier         *)
(* transform of ev v at x - Tr x, and x |-> x - Tr x permutes m.             *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_WEYL_CONSTANT = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {}
        ==> ?c. ~(c = Cx(&0)) /\
                !v. v IN theta_weil_space (k,m)
                    ==> theta_sum m
                          (theta_weil_ev (k,m)
                             (theta_weil_act (k,m)
                                (ring_mat2 (ring_0 (adele_ring k))
                                           (ring_1 (adele_ring k))
                                           (ring_neg (adele_ring k)
                                              (ring_1 (adele_ring k)))
                                           (ring_0 (adele_ring k)),
                                 ring_1 (adele_ring m)) v)) =
                        c * theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `m:A ring` RING_OF_INTEGERS_FREE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `w:num->A`) THEN
  MP_TAC(ISPECL [`m:A ring`; `w:num->A`]
    ADELIC_BOX_HAAR_MEASURE_NORMALIZED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:(tpsn_adele)measure_space`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `mu:(tpsn_adele)measure_space`]
    THETA_WEIL_WEYL_TRANSFORM) THEN
  TPSN_ANTS_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wt")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:tpsn_vec` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPSN_TRACE_CHARACTER) THEN
  TPSN_ANTS_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (mu:(tpsn_adele)measure_space) =
                ring_carrier(adele_ring (m:A ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (ring_additive_group (adele_ring (m:A ring)))
                   (adele_topology m) (mu:(tpsn_adele)measure_space)` THEN
    REWRITE_TAC[haar_measure; left_invariant_measure;
                RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  TPSN_USE_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  MP_TAC(ISPECL
   [`m:A ring`; `w:num->A`; `mu:(tpsn_adele)measure_space`;
    `\z:tpsn_adele. standard_adelic_character (k:A ring)
                      (adelic_trace (k,m:A ring) I z)`;
    `theta_weil_ev (k:A ring,m:A ring) (v:tpsn_vec)`]
   ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
    MATCH_MP_TAC THETA_WEIL_EV_PURE_TENSOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_INV_1; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[theta_sum] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th]))) THEN
  TRANS_TAC EQ_TRANS
   `family_sum (ring_carrier (m:A ring))
      (\b:A. c *
             measure_integral (mu:(tpsn_adele)measure_space)
               (\y. standard_adelic_character k
                      (adelic_trace (k:A ring,m) I
                         (ring_neg (adele_ring m)
                            (ring_mul (adele_ring m) y (adele_map m b)))) *
                    theta_weil_ev (k,m) (v:tpsn_vec) y))` THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC APSB_USUM_CMUL THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`\x:A. ring_sub m x (algebra_trace (k:A ring,m:A ring) I x)`;
    `ring_carrier (m:A ring)`;
    `\b:A. c *
           measure_integral (mu:(tpsn_adele)measure_space)
             (\y. standard_adelic_character k
                    (adelic_trace (k:A ring,m:A ring) I
                       (ring_neg (adele_ring m)
                          (ring_mul (adele_ring m) y (adele_map m b)))) *
                  theta_weil_ev (k,m) (v:tpsn_vec) y)`]
   FAMILY_SUM_REINDEX) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier m
        ==> algebra_trace (k:A ring,m:A ring) I x IN ring_carrier m /\
            ring_sub m x (algebra_trace (k,m) I x) IN ring_carrier m /\
            ring_sub m (ring_sub m x (algebra_trace (k,m) I x))
                       (algebra_trace (k,m) I
                          (ring_sub m x (algebra_trace (k,m) I x))) = x`
  (LABEL_TAC "inv") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC TPSN_QUADRATIC_CONJ_INVOLUTION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "inv" (fun th ->
      MP_TAC(el 2 (CONJUNCTS(MATCH_MP th
        (ASSUME `(y:A) IN ring_carrier m`)))) THEN
      MP_TAC(el 2 (CONJUNCTS(MATCH_MP th
        (ASSUME `(x:A) IN ring_carrier m`))))) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && tpsn_head "ring_sub" (lhs(concl th))
      then SUBST1_TAC th else failwith "not the equation") THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x:A. ring_sub m x (algebra_trace (k:A ring,m:A ring) I x))
          (ring_carrier m) = ring_carrier m`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      USE_THEN "inv" (fun th ->
        ACCEPT_TAC(el 1 (CONJUNCTS(MATCH_MP th
          (ASSUME `(x:A) IN ring_carrier m`)))));
      DISCH_TAC THEN
      EXISTS_TAC
       `ring_sub m y (algebra_trace (k:A ring,m:A ring) I y)` THEN
      USE_THEN "inv" (fun th ->
        let cs = CONJUNCTS(MATCH_MP th
                   (ASSUME `(y:A) IN ring_carrier m`)) in
        REWRITE_TAC[el 1 cs; el 2 cs])];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "inv" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:A) IN ring_carrier m`))) THEN
  ABBREV_TAC `t = algebra_trace (k:A ring,m:A ring) I x` THEN
  SUBGOAL_THEN
   `adele_map m (x:A) IN ring_carrier(adele_ring m) /\
    adele_map m (ring_sub m x t) IN ring_carrier(adele_ring m)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "wt" (fun th ->
    SUBST1_TAC(CONJUNCT2(MATCH_MP th
      (CONJ (ASSUME `(v:tpsn_vec) IN theta_weil_space (k:A ring,m:A ring)`)
            (ASSUME `adele_map m (x:A) IN
                     ring_carrier(adele_ring (m:A ring))`))))) THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
   `(!y. y IN measure_carrier mu ==> (f:tpsn_adele->complex) y = g y)
    ==> measure_integral mu f = measure_integral mu g`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:tpsn_adele` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `adele_map (m:A ring) x`;
    `ring_neg (adele_ring (m:A ring)) (adele_map m (ring_sub m x t))`;
    `y:tpsn_adele`] TPSN_ADELIC_POLAR_TRACE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `x:A`]
      ADELIC_TRACE_PRINCIPAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`] ADELE_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `t:A` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
      REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_NEG th);
                   GSYM(MATCH_MP RING_HOMOMORPHISM_ADD th);
                   RING_NEG; RING_SUB]) THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add r x (ring_neg r (ring_sub r x t)) = (t:A)`) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r (ring_neg r a) y = ring_neg r (ring_mul r y (a:A))`) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The results without the hypothesis (W); the clause statements and the     *)
(* datum.                                                                    *)
(* ========================================================================= *)

let TPSN_EPS_PRINCIPAL = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {}
        ==> !a. ring_unit k a
                ==> theta_weil_eps (k,m) (adele_map k a) = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_WEYL_CONSTANT) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `kw:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `kw:complex`]
    TPSN_WEIL_ARGUMENT) THEN
  TPSN_ANTS_TAC THEN SIMP_TAC[]);;

let TPSN_THETA_SUM_RATIONAL_PAIRS = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {}
        ==> !p (v:tpsn_vec).
                p IN theta_rational_pairs (k,m) /\
                v IN theta_weil_space (k,m)
                ==> theta_sum m
                      (theta_weil_ev (k,m) (theta_weil_act (k,m) p v)) =
                    theta_sum m (theta_weil_ev (k,m) v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_WEYL_CONSTANT) THEN
  TPSN_ANTS_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `kw:complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC TPSN_THETA_SUM_RATIONAL THEN EXISTS_TAC `kw:complex` THEN
  ASM_REWRITE_TAC[]);;

let THETA_WEIL_K6_RATIONAL = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> (!p v. p IN theta_rational_pairs (k,m) /\
                   v IN (theta_weil_space (k,m))
                   ==> theta_sum m
                         ((theta_weil_ev (k,m))
                            ((theta_weil_act (k,m)) p v)) =
                       theta_sum m ((theta_weil_ev (k,m)) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TPSN_THETA_SUM_RATIONAL_PAIRS THEN ASM_REWRITE_TAC[]);;

let THETA_WEIL_K5_PRINCIPAL = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> (!a. ring_unit k a
                 ==> (theta_weil_eps (k,m))(adele_map k a) = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TPSN_EPS_PRINCIPAL THEN ASM_REWRITE_TAC[]);;

let THETA_KERNEL_DATUM_EXISTS = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> theta_kernel_datum (k,m) chi
              (theta_weil_space (k,m),theta_weil_act (k,m),
               theta_weil_ev (k,m),theta_weil_eps (k,m),
               theta_weil_vector (k,m) chi,theta_weil_level (k,m) chi,
               theta_weil_bad (k,m) chi)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hth ->
    PURE_ONCE_REWRITE_TAC[theta_kernel_datum] THEN
    MAP_EVERY (fun th -> STRIP_ASSUME_TAC(MATCH_MP th hth))
     [THETA_WEIL_K1; THETA_WEIL_K2; THETA_WEIL_K3; THETA_WEIL_K4;
      THETA_WEIL_K5; THETA_WEIL_K5_PRINCIPAL; THETA_WEIL_K6_SUMMABLE;
      THETA_WEIL_K6_RATIONAL; THETA_WEIL_K7; THETA_WEIL_K8; THETA_WEIL_K9;
      THETA_WEIL_K10; THETA_WEIL_K11; THETA_WEIL_K12; THETA_WEIL_K13]) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The abbreviations of types are removed; the interface is restored.        *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "tpsn_adele";;
remove_type_abbrev "tpsn_vec";;

the_interface := thetapoisson_saved_interface;;
