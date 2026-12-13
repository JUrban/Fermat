(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: lattice      *)
(* sums for the theta kernel datum of FLT/thetadatum.ml: the theta           *)
(* sum is continuous on the pairs, with the uniform bounds that the          *)
(* analysis of the theta lift uses.                                          *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m over k by the inclusion I,  *)
(* (S,act,ev,eps,v0,N,s0) a theta kernel datum for (k,m) and chi. Notation   *)
(* of this header: A_m = adele_ring m, the pairs = theta_pairs (k,m) with    *)
(* the subspace topology of PT = prod_topology (general_linear_topology      *)
(* (adele_ring k) (adele_topology k)) (idele_topology m), |x|^2 = the sum    *)
(* over the complex embeddings g of m of norm(FST x g) pow 2 for an adele x, *)
(* a "majorant" = a function h >= 0 on the finite adeles of m with           *)
(* schwartz_bruhat (finite_adele_topology (ring_of_integers m))              *)
(* (\y. Cx(h y)), H1 = the ideles u of m with idelic_norm (k,m) I u = 1.     *)
(*                                                                           *)
(* The statement:                                                            *)
(* THETA_SUM_CONTINUOUS                                                      *)
(*     For v in S the map p |-> theta_sum m (ev (act p v)) is continuous on  *)
(*     the pairs.                                                            *)
(* The lattice sums (general lemmas on a number field k; LS, LB, LT):        *)
(* THSM_GAUSSIAN_LATTICE_SUM_BOUND, _USUMMABLE, _SUM_BOUND_ADELE             *)
(*     For c > 0 and a majorant h the function x |-> exp(--c * (the sum over *)
(*     the complex embeddings g of norm(g x) pow 2)) * h(the finite adele of *)
(*     x) has bounded finite partial sums over ring_carrier k, and is        *)
(*     family_summable; also in the form with FST(adele_map k x) and         *)
(*     SND(adele_map k x), which is the form of clause K7 of the datum.      *)
(* THSM_ADELE_MAP_COMPONENTS, THSM_ADELE_MUL_COMPONENTS                      *)
(*     FST(adele_map k x) g = g x for an embedding g, and SND(adele_map k x) *)
(*     is the finite adele of x; the components of a product of adeles.      *)
(* THSM_NORM_PRODUCT_LOWER_BOUND                                             *)
(*     For a majorant h there is nu > 0 with nu <= the product over the      *)
(*     embeddings g of norm(g x) for all x <> 0 in k with h <> 0 at the      *)
(*     finite adele of x.                                                    *)
(* THSM_SCHWARTZ_BRUHAT_IDELE_TRANSLATES, _ADELE_TRANSLATES                  *)
(*     For a majorant h and a compact set w of finite ideles (of ideles)     *)
(*     there is a majorant h' with h(x u) <= h' x for all u in w.            *)
(* THSM_IDELE_COMPACT_LOWER_BOUND, THSM_MAJORANT_IDELE_TRANSLATE             *)
(*     On a compact set w of ideles the components at the embeddings are     *)
(*     bounded below by some e > 0; so exp(--c0 * |x u|^2) * h(SND(x u)) <=  *)
(*     exp(--c1 * |x|^2) * h'(SND x) for u in w, with c1 = c0 * e pow 2.     *)
(* The pairs:                                                                *)
(* THSM_CLOSED_IN_THETA_PAIRS, THSM_LOCALLY_COMPACT_SPACE_PAIRS,             *)
(* THSM_THETA_PAIRS_SUBSET_TOPSPACE                                          *)
(*     The pairs are a closed subset of PT, and PT is locally compact.       *)
(* THSM_THETA_PAIRS_NORM_ONE_TRANSLATE, THSM_COMPACT_IN_PAIR_TRANSLATES,     *)
(* THSM_CONTINUOUS_MAP_NORM_ONE_PAIR, THSM_CONTINUOUS_MAP_PAIR_TRANSLATE,    *)
(* THSM_THETA_PAIRS_UNIPOTENT                                                *)
(*     For u in H1 and a pair (g,h): (1,u) and (g,h u) are pairs, and        *)
(*     (1,u) (g,h) = (g,h u); the pairs (g,h u), (g,h) in a compact set of   *)
(*     pairs and u in a compact subset of H1, form a compact set of pairs;   *)
(*     u |-> (1,u) is continuous from H1 to the pairs, and ((g,h),u) |->     *)
(*     (g,h u) from the product of the pairs and H1 to the pairs. For an     *)
(*     adele b of k and n(b) = [1 b; 0 1]: (n(b),1) and (n(b) g,h) are       *)
(*     pairs.                                                                *)
(* The datum (the clauses used, as theorems, and their consequences):        *)
(* THSM_DATUM_ACT, _UNIPOTENT, _SCALE, _SUMMABLE, _MAJORANT, _CONTINUOUS     *)
(*     The clauses K1, K2, K3, the first part of K6, K7 and K8.              *)
(* THSM_DATUM_NORM_ONE_SHIFT, THSM_DATUM_NORM_ONE_TRANSLATE,                 *)
(* THSM_DATUM_UNIT_PAIR                                                      *)
(*     ev (act (1,u) v) x = ev v (x u), and ev (act (g,h u) v) x =           *)
(*     ev (act (g,h) v) (x u), for u in H1;                                  *)
(*     ev (act (1,1) v) x = ev v x.                                          *)
(* The uniform bounds:                                                       *)
(* THSM_THETA_COMPACT_MAJORANT, THSM_THETA_SUM_UNIFORM_BOUND                 *)
(*     For a compact set c of pairs and v in S: a function on m with bounded *)
(*     finite partial sums that bounds norm(ev (act p v) (adele_map m x))    *)
(*     for all p in c; so the finite partial sums of these norms are bounded *)
(*     by one constant for all p in c.                                       *)
(* THSM_THETA_TRANSLATE_MAJORANT, THSM_THETA_TRANSLATE_UNIFORM_BOUND         *)
(*     The same with the Gaussian majorant kept and a translation: for c as  *)
(*     before and a compact set w of ideles of m there are a0 >= 0, c0 > 0   *)
(*     and a majorant hf with norm(ev (act p v) (x u)) <= a0 * exp(--c0 *    *)
(*     |x|^2) * hf(SND x) for p in c, u in w and all adeles x of m; and the  *)
(*     finite partial sums over x in m of norm(ev (act p v) (adele_map m x * *)
(*     u)) are bounded by one constant.                                      *)
(* THSM_THETA_SUBSUM_NORM_LE, THSM_THETA_NORM_SUM_UNIFORM_BOUND,             *)
(* THSM_THETA_TRANSLATE_SUBSUM_NORM_LE,                                      *)
(* THSM_THETA_TRANSLATE_NORM_SUM_UNIFORM_BOUND                               *)
(*     The sum of the norms over a subset s of m as the real number          *)
(*     norm(family_sum s (\x. Cx(norm(ev (act p v) (adele_map m x))))): it   *)
(*     bounds the finite partial sums and the norm of the sum over s, and is *)
(*     bounded on a compact set of pairs uniformly in s; the same for the    *)
(*     family translated by an idele (by a compact set of ideles).           *)
(* Continuity:                                                               *)
(* THSM_THETA_SUBSUM_CONTINUOUS, THSM_THETA_NORM_SUBSUM_CONTINUOUS,          *)
(* THSM_THETA_NORM_SUM_CONTINUOUS_REAL                                       *)
(*     For every subset s of m the maps p |-> family_sum s (\x. ev (act p v) *)
(*     (adele_map m x)) and p |-> family_sum s (\x. Cx(norm(ev (act p v)     *)
(*     (adele_map m x)))) are continuous on the pairs.                       *)
(* THSM_DATUM_SHIFT_CONTINUOUS, THSM_THETA_SHIFT_SUBSUM_CONTINUOUS,          *)
(* THSM_THETA_SHIFT_NORM_SUBSUM_CONTINUOUS                                   *)
(*     For v in S the maps u |-> ev v (x u), u |-> family_sum s (\x. ev v    *)
(*     (adele_map m x * u)) and the same with norms are continuous on H1.    *)
(* THSM_THETA_PAIR_SHIFT_SUBSUM_CONTINUOUS,                                  *)
(* THSM_THETA_PAIR_SHIFT_NORM_SUBSUM_CONTINUOUS                              *)
(*     Jointly: (p,u) |-> family_sum s (\x. ev (act p v) (adele_map m x *    *)
(*     u)) and the same with norms are continuous on the product of the      *)
(*     pairs and H1.                                                         *)
(* The first step of the expansion on the unipotent group:                   *)
(* THSM_THETA_SUM_UNIPOTENT, THSM_THETA_SUM_NORM_ONE_TRANSLATE               *)
(*     theta_sum m (ev (act (n(b) g,h) v)) is the sum over x in m of         *)
(*     psi(b * (the principal adele of the norm of x)) * ev (act (g,h) v) x, *)
(*     psi = standard_adelic_character k; for u in H1, theta_sum m           *)
(*     (ev (act (g,h u) v)) is the sum over x in m of                        *)
(*     ev (act (g,h) v) (x u).                                               *)
(* Auxiliary general lemmas (the first sections of the file): the M-test     *)
(* THSM_CONTINUOUS_MAP_USUM, _LOCALLY_COMPACT (with the bound for the tails  *)
(* of a sum with bounded partial sums, ANT/algmisc.ml),                      *)
(* THSM_USUM_NORM_BOUNDS (the sum of the norms bounds the partial sums and   *)
(* the sum); THSM_SCHWARTZ_BRUHAT_BOUNDED, THSM_SCHWARTZ_BRUHAT_SUP_         *)
(* TRANSLATES; THSM_CONTINUOUS_MAP_GL2_DET; THSM_EXP_NEG_SQUARE_BOUND and    *)
(* THSM_FRACTIONAL_IDEAL_DENOMINATOR (corollaries of theorems of             *)
(* Multivariate/transcendentals.ml and ANT/fractional_ideals.ml),            *)
(* THSM_GAUSSIAN_WEIGHT_BOUND; THSM_IDELE_NORM_1, THSM_IDELIC_NORM_1 (the    *)
(* norms of the idele 1); and a few small ones. That the product of the      *)
(* norms of the conjugates of a nonzero algebraic integer is at least 1      *)
(* (LB) is a theorem of ANT/infinite_places.ml.                              *)
(*                                                                           *)
(* Route. LS: a majorant is bounded and vanishes at the finite adele of x    *)
(* unless d x is an algebraic integer, for one d <> 0 (FINITE_ADELE_COMPACT_ *)
(* SUPPORT_DENOMINATOR, FLT/adelicpoisson.ml); exp(--c * t pow 2) <= K /     *)
(* (1 + t) pow n for t >= 0, so the Gaussian is bounded by the weight of     *)
(* MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND (work/infinite_adele_      *)
(* mixed.ml), which is summable over the nonzero elements of the fractional  *)
(* ideal of the x with d x integral. (No Gaussian is shown to be a           *)
(* mixed_schwartz function.) LB: the product over the embeddings of          *)
(* norm(g(d x)) is at least 1 (the ideal norm). LT: h' x = the supremum of   *)
(* h(x u) over u in w, by a general lemma on a continuous action with a      *)
(* continuous inverse (THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES). Continuity: a   *)
(* Weierstrass M-test for family_sum (THSM_CONTINUOUS_MAP_USUM,              *)
(* _LOCALLY_COMPACT): a point of the pairs has a compact neighbourhood in    *)
(* the pairs, K7 gives the majorant there, LS its summability, K8 the        *)
(* continuity of the terms. The majorant for translates: K7 at the adele x   *)
(* u, then LT and the lower bound of the components of u. For u in H1: K3    *)
(* with norm 1 and K1.                                                       *)
(*                                                                           *)
(* Loading: the three needs lines below in this order (thetadatum.ml after   *)
(* the two chains); the file sets its numeral priorities and restores the    *)
(* interface at its end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 51 of the 60 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetasum_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/adelicpoissonsb.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := thetasum_saved_tie;;

let thetasum_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: real analysis, unordered sums (the Weierstrass M-test).   *)
(* ------------------------------------------------------------------------- *)

let THSM_EXP_NEG_SQUARE_BOUND = prove
 (`!c N. &0 < c
         ==> ?K. &0 < K /\
                 !t. &0 <= t
                     ==> exp(--c * t pow 2) <= K * inv((&1 + t) pow N)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `exp(&N pow 2 / (&4 * c))` THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:real`; `N:num`; `t:real`] GAUSSIAN_DECAY_POW) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= t ==> abs t = (t:real)`; REAL_MUL_LNEG;
               real_div]);;

let THSM_REAL_LE_MUL_MAJORANT = prove
 (`!g h b k w.
        &0 <= g /\ &0 <= h /\ h <= b /\ g <= k * w
        ==> g * h <= (k * b) * w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `g * b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(k * b) * w = (k * w) * b` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC);;

let THSM_CONTINUOUS_MAP_USUM = prove
 (`!(top:C topology) (s:B->bool) (f:C->B->real^N).
        (!x. x IN s ==> continuous_map (top,euclidean) (\p. f p x)) /\
        (!p0. p0 IN topspace top
              ==> ?u g b. open_in top u /\ p0 IN u /\
                          (!t. FINITE t /\ t SUBSET s ==> sum t g <= b) /\
                          (!p x. p IN u /\ x IN s ==> norm(f p x) <= g x))
        ==> continuous_map (top,euclidean) (\p. family_sum s (f p))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  REWRITE_TAC[IN_MBALL; EUCLIDEAN_METRIC; IN_UNIV] THEN
  X_GEN_TAC `p0:C` THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p0:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:C->bool` (X_CHOOSE_THEN `g:B->real`
   (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`s:B->bool`; `g:B->real`; `b:real`]
    SUM_BOUNDED_TAIL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e / &3`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!p:C. p IN u
          ==> dist(family_sum s ((f:C->B->real^N) p),vsum t (f p)) <= e / &3`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`s:B->bool`; `(f:C->B->real^N) p`]
      FAMILY_SUMS_DIST_LE) THEN
    EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC USUMS_USUM THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
      EXISTS_TAC `b:real` THEN X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum w (g:B->real)` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `vsum w ((f:C->B->real^N) p) = vsum t (f p) + vsum (w DIFF t) (f p)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `w:B->bool = t UNION (w DIFF t)`
         (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
        THENL [ASM SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC VSUM_UNION THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
        SET_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[NORM_ARITH `dist(a + b:real^N,a) = norm b`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum (w DIFF t) (g:B->real)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[FINITE_DIFF] THEN
        ASM SET_TAC[];
        MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[FINITE_DIFF] THEN ASM SET_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:C topology`; `t:B->bool`; `f:C->B->real^N`]
    CONTINUOUS_MAP_VSUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  DISCH_THEN(MP_TAC o SPEC `p0:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &3`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_MBALL; EUCLIDEAN_METRIC; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u INTER w:C->bool` THEN
  ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER] THEN
  X_GEN_TAC `p:C` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:C`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `p:C` th) THEN MP_TAC(SPEC `p0:C` th)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NORM_ARITH);;

let THSM_CONTINUOUS_MAP_USUM_LOCALLY_COMPACT = prove
 (`!(top:C topology) tp (s:B->bool) (f:C->B->real^N).
      locally_compact_space top /\ closed_in top tp /\
      (!x. x IN s
           ==> continuous_map (subtopology top tp,euclidean) (\p. f p x)) /\
      (!c. compact_in top c /\ c SUBSET tp
           ==> ?g b. (!t. FINITE t /\ t SUBSET s ==> sum t g <= b) /\
                     (!p x. p IN c /\ x IN s ==> norm(f p x) <= g x))
      ==> continuous_map (subtopology top tp,euclidean)
          (\p. family_sum s (f p))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC THSM_CONTINUOUS_MAP_USUM THEN
  ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
  X_GEN_TAC `p0:C` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p0:C` o
    GEN_REWRITE_RULE I [locally_compact_space]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:C->bool`; `k0:C->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `tp INTER k0:C->bool`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CLOSED_INTER_COMPACT_IN; INTER_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:B->real`; `b:real`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u0 INTER tp:C->bool`; `g:B->real`; `b:real`] THEN
  ASM_REWRITE_TAC[IN_INTER; OPEN_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
   [EXISTS_TAC `u0:C->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INTER] THEN ASM SET_TAC[]]);;

let THSM_USUM_NORM_BOUNDS = prove
 (`!(s:A->bool) (f:A->real^N).
      family_summable s f
      ==> (!t. FINITE t /\ t SUBSET s
               ==> sum t (\x. norm(f x)) <=
                   norm(family_sum s (\x. Cx(norm(f x))))) /\
          norm(family_sum s f) <= norm(family_sum s (\x. Cx(norm(f x))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC USUM_NORM_LE THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `family_summable s (\x:A. Cx(norm((f:A->real^N) x)))` MP_TAC
  THENL
   [UNDISCH_TAC `family_summable s (f:A->real^N)` THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX; REAL_ABS_NORM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP USUMS_USUM) THEN
  ABBREV_TAC `l = family_sum s (\x:A. Cx(norm((f:A->real^N) x)))` THEN
  REWRITE_TAC[family_sums] THEN DISCH_TAC THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `sum t (\x:A. norm((f:A->real^N) x)) - norm(l:complex)`) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t0 UNION t:A->bool`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION; VSUM_CX] THEN
  REWRITE_TAC[REAL_NOT_LT] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum (t0 UNION t) (\x:A. norm((f:A->real^N) x)) - norm(l:complex)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `a - l <= b - l <=> a <= b`] THEN
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION; NORM_POS_LE];
    REWRITE_TAC[dist] THEN
    MATCH_MP_TAC(NORM_ARITH
     `s <= norm(x:complex) ==> s - norm l <= norm(x - l)`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Schwartz-Bruhat functions on a topological space.         *)
(* ------------------------------------------------------------------------- *)

(* Copy of APS_SCHWARTZ_BRUHAT_BOUNDED, a local let of                       *)
(* ADELIC_PURE_TENSOR_PRINCIPAL_SUMMABLE in FLT/adelicpoisson.ml.            *)
let THSM_SCHWARTZ_BRUHAT_BOUNDED = prove
 (`!(top:A topology) (h:A->complex).
     schwartz_bruhat top h ==> ?b. !x. x IN topspace top ==> norm(h x) <= b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN
  ABBREV_TAC `cl = (top:A topology) closure_of
                    {x | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))}`
  THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `IMAGE (\c. {x | x IN topspace top /\ (h:A->complex) x IN {c}}) (:complex)`
     o CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [compact_in]) THEN
    REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c <=> (a /\ b) /\ c`] THEN
  REWRITE_TAC[FINITE_SUBSET_IMAGE] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`vv:(A->bool)->bool`; `s:complex->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM; IN_SING] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `(Cx(&0)) INSERT (s:complex->bool)` FINITE_IMP_BOUNDED) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; bounded] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN
  ASM_CASES_TAC `(h:A->complex) x = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(x:A) IN cl` MP_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`;
      `{x | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))}`]
      CLOSURE_OF_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES = prove
 (`!(top:A topology) (topw:B topology) (mu:A->B->A) (nu:A->B->A) w
    (h:A->real).
      hausdorff_space top /\ compact_in topw w /\
      continuous_map (prod_topology top topw,top) (\p. mu (FST p) (SND p)) /\
      continuous_map (prod_topology top topw,top) (\p. nu (FST p) (SND p)) /\
      (!x u. x IN topspace top /\ u IN topspace topw ==> nu (mu x u) u = x) /\
      (!y. &0 <= h y) /\ schwartz_bruhat top (\y. Cx(h y))
      ==> ?h'. (!y. &0 <= h' y) /\ schwartz_bruhat top (\y. Cx(h' y)) /\
               !x u. x IN topspace top /\ u IN w ==> h(mu x u) <= h' x`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `w:B->bool = {}` THENL
   [EXISTS_TAC `(\y. &0):A->real` THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LE_REFL; SCHWARTZ_BRUHAT_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->bool) SUBSET topspace topw` ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x u. x IN topspace top /\ u IN w
          ==> (mu:A->B->A) x u IN topspace top`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`prod_topology (top:A topology) (topw:B topology)`; `top:A topology`;
      `\p:A#B. (mu:A->B->A) (FST p) (SND p)`]
     CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_PROD_TOPOLOGY;
                    FORALL_PAIR_THM; IN_CROSS] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `\y:A. Cx(h y)`]
    THSM_SCHWARTZ_BRUHAT_BOUNDED) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  SUBGOAL_THEN
   `!x u. x IN topspace top /\ u IN w
          ==> (h:A->real)((mu:A->B->A) x u) <= b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs x <= b ==> x <= b`) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `h' = \x:A. if x IN topspace top
               then sup (IMAGE (\u:B. (h:A->real)((mu:A->B->A) x u)) w)
               else &0` THEN
  SUBGOAL_THEN
   `!x. x IN topspace top
        ==> (!u. u IN w ==> (h:A->real)((mu:A->B->A) x u) <= h' x) /\
            (!c. (!u. u IN w ==> h(mu x u) <= c) ==> h' x <= c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "h'" THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `IMAGE (\u:B. (h:A->real)((mu:A->B->A) x u)) w` SUP) THEN
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
    ANTS_TAC THENL [EXISTS_TAC `b:real` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. &0 <= h' y` ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN topspace top` THENL
     [UNDISCH_TAC `~(w:B->bool = {})` THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_TAC `u0:B`) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(h:A->real)((mu:A->B->A) x u0)` THEN ASM_SIMP_TAC[];
      EXPAND_TAC "h'" THEN ASM_REWRITE_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0. x0 IN topspace top
         ==> ?a. open_in top a /\ x0 IN a /\
                 !x u. x IN a /\ u IN w
                       ==> (h:A->real)((mu:A->B->A) x u) = h(mu x0 u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x0:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!u. u IN w
          ==> ?a v. open_in top a /\ open_in topw v /\ x0 IN a /\ u IN v /\
                    !x u'. x IN a /\ u' IN v
                           ==> (h:A->real)((mu:A->B->A) x u') = h(mu x0 u)`
    MP_TAC THENL
     [X_GEN_TAC `u:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`\p:A#B. (mu:A->B->A) (FST p) (SND p)`;
        `prod_topology (top:A topology) (topw:B topology)`;
        `top:A topology`;
        `{y:A | y IN topspace top /\
                Cx(h y) IN {Cx(h((mu:A->B->A) x0 u))}}`]
       OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `schwartz_bruhat top (\y:A. Cx(h y))` THEN
        REWRITE_TAC[schwartz_bruhat] THEN
        DISCH_THEN(MP_TAC o
          SPEC `{Cx((h:A->real)((mu:A->B->A) x0 u))}` o CONJUNCT1) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
      DISCH_THEN(MP_TAC o SPECL [`x0:A`; `u:B`]) THEN
      REWRITE_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS; IN_SING;
                  CX_INJ] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A->bool` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B->bool` THEN
      REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; IN_SING;
                  CX_INJ] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
     [RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`af:B->A->bool`; `vf:B->B->bool`] THEN DISCH_TAC THEN
    UNDISCH_TAC `compact_in topw (w:B->bool)` THEN REWRITE_TAC[compact_in] THEN
    DISCH_THEN(MP_TAC o SPEC `IMAGE (vf:B->B->bool) w` o CONJUNCT2) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FORALL_IN_IMAGE] THEN
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[TAUT `a /\ b /\ c <=> (a /\ b) /\ c`] THEN
    REWRITE_TAC[FINITE_SUBSET_IMAGE; LEFT_AND_EXISTS_THM;
                LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`vv:(B->bool)->bool`; `w0:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(w0:B->bool = {})` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `INTERS (IMAGE (af:B->A->bool) w0)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTERS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[IN_INTERS; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[IN_INTERS; FORALL_IN_IMAGE] THEN
      MAP_EVERY X_GEN_TAC [`x:A`; `u':B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?u:B. u IN w0 /\ (u':B) IN (vf:B->B->bool) u`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(u:B) IN w` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(h:A->real)((mu:A->B->A) x0 u)` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `h':A->real` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    X_GEN_TAC `x0:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x0:A` o check
     (fun th -> is_forall(concl th) &&
                is_imp(snd(dest_forall(concl th))) &&
                is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN topspace top` ASSUME_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h':A->real) x = h' x0` (fun th -> ASM_REWRITE_TAC[th]) THEN
    EXPAND_TAC "h'" THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(!u:B. u IN w ==> (f:B->real) u = g u)
      ==> IMAGE f w = IMAGE g w`) THEN
    X_GEN_TAC `u:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `kk = top closure_of {y:A | y IN topspace top /\ ~(Cx(h y) = Cx(&0))}` THEN
  SUBGOAL_THEN `compact_in top (kk:A->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `schwartz_bruhat top (\y:A. Cx(h y))` THEN
    ASM_REWRITE_TAC[schwartz_bruhat] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `kc = IMAGE (\p:A#B. (nu:A->B->A) (FST p) (SND p)) (kk CROSS w)` THEN
  SUBGOAL_THEN `compact_in top (kc:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "kc" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (top:A topology) (topw:B topology)` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `kc:A->bool` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; CX_INJ] THEN X_GEN_TAC `x:A` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?u:B. u IN w /\ ~((h:A->real)((mu:A->B->A) x u) = &0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((h':A->real) x = &0)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y /\ y <= &0 ==> y = &0`) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check
     (fun th -> is_forall(concl th) &&
                is_imp(snd(dest_forall(concl th))) &&
                is_conj(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SMT_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  EXPAND_TAC "kc" THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY EXISTS_TAC [`(mu:A->B->A) x u`; `u:B`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  EXPAND_TAC "kk" THEN
  MP_TAC(ISPECL [`top:A topology`;
    `{y:A | y IN topspace top /\ ~(Cx(h y) = Cx(&0))}`]
    CLOSURE_OF_SUBSET) THEN
  ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM; CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the determinant on GL2 of a topological ring.             *)
(* ------------------------------------------------------------------------- *)

let THSM_CONTINUOUS_MAP_GL2_DET = prove
 (`!(r:A ring) top.
      topological_ring r top
      ==> continuous_map (general_linear_topology r top:(A^2^2)topology,top)
                         (ring_matrix_det r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_ring])
  THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\g:A^2^2. ring_sub r (ring_mul r (g$1$1) (g$2$2))
                         (ring_mul r (g$1$2) (g$2$1))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A^2^2` THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM; ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(g:A^2^2)$1$1`; `(g:A^2^2)$1$2`; `(g:A^2^2)$2$1`;
      `(g:A^2^2)$2$2`] RING_MATRIX_DET_MAT2) THEN
    ASM_REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY; DIMINDEX_2; ARITH]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: a number field; the components of adeles and ideles.      *)
(* ------------------------------------------------------------------------- *)

let THSM_PRODUCT_INV_POW_LOWER = prove
 (`!(s:(A->real)->bool) x r n.
      FINITE s /\ (!v. v IN s ==> &0 <= v x /\ v x <= r)
      ==> inv((&1 + r) pow (n * CARD s))
          <= product s (\v. inv((&1 + v x) pow n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_POW_POW; REAL_INV_POW] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_CONST] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A->real`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= inv(&1 + r)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_LE] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_REAL_ARITH_TAC);;

let THSM_GAUSSIAN_WEIGHT_BOUND = prove
 (`!(k:A ring) c n.
      number_field k /\ &0 < c
      ==> ?K. &0 < K /\
              !x. exp(--c * sum (complex_embeddings k) (\g. norm(g x) pow 2))
                  <= K * product (real_infinite_places k)
                                 (\v. inv((&1 + v x) pow n)) *
                         product (complex_infinite_places k)
                                 (\v. inv((&1 + v x) pow (2 * n)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `nn = n * CARD(real_infinite_places (k:A ring)) +
         (2 * n) * CARD(complex_infinite_places k)` THEN
  MP_TAC(SPECL [`c:real`; `nn:num`] THSM_EXP_NEG_SQUARE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `K:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:A` THEN
  ABBREV_TAC
   `ss = sum (complex_embeddings k) (\g:A->complex. norm(g(x:A)) pow 2)` THEN
  SUBGOAL_THEN `&0 <= ss` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN MATCH_MP_TAC SUM_POS_LE THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(real_infinite_places (k:A ring)) /\
    FINITE(complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:A->real. v IN infinite_places k ==> &0 <= v x /\ v x <= sqrt ss`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_places; FORALL_IN_IMAGE; NORM_POS_LE] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_RSQRT THEN EXPAND_TAC "ss" THEN
    MP_TAC(ISPECL
     [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
      `\g:A->complex. norm(g(x:A)) pow 2`] SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET; SUM_SING;
                 REAL_LE_POW_2];
    ALL_TAC] THEN
  ABBREV_TAC `r = sqrt ss` THEN
  SUBGOAL_THEN `&0 <= r /\ r pow 2 = ss` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[SQRT_POS_LE; SQRT_POW_2]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r:real` o check
   (fun th -> is_forall(concl th) &&
              type_of(fst(dest_forall(concl th))) = `:real`)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  EXPAND_TAC "nn" THEN REWRITE_TAC[REAL_POW_ADD; REAL_INV_MUL] THEN
  SUBGOAL_THEN `!j. &0 <= inv((&1 + r) pow j)` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC THSM_PRODUCT_INV_POW_LOWER THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET]);;

let THSM_FRACTIONAL_IDEAL_DENOMINATOR = prove
 (`!(k:A ring) d.
      number_field k /\ d IN ring_carrier(ring_of_integers k) /\
      ~(d = ring_0 k)
      ==> fractional_ideal (ring_of_integers k,k) I
            {x | x IN ring_carrier k /\
                 ring_mul k d x IN ring_carrier(ring_of_integers k)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `d:A`]
    FRACTIONAL_IDEAL_WITH_DENOMINATOR) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; RING_OF_INTEGERS; I_THM;
               IMAGE_I]);;

let THSM_ADELE_MAP_COMPONENTS = prove
 (`!(k:A ring) x.
     (!g. g IN complex_embeddings k ==> FST(adele_map k x) g = g x) /\
     SND(adele_map k x) = finite_adele_map (ring_of_integers k,k) I x`,
  REWRITE_TAC[adele_map; infinite_adele_map] THEN SIMP_TAC[RESTRICTION]);;

let THSM_ADELE_MAP_SUM_NORM = prove
 (`!(k:A ring) x.
     sum (complex_embeddings k) (\g. norm(FST(adele_map k x) g) pow 2) =
     sum (complex_embeddings k) (\g. norm(g x) pow 2)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  SIMP_TAC[THSM_ADELE_MAP_COMPONENTS]);;

let THSM_ADELE_MUL_COMPONENTS = prove
 (`!(k:A ring) x u.
     (!e. e IN complex_embeddings k
          ==> FST(ring_mul (adele_ring k) x u) e = FST x e * FST u e) /\
     SND(ring_mul (adele_ring k) x u) =
     ring_mul (finite_adele_ring (ring_of_integers k)) (SND x) (SND u)`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; INFINITE_ADELE_RING] THEN
  SIMP_TAC[RESTRICTION]);;

let THSM_IDELE_NORM_1 = prove
 (`!k:A ring. number_field k ==> idele_norm k (ring_1(adele_ring k)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring (k:A ring))`;
                 `ring_1(adele_ring (k:A ring))`] IDELE_NORM_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1(adele_ring (k:A ring))`]
    IDELE_NORM_POS) THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1] THEN
  REWRITE_TAC[REAL_ARITH `x = x * x <=> x * (x - &1) = &0`; REAL_ENTIRE] THEN
  REAL_ARITH_TAC);;

let THSM_IDELIC_NORM_1 = prove
 (`!(k:A ring) (m:A ring).
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I
      ==> idelic_norm (k,m) I (ring_1(adele_ring m)) = ring_1(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
  REWRITE_TAC[UNIT_GROUP]);;

let THSM_IDELE_COMPACT_LOWER_BOUND = prove
 (`!(k:A ring) w.
      number_field k /\ compact_in (idele_topology k) w
      ==> ?e. &0 < e /\
              !u g. u IN w /\ g IN complex_embeddings k
                    ==> e <= norm(FST u g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings (k:A ring)
        ==> ?e. &0 < e /\
                !u:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
                    u IN w ==> e <= norm(FST u g)`
  MP_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_CASES_TAC
     `w:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool = {}`
    THENL
     [EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01];
      ALL_TAC] THEN
    MP_TAC(ISPEC
     `IMAGE (\u:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
               norm(FST u (g:A->complex))) w`
     REAL_COMPACT_ATTAINS_INF) THEN
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; real_compact_def; EXISTS_IN_IMAGE;
                    FORALL_IN_IMAGE] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
      SUBGOAL_THEN
       `(\u:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
           FST u (g:A->complex)) = (\z. z g) o FST`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `infinite_idele_topology (k:A ring)` THEN
      REWRITE_TAC[idele_topology; CONTINUOUS_MAP_FST] THEN
      REWRITE_TAC[infinite_idele_topology] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_INFINITE_ADELE_EVAL];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `u0:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
     STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `norm(FST (u0:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
               (g:A->complex))` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    MATCH_MP_TAC IDELE_FST_COMPONENT_NONZERO THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `ef:(A->complex)->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ef:(A->complex)->real`; `complex_embeddings (k:A ring)`]
    LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REAL_LE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: lattice sums of Gaussian majorants (LS, LB, LT).          *)
(* ------------------------------------------------------------------------- *)

let THSM_GAUSSIAN_LATTICE_SUM_BOUND = prove
 (`!(k:A ring) c h.
      number_field k /\ &0 < c /\ (!y. &0 <= h y) /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y))
      ==> ?b. !t. FINITE t /\ t SUBSET ring_carrier k
                  ==> sum t (\x. exp(--c * sum (complex_embeddings k)
                                               (\g. norm(g x) pow 2)) *
                                 h(finite_adele_map (ring_of_integers k,k)
                                                    I x)) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool. Cx(h y)`]
   FINITE_ADELE_COMPACT_SUPPORT_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [schwartz_bruhat]) THEN
    SIMP_TAC[];
    REWRITE_TAC[CX_INJ] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP THSM_SCHWARTZ_BRUHAT_BOUNDED) THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN DISCH_THEN(X_CHOOSE_TAC `bh:real`) THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> h(finite_adele_map (ring_of_integers k,k) I x) <= bh`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `abs y <= b ==> y <= b`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `x:A`] APSB_ADELE_MAP_CARRIER) THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; adele_map; adele_ring;
                 PROD_RING; IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= bh` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `(h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real)
      (finite_adele_map (ring_of_integers k,k) I (ring_0 k:A))` THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `jj = {x:A | x IN ring_carrier k /\
                ring_mul k d x IN ring_carrier(ring_of_integers k)}` THEN
  MP_TAC(ISPECL [`k:A ring`; `jj:A->bool`; `0`; `0`; `&1`]
    MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN EXPAND_TAC "jj" THEN
    MATCH_MP_TAC THSM_FRACTIONAL_IDEAL_DENOMINATOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o SPEC `n0:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cw:real` (MP_TAC o SPEC `&1`)) THEN
  REWRITE_TAC[REAL_LE_REFL; real_pow; REAL_MUL_LID; REAL_INV_1;
              REAL_MUL_RID] THEN
  DISCH_THEN(LABEL_TAC "wt") THEN
  MP_TAC(SPECL [`k:A ring`; `c:real`; `n0:num`]
    THSM_GAUSSIAN_WEIGHT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kg:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kg"))) THEN
  EXISTS_TAC `bh + (kg * bh) * cw` THEN X_GEN_TAC `t:A->bool` THEN
  STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\x:A. (if x = ring_0 k then bh else &0) +
                 (kg * bh) *
                 (if x IN jj /\ ~(x = ring_0 k)
                  then product (real_infinite_places k)
                               (\v. inv((&1 + v x) pow n0)) *
                       product (complex_infinite_places k)
                               (\v. inv((&1 + v x) pow (2 * n0)))
                  else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "kg" (MP_TAC o SPEC `x:A`) THEN
    ABBREV_TAC
     `gx = exp(--c * sum (complex_embeddings k)
                         (\g:A->complex. norm(g(x:A)) pow 2))` THEN
    ABBREV_TAC
     `hx = (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real)
           (finite_adele_map (ring_of_integers k,k) I (x:A))` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= gx /\ gx <= &1` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "gx" THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      REWRITE_TAC[REAL_ARITH `--c * s <= &0 <=> &0 <= c * s`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= hx /\ hx <= bh` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "hx" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * hx` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LID] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC THSM_REAL_LE_MUL_MAJORANT THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `hx = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        UNDISCH_TAC `~((x:A) IN jj)` THEN EXPAND_TAC "jj" THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]]];
    ASM_SIMP_TAC[SUM_ADD; SUM_LMUL] THEN REWRITE_TAC[SUM_DELTA] THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= bh /\ b <= c ==> a + b <= bh + c`) THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        USE_THEN "wt" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[FINITE_RESTRICT] THEN SET_TAC[]]]]);;

let THSM_GAUSSIAN_LATTICE_SUM_BOUND_ADELE = prove
 (`!(k:A ring) c h.
      number_field k /\ &0 < c /\ (!y. &0 <= h y) /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y))
      ==> ?b. !t. FINITE t /\ t SUBSET ring_carrier k
                  ==> sum t (\x. exp(--c * sum (complex_embeddings k)
                                     (\g. norm(FST(adele_map k x) g) pow 2)) *
                                 h(SND(adele_map k x))) <= b`,
  REWRITE_TAC[THSM_ADELE_MAP_SUM_NORM; THSM_ADELE_MAP_COMPONENTS;
              THSM_GAUSSIAN_LATTICE_SUM_BOUND]);;

let THSM_GAUSSIAN_LATTICE_USUMMABLE = prove
 (`!(k:A ring) c h.
      number_field k /\ &0 < c /\ (!y. &0 <= h y) /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y))
      ==> family_summable (ring_carrier k)
            (\x. Cx(exp(--c * sum (complex_embeddings k)
                                  (\g. norm(g x) pow 2)) *
                    h(finite_adele_map (ring_of_integers k,k) I x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    X_CHOOSE_TAC `b:real` (MATCH_MP THSM_GAUSSIAN_LATTICE_SUM_BOUND th)) THEN
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX; REAL_ABS_MUL;
              REAL_ABS_EXP] THEN
  EXISTS_TAC `b:real` THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`]);;

let THSM_NORM_PRODUCT_LOWER_BOUND = prove
 (`!(k:A ring) h.
      number_field k /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y))
      ==> ?nu. &0 < nu /\
               !x. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                   ~(h(finite_adele_map (ring_of_integers k,k) I x) = &0)
                   ==> nu <= product (complex_embeddings k) (\g. norm(g x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool. Cx(h y)`]
   FINITE_ADELE_COMPACT_SUPPORT_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [schwartz_bruhat]) THEN
    SIMP_TAC[];
    REWRITE_TAC[CX_INJ] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `pd = product (complex_embeddings k) (\g:A->complex. norm(g(d:A)))` THEN
  SUBGOAL_THEN `&1 <= pd` ASSUME_TAC THENL
   [EXPAND_TAC "pd" THEN
    MATCH_MP_TAC RING_OF_INTEGERS_NORM_PRODUCT_GE_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < pd` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `inv pd` THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_mul k d x:A`]
    RING_OF_INTEGERS_NORM_PRODUCT_GE_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `product (complex_embeddings k)
            (\g:A->complex. norm(g(ring_mul k d x:A))) =
    pd * product (complex_embeddings k) (\g. norm(g x))`
  SUBST1_TAC THENL
   [EXPAND_TAC "pd" THEN
    ASM_SIMP_TAC[GSYM PRODUCT_MUL; FINITE_COMPLEX_EMBEDDINGS] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `g:A->complex` THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_MUL] THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`d:A`; `x:A`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[REAL_ARITH `inv p = &1 / p`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_REWRITE_TAC[]);;

let THSM_SCHWARTZ_BRUHAT_IDELE_TRANSLATES = prove
 (`!(k:A ring) h wf.
      number_field k /\ (!y. &0 <= h y) /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y)) /\
      compact_in (finite_idele_topology (ring_of_integers k)) wf
      ==> ?h'. (!y. &0 <= h' y) /\
               schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                               (\y. Cx(h' y)) /\
               !x u. x IN ring_carrier
                            (finite_adele_ring (ring_of_integers k)) /\
                     u IN wf
                     ==> h(ring_mul (finite_adele_ring (ring_of_integers k))
                                    x u) <= h' x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL
   [`finite_adele_topology (ring_of_integers (k:A ring))`;
    `finite_idele_topology (ring_of_integers (k:A ring))`;
    `\x u. ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) x u`;
    `\x u. ring_mul (finite_adele_ring (ring_of_integers (k:A ring))) x
             (ring_inv (finite_adele_ring (ring_of_integers k)) u)`;
    `wf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`]
   THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES) THEN
  ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY;
               TOPSPACE_FINITE_ADELE_TOPOLOGY;
               TOPSPACE_FINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `continuous_map
     (prod_topology (finite_adele_topology (ring_of_integers (k:A ring)))
                    (finite_idele_topology (ring_of_integers k)),
      finite_idele_topology (ring_of_integers k)) SND /\
    continuous_map
     (finite_idele_topology (ring_of_integers (k:A ring)),
      finite_adele_topology (ring_of_integers k)) (\x. x) /\
    continuous_map
     (finite_idele_topology (ring_of_integers (k:A ring)),
      finite_idele_topology (ring_of_integers k))
     (ring_inv (finite_adele_ring (ring_of_integers k)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_SND;
                 CONTINUOUS_MAP_FINITE_IDELE_INCLUSION] THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      TOPOLOGICAL_GROUP_FINITE_IDELES) THEN
    ASM_REWRITE_TAC[topological_group; UNIT_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING] THEN
    REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
    SUBGOAL_THEN
     `SND:((A->bool)->(num->A->bool)#(num->A->bool)->bool)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
          ->((A->bool)->(num->A->bool)#(num->A->bool)->bool) =
      (\x. x) o SND`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF; ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `finite_idele_topology (ring_of_integers (k:A ring))` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING] THEN
    REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
    SUBGOAL_THEN
     `(\p:((A->bool)->(num->A->bool)#(num->A->bool)->bool)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
         ring_inv (finite_adele_ring (ring_of_integers (k:A ring))) (SND p)) =
      (\x. x) o
      (ring_inv (finite_adele_ring (ring_of_integers k)) o SND)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `finite_idele_topology (ring_of_integers (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `finite_idele_topology (ring_of_integers (k:A ring))` THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                 RING_MUL_RINV; RING_MUL_RID]]);;

let THSM_SCHWARTZ_BRUHAT_ADELE_TRANSLATES = prove
 (`!(k:A ring) h w.
      number_field k /\ (!y. &0 <= h y) /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y)) /\
      compact_in (idele_topology k) w
      ==> ?h'. (!y. &0 <= h' y) /\
               schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                               (\y. Cx(h' y)) /\
               !x u. x IN ring_carrier(adele_ring k) /\ u IN w
                     ==> h(SND(ring_mul (adele_ring k) x u)) <= h'(SND x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`;
    `IMAGE SND
      (w:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool)`]
   THSM_SCHWARTZ_BRUHAT_IDELE_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[idele_topology; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `h':((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[THSM_ADELE_MUL_COMPONENTS] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      ring_carrier(adele_ring k)` THEN
    REWRITE_TAC[adele_ring; PROD_RING] THEN
    SPEC_TAC(`x:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`,
             `x:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
    SIMP_TAC[FORALL_PAIR_THM; IN_CROSS];
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

let THSM_MAJORANT_IDELE_TRANSLATE = prove
 (`!(k:A ring) c0 h w.
      number_field k /\ &0 < c0 /\ (!y. &0 <= h y) /\
      schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                      (\y. Cx(h y)) /\
      compact_in (idele_topology k) w
      ==> ?c1 h'.
            &0 < c1 /\ (!y. &0 <= h' y) /\
            schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                            (\y. Cx(h' y)) /\
            !x u. x IN ring_carrier(adele_ring k) /\ u IN w
                  ==> exp(--c0 * sum (complex_embeddings k)
                           (\g. norm(FST(ring_mul (adele_ring k) x u) g)
                                pow 2)) *
                      h(SND(ring_mul (adele_ring k) x u))
                      <= exp(--c1 * sum (complex_embeddings k)
                                        (\g. norm(FST x g) pow 2)) *
                         h'(SND x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL THSM_SCHWARTZ_BRUHAT_ADELE_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `h':((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL THSM_IDELE_COMPACT_LOWER_BOUND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`c0 * e pow 2`;
    `h':((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_ARITH
   `--c * s <= --(c * e) * s' <=> c * (e * s') <= c * s`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[THSM_ADELE_MUL_COMPONENTS; COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The pairs: closed in a locally compact space; multiplication by ideles of *)
(* norm 1 and by unipotent matrices.                                         *)
(* ------------------------------------------------------------------------- *)

let THSM_LOCALLY_COMPACT_SPACE_PAIRS = prove
 (`!(k:A ring) (m:A ring).
      number_field k /\ number_field m
      ==> locally_compact_space
           (prod_topology
             (general_linear_topology (adele_ring k) (adele_topology k)
               :((((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)
                topology)
             (idele_topology m))`,
  SIMP_TAC[LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY;
           LOCALLY_COMPACT_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY;
           LOCALLY_COMPACT_SPACE_IDELE_TOPOLOGY]);;

let THSM_CLOSED_IN_THETA_PAIRS = prove
 (`!(k:A ring) (m:A ring).
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I
      ==> closed_in
           (prod_topology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (idele_topology m))
           (theta_pairs (k,m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `theta_pairs (k:A ring,m:A ring) =
    {p | p IN topspace
              (prod_topology
                (general_linear_topology (adele_ring k) (adele_topology k))
                (idele_topology m)) /\
         idelic_norm (k,m) I (SND p) = ring_matrix_det (adele_ring k) (FST p)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[theta_pairs; EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
                IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    REWRITE_TAC[CONJ_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAPS_EQ THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[HAUSDORFF_SPACE_ADELE_TOPOLOGY] THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_OF_SND] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      CONTINUOUS_MAP_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPEC `m:A ring` CONTINUOUS_MAP_IDELE_INCLUSION) THEN
    ASM_REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF; ETA_AX];
    REWRITE_TAC[CONTINUOUS_MAP_OF_FST; ETA_AX] THEN DISJ2_TAC THEN
    MATCH_MP_TAC THSM_CONTINUOUS_MAP_GL2_DET THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING]]);;

let THSM_THETA_PAIRS_SUBSET_TOPSPACE = prove
 (`!(k:A ring) (m:A ring).
      number_field m
      ==> theta_pairs (k,m) SUBSET
          topspace
           (prod_topology
             (general_linear_topology (adele_ring k) (adele_topology k))
             (idele_topology m))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; theta_pairs; IN_ELIM_PAIR_THM;
              TOPSPACE_PROD_TOPOLOGY; IN_CROSS;
              TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM]);;

let THSM_THETA_PAIRS_NORM_ONE_TRANSLATE = prove
 (`!(k:A ring) (m:A ring) g h u.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      (g,h) IN theta_pairs (k,m) /\
      ring_unit (adele_ring m) u /\
      idelic_norm (k,m) I u = ring_1(adele_ring k)
      ==> (ring_matrix_1(adele_ring k),u) IN theta_pairs (k,m) /\
          (g,ring_mul (adele_ring m) h u) IN theta_pairs (k,m) /\
          theta_pair_mul (k,m) (ring_matrix_1(adele_ring k),u) (g,h) =
          (g,ring_mul (adele_ring m) h u)`,
  REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM; theta_pair_mul; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_1; RING_UNIT_MUL; RING_MATRIX_MUL_LID] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP];
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`h:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `u:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[RING_MUL_RID; RING_MATRIX_DET];
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

let THSM_THETA_PAIRS_UNIPOTENT = prove
 (`!(k:A ring) (m:A ring) b g h.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      b IN ring_carrier(adele_ring k) /\ (g,h) IN theta_pairs (k,m)
      ==> (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                     (ring_1(adele_ring k)),
           ring_1(adele_ring m)) IN theta_pairs (k,m) /\
          theta_pair_mul (k,m)
            (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                       (ring_1(adele_ring k)),
             ring_1(adele_ring m)) (g,h) =
          (ring_matrix_mul (adele_ring k)
             (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) g,h) /\
          (ring_matrix_mul (adele_ring k)
             (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                        (ring_1(adele_ring k))) g,h) IN theta_pairs (k,m)`,
  REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM; theta_pair_mul; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `nb:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 =
    ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
              (ring_1(adele_ring (k:A ring)))` THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
     (nb:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) /\
    ring_matrix_det (adele_ring k) nb = ring_1(adele_ring k) /\
    nb IN group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nb" THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2;
                 IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                 RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_1; THSM_IDELIC_NORM_1; RING_MUL_LID;
               RING_UNIT_IN_CARRIER; RING_MATRIX_DET_MUL;
               RING_MATRIX_DET] THEN
  REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]);;

let THSM_CONTINUOUS_MAP_NORM_ONE_PAIR = prove
 (`!(k:A ring) (m:A ring).
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I
      ==> continuous_map
           (subtopology (idele_topology m)
              {u | ring_unit (adele_ring m) u /\
                   idelic_norm (k,m) I u = ring_1(adele_ring k)},
            subtopology
              (prod_topology
                (general_linear_topology (adele_ring k) (adele_topology k))
                (idele_topology m))
              (theta_pairs (k,m)))
           (\u. ring_matrix_1(adele_ring k),u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                CONTINUOUS_MAP_CONST] THEN
    DISJ2_TAC THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM] THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN
    MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The clauses of the theta kernel datum that are used, and the translation  *)
(* by ideles of norm 1.                                                      *)
(* ------------------------------------------------------------------------- *)

let THSM_DATUM_ACT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
     theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
     ==> (!p v. p IN theta_pairs (k,m) /\ v IN S ==> act p v IN S) /\
         (!p p' v. p IN theta_pairs (k,m) /\ p' IN theta_pairs (k,m) /\
                   v IN S
                   ==> act (theta_pair_mul (k,m) p p') v =
                       act p (act p' v))`,
  REWRITE_TAC[theta_kernel_datum] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let THSM_DATUM_UNIPOTENT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
     theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
     ==> !b v x. b IN ring_carrier(adele_ring k) /\ v IN S /\
                 x IN ring_carrier(adele_ring m)
                 ==> ev (act (ring_mat2 (ring_1(adele_ring k)) b
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k)),
                              ring_1(adele_ring m)) v) x =
                     standard_adelic_character k
                       (ring_mul (adele_ring k) b
                                 (idelic_norm (k,m) I x)) *
                     ev v x`,
  REWRITE_TAC[theta_kernel_datum] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let THSM_DATUM_SCALE = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
     theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
     ==> !u v x. ring_unit (adele_ring m) u /\ v IN S /\
                 x IN ring_carrier(adele_ring m)
                 ==> ev (act (ring_mat2 (idelic_norm (k,m) I u)
                                        (ring_0(adele_ring k))
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k)),
                              u) v) x =
                     Cx(sqrt(idele_norm m u)) *
                     ev v (ring_mul (adele_ring m) x u)`,
  REWRITE_TAC[theta_kernel_datum] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let THSM_DATUM_MAJORANT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
     theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
     ==> !c v. compact_in
                (prod_topology
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  (idele_topology m)) c /\
               c SUBSET theta_pairs (k,m) /\ v IN S
               ==> ?a0 c0 h.
                     &0 < c0 /\ (!y. &0 <= h y) /\
                     schwartz_bruhat
                       (finite_adele_topology (ring_of_integers m))
                       (\y. Cx(h y)) /\
                     !p x. p IN c /\ x IN ring_carrier(adele_ring m)
                           ==> norm(ev (act p v) x) <=
                               a0 * exp(--c0 * sum (complex_embeddings m)
                                              (\g. norm(FST x g) pow 2)) *
                               h(SND x)`,
  REWRITE_TAC[theta_kernel_datum] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let THSM_DATUM_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
     theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
     ==> !v x. v IN S /\ x IN ring_carrier(adele_ring m)
               ==> continuous_map
                    (subtopology
                      (prod_topology
                        (general_linear_topology (adele_ring k)
                                                 (adele_topology k))
                        (idele_topology m))
                      (theta_pairs (k,m)),
                     euclidean)
                    (\p. ev (act p v) x)`,
  REWRITE_TAC[theta_kernel_datum] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let THSM_DATUM_NORM_ONE_SHIFT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v u x.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      ring_unit (adele_ring m) u /\
      idelic_norm (k,m) I u = ring_1(adele_ring k) /\
      x IN ring_carrier(adele_ring m)
      ==> ev (act (ring_matrix_1(adele_ring k),u) v) x =
          ev v (ring_mul (adele_ring m) x u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC_ALL o MATCH_MP THSM_DATUM_SCALE) THEN
  ASM_REWRITE_TAC[GSYM RING_MATRIX_1_MAT2] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    IDELE_NORM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  ASM_SIMP_TAC[THSM_IDELE_NORM_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SQRT_1; COMPLEX_MUL_LID]);;

let THSM_DATUM_NORM_ONE_TRANSLATE = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v g h u x.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      (g,h) IN theta_pairs (k,m) /\
      ring_unit (adele_ring m) u /\
      idelic_norm (k,m) I u = ring_1(adele_ring k) /\
      x IN ring_carrier(adele_ring m)
      ==> ev (act (g,ring_mul (adele_ring m) h u) v) x =
          ev (act (g,h) v) (ring_mul (adele_ring m) x u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL THSM_THETA_PAIRS_NORM_ONE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSM_DATUM_ACT) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC THSM_DATUM_NORM_ONE_SHIFT THEN
  ASM_SMT_TAC[]);;

let THSM_DATUM_UNIT_PAIR = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v x.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      x IN ring_carrier(adele_ring m)
      ==> (ring_matrix_1(adele_ring k),ring_1(adele_ring m)) IN
          theta_pairs (k,m) /\
          ev (act (ring_matrix_1(adele_ring k),ring_1(adele_ring m)) v) x =
          ev v x`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM; RING_UNIT_1;
                RING_MATRIX_DET_1] THEN
    ASM_SIMP_TAC[THSM_IDELIC_NORM_1] THEN
    MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `S:X->bool`;
      `act:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#
           (((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->X->X`;
      `ev:X->((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `eps:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`; `v:X`;
      `ring_1(adele_ring (m:A ring))`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     THSM_DATUM_NORM_ONE_SHIFT) THEN
    ASM_SIMP_TAC[RING_UNIT_1; THSM_IDELIC_NORM_1; RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Uniform bounds on compact sets of pairs (M).                              *)
(* ------------------------------------------------------------------------- *)

let THSM_THETA_COMPACT_MAJORANT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v c.
      number_field m /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      compact_in
       (prod_topology
         (general_linear_topology (adele_ring k) (adele_topology k))
         (idele_topology m)) c /\
      c SUBSET theta_pairs (k,m)
      ==> ?g b. (!t. FINITE t /\ t SUBSET ring_carrier m ==> sum t g <= b) /\
                (!p x. p IN c /\ x IN ring_carrier m
                       ==> norm(ev (act p v) (adele_map m x)) <= g x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC_ALL o MATCH_MP THSM_DATUM_MAJORANT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a0:real`; `c0:real`;
    `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A ring`; `c0:real`;
    `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`]
   THSM_GAUSSIAN_LATTICE_SUM_BOUND_ADELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  EXISTS_TAC
   `\x:A. a0 * exp(--c0 * sum (complex_embeddings m)
                        (\g. norm(FST(adele_map m x) g) pow 2)) *
          (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real)
          (SND(adele_map m x))` THEN
  EXISTS_TAC `abs a0 * b` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL_ABS THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]]);;

let THSM_THETA_SUM_UNIFORM_BOUND = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v c.
      number_field m /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      compact_in
       (prod_topology
         (general_linear_topology (adele_ring k) (adele_topology k))
         (idele_topology m)) c /\
      c SUBSET theta_pairs (k,m)
      ==> ?b. !p t. p IN c /\ FINITE t /\ t SUBSET ring_carrier m
                    ==> sum t (\x. norm(ev (act p v) (adele_map m x))) <= b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP THSM_THETA_COMPACT_MAJORANT) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->real`
   (X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `b:real` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum t (g:A->real)` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[SUBSET]);;

let THSM_THETA_TRANSLATE_MAJORANT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v c w.
      number_field m /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      compact_in
       (prod_topology
         (general_linear_topology (adele_ring k) (adele_topology k))
         (idele_topology m)) c /\
      c SUBSET theta_pairs (k,m) /\
      compact_in (idele_topology m) w
      ==> ?a0 c0 hf.
            &0 <= a0 /\ &0 < c0 /\ (!y. &0 <= hf y) /\
            schwartz_bruhat (finite_adele_topology (ring_of_integers m))
                            (\y. Cx(hf y)) /\
            !p u x. p IN c /\ u IN w /\ x IN ring_carrier(adele_ring m)
                    ==> norm(ev (act p v) (ring_mul (adele_ring m) x u)) <=
                        a0 * exp(--c0 * sum (complex_embeddings m)
                                            (\e. norm(FST x e) pow 2)) *
                        hf(SND x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC_ALL o MATCH_MP THSM_DATUM_MAJORANT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a0:real`; `c0:real`;
    `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A ring`; `c0:real`;
    `h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`;
    `w:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
   THSM_MAJORANT_IDELE_TRANSLATE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`c1:real`;
    `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`abs a0`; `c1:real`;
    `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`] THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (m:A ring)) x u IN ring_carrier(adele_ring m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE o check
     (fun th -> free_in `w:((A->complex)->complex)#
                           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                           ->bool` (concl th))) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `a0 * exp(--c0 * sum (complex_embeddings (m:A ring))
               (\g. norm(FST(ring_mul (adele_ring m) x u) g) pow 2)) *
         (h:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real)
         (SND(ring_mul (adele_ring m) x u))` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LE]);;

let THSM_THETA_TRANSLATE_UNIFORM_BOUND = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v c w.
      number_field m /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      compact_in
       (prod_topology
         (general_linear_topology (adele_ring k) (adele_topology k))
         (idele_topology m)) c /\
      c SUBSET theta_pairs (k,m) /\
      compact_in (idele_topology m) w
      ==> ?b. !p u t.
                p IN c /\ u IN w /\ FINITE t /\ t SUBSET ring_carrier m
                ==> sum t (\x. norm(ev (act p v)
                                       (ring_mul (adele_ring m)
                                                 (adele_map m x) u))) <= b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
                       MP_TAC(MATCH_MP THSM_THETA_TRANSLATE_MAJORANT th)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a0:real`; `c0:real`;
    `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A ring`; `c0:real`;
    `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`]
   THSM_GAUSSIAN_LATTICE_SUM_BOUND_ADELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  EXISTS_TAC `abs a0 * b` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\x:A. a0 * exp(--c0 * sum (complex_embeddings m)
                               (\e. norm(FST(adele_map m x) e) pow 2)) *
                 (hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real)
                 (SND(adele_map m x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUM_POS_LE THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE]]);;

let THSM_THETA_TRANSLATE_SUBSUM_NORM_LE = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v p u s.
      number_field m /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      p IN theta_pairs (k,m) /\ ring_unit (adele_ring m) u /\
      s SUBSET ring_carrier m
      ==> family_summable s
            (\x. ev (act p v) (ring_mul (adele_ring m) (adele_map m x) u)) /\
          (!t. FINITE t /\ t SUBSET s
               ==> sum t (\x. norm(ev (act p v)
                                      (ring_mul (adele_ring m)
                                                (adele_map m x) u))) <=
                   norm(family_sum s
                         (\x. Cx(norm(ev (act p v)
                                         (ring_mul (adele_ring m)
                                                   (adele_map m x) u)))))) /\
          norm(family_sum s
                (\x. ev (act p v)
                        (ring_mul (adele_ring m) (adele_map m x) u))) <=
          norm(family_sum s
                (\x. Cx(norm(ev (act p v)
                                (ring_mul (adele_ring m)
                                          (adele_map m x) u)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `chi:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `S:X->bool`;
      `act:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#
           (((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))->X->X`;
      `ev:X->((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `eps:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`; `v:X`;
      `{p:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2#
          (((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))}`;
      `{u:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)}`]
     THSM_THETA_TRANSLATE_UNIFORM_BOUND) THEN
    ASM_REWRITE_TAC[COMPACT_IN_SING; SING_SUBSET; IN_SING] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
      MP_TAC(SPEC_ALL THSM_THETA_PAIRS_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `b:real` THEN DISCH_TAC THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET_TRANS];
    DISCH_THEN(MP_TAC o MATCH_MP THSM_USUM_NORM_BOUNDS) THEN
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the theta sum and of the sums over subsets (the statement   *)
(* THETA_SUM_CONTINUOUS; C).                                                 *)
(* ------------------------------------------------------------------------- *)

let THSM_THETA_SUBSUM_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v s.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      s SUBSET ring_carrier m
      ==> continuous_map
           (subtopology
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (idele_topology m))
             (theta_pairs (k,m)),
            euclidean)
           (\p. family_sum s (\x. ev (act p v) (adele_map m x)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC THSM_CONTINUOUS_MAP_USUM_LOCALLY_COMPACT THEN
  ASM_SIMP_TAC[THSM_LOCALLY_COMPACT_SPACE_PAIRS;
               THSM_CLOSED_IN_THETA_PAIRS] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP THSM_DATUM_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL THSM_THETA_COMPACT_MAJORANT) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS]; ASM_SMT_TAC[SUBSET]]]);;

let THETA_SUM_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     finite_order_hecke_character m chi /\
     theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S
     ==> continuous_map
          (subtopology
            (prod_topology
              (general_linear_topology (adele_ring k) (adele_topology k))
              (idele_topology m))
            (theta_pairs (k,m)),
           euclidean)
          (\p. theta_sum m (ev (act p v)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_sum] THEN
  MATCH_MP_TAC THSM_THETA_SUBSUM_CONTINUOUS THEN
  ASM_SMT_TAC[SUBSET_REFL]);;

let THSM_THETA_NORM_SUBSUM_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v s.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      s SUBSET ring_carrier m
      ==> continuous_map
           (subtopology
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (idele_topology m))
             (theta_pairs (k,m)),
            euclidean)
           (\p. family_sum s (\x. Cx(norm(ev (act p v) (adele_map m x)))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC THSM_CONTINUOUS_MAP_USUM_LOCALLY_COMPACT THEN
  ASM_SIMP_TAC[THSM_LOCALLY_COMPACT_SPACE_PAIRS;
               THSM_CLOSED_IN_THETA_PAIRS] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NORM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP THSM_DATUM_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL THSM_THETA_COMPACT_MAJORANT) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS]; ASM_SMT_TAC[SUBSET]]]);;

let THSM_DATUM_SHIFT_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v x.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      x IN ring_carrier(adele_ring m)
      ==> continuous_map
           (subtopology (idele_topology m)
              {u | ring_unit (adele_ring m) u /\
                   idelic_norm (k,m) I u = ring_1(adele_ring k)},
            euclidean)
           (\u. ev v (ring_mul (adele_ring m) x u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC_ALL o MATCH_MP THSM_DATUM_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL THSM_CONTINUOUS_MAP_NORM_ONE_PAIR) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] CONTINUOUS_MAP_EQ) THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC THSM_DATUM_NORM_ONE_SHIFT THEN ASM_SMT_TAC[]);;

let THSM_THETA_SHIFT_SUBSUM_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v s.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      s SUBSET ring_carrier m
      ==> continuous_map
           (subtopology (idele_topology m)
              {u | ring_unit (adele_ring m) u /\
                   idelic_norm (k,m) I u = ring_1(adele_ring k)},
            euclidean)
           (\u. family_sum s
                 (\x. ev v (ring_mul (adele_ring m) (adele_map m x) u)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL THSM_THETA_SUBSUM_CONTINUOUS) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL THSM_CONTINUOUS_MAP_NORM_ONE_PAIR) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] CONTINUOUS_MAP_EQ) THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC APSB_USUM_EQ THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC THSM_DATUM_NORM_ONE_SHIFT THEN
  ASM_SMT_TAC[APSB_ADELE_MAP_CARRIER; SUBSET]);;

let THSM_THETA_SHIFT_NORM_SUBSUM_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v s.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      s SUBSET ring_carrier m
      ==> continuous_map
           (subtopology (idele_topology m)
              {u | ring_unit (adele_ring m) u /\
                   idelic_norm (k,m) I u = ring_1(adele_ring k)},
            euclidean)
           (\u. family_sum s
                 (\x. Cx(norm(ev v (ring_mul (adele_ring m)
                                            (adele_map m x) u)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL THSM_THETA_NORM_SUBSUM_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL THSM_CONTINUOUS_MAP_NORM_ONE_PAIR) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] CONTINUOUS_MAP_EQ) THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC APSB_USUM_EQ THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC THSM_DATUM_NORM_ONE_SHIFT THEN
  ASM_SMT_TAC[APSB_ADELE_MAP_CARRIER; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The theta sum after a unipotent matrix and after a translation by an      *)
(* idele of norm 1 (the first step of the expansion on the unipotent group). *)
(* ------------------------------------------------------------------------- *)

let THSM_THETA_SUM_UNIPOTENT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v b g h.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      b IN ring_carrier(adele_ring k) /\ (g,h) IN theta_pairs (k,m)
      ==> theta_sum m
            (ev (act (ring_matrix_mul (adele_ring k)
                        (ring_mat2 (ring_1(adele_ring k)) b
                                   (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))) g,h) v)) =
          family_sum (ring_carrier m)
            (\x. standard_adelic_character k
                   (ring_mul (adele_ring k) b
                      (adele_map k (algebra_norm (k,m) I x))) *
                 ev (act (g,h) v) (adele_map m x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL THSM_THETA_PAIRS_UNIPOTENT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSM_DATUM_ACT) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[theta_sum] THEN MATCH_MP_TAC APSB_USUM_EQ THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP THSM_DATUM_UNIPOTENT th; APSB_ADELE_MAP_CARRIER;
                 IDELIC_NORM_ADELE_MAP]));;

let THSM_THETA_SUM_NORM_ONE_TRANSLATE = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v g h u.
      number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
      theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
      (g,h) IN theta_pairs (k,m) /\
      ring_unit (adele_ring m) u /\
      idelic_norm (k,m) I u = ring_1(adele_ring k)
      ==> theta_sum m (ev (act (g,ring_mul (adele_ring m) h u) v)) =
          family_sum (ring_carrier m)
            (\x. ev (act (g,h) v)
                    (ring_mul (adele_ring m) (adele_map m x) u))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_sum] THEN
  MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC THSM_DATUM_NORM_ONE_TRANSLATE THEN
  ASM_SMT_TAC[APSB_ADELE_MAP_CARRIER]);;

the_interface := thetasum_saved_interface;;
