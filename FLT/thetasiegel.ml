(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the theta    *)
(* lift of FLT/thetadatum.ml is bounded on translated Siegel sets, with      *)
(* an explicit exponentially decaying majorant, and the lift with the level  *)
(* is bounded and square integrable on Siegel unions.                        *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k by the   *)
(* inclusion I, k without real embedding, s the conjugation of m over k, chi *)
(* a Hecke character of m of finite order, mu a Haar measure of the ideles   *)
(* of m and d a fundamental domain of the principal ideles,                  *)
(* (S,act,ev,eps,v0,N,s0) a theta kernel datum for (k,m) and chi, R a        *)
(* transversal (theta_unit_transversal (k,m) s0 R). "NFX" is the hypothesis  *)
(* that chi is not fixed by s: chi(s y) <> chi y for some idele y of m.      *)
(* Notation of this header: A = adele_ring k, G = GL2(A), Nm = idelic_norm   *)
(* (k,m) I, n(x) = [1 x; 0 1], dg(t) = [t 0; 0 1], sc(z) = [z 0; 0 z], the   *)
(* pairs = theta_pairs (k,m), FP = theta_lift_pairs, FX = theta_lift and     *)
(* FF = theta_level_lift (at v0), K = adelic_maximal_compact k, SS =         *)
(* centre_cut_siegel_set k c u d1 d2, an adele has the infinite part FST and *)
(* the finite part SND, n(k) and n(m) = the numbers of complex embeddings of *)
(* k and of m (n(m) = 2 n(k): THSG_CARD_COMPLEX_EMBEDDINGS_QUADRATIC).       *)
(*                                                                           *)
(* The statements:                                                           *)
(* THETA_LEVEL_LIFT_BOUNDED_SIEGEL                                           *)
(*     Under NFX, for 0 < c, 0 < d1 and a finite subset t of G, FF is        *)
(*     bounded on siegel_union k t c u d1 d2.                                *)
(* THETA_LEVEL_LIFT_SQUARE_INTEGRABLE                                        *)
(*     Under the same hypotheses FF is in measure_lp (restrict_measure m0    *)
(*     (siegel_union k t c u d1 d2)) (&2) for every Haar measure m0 of G.    *)
(* The majorant (steps S1 to S4):                                            *)
(* THSG_THETA_LIFT_SIEGEL_MAJORANT                                           *)
(*     Under NFX, for x1 in G and 0 < c there are B >= 0 and c2 > 0 with     *)
(*       norm(FX(g x1)) <= B * sqrt h * exp(--c2 * h rpow (&1 / &(n(k))))    *)
(*     for all g in SS, where h = arch_height k (ring_matrix_map FST g) is   *)
(*     the product of the local heights of g over the embeddings of k. With  *)
(*     Y = sqrt h and r = n(k) / 2 (the number of complex places) this is    *)
(*     B * Y * exp(--c2 * Y rpow (&1 / &r)); that the heights at conjugate   *)
(*     embeddings agree is not needed and not proved.                        *)
(* THSG_THETA_LIFT_BOUNDED_SIEGEL_TRANSLATE                                  *)
(*     So FX is bounded on the right translate of SS by x1.                  *)
(* S4, the estimate on the pairs:                                            *)
(* THSG_LIFT_PAIRS_ESTIMATE_EXPLICIT                                         *)
(*     Let Cp be a set of pairs, W a set of ideles of m of norm 1 that       *)
(*     covers the ideles of norm 1 modulo the elements of m of norm 1, and   *)
(*     a0 >= 0, c0 > 0, hf >= 0 (a function on the finite adeles of m),      *)
(*     nu > 0, b4, sH, c > 0 such that                                       *)
(*       norm(ev (act p v0) (x u)) <= a0 * exp(--c0 * |x|^2) * hf(SND x)     *)
(*         for p in Cp, u in W and all adeles x of m (|x|^2 = the sum of     *)
(*         norm(FST x e) pow 2 over the embeddings e of m),                  *)
(*       nu <= the product over e of norm(e z) for z <> 0 in m with hf <> 0  *)
(*         at the finite adele of z,                                         *)
(*       the finite sums over z in m of exp(--(c0 * c / &2) * |z|^2) *       *)
(*         hf(the finite adele of z) are at most b4,                         *)
(*       sqrt(idele_norm m hc) <= sH for (c1,hc) in Cp.                      *)
(*     Then for all adeles x of k, all (c1,hc) in Cp and all ideles hb of m  *)
(*     with finite part 1 and c <= norm(FST hb e) pow 2 at every e, with     *)
(*     y = idele_norm m hb:                                                  *)
(*       norm(FP (n(x) (dg(Nm hb) c1), hb hc)) <=                            *)
(*       (sH * mu(band) * a0 * b4) * y *                                     *)
(*       exp(--(c0 / &2 * &(n(m))) * ((nu * y) pow 2) rpow (&1 / &(n(m)))).  *)
(*     (mu(band) = the measure of the norm band of d in theta_class_         *)
(*     average.)                                                             *)
(* THSG_LIFT_PAIRS_ESTIMATE                                                  *)
(*     For a compact set Cp of pairs and c > 0 such data exist; so there are *)
(*     B >= 0 and c2 > 0 with norm(FP (n(x) (dg(Nm hb) c1), hb hc)) <=       *)
(*     B * y * exp(--c2 * y rpow (&2 / &(n(m)))), namely B = abs(sH *        *)
(*     mu(band) * a0 * b4) and c2 = (c0 / &2 * &(n(m))) * (nu pow 2) rpow    *)
(*     (&1 / &(n(m))).                                                       *)
(* THSG_DATUM_UPPER_TRIANGULAR, THSG_THETA_SUM_SPLIT_ZERO,                   *)
(* THSG_LIFT_PAIRS_NONZERO_TERMS_BOUND, THSG_NONZERO_TERM_BOUND              *)
(*     The steps of S4: ev (act (n(x) (dg(Nm hb) c1), hb hc) v) y =          *)
(*     psi(x Nm y) * sqrt(idele_norm m hb) * ev (act (c1,hc) v) (y hb) (K1   *)
(*     to K3); the term z = 0 of the theta sum at (g,h u) does not depend on *)
(*     u; hence (the class average of chi is 0 under NFX) FP at (g,h) is     *)
(*     bounded by sqrt(idele_norm m h) * mu(band) * a bound of the sums over *)
(*     z <> 0 for u in W; one term of these sums.                            *)
(* S2 and S3, the pairs over a compact set:                                  *)
(* THSG_COMPACT_PAIRS_COVER                                                  *)
(*     For a compact subset C of G there is a compact set Cp of pairs such   *)
(*     that every g in C whose determinant is a Nm(h), a in k^x and h an     *)
(*     idele of m, has a' in k^x and h' with (dg(a')^-1 g,h') in Cp.         *)
(* THSG_THETA_LIFT_UPPER_EQ_PAIRS, THSG_THETA_LIFT_ESTIMATE                  *)
(*     FX(n(x) (dg(Nm hb) c')) = FP (n(x / a) (dg(Nm hb) (dg(a)^-1 c')),     *)
(*     hb h) for a pair (dg(a)^-1 c',h); so for a compact subset C of G and  *)
(*     c > 0 there are B, c2 with norm(FX(n(x) (dg(Nm hb) c'))) <= B * y *   *)
(*     exp(--c2 * y rpow (&2 / &(n(m)))) for all x, all c' in C and hb as    *)
(*     in S4 (FX is 0 where the determinant is not of the form a Nm(h)).     *)
(* S1, the coordinates:                                                      *)
(* THSG_SIEGEL_COORDINATES                                                   *)
(*     Every g in SS is sc(z) (n(x) (dg(Nm hb) kap)) with z an idele of k    *)
(*     with finite part 1, x an adele of k, hb an idele of m with finite     *)
(*     part 1 and c <= norm(FST hb e) pow 2 at the embeddings e of m, kap in *)
(*     K; idele_norm m hb = arch_height k (ring_matrix_map FST g), and       *)
(*     idele_norm k z pow 2 * idele_norm m hb <= abs d2 pow n(k). (No theta  *)
(*     notion: the last of the general lemmas.)                              *)
(* THSG_IDELIC_NORM_INFINITE_SQRT, THSG_IDELE_ABS_PHASE,                     *)
(* THSG_MAXIMAL_COMPACT_UNIT_LMUL, THSG_LEVEL_ZERO_UPPER_ENTRIES             *)
(*     The idele of m with the components sqrt(norm(y g)) over the           *)
(*     embeddings g of k and finite part 1 has the norm (norm(y g), 1); the  *)
(*     absolute value of an idele and its quotient by it; sc(w) K and        *)
(*     dg(w) K lie in K for an idele w with components of absolute value 1   *)
(*     and a finite part that is a unit of the integral finite adeles; the   *)
(*     diagonal entries of an upper triangular matrix of level zero.         *)
(* THSG_CENTRAL_CHARACTER_NORM                                               *)
(*     norm(theta_central_character (k,m) chi eps z) = idele_norm k z for an *)
(*     idele z of k with finite part 1.                                      *)
(*                                                                           *)
(* Route. S1: the Iwasawa decomposition g = b kap0 of the tree (ADELE_GL2_   *)
(* IWASAWA, FLT/automorphic.ml), b = [p q; 0 r]; with y = p / r, x = q / r,  *)
(* z and ya the absolute values of r and y (finite part 1): b = sc(z) n(x)   *)
(* dg(ya) sc(r / z) dg(y / ya), and sc(r / z) dg(y / ya) kap0 is in K; ya =  *)
(* Nm hb. The local height of g at an embedding is norm(FST y s) (the height *)
(* does not change under right multiplication by a row isometry), and the    *)
(* absolute value of the determinant is norm(FST r s) pow 2 * norm(FST y s). *)
(* The window bound u and d1 are not used. S2, S3: the g whose determinant   *)
(* is a Nm(h) form a closed set (an open subgroup of the ideles is closed,   *)
(* OPEN_IN_PRINCIPAL_IDELIC_NORMS of FLT/thetalift.ml; det is continuous     *)
(* into the idele topology); the pairs are locally compact and their         *)
(* projection to G is open; a finite subcover.                               *)
(* S4: K1, K2, K3 of the datum; the term z = 0 by THETA_CLASS_               *)
(* AVERAGE_CHARACTER; the terms z <> 0 by the majorant THSM_THETA_TRANSLATE_ *)
(* MAJORANT of FLT/thetasum.ml at the adele z hb, the lower bound THSM_      *)
(* NORM_PRODUCT_LOWER_BOUND, the inequality of the arithmetic and geometric  *)
(* means over the embeddings of m (AGM_ROOT), half of the exponent for the   *)
(* decay in y and half for the lattice sum THSM_GAUSSIAN_LATTICE_SUM_BOUND;  *)
(* THETA_CLASS_AVERAGE_BOUND. Then FX(g x1) = (central character at z) *     *)
(* FX(n(x) dg(Nm hb) (kap x1)) (THETA_LIFT_CENTRAL), kap x1 in the compact   *)
(* set K x1, and idele_norm k z * sqrt y <= sqrt(abs d2 pow n(k)). FF is a   *)
(* finite sum of FX at g x dg(t). FF is continuous                           *)
(* (THETA_LEVEL_LIFT_CONTINUOUS), hence measurable; a Siegel union has       *)
(* finite Haar measure (CENTRE_CUT_SIEGEL_SET_HAAR_FINITE,                   *)
(* FLT/siegelvolume.ml; HAAR_MODULUS_RIGHT_MUL, FLT/haarmeasure.ml).         *)
(*                                                                           *)
(* The proofs use theorems of FLT/quadideles.ml, thetaaverage.ml,            *)
(* thetasum.ml and thetalift.ml (of the last one also CONTINUOUS_MAP_RING_   *)
(* MATRIX_DET_IDELE: det is continuous from G to the ideles of k, and        *)
(* fourteen short lemmas on rings, GL2, the adeles and ideles, and the       *)
(* pairs). One short lemma of FLT/thetalift.ml is repeated under a THSG_     *)
(* name (marked below: THSG_HECKE_FACTS, with two more conjuncts).           *)
(*                                                                           *)
(* Order of the file: the general lemmas (real analysis, unordered sums,     *)
(* measures, rings, 2 x 2 matrices, ideles, GL2 of the adeles, S1), then the *)
(* pairs, S4, S2 and S3, the lift on a translate of a Siegel set, the        *)
(* statements.                                                               *)
(*                                                                           *)
(* Loading: the three needs lines below in this order (thetalift.ml first:   *)
(* 100/fourier.ml in its chain sets no numeral priorities and does not load  *)
(* after cuspspectral.ml and siegelvolume.ml). The file sets its numeral     *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetalift.ml comes      *)
(* first (for 100/fourier.ml in its chain: see there).                       *)
(* ------------------------------------------------------------------------- *)

let thetasiegel_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetalift.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := thetasiegel_saved_tie;;

let thetasiegel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The type of an adele of a field on the type A (an abbreviation for this   *)
(* file only: it is removed at the end).                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("thsg_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Helper tactics (as in thetalift.ml). THSG_CTX_TAC ttac th applies         *)
(* ttac to th with those of its outer universally quantified variables that  *)
(* are named in thsg_ctx_names (the standing objects) instantiated to the    *)
(* free variables of the same names in the goal; the other variables stay    *)
(* quantified, in their order. THSG_USE_TAC th, for th = |- p ==> q: p is    *)
(* proved by rewriting with the assumptions, q is stripped into the          *)
(* assumptions.                                                              *)
(* ------------------------------------------------------------------------- *)

let thsg_ctx_names =
  ["k"; "m"; "chi"; "s"; "mu"; "d"; "S"; "act"; "ev"; "eps"; "v0"; "N";
   "s0"; "R"];;

let THSG_CTX_TAC (ttac:thm_tactic) (th:thm) : tactic =
  fun (asl,w) ->
    let fvs = itlist (union o frees o concl o snd) asl (frees w) in
    let avs,_ = strip_forall(concl th) in
    let th1 = SPECL avs th in
    let pick v =
      let n = fst(dest_var v) in
      if not(mem n thsg_ctx_names) then failwith "pick" else
      let u = find (fun u -> fst(dest_var u) = n &&
                             can (type_match (type_of v) (type_of u)) [])
                   fvs in
      v,u in
    let prs = mapfilter pick avs in
    let tyin = itlist (fun (v,u) acc -> type_match (type_of v) (type_of u) acc)
                      prs [] in
    let th2 = INST_TYPE tyin th1 in
    let th3 = INST (map (fun (v,u) -> u,inst tyin v) prs) th2 in
    let rest = filter (fun v -> not(exists (fun (v',_) -> v' = v) prs)) avs in
    ttac (GENL (map (inst tyin) rest) th3) (asl,w);;

let THSG_USE_TAC (th:thm) : tactic =
  MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC];;

let THSG_CTX_USE_TAC (th:thm) : tactic = THSG_CTX_TAC THSG_USE_TAC th;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Real analysis: the inequality of the arithmetic and geometric means as a  *)
(* lower bound of a sum; the splitting of a Gaussian exponent that it gives  *)
(* (half of the exponent for the product of the weights, half for the sum);  *)
(* sqrt y * exp(--c2 * y rpow a) is bounded on y > 0; the product of n-th    *)
(* powers.                                                                   *)
(* ------------------------------------------------------------------------- *)

let THSG_AGM_LOWER_BOUND = prove
 (`!(s:A->bool) x n b.
        s HAS_SIZE n /\ ~(n = 0) /\ (!i. i IN s ==> &0 <= x i) /\
        &0 <= b /\ b <= product s x
        ==> &n * b rpow (&1 / &n) <= sum s x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:A->bool`; `x:A->real`; `n:num`] AGM_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `b rpow (&1 / &n) <= root n (product (s:A->bool) x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `root n (product (s:A->bool) x) = product s x rpow (&1 / &n)`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_ROOT_RPOW THEN ASM_REWRITE_TAC[] THEN
      DISJ1_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&n * root n (product (s:A->bool) x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_REAL_ARITH_TAC]);;

let THSG_EXP_SUM_SPLIT = prove
 (`!(s:A->bool) w x n c c0 b.
        s HAS_SIZE n /\ ~(n = 0) /\ &0 <= c0 /\ &0 <= c /\
        (!i. i IN s ==> c <= w i /\ &0 <= x i) /\
        &0 <= b /\ b <= product s (\i. w i * x i)
        ==> exp(--c0 * sum s (\i. w i * x i)) <=
            exp(--(c0 / &2 * &n) * b rpow (&1 / &n)) *
            exp(--(c0 * c / &2) * sum s x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  MP_TAC(ISPECL [`s:A->bool`; `\i:A. (w:A->real) i * x i`; `n:num`; `b:real`]
    THSG_AGM_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:A` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_MESON_TAC[REAL_LE_TRANS];
    DISCH_TAC] THEN
  SUBGOAL_THEN `c * sum (s:A->bool) x <= sum s (\i. w i * x i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
    CONJ_TAC THENL [ASM_MESON_TAC[HAS_SIZE]; ALL_TAC] THEN
    X_GEN_TAC `i:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= c0 / &2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c0 / &2`; `&n * b rpow (&1 / &n)`;
                 `sum (s:A->bool) (\i. w i * x i)`] REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`c0 / &2`; `c * sum (s:A->bool) x`;
                 `sum (s:A->bool) (\i. w i * x i)`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let THSG_SQRT_EXP_RPOW_BOUND = prove
 (`!c2 a y.
        &0 < c2 /\ &0 < a /\ &0 < y
        ==> sqrt y * exp(--c2 * y rpow a) <=
            exp(--(&1 + log(&2 * a * c2)) / (&2 * a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sqrt y = exp(log y / &2)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM LOG_SQRT; EXP_LOG; SQRT_POS_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rpow] THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `&0 < &2 * a * c2 /\ &0 < &2 * a` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `a * log y + log(&2 * a * c2)` REAL_EXP_LE_X) THEN
  ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG; REAL_LE_RDIV_EQ] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A uniform bound over a finite index set (from UPPER_BOUND_FINITE_SET_REAL *)
(* of Multivariate/misc.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

let THSG_FINITE_UNIFORM_BOUND = prove
 (`!(t:B->bool) (P:C->bool) (f:B->C->real).
        FINITE t /\ (!x. x IN t ==> ?Kb. !g. P g ==> f x g <= Kb)
        ==> ?Kb. !x g. x IN t /\ P g ==> f x g <= Kb`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `kf:B->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`kf:B->real`; `t:B->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  ASM_MESON_TAC[REAL_LE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Unordered sums: one term taken out.                                       *)
(* ------------------------------------------------------------------------- *)

let THSG_USUM_DELETE = prove
 (`!(s:A->bool) (f:A->real^N) a.
        family_summable s f /\ a IN s
        ==> family_sum s f = f a + family_sum (s DELETE a) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  SUBGOAL_THEN `s = {a:A} UNION (s DELETE a)`
   (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC USUMS_UNION THEN REPEAT CONJ_TAC THENL
   [SET_TAC[];
    MP_TAC(ISPECL [`{a:A}`; `f:A->real^N`] FAMILY_SUMS_FINITE) THEN
    REWRITE_TAC[FINITE_SING; VSUM_SING];
    MATCH_MP_TAC USUMS_USUM THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Measure theory: a measurable function is measurable for a restriction of  *)
(* the measure.                                                              *)
(* ------------------------------------------------------------------------- *)

let THSG_MEASURE_MEASURABLE_RESTRICT = prove
 (`!(m:A measure_space) e (f:A->real^N).
        e IN measure_sets m /\ measure_measurable m f
        ==> measure_measurable (restrict_measure m e) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[measure_measurable; IN_ELIM_THM] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  SUBGOAL_THEN
   `{x | x IN e /\ (f:A->real^N) x IN u} =
    e INTER {x | x IN measure_carrier m /\ f x IN u}`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
    SET_TAC[];
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[measure_measurable]]);;

(* ------------------------------------------------------------------------- *)
(* Rings: identities of units; quotients of units of a subring.              *)
(* ------------------------------------------------------------------------- *)

let THSG_RING_DIV_EQ = prove
 (`!(r:A ring) n d a h.
        ring_unit r n /\ d IN ring_carrier r /\ a IN ring_carrier r /\
        h IN ring_carrier r /\ ring_mul r n d = ring_mul r a h
        ==> d = ring_mul r a (ring_mul r (ring_inv r n) h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_mul r a (ring_mul r (ring_inv r n) h):A =
    ring_mul r (ring_inv r n) (ring_mul r a h)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_AC; RING_INV];
    ASM_SIMP_TAC[RING_EQ_MUL_LINV; RING_MUL]]);;

let THSG_RING_UNIT_INSERT = prove
 (`!(r:A ring) al n d.
        ring_unit r al /\ n IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r n d =
            ring_mul r al (ring_mul r n (ring_mul r (ring_inv r al) d))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_inv r (al:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul r (ring_mul r al (ring_inv r al)) (ring_mul r n (d:A))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_LID; RING_MUL];
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r a i) (ring_mul r n d) =
      ring_mul r a (ring_mul r n (ring_mul r i (d:A)))`) THEN
    ASM_REWRITE_TAC[]]);;

let THSG_SUBRING_UNIT_DIV = prove
 (`!(r:A ring) s a b.
        s subring_of r /\
        ring_unit (subring_generated r s) a /\
        ring_unit (subring_generated r s) b
        ==> ring_unit (subring_generated r s) (ring_mul r (ring_inv r a) b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_INV_MUL; RING_INV;
               RING_UNIT_IN_CARRIER; RING_INV_INV] THEN
  CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices over a ring. An upper triangular invertible matrix (from   *)
(* the theorem of Library/matrix_groups.ml, which also has the scalar matrix *)
(* sc(c) = [c 0; 0 c] as a ring_mat2); dg(b) n(x) dg(n) c = n(b x) dg(n)     *)
(* dg(b) c for dg(a) = [a 0; 0 1] and n(x) = [1 x; 0 1]; sc(z) n(x) dg(n)    *)
(* sc(u) dg(w) as one matrix; identities in GL2 from GROUP_RULE (as          *)
(* THLF_GL_RULE of thetalift.ml).                                            *)
(* ------------------------------------------------------------------------- *)

let THSG_UPPER_TRIANGULAR_ENTRIES = prove
 (`!(r:A ring) (b:A^2^2).
        b IN group_carrier(general_linear_group r) /\ b$2$1 = ring_0 r
        ==> ring_unit r (b$1$1) /\ ring_unit r (b$2$2) /\
            b$1$2 IN ring_carrier r /\
            b = ring_mat2 (b$1$1) (b$1$2) (ring_0 r) (b$2$2)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER]);;

let THSG_DIAG_UNIPOTENT_COMMUTE = prove
 (`!(r:A ring) b x n (c:A^2^2).
        b IN ring_carrier r /\ x IN ring_carrier r /\ n IN ring_carrier r /\
        ring_matrix r c
        ==> ring_matrix_mul r (ring_mat2 b (ring_0 r) (ring_0 r) (ring_1 r))
              (ring_matrix_mul r
                 (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
                 (ring_matrix_mul r
                    (ring_mat2 n (ring_0 r) (ring_0 r) (ring_1 r)) c)) =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_mul r b x) (ring_0 r) (ring_1 r))
              (ring_matrix_mul r
                 (ring_mat2 n (ring_0 r) (ring_0 r) (ring_1 r))
                 (ring_matrix_mul r
                    (ring_mat2 b (ring_0 r) (ring_0 r) (ring_1 r)) c))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let THSG_UPPER_TRIANGULAR_FACTOR5 = prove
 (`!(r:A ring) z x n u w.
        z IN ring_carrier r /\ x IN ring_carrier r /\ n IN ring_carrier r /\
        u IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_matrix_mul r (ring_matrix_scalar r z)
              (ring_matrix_mul r
                 (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
                 (ring_matrix_mul r
                    (ring_mat2 n (ring_0 r) (ring_0 r) (ring_1 r))
                    (ring_matrix_mul r (ring_matrix_scalar r u)
                       (ring_mat2 w (ring_0 r) (ring_0 r) (ring_1 r))))) =
            ring_mat2 (ring_mul r (ring_mul r z u) (ring_mul r n w))
                      (ring_mul r (ring_mul r z u) x)
                      (ring_0 r) (ring_mul r z u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_ADD;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let THSG_GL_RULE tm =
  (GEN `r:A ring` o REWRITE_RULE[CONJUNCT2 GENERAL_LINEAR_GROUP] o
   ISPEC `general_linear_group (r:A ring):(A^2^2)group` o GROUP_RULE) tm;;

(* ------------------------------------------------------------------------- *)
(* Complex 2 x 2 matrices: the local height and the absolute value of the    *)
(* determinant do not change under right multiplication by a row isometry;   *)
(* dg(w) and sc(w) times a row isometry are row isometries when norm w = 1.  *)
(* ------------------------------------------------------------------------- *)

let THSG_ARCH_LOCAL_HEIGHT_RMUL = prove
 (`!(m:complex^2^2) (c:complex^2^2).
        complex_row_isometry c
        ==> arch_local_height(ring_matrix_mul complex_ring m c) =
            arch_local_height m`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
           ARCH_LOCAL_HEIGHT_MAT2] THEN
  MATCH_MP_TAC ARCH_LOCAL_HEIGHT_MAT2_ISOMETRY_RMUL THEN
  ASM_REWRITE_TAC[]);;

let THSG_ARCH_DET_RMUL = prove
 (`!(m:complex^2^2) (c:complex^2^2).
        complex_row_isometry c
        ==> norm(ring_matrix_det complex_ring
                   (ring_matrix_mul complex_ring m c)) =
            norm(ring_matrix_det complex_ring m)`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN STRIP_TAC THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV;
           COMPLEX_RING_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[COMPLEX_RING
   `(a * a' + b * c') * (c * b' + d * d') -
    (a * b' + b * d') * (c * a' + d * c') =
    (a * d - b * c) * (a' * d' - b' * c'):complex`] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_RID]);;

let THSG_ROW_ISOMETRY_DIAG_LMUL = prove
 (`!w a b c d.
        norm w = &1 /\ complex_row_isometry (ring_mat2 a b c d)
        ==> complex_row_isometry (ring_mat2 (w * a) (w * b) c d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_RING
     `(w * a) * d - (w * b) * c = w * (a * d - b * c):complex`] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID];
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x * w:complex`; `y:complex`]) THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; COMPLEX_NORM_MUL] THEN
    ASM_REWRITE_TAC[REAL_MUL_RID]]);;

let THSG_ROW_ISOMETRY_SCALAR_LMUL = prove
 (`!w a b c d.
        norm w = &1 /\ complex_row_isometry (ring_mat2 a b c d)
        ==> complex_row_isometry
              (ring_mat2 (w * a) (w * b) (w * c) (w * d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_RING
     `(w * a) * (w * d) - (w * b) * (w * c) =
      w * w * (a * d - b * c):complex`] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID];
    MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
    REWRITE_TAC[COMPLEX_RING
     `x * (w * a) + y * (w * c) = w * (x * a + y * c):complex`] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Number fields, adeles and ideles. A Hecke character of finite order:      *)
(* facts of the tree in the form used below (a copy of THLF_HECKE_FACTS of   *)
(* thetalift.ml with two more conjuncts: the character is a Hecke character  *)
(* and has absolute value 1).                                                *)
(* ------------------------------------------------------------------------- *)

let THSG_HECKE_FACTS = prove
 (`!(m:A ring) chi.
        finite_order_hecke_character m chi
        ==> (!x y. ring_unit (adele_ring m) x /\ ring_unit (adele_ring m) y
                   ==> chi(ring_mul (adele_ring m) x y) = chi x * chi y) /\
            (!c. ring_unit m c ==> chi(adele_map m c) = Cx(&1)) /\
            continuous_map (idele_topology m,euclidean) chi /\
            hecke_character m chi /\
            (!x. ring_unit (adele_ring m) x ==> norm(chi x) = &1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_ORDER_HECKE_CHARACTER_UNITARY) THEN
  REWRITE_TAC[unitary_hecke_character; UNIT_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `hecke_character (m:A ring) chi` THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM; principal_ideles] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An idele with finite part 1: its idele norm is the product of the         *)
(* absolute values of its components at the embeddings. The number of        *)
(* embeddings of a quadratic extension (from the theorem for an extension    *)
(* of any degree of ANT/complex_embeddings.ml).                              *)
(* ------------------------------------------------------------------------- *)

let THSG_IDELE_NORM_FINITE_PART_ONE = prove
 (`!(k:A ring) (x:thsg_adele).
        number_field k /\
        SND x = ring_1(finite_adele_ring(ring_of_integers k))
        ==> idele_norm k x =
            product (complex_embeddings k) (\g. norm(FST x g))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[idele_norm; infinite_idele_norm] THEN
  SUBGOAL_THEN
   `finite_idele_norm (ring_of_integers k)
      (ring_1(finite_adele_ring(ring_of_integers (k:A ring)))) = &1`
   (fun th -> REWRITE_TAC[th; REAL_MUL_RID]) THEN
  MATCH_MP_TAC FINITE_IDELE_NORM_INTEGRAL_UNITS THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
  MP_TAC(ISPEC `subring_generated (finite_adele_ring(ring_of_integers k))
                  (integral_finite_adeles(ring_of_integers (k:A ring)))`
    RING_UNIT_1) THEN
  REWRITE_TAC[SUBRING_GENERATED]);;

let THSG_CARD_COMPLEX_EMBEDDINGS_QUADRATIC = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2
        ==> CARD(complex_embeddings m) = 2 * CARD(complex_embeddings k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    CARD_COMPLEX_EMBEDDINGS_EXTENSION) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The idele of m with the components sqrt(norm(y g)) at the embeddings over *)
(* an embedding g of k and with finite part 1 (y an infinite idele of k, m   *)
(* of degree 2 over k): its norm to k has the components norm(y g) and the   *)
(* finite part 1.                                                            *)
(* ------------------------------------------------------------------------- *)

let THSG_IDELIC_NORM_INFINITE_SQRT = prove
 (`!(k:A ring) (m:A ring) (y:(A->complex)->complex).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        y IN ring_carrier(infinite_adele_ring k) /\
        (!g. g IN complex_embeddings k ==> ~(y g = Cx(&0)))
        ==> ring_unit (adele_ring m)
             (RESTRICTION (complex_embeddings m)
                (\e. Cx(sqrt(norm(y(RESTRICTION (ring_carrier k)
                                                (e o (I:A->A))))))),
              ring_1(finite_adele_ring(ring_of_integers m))) /\
            idelic_norm (k,m) I
             (RESTRICTION (complex_embeddings m)
                (\e. Cx(sqrt(norm(y(RESTRICTION (ring_carrier k)
                                                (e o (I:A->A))))))),
              ring_1(finite_adele_ring(ring_of_integers m))) =
            (RESTRICTION (complex_embeddings k) (\g. Cx(norm(y g))),
             ring_1(finite_adele_ring(ring_of_integers k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings (m:A ring)
        ==> RESTRICTION (ring_carrier (k:A ring)) (e o (I:A->A)) IN
            complex_embeddings k`
  ASSUME_TAC THENL [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_COMPOSE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`m:A ring`;
      `infinite_adele_transport (k:A ring,m:A ring) I
         (y:(A->complex)->complex)`;
      `sqrt`;
      `ring_1(finite_adele_ring(ring_of_integers (m:A ring)))`]
      RING_UNIT_ADELE_NORM_FUNCTION) THEN
    REWRITE_TAC[RING_UNIT_1] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
          RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[infinite_adele_transport; RESTRICTION; SQRT_EQ_0;
                     COMPLEX_NORM_ZERO]];
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[infinite_adele_transport; RESTRICTION]];
    ALL_TAC] THEN
  REWRITE_TAC[idelic_norm; PAIR_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[infinite_idelic_norm; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `g:A->complex`; `k:A ring`; `m:A ring`;
                   `complex_ring`] HAS_SIZE_RING_HOMOMORPHISM_EXTENSIONS) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
        ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
        ASM_MESON_TAC[number_field];
        UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
        SIMP_TAC[complex_embeddings; IN_ELIM_THM]];
      ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC] THEN
    TRANS_TAC EQ_TRANS
     `cproduct (ring_homomorphism_extensions (k:A ring,m:A ring,complex_ring)
                 ((I:A->A),(g:A->complex)))
               (\e:A->complex. Cx(sqrt(norm((y:(A->complex)->complex) g))))`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `e:A->complex` THEN
      REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(e:A->complex) IN complex_embeddings (m:A ring) /\
        RESTRICTION (ring_carrier (k:A ring)) (e o (I:A->A)) = g`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [ASM_REWRITE_TAC[complex_embeddings; IN_ELIM_THM]; ALL_TAC] THEN
        UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
        REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
        STRIP_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[I_THM]) THEN
        REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM; I_THM] THEN
        X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_CONST] THEN
    REWRITE_TAC[GSYM CX_POW] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SQRT_POW_2 THEN REWRITE_TAC[NORM_POS_LE];
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[adele_ring; PROD_RING; idelic_norm; PAIR_EQ] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The absolute value of an idele x of k: the idele xa with the components   *)
(* norm(FST x s) at the embeddings and finite part 1. The quotient x / xa    *)
(* has components of absolute value 1 and the finite part of x.              *)
(* ------------------------------------------------------------------------- *)

let THSG_IDELE_ABS_PHASE = prove
 (`!(k:A ring) (x:thsg_adele) xa.
        number_field k /\ ring_unit (adele_ring k) x /\
        xa = (RESTRICTION (complex_embeddings k) (\s. Cx(norm(FST x s))),
              ring_1(finite_adele_ring(ring_of_integers k)))
        ==> ring_unit (adele_ring k) xa /\
            (!s. s IN complex_embeddings k
                 ==> FST xa s = Cx(norm(FST x s))) /\
            SND xa = ring_1(finite_adele_ring(ring_of_integers k)) /\
            ring_unit (adele_ring k)
              (ring_mul (adele_ring k) (ring_inv (adele_ring k) xa) x) /\
            (!s. s IN complex_embeddings k
                 ==> norm(FST(ring_mul (adele_ring k)
                                (ring_inv (adele_ring k) xa) x) s) = &1) /\
            SND(ring_mul (adele_ring k) (ring_inv (adele_ring k) xa) x) =
            SND x /\
            ring_mul (adele_ring k) xa
              (ring_mul (adele_ring k) (ring_inv (adele_ring k) xa) x) = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "xa"))) THEN
  SUBGOAL_THEN
   `!s. s IN complex_embeddings (k:A ring)
        ==> ~(FST (x:thsg_adele) s = Cx(&0))`
  ASSUME_TAC THENL [ASM_MESON_TAC[IDELE_FST_COMPONENT_NONZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (xa:thsg_adele) /\
    (!s. s IN complex_embeddings k
         ==> FST xa s = Cx(norm(FST (x:thsg_adele) s))) /\
    SND xa = ring_1(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "xa" SUBST1_TAC THEN REWRITE_TAC[FST; SND] THEN
    SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `FST(x:thsg_adele)`; `\t:real. t`;
      `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`]
      RING_UNIT_ADELE_NORM_FUNCTION) THEN
    REWRITE_TAC[RING_UNIT_1] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_ZERO] THEN
    UNDISCH_TAC `ring_unit (adele_ring (k:A ring)) (x:thsg_adele)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS_FST_SND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "xa" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (k:A ring)) xa (ring_inv (adele_ring k) xa) =
    ring_1(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (adele_ring (k:A ring)) (xa:thsg_adele) IN
    ring_carrier(adele_ring k) /\
    (x:thsg_adele) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(ring_inv (adele_ring (k:A ring)) (xa:thsg_adele)) IN
    ring_carrier(finite_adele_ring(ring_of_integers k)) /\
    SND(x:thsg_adele) IN ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ADELE_RING_CARRIER_SND]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_inv (adele_ring (k:A ring)) xa`; `x:thsg_adele`;
      `s:A->complex`] ADELE_RING_FST_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `xa:thsg_adele`; `ring_inv (adele_ring (k:A ring)) xa`;
      `s:A->complex`] ADELE_RING_FST_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      MP_TAC(last(CONJUNCTS th)) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NORM;
                REAL_ABS_NUM] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`; `ring_inv (adele_ring (k:A ring)) xa`;
                   `x:thsg_adele`] THSM_ADELE_MUL_COMPONENTS) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `SND(ring_inv (adele_ring (k:A ring)) (xa:thsg_adele)) =
      ring_1(finite_adele_ring(ring_of_integers k))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `xa:thsg_adele`;
                     `ring_inv (adele_ring (k:A ring)) xa`]
        THSM_ADELE_MUL_COMPONENTS) THEN
      ASM_REWRITE_TAC[ADELE_RING_FST_SND] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_MUL_LID] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ASM_SIMP_TAC[RING_MUL_LID]];
    MATCH_MP_TAC RING_MUL_RINV_CANCEL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* GL2 of the adeles. The matrix of a product at an embedding; dg(y) in the  *)
(* adelic level zero group; the maximal compact subgroup is stable under     *)
(* left multiplication by sc(w) and by dg(w) for an idele w whose components *)
(* at the embeddings have absolute value 1 and whose finite part is a unit   *)
(* of the integral finite adeles; the finite parts of the diagonal entries   *)
(* of an upper triangular matrix of level zero are such units.               *)
(* ------------------------------------------------------------------------- *)

let THSG_ARCH_COMPONENT_MUL = prove
 (`!(k:A ring) (g:thsg_adele^2^2) (u:thsg_adele^2^2) s.
        s IN complex_embeddings k /\
        ring_matrix (adele_ring k) g /\ ring_matrix (adele_ring k) u
        ==> ((lambda i j. FST((ring_matrix_mul (adele_ring k) g u)$i$j) s)
             :complex^2^2) =
            ring_matrix_mul complex_ring
              ((lambda i j. FST(g$i$j) s):complex^2^2)
              ((lambda i j. FST(u$i$j) s):complex^2^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
    RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m:thsg_adele^2^2.
       (lambda i j. FST(m$i$j) (s:A->complex)):complex^2^2 =
       ring_matrix_map (\x:thsg_adele. FST x s) m`
   (fun th -> REWRITE_TAC[th]) THENL
   [SIMP_TAC[ring_matrix_map]; ALL_TAC] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN ASM_REWRITE_TAC[]);;

let THSG_DIAG_IN_ADELIC_LEVEL_ZERO = prove
 (`!(k:A ring) (n:A->bool) (w:thsg_adele).
        ring_unit (adele_ring k) w /\
        ring_unit (subring_generated (finite_adele_ring (ring_of_integers k))
                    (integral_finite_adeles (ring_of_integers k))) (SND w)
        ==> ring_mat2 w (ring_0(adele_ring k)) (ring_0(adele_ring k))
                      (ring_1(adele_ring k)) IN adelic_level_zero k n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adelic_level_zero; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG] THEN
  REWRITE_TAC[MATRIX_LAMBDA_SND_RING_MAT2] THEN
  SUBGOAL_THEN
   `SND(ring_0(adele_ring(k:A ring))) =
    ring_0(finite_adele_ring(ring_of_integers k)) /\
    SND(ring_1(adele_ring(k:A ring))) =
    ring_1(finite_adele_ring(ring_of_integers k))`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[adele_ring; PROD_RING]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] FINITE_LEVEL_ONE_SUBSET) THEN
  MATCH_MP_TAC THLF_FINITE_LEVEL_ONE_DIAG THEN
  UNDISCH_TAC
   `ring_unit (subring_generated (finite_adele_ring (ring_of_integers k))
                (integral_finite_adeles (ring_of_integers (k:A ring))))
              (SND (w:thsg_adele))` THEN
  SIMP_TAC[RING_UNIT_SUBRING_GENERATED; INTEGRAL_FINITE_ADELES_SUBRING]);;

let THSG_MAXIMAL_COMPACT_UNIT_LMUL = prove
 (`!(k:A ring) (w:thsg_adele) kap.
        number_field k /\ ring_unit (adele_ring k) w /\
        (!s. s IN complex_embeddings k ==> norm(FST w s) = &1) /\
        ring_unit (subring_generated (finite_adele_ring (ring_of_integers k))
                    (integral_finite_adeles (ring_of_integers k))) (SND w) /\
        kap IN adelic_maximal_compact k
        ==> ring_matrix_mul (adele_ring k)
              (ring_matrix_scalar (adele_ring k) w) kap IN
            adelic_maximal_compact k /\
            ring_matrix_mul (adele_ring k)
              (ring_mat2 w (ring_0(adele_ring k)) (ring_0(adele_ring k))
                         (ring_1(adele_ring k))) kap IN
            adelic_maximal_compact k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_maximal_compact; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers (k:A ring))`;
                 `w:thsg_adele`] RING_MATRIX_SCALAR_IN_ADELIC_LEVEL_ZERO) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers (k:A ring))`;
                 `w:thsg_adele`] THSG_DIAG_IN_ADELIC_LEVEL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers (k:A ring))`]
    ADELIC_LEVEL_ZERO_SUBGROUP) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:thsg_adele^2^2.
        x IN adelic_level_zero k (ring_carrier(ring_of_integers (k:A ring)))
        ==> ring_matrix (adele_ring k) x`
  ASSUME_TAC THENL
   [SIMP_TAC[adelic_level_zero; IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:thsg_adele^2^2.
        x IN adelic_level_zero k (ring_carrier(ring_of_integers (k:A ring))) /\
        y IN adelic_level_zero k (ring_carrier(ring_of_integers k))
        ==> ring_matrix_mul (adele_ring k) x y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group (adele_ring (k:A ring)):(thsg_adele^2^2)group`;
      `adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k))`;
      `x:thsg_adele^2^2`; `y:thsg_adele^2^2`] IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex` o check (fun th ->
    is_forall(concl th) &&
    (try fst(dest_const(rator(rand(snd(dest_forall(concl th)))))) =
         "complex_row_isometry"
     with Failure _ -> false))) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[THSG_ARCH_COMPONENT_MUL] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
  REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; RING_MAT2_COMPONENT] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:thsg_adele`; `w:thsg_adele`; `s:A->complex`]
    ADELE_RING_FST_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
  SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
              COMPLEX_MUL_LID] THEN
  DISCH_TAC THENL
   [MATCH_MP_TAC THSG_ROW_ISOMETRY_SCALAR_LMUL;
    MATCH_MP_TAC THSG_ROW_ISOMETRY_DIAG_LMUL] THEN
  ASM_SIMP_TAC[]);;

let THSG_LEVEL_ZERO_UPPER_ENTRIES = prove
 (`!(k:A ring) (p:thsg_adele) q r.
        ring_unit (adele_ring k) p /\ ring_unit (adele_ring k) r /\
        q IN ring_carrier(adele_ring k) /\
        ring_mat2 p q (ring_0(adele_ring k)) r IN
        adelic_level_zero k (ring_carrier(ring_of_integers k))
        ==> ring_unit
              (subring_generated (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) (SND p) /\
            ring_unit
              (subring_generated (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) (SND r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adelic_level_zero; IN_ELIM_THM; MATRIX_LAMBDA_SND_RING_MAT2;
              ADELE_RING_FST_SND] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_LEVEL_ZERO_DET_INTEGRAL_UNIT) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [finite_level_zero]) THEN
  REWRITE_TAC[IN_ELIM_THM; ADELICGL2_LEVEL_MAT2] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SND(p:thsg_adele) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
    SND(q:thsg_adele) IN
    ring_carrier(finite_adele_ring(ring_of_integers k)) /\
    SND(r:thsg_adele) IN
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ADELE_RING_CARRIER_SND; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_MUL_RZERO; RING_SUB_RZERO;
               RING_MUL] THEN
  MP_TAC(ISPECL
   [`subring_generated (finite_adele_ring(ring_of_integers (k:A ring)))
       (integral_finite_adeles(ring_of_integers k))`;
    `SND(p:thsg_adele)`; `SND(r:thsg_adele)`] RING_UNIT_MUL_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               INTEGRAL_FINITE_ADELES_SUBRING] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S1, coordinates on a centre-cut Siegel set. Every g in                    *)
(* centre_cut_siegel_set k c u d1 d2 is sc(z) n(x) dg(Nm hb) kap with z an   *)
(* idele of k with finite part 1, x an adele of k, hb an idele of m with     *)
(* finite part 1 and c <= norm(FST hb e) pow 2 at the embeddings e of m, kap *)
(* in the maximal compact subgroup; idele_norm m hb is the product           *)
(* arch_height of the local heights of g, and idele_norm k z pow 2 *         *)
(* idele_norm m hb (the product of the absolute values of the determinants   *)
(* of g at the embeddings) is at most abs d2 pow (the number of embeddings   *)
(* of k). From the Iwasawa decomposition g = b kap0 of the tree: b = [p q; 0 *)
(* r], y = p / r, x = q / r, z and Nm hb the absolute values of r and y, kap *)
(* = sc(r / z) dg(y / Nm hb) kap0. (m of degree 2 over k; the window bound u *)
(* and d1 are not used.)                                                     *)
(* ------------------------------------------------------------------------- *)

let THSG_SIEGEL_COORDINATES = prove
 (`!(k:A ring) (m:A ring) c u d1 d2 (g:thsg_adele^2^2).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        g IN centre_cut_siegel_set k c u d1 d2
        ==> ?z x hb kap.
              ring_unit (adele_ring k) z /\
              SND z = ring_1(finite_adele_ring(ring_of_integers k)) /\
              x IN ring_carrier(adele_ring k) /\
              ring_unit (adele_ring m) hb /\
              SND hb = ring_1(finite_adele_ring(ring_of_integers m)) /\
              (!e. e IN complex_embeddings m
                   ==> c <= norm(FST hb e) pow 2) /\
              kap IN adelic_maximal_compact k /\
              g = ring_matrix_mul (adele_ring k)
                    (ring_matrix_scalar (adele_ring k) z)
                    (ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k)))
                       (ring_matrix_mul (adele_ring k)
                          (ring_mat2 (idelic_norm (k,m) I hb)
                                     (ring_0(adele_ring k))
                                     (ring_0(adele_ring k))
                                     (ring_1(adele_ring k)))
                          kap)) /\
              idele_norm m hb = arch_height k (ring_matrix_map FST g) /\
              idele_norm k z pow 2 * idele_norm m hb <=
              abs d2 pow CARD(complex_embeddings k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE RAND_CONV [centre_cut_siegel_set]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sieg")) THEN
  ABBREV_TAC
   `lz:thsg_adele^2^2->bool =
    adelic_level_zero (k:A ring) (ring_carrier(ring_of_integers k))` THEN
  SUBGOAL_THEN
   `(!x:thsg_adele^2^2.
        x IN lz ==> x IN group_carrier(general_linear_group(adele_ring k))) /\
    (!x:thsg_adele^2^2. x IN lz ==> ring_matrix_inv (adele_ring k) x IN lz) /\
    (!x y:thsg_adele^2^2.
        x IN lz /\ y IN lz ==> ring_matrix_mul (adele_ring k) x y IN lz)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers (k:A ring))`]
      ADELIC_LEVEL_ZERO_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; CONJUNCT2 GENERAL_LINEAR_GROUP; SUBSET] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:thsg_adele^2^2`] ADELE_GL2_IWASAWA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:thsg_adele^2^2`
   (X_CHOOSE_THEN `kap0:thsg_adele^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "geq" o SYM)))))) THEN
  SUBGOAL_THEN
   `(kap0:thsg_adele^2^2) IN lz /\
    !s. s IN complex_embeddings (k:A ring)
        ==> complex_row_isometry
              (lambda i j. FST((kap0:thsg_adele^2^2)$i$j) s)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kiso")) THENL
   [UNDISCH_TAC `(kap0:thsg_adele^2^2) IN adelic_maximal_compact k` THEN
    ASM_REWRITE_TAC[adelic_maximal_compact; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(kap0:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:thsg_adele^2^2) IN lz` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `b:thsg_adele^2^2 =
      ring_matrix_mul (adele_ring (k:A ring)) g
                      (ring_matrix_inv (adele_ring k) kap0)`
    SUBST1_TAC THENL
     [EXPAND_TAC "g" THEN
      MATCH_MP_TAC(THSG_GL_RULE
       `(x:A^2^2) = group_mul G (group_mul G x y) (group_inv G y)`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `b:thsg_adele^2^2`]
    THSG_UPPER_TRIANGULAR_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p:thsg_adele = (b:thsg_adele^2^2)$1$1` THEN
  ABBREV_TAC `q:thsg_adele = (b:thsg_adele^2^2)$1$2` THEN
  ABBREV_TAC `r:thsg_adele = (b:thsg_adele^2^2)$2$2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "beq" o SYM)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:thsg_adele`; `q:thsg_adele`; `r:thsg_adele`]
    THSG_LEVEL_ZERO_UPPER_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(p:thsg_adele) IN ring_carrier(adele_ring (k:A ring)) /\
    r IN ring_carrier(adele_ring k) /\
    ring_inv (adele_ring k) r IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      (ring_mul (adele_ring k) (ring_inv (adele_ring k) r) (p:thsg_adele)) /\
    ring_mul (adele_ring k) (ring_inv (adele_ring k) r) (q:thsg_adele) IN
    ring_carrier(adele_ring k) /\
    ring_mul (adele_ring k) r
      (ring_mul (adele_ring k) (ring_inv (adele_ring k) r) p) = p /\
    ring_mul (adele_ring k) r
      (ring_mul (adele_ring k) (ring_inv (adele_ring k) r) q) = q`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL;
                 RING_MUL_RINV_CANCEL];
    ALL_TAC] THEN
  ABBREV_TAC
   `y:thsg_adele =
    ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) r) p` THEN
  ABBREV_TAC
   `x:thsg_adele =
    ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) r) q` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `ra:thsg_adele =
    (RESTRICTION (complex_embeddings (k:A ring))
                 (\s. Cx(norm(FST (r:thsg_adele) s))),
     ring_1(finite_adele_ring(ring_of_integers k)))` THEN
  MP_TAC(ISPECL [`k:A ring`; `r:thsg_adele`; `ra:thsg_adele`]
    THSG_IDELE_ABS_PHASE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `rho:thsg_adele =
    ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) ra) r` THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `ya:thsg_adele =
    (RESTRICTION (complex_embeddings (k:A ring))
                 (\s. Cx(norm(FST (y:thsg_adele) s))),
     ring_1(finite_adele_ring(ring_of_integers k)))` THEN
  MP_TAC(ISPECL [`k:A ring`; `y:thsg_adele`; `ya:thsg_adele`]
    THSG_IDELE_ABS_PHASE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w:thsg_adele =
    ring_mul (adele_ring (k:A ring)) (ring_inv (adele_ring k) ya) y` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(y:thsg_adele) IN ring_carrier(infinite_adele_ring (k:A ring)) /\
    (!s. s IN complex_embeddings k ==> ~(FST (y:thsg_adele) s = Cx(&0))) /\
    (!s. s IN complex_embeddings k ==> ~(FST (r:thsg_adele) s = Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit (adele_ring (k:A ring)) (y:thsg_adele)` THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS_FST_SND] THEN SIMP_TAC[];
      CONJ_TAC THEN X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC IDELE_FST_COMPONENT_NONZERO THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `hb:thsg_adele =
    (RESTRICTION (complex_embeddings (m:A ring))
       (\e. Cx(sqrt(norm(FST (y:thsg_adele)
                          (RESTRICTION (ring_carrier (k:A ring))
                                       (e o (I:A->A))))))),
     ring_1(finite_adele_ring(ring_of_integers m)))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `FST(y:thsg_adele)`]
    THSG_IDELIC_NORM_INFINITE_SQRT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit
     (subring_generated (finite_adele_ring(ring_of_integers (k:A ring)))
        (integral_finite_adeles(ring_of_integers k))) (SND(w:thsg_adele))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `y:thsg_adele` &&
      can (find_term (fun t -> t = `p:thsg_adele`)) (lhand(concl th)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_inv (adele_ring (k:A ring)) r`;
                   `p:thsg_adele`] THSM_ADELE_MUL_COMPONENTS) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`;
      `finite_adele_ring(ring_of_integers (k:A ring))`;
      `SND:thsg_adele->(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      RING_HOMOMORPHISM_INV) THEN
    REWRITE_TAC[ADELE_RING_FST_SND] THEN
    DISCH_THEN(MP_TAC o SPEC `r:thsg_adele`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC THSG_SUBRING_UNIT_DIV THEN
    ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  ABBREV_TAC
   `dw:thsg_adele^2^2 =
    ring_mat2 w (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
              (ring_1(adele_ring k))` THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (dw:thsg_adele^2^2)
       (kap0:thsg_adele^2^2) IN
    adelic_maximal_compact k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `w:thsg_adele`; `kap0:thsg_adele^2^2`]
      THSG_MAXIMAL_COMPACT_UNIT_LMUL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_scalar (adele_ring k) rho)
      (ring_matrix_mul (adele_ring k) (dw:thsg_adele^2^2)
       (kap0:thsg_adele^2^2)) IN
    adelic_maximal_compact k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `rho:thsg_adele`;
      `ring_matrix_mul (adele_ring (k:A ring)) (dw:thsg_adele^2^2)
       (kap0:thsg_adele^2^2)`]
      THSG_MAXIMAL_COMPACT_UNIT_LMUL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN complex_embeddings (k:A ring)
        ==> &0 < norm(FST (r:thsg_adele) s) /\
            arch_local_height (lambda i j. FST((g:thsg_adele^2^2)$i$j) s) =
            norm(FST (y:thsg_adele) s) /\
            norm(ring_matrix_det complex_ring
                  ((lambda i j. FST((g:thsg_adele^2^2)$i$j) s):complex^2^2)) =
            norm(FST r s) pow 2 * norm(FST y s)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < norm(FST (r:thsg_adele) (s:A->complex))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `norm(FST (p:thsg_adele) (s:A->complex)) =
      norm(FST (r:thsg_adele) s) * norm(FST (y:thsg_adele) s)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `r:thsg_adele`; `y:thsg_adele`;
                     `s:A->complex`] ADELE_RING_FST_COMPONENTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL];
      ALL_TAC] THEN
    EXPAND_TAC "g" THEN
    MP_TAC(ISPECL [`k:A ring`; `b:thsg_adele^2^2`; `kap0:thsg_adele^2^2`;
                   `s:A->complex`] THSG_ARCH_COMPONENT_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ASSUME
         `(b:thsg_adele^2^2) IN
          group_carrier(general_linear_group(adele_ring (k:A ring)))`);
        MP_TAC(ASSUME
         `(kap0:thsg_adele^2^2) IN
          group_carrier(general_linear_group(adele_ring (k:A ring)))`)] THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "kiso" (ASSUME_TAC o SPEC `s:A->complex`) THEN
    ASM_SIMP_TAC[THSG_ARCH_LOCAL_HEIGHT_RMUL; THSG_ARCH_DET_RMUL] THEN
    EXPAND_TAC "b" THEN
    REWRITE_TAC[MATRIX_LAMBDA_FST_MAT2; RING_MAT2_COMPONENT] THEN
    MP_TAC(ISPECL [`k:A ring`; `r:thsg_adele`; `r:thsg_adele`;
                   `s:A->complex`] ADELE_RING_FST_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[ARCH_LOCAL_HEIGHT_MAT2; COMPLEX_RING_MATRIX_DET_MAT2] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO; COMPLEX_NORM_MUL;
                COMPLEX_NORM_0] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < norm(FST (r:thsg_adele) (s:A->complex))` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings (m:A ring)
        ==> RESTRICTION (ring_carrier (k:A ring)) (e o (I:A->A)) IN
            complex_embeddings k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN
    EXISTS_TAC `m:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_norm (m:A ring) hb =
    product (complex_embeddings (k:A ring))
            (\s. norm(FST (y:thsg_adele) s)) /\
    idele_norm k (ra:thsg_adele) =
    product (complex_embeddings k) (\s. norm(FST (r:thsg_adele) s))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `hb:thsg_adele` o
        el 4 o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `ya:thsg_adele`]
        THSG_IDELE_NORM_FINITE_PART_ONE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:A->complex` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NORM];
      MP_TAC(ISPECL [`k:A ring`; `ra:thsg_adele`]
        THSG_IDELE_NORM_FINITE_PART_ONE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:A->complex` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_NORM]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ra:thsg_adele`; `x:thsg_adele`; `hb:thsg_adele`;
    `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_scalar (adele_ring k) rho)
      (ring_matrix_mul (adele_ring k) (dw:thsg_adele^2^2)
       (kap0:thsg_adele^2^2))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "hb" THEN REWRITE_TAC[SND];
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN EXPAND_TAC "hb" THEN
    ASM_SIMP_TAC[FST; RESTRICTION; COMPLEX_NORM_CX; REAL_POW2_ABS;
                 SQRT_POW_2; NORM_POS_LE] THEN
    REMOVE_THEN "loc" (MP_TAC o SPEC
     `RESTRICTION (ring_carrier (k:A ring)) ((e:A->complex) o (I:A->A))`) THEN
    REMOVE_THEN "sieg" (MP_TAC o SPEC
     `RESTRICTION (ring_carrier (k:A ring)) ((e:A->complex) o (I:A->A))`) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `ring_mat2 (ya:thsg_adele) (ring_0(adele_ring (k:A ring)))
                (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      (dw:thsg_adele^2^2) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_scalar (adele_ring k) (ra:thsg_adele):thsg_adele^2^2 IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_matrix_scalar (adele_ring k) (rho:thsg_adele):thsg_adele^2^2 IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_mat2 (ring_1(adele_ring k)) (x:thsg_adele) (ring_0(adele_ring k))
                (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "dw" THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG;
                   IN_GENERAL_LINEAR_GROUP_SCALAR;
                   IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                   RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
                   RING_UNIT_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `ra:thsg_adele`; `x:thsg_adele`;
      `ya:thsg_adele`; `rho:thsg_adele`; `w:thsg_adele`]
      THSG_UPPER_TRIANGULAR_FACTOR5) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    EXPAND_TAC "g" THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(THSG_GL_RULE
     `group_mul G (group_mul G a (group_mul G b (group_mul G c
        (group_mul G d e)))) (f:A^2^2) =
      group_mul G a (group_mul G b (group_mul G c
        (group_mul G d (group_mul G e f))))`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[arch_height] THEN MATCH_MP_TAC PRODUCT_EQ THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    REMOVE_THEN "loc" (MP_TAC o SPEC `s:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT];
    ASM_SIMP_TAC[GSYM PRODUCT_POW; GSYM PRODUCT_MUL;
                 FINITE_COMPLEX_EMBEDDINGS] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `product (complex_embeddings (k:A ring))
                        (\s:A->complex. abs d2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
      X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      REMOVE_THEN "loc" (MP_TAC o SPEC `s:A->complex`) THEN
      REMOVE_THEN "sieg" (MP_TAC o SPEC `s:A->complex`) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `FST (y:thsg_adele) (s:A->complex)` NORM_POS_LE) THEN
      MP_TAC(ISPEC `norm(FST (r:thsg_adele) (s:A->complex))`
        REAL_LE_POW_2) THEN
      REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[PRODUCT_CONST; FINITE_COMPLEX_EMBEDDINGS; REAL_LE_REFL]]]);;

(* ========================================================================= *)
(* The pairs.                                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The pair of dg(Nm hb), a product of three pairs.                          *)
(* ------------------------------------------------------------------------- *)

let THSG_DIAG_NORM_PAIR = prove
 (`!(k:A ring) (m:A ring) hb.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        ring_unit (adele_ring m) hb
        ==> (ring_mat2 (idelic_norm (k,m) I hb) (ring_0(adele_ring k))
                       (ring_0(adele_ring k)) (ring_1(adele_ring k)),hb) IN
            theta_pairs (k,m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[THLF_IN_PAIRS; IN_GENERAL_LINEAR_GROUP_MAT2_DIAG]);;

let THSG_PAIR_TRIPLE_EQ = prove
 (`!(k:A ring) (m:A ring) (nm:thsg_adele^2^2) dg c1 hb hc.
        hb IN ring_carrier(adele_ring m) /\ hc IN ring_carrier(adele_ring m)
        ==> theta_pair_mul (k,m) (nm,ring_1(adele_ring m))
              (theta_pair_mul (k,m) (dg,hb) (c1,hc)) =
            (ring_matrix_mul (adele_ring k) nm
               (ring_matrix_mul (adele_ring k) dg c1),
             ring_mul (adele_ring m) hb hc)`,
  SIMP_TAC[theta_pair_mul; RING_MUL_LID; RING_MUL]);;

(* ========================================================================= *)
(* S4: the estimate on the pairs.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The function of the datum at a pair (n(x) (dg(Nm hb) c1), hb hc), by K1,  *)
(* K2 and K3.                                                                *)
(* ------------------------------------------------------------------------- *)

let THSG_DATUM_UPPER_TRIANGULAR = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v x hb c1 hc y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        x IN ring_carrier(adele_ring k) /\ ring_unit (adele_ring m) hb /\
        (c1,hc) IN theta_pairs (k,m) /\ y IN ring_carrier(adele_ring m)
        ==> (ring_matrix_mul (adele_ring k)
               (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                          (ring_1(adele_ring k)))
               (ring_matrix_mul (adele_ring k)
                  (ring_mat2 (idelic_norm (k,m) I hb) (ring_0(adele_ring k))
                             (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                  c1),
             ring_mul (adele_ring m) hb hc) IN theta_pairs (k,m) /\
            ev (act (ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k)))
                       (ring_matrix_mul (adele_ring k)
                          (ring_mat2 (idelic_norm (k,m) I hb)
                                     (ring_0(adele_ring k))
                                     (ring_0(adele_ring k))
                                     (ring_1(adele_ring k)))
                          c1),
                     ring_mul (adele_ring m) hb hc) v) y =
            standard_adelic_character k
              (ring_mul (adele_ring k) x (idelic_norm (k,m) I y)) *
            Cx(sqrt(idele_norm m hb)) *
            ev (act (c1,hc) v) (ring_mul (adele_ring m) y hb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSM_DATUM_ACT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP THSM_DATUM_UNIPOTENT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP THSM_DATUM_SCALE) THEN
  SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) hc` ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `(c1:thsg_adele^2^2,hc:thsg_adele) IN theta_pairs (k:A ring,m:A ring)`)
    THEN SIMP_TAC[THLF_IN_PAIRS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM THSG_PAIR_TRIPLE_EQ; RING_UNIT_IN_CARRIER] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `hb:thsg_adele`]
    THSG_DIAG_NORM_PAIR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `x:thsg_adele`;
                 `c1:thsg_adele^2^2`; `hc:thsg_adele`]
    THSM_THETA_PAIRS_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
    `(ring_mat2 (idelic_norm (k:A ring,m:A ring) I hb) (ring_0(adele_ring k))
                (ring_0(adele_ring k)) (ring_1(adele_ring k)),
      (hb:thsg_adele))`;
    `(c1:thsg_adele^2^2),(hc:thsg_adele)`] THLF_PAIR_MUL_IN_PAIRS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
    `(ring_mat2 (ring_1(adele_ring (k:A ring))) (x:thsg_adele)
                (ring_0(adele_ring k)) (ring_1(adele_ring k)),
      ring_1(adele_ring (m:A ring)))`;
    `theta_pair_mul (k:A ring,m:A ring)
       (ring_mat2 (idelic_norm (k,m) I hb) (ring_0(adele_ring k))
                  (ring_0(adele_ring k)) (ring_1(adele_ring k)),
        (hb:thsg_adele))
       ((c1:thsg_adele^2^2),(hc:thsg_adele))`] THLF_PAIR_MUL_IN_PAIRS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(act:thsg_adele^2^2#thsg_adele->X->X) (c1,hc) v IN S`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:thsg_adele^2^2#thsg_adele->X->X)
      (ring_mat2 (idelic_norm (k:A ring,m:A ring) I hb)
                 (ring_0(adele_ring k)) (ring_0(adele_ring k))
                 (ring_1(adele_ring k)),
       (hb:thsg_adele))
      (act (c1,hc) v) IN S`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The term x = 0 of the theta sum taken out.                                *)
(* ------------------------------------------------------------------------- *)

let THSG_THETA_SUM_SPLIT_ZERO = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v g h u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\ v IN S /\
        (g,h) IN theta_pairs (k,m) /\ ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> theta_sum m (ev (act (g,ring_mul (adele_ring m) h u) v)) =
            ev (act (g,h) v) (ring_0(adele_ring m)) +
            family_sum (ring_carrier m DELETE ring_0 m)
                 (\x. ev (act (g,h) v)
                         (ring_mul (adele_ring m) (adele_map m x) u))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thsg_adele->complex`; `S:X->bool`;
    `act:thsg_adele^2^2#thsg_adele->X->X`; `ev:X->thsg_adele->complex`;
    `eps:thsg_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `v:X`; `g:thsg_adele^2^2`; `h:thsg_adele`; `u:thsg_adele`]
    THSM_THETA_SUM_NORM_ONE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thsg_adele->complex`; `S:X->bool`;
    `act:thsg_adele^2^2#thsg_adele->X->X`; `ev:X->thsg_adele->complex`;
    `eps:thsg_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `v:X`; `(g:thsg_adele^2^2),(h:thsg_adele)`; `u:thsg_adele`;
    `ring_carrier (m:A ring)`]
    THSM_THETA_TRANSLATE_SUBSUM_NORM_LE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`ring_carrier (m:A ring)`;
    `\x:A. (ev:X->thsg_adele->complex)
            ((act:thsg_adele^2^2#thsg_adele->X->X) (g,h) v)
            (ring_mul (adele_ring (m:A ring)) (adele_map m x) u)`;
    `ring_0 (m:A ring)`] THSG_USUM_DELETE) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Clauses of the datum that thetasum.ml does not state: v0 is in S, and eps *)
(* takes the values 1 and -1 on the ideles.                                  *)
(* ------------------------------------------------------------------------- *)

let THSG_DATUM_V0_EPS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
        ==> v0 IN S /\
            (!z. ring_unit (adele_ring k) z
                 ==> eps z = Cx(&1) \/ eps z = --Cx(&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_kernel_datum] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The lift on the pairs is bounded by the sums over the nonzero elements of *)
(* m: the term x = 0 of the theta sum does not depend on u, and the class    *)
(* average of chi is 0. W is a set of ideles of norm 1 that covers the       *)
(* ideles of norm 1 modulo the elements of m of norm 1.                      *)
(* ------------------------------------------------------------------------- *)

let THSG_LIFT_PAIRS_NONZERO_TERMS_BOUND = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    v g h W b.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        v IN S /\ (g,h) IN theta_pairs (k,m) /\
        (!w. w IN W
             ==> ring_unit (adele_ring m) w /\
                 idelic_norm (k,m) I w = ring_1(adele_ring k)) /\
        (!u. ring_unit (adele_ring m) u /\
             idelic_norm (k,m) I u = ring_1(adele_ring k)
             ==> ?c w. ring_unit m c /\
                       algebra_norm (k,m) I c = ring_1 k /\ w IN W /\
                       u = ring_mul (adele_ring m) (adele_map m c) w) /\
        (!w. w IN W
             ==> norm(family_sum (ring_carrier m DELETE ring_0 m)
                       (\x. ev (act (g,h) v)
                               (ring_mul (adele_ring m) (adele_map m x) w)))
                 <= b)
        ==> norm(theta_lift_pairs (k,m) chi s mu d (act,ev) v (g,h)) <=
            sqrt(idele_norm m h) *
            measure_value mu
             (d INTER {y | ring_unit (adele_ring m) y /\
                           &1 <= idele_norm m y /\ idele_norm m y <= &2}) *
            b`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m:A ring`; `chi:thsg_adele->complex`] THSG_HECKE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) h` ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `(g:thsg_adele^2^2,h:thsg_adele) IN theta_pairs (k:A ring,m:A ring)`)
    THEN SIMP_TAC[THLF_IN_PAIRS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt(idele_norm (m:A ring) h)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[theta_lift_pairs; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `J = \u:thsg_adele.
          (chi:thsg_adele->complex)(ring_mul (adele_ring (m:A ring)) h u) *
          theta_sum m
           ((ev:X->thsg_adele->complex)
            ((act:thsg_adele^2^2#thsg_adele->X->X)
             (g,ring_mul (adele_ring m) h u) v))` THEN
  ABBREV_TAC
   `T0 = (ev:X->thsg_adele->complex)
           ((act:thsg_adele^2^2#thsg_adele->X->X) (g,h) v)
           (ring_0(adele_ring (m:A ring)))` THEN
  SUBGOAL_THEN `theta_class_function (k:A ring,m:A ring)
                  (J:thsg_adele->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN
    THSG_CTX_TAC MATCH_MP_TAC THETA_LIFT_PAIRS_CLASS_FUNCTION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `theta_class_function (k:A ring,m:A ring)
                  (chi:thsg_adele->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THAV_CLASS_FUNCTION_HECKE_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_class_function (k:A ring,m:A ring)
      (\u:thsg_adele. (chi h * T0) * (chi:thsg_adele->complex) u)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THAV_CLASS_FUNCTION_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_class_average (m:A ring) s mu d (J:thsg_adele->complex) =
    theta_class_average m s mu d
      (\u. J u - (chi h * T0) * (chi:thsg_adele->complex) u)`
  SUBST1_TAC THENL
   [THSG_CTX_TAC (MP_TAC o SPECL
     [`J:thsg_adele->complex`;
      `\u:thsg_adele. (chi h * T0) * (chi:thsg_adele->complex) u`])
      THAV_CLASS_AVERAGE_SUB THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    THSG_CTX_TAC (MP_TAC o SPECL
     [`(chi:thsg_adele->complex) h * T0`; `chi:thsg_adele->complex`])
      THAV_CLASS_AVERAGE_CMUL THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    THSG_CTX_TAC MP_TAC THETA_CLASS_AVERAGE_CHARACTER THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  THSG_CTX_TAC MATCH_MP_TAC THETA_CLASS_AVERAGE_BOUND THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `J:thsg_adele->complex`;
      `\u:thsg_adele. (chi h * T0) * (chi:thsg_adele->complex) u`]
      THAV_CLASS_FUNCTION_SUB) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:thsg_adele` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:thsg_adele` o check (fun th ->
    is_forall(concl th) &&
    is_imp(snd(dest_forall(concl th))) &&
    is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `w:thsg_adele`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) w /\
    idelic_norm (k:A ring,m) I w = ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `J:thsg_adele->complex`;
    `\u:thsg_adele. (chi h * T0) * (chi:thsg_adele->complex) u`]
    THAV_CLASS_FUNCTION_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [theta_class_function] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `w:thsg_adele`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "J" THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thsg_adele->complex`; `S:X->bool`;
    `act:thsg_adele^2^2#thsg_adele->X->X`; `ev:X->thsg_adele->complex`;
    `eps:thsg_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `v:X`; `g:thsg_adele^2^2`; `h:thsg_adele`; `w:thsg_adele`]
    THSG_THETA_SUM_SPLIT_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[COMPLEX_RING
   `(a * b) * (t + u) - (a * t) * b = (a * b) * u:complex`] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN ASM_SIMP_TAC[REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* One term of the sum over the nonzero elements of m: the Gaussian majorant *)
(* of K7 at the adele z hb, the lower bound nu of the product of the         *)
(* absolute values of z, and the inequality of the means.                    *)
(* ------------------------------------------------------------------------- *)

let THSG_NONZERO_TERM_BOUND = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0
    Cp W a0 c0 hf nu c x hb c1 hc w z.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        Cp SUBSET theta_pairs (k,m) /\
        (!w. w IN W
             ==> ring_unit (adele_ring m) w /\
                 idelic_norm (k,m) I w = ring_1(adele_ring k)) /\
        &0 <= a0 /\ &0 < c0 /\ &0 < c /\ &0 < nu /\ (!y. &0 <= hf y) /\
        (!p u x. p IN Cp /\ u IN W /\ x IN ring_carrier(adele_ring m)
                 ==> norm(ev (act p v0) (ring_mul (adele_ring m) x u)) <=
                     a0 * exp(--c0 * sum (complex_embeddings m)
                                         (\e. norm(FST x e) pow 2)) *
                     hf(SND x)) /\
        (!x. x IN ring_carrier m /\ ~(x = ring_0 m) /\
             ~(hf(finite_adele_map (ring_of_integers m,m) I x) = &0)
             ==> nu <= product (complex_embeddings m) (\g. norm(g x))) /\
        x IN ring_carrier(adele_ring k) /\ ring_unit (adele_ring m) hb /\
        SND hb = ring_1(finite_adele_ring(ring_of_integers m)) /\
        (!e. e IN complex_embeddings m ==> c <= norm(FST hb e) pow 2) /\
        (c1,hc) IN Cp /\ w IN W /\ z IN ring_carrier m /\ ~(z = ring_0 m)
        ==> norm(ev (act (ring_matrix_mul (adele_ring k)
                            (ring_mat2 (ring_1(adele_ring k)) x
                                       (ring_0(adele_ring k))
                                       (ring_1(adele_ring k)))
                            (ring_matrix_mul (adele_ring k)
                               (ring_mat2 (idelic_norm (k,m) I hb)
                                          (ring_0(adele_ring k))
                                          (ring_0(adele_ring k))
                                          (ring_1(adele_ring k)))
                               c1),
                          ring_mul (adele_ring m) hb hc) v0)
                    (ring_mul (adele_ring m) (adele_map m z) w)) <=
            (sqrt(idele_norm m hb) * a0 *
             exp(--(c0 / &2 * &(CARD(complex_embeddings m))) *
                 ((nu * idele_norm m hb) pow 2) rpow
                 (&1 / &(CARD(complex_embeddings m))))) *
            exp(--(c0 * c / &2) *
                sum (complex_embeddings m) (\g. norm(g z) pow 2)) *
            hf(finite_adele_map (ring_of_integers m,m) I z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSG_DATUM_V0_EPS) THEN
  MP_TAC(ISPEC `m:A ring` THLF_ADELE_MAP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THLF_IDELIC_NORM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c1:thsg_adele^2^2,hc:thsg_adele) IN theta_pairs (k:A ring,m)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) w /\
    idelic_norm (k:A ring,m) I w = ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (m:A ring) z` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A ring`; `z:A`] FIELD_UNIT) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) (adele_map m z)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `zm:thsg_adele = adele_map (m:A ring) z` THEN
  SUBGOAL_THEN
   `(zm:thsg_adele) IN ring_carrier(adele_ring (m:A ring)) /\
    w IN ring_carrier(adele_ring m) /\ hb IN ring_carrier(adele_ring m)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) (ring_mul (adele_ring m) zm w)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `idelic_norm (k:A ring,m:A ring) I (ring_mul (adele_ring m) zm w) IN
    ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thsg_adele->complex`; `S:X->bool`;
    `act:thsg_adele^2^2#thsg_adele->X->X`; `ev:X->thsg_adele->complex`;
    `eps:thsg_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `v0:X`; `x:thsg_adele`; `hb:thsg_adele`; `c1:thsg_adele^2^2`;
    `hc:thsg_adele`; `ring_mul (adele_ring (m:A ring)) zm w`]
    THSG_DATUM_UPPER_TRIANGULAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN
   `norm(standard_adelic_character (k:A ring)
          (ring_mul (adele_ring k) x
            (idelic_norm (k,m:A ring) I (ring_mul (adele_ring m) zm w)))) =
    &1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < idele_norm (m:A ring) hb` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt(idele_norm (m:A ring) hb)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`; REAL_MUL_LID] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (m:A ring)) (ring_mul (adele_ring m) zm w) hb =
    ring_mul (adele_ring m) (ring_mul (adele_ring m) zm hb) w`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(c1:thsg_adele^2^2),(hc:thsg_adele)`; `w:thsg_adele`;
    `ring_mul (adele_ring (m:A ring)) zm hb`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 3)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A ring`; `zm:thsg_adele`; `hb:thsg_adele`]
    THSM_ADELE_MUL_COMPONENTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL [`m:A ring`; `z:A`] THSM_ADELE_MAP_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring(ring_of_integers (m:A ring)))
      (finite_adele_map (ring_of_integers m,m) I z)
      (ring_1(finite_adele_ring(ring_of_integers m))) =
    finite_adele_map (ring_of_integers m,m) I z`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`m:A ring`; `zm:thsg_adele`] ADELE_RING_CARRIER_SND) THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `hf(finite_adele_map (ring_of_integers (m:A ring),m) I z) = &0`
  THENL [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings (m:A ring))
        (\e. norm(FST(ring_mul (adele_ring m) (zm:thsg_adele) hb) e) pow 2) =
    sum (complex_embeddings m)
        (\e. norm(FST (hb:thsg_adele) e) pow 2 * norm(e (z:A)) pow 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_embeddings (m:A ring)`;
    `\e:A->complex. norm(FST (hb:thsg_adele) e) pow 2`;
    `\e:A->complex. norm(e (z:A)) pow 2`;
    `CARD(complex_embeddings (m:A ring))`; `c:real`; `c0:real`;
    `(nu * idele_norm (m:A ring) hb) pow 2`] THSG_EXP_SUM_SPLIT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_COMPLEX_EMBEDDINGS; REAL_LT_IMP_LE;
               REAL_LE_POW_2] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                 COMPLEX_EMBEDDINGS_NONEMPTY];
    ASM_SIMP_TAC[PRODUCT_MUL; FINITE_COMPLEX_EMBEDDINGS;
                 PRODUCT_POW] THEN
    MP_TAC(ISPECL [`m:A ring`; `hb:thsg_adele`]
      THSG_IDELE_NORM_FINITE_PART_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_POW_MUL] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* S4 with the constants explicit. The data: a set Cp of pairs; W as in the  *)
(* lemma before the last; the majorant a0, c0, hf of K7 on Cp and W          *)
(* (THSM_THETA_TRANSLATE_MAJORANT); the lower bound nu of the products of    *)
(* the absolute values (THSM_NORM_PRODUCT_LOWER_BOUND); a bound b4 of the    *)
(* lattice sums of exp(--(c0 * c / &2) * |z|^2) * hf z                       *)
(* (THSM_GAUSSIAN_LATTICE_SUM_BOUND); a bound sH of sqrt(idele_norm m hc) on *)
(* Cp. Then, with y = idele_norm m hb and n the number of embeddings of m,   *)
(* the lift at the pair (n(x) (dg(Nm hb) c1), hb hc) is at most (sH *        *)
(* mu(band) * a0 * b4) * y * exp(--(c0 / &2 * &n) * ((nu * y) pow 2) rpow    *)
(* (&1 / &n)) for all adeles x of k, all (c1,hc) in Cp and all ideles hb of  *)
(* m with finite part 1 and c <= norm(FST hb e) pow 2 at the embeddings e of *)
(* m.                                                                        *)
(* ------------------------------------------------------------------------- *)

let THSG_LIFT_PAIRS_ESTIMATE_EXPLICIT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    Cp W a0 c0 hf nu b4 sH c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        Cp SUBSET theta_pairs (k,m) /\
        (!w. w IN W
             ==> ring_unit (adele_ring m) w /\
                 idelic_norm (k,m) I w = ring_1(adele_ring k)) /\
        (!u. ring_unit (adele_ring m) u /\
             idelic_norm (k,m) I u = ring_1(adele_ring k)
             ==> ?c w. ring_unit m c /\
                       algebra_norm (k,m) I c = ring_1 k /\ w IN W /\
                       u = ring_mul (adele_ring m) (adele_map m c) w) /\
        &0 <= a0 /\ &0 < c0 /\ &0 < c /\ &0 < nu /\ (!y. &0 <= hf y) /\
        (!p u x. p IN Cp /\ u IN W /\ x IN ring_carrier(adele_ring m)
                 ==> norm(ev (act p v0) (ring_mul (adele_ring m) x u)) <=
                     a0 * exp(--c0 * sum (complex_embeddings m)
                                         (\e. norm(FST x e) pow 2)) *
                     hf(SND x)) /\
        (!x. x IN ring_carrier m /\ ~(x = ring_0 m) /\
             ~(hf(finite_adele_map (ring_of_integers m,m) I x) = &0)
             ==> nu <= product (complex_embeddings m) (\g. norm(g x))) /\
        (!t. FINITE t /\ t SUBSET ring_carrier m
             ==> sum t (\x. exp(--(c0 * c / &2) *
                                sum (complex_embeddings m)
                                    (\g. norm(g x) pow 2)) *
                            hf(finite_adele_map (ring_of_integers m,m) I x))
                 <= b4) /\
        (!c1 hc. (c1,hc) IN Cp ==> sqrt(idele_norm m hc) <= sH)
        ==> !x hb c1 hc.
                x IN ring_carrier(adele_ring k) /\
                ring_unit (adele_ring m) hb /\
                SND hb = ring_1(finite_adele_ring(ring_of_integers m)) /\
                (!e. e IN complex_embeddings m
                     ==> c <= norm(FST hb e) pow 2) /\
                (c1,hc) IN Cp
                ==> norm(theta_lift_pairs (k,m) chi s mu d (act,ev) v0
                          (ring_matrix_mul (adele_ring k)
                             (ring_mat2 (ring_1(adele_ring k)) x
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k)))
                             (ring_matrix_mul (adele_ring k)
                                (ring_mat2 (idelic_norm (k,m) I hb)
                                           (ring_0(adele_ring k))
                                           (ring_0(adele_ring k))
                                           (ring_1(adele_ring k)))
                                c1),
                           ring_mul (adele_ring m) hb hc)) <=
                    (sH *
                     measure_value mu
                      (d INTER {y | ring_unit (adele_ring m) y /\
                                    &1 <= idele_norm m y /\
                                    idele_norm m y <= &2}) *
                     a0 * b4) *
                    idele_norm m hb *
                    exp(--(c0 / &2 * &(CARD(complex_embeddings m))) *
                        ((nu * idele_norm m hb) pow 2) rpow
                        (&1 / &(CARD(complex_embeddings m))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSG_DATUM_V0_EPS) THEN
  SUBGOAL_THEN `(c1:thsg_adele^2^2,hc:thsg_adele) IN theta_pairs (k:A ring,m)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) hc` ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `(c1:thsg_adele^2^2,hc:thsg_adele) IN theta_pairs (k:A ring,m:A ring)`)
    THEN SIMP_TAC[THLF_IN_PAIRS];
    ALL_TAC] THEN
  ABBREV_TAC
   `gg:thsg_adele^2^2 =
    ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                 (ring_1(adele_ring k)))
      (ring_matrix_mul (adele_ring k)
         (ring_mat2 (idelic_norm (k,m:A ring) I hb) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k)))
         c1)` THEN
  ABBREV_TAC `yy = idele_norm (m:A ring) hb` THEN
  ABBREV_TAC
   `ee = exp(--(c0 / &2 * &(CARD(complex_embeddings (m:A ring)))) *
             ((nu * yy) pow 2) rpow (&1 / &(CARD(complex_embeddings m))))` THEN
  ABBREV_TAC
   `mb = measure_value (mu:(thsg_adele)measure_space)
          (d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                        &1 <= idele_norm m y /\ idele_norm m y <= &2})` THEN
  SUBGOAL_THEN `&0 < yy` ASSUME_TAC THENL
   [EXPAND_TAC "yy" THEN MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ee` ASSUME_TAC THENL
   [EXPAND_TAC "ee" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < mb` ASSUME_TAC THENL
   [EXPAND_TAC "mb" THEN
    MP_TAC(ISPECL [`m:A ring`; `mu:(thsg_adele)measure_space`;
                   `d:thsg_adele->bool`] THAV_CLASS_AVERAGE_BAND) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= b4` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `{}:A->bool` o check (fun th ->
      is_forall(concl th) &&
      (try fst(dest_var(fst(dest_forall(concl th)))) = "t"
       with Failure _ -> false))) THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; SUM_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thsg_adele->complex`; `S:X->bool`;
    `act:thsg_adele^2^2#thsg_adele->X->X`; `ev:X->thsg_adele->complex`;
    `eps:thsg_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `v0:X`; `x:thsg_adele`; `hb:thsg_adele`; `c1:thsg_adele^2^2`;
    `hc:thsg_adele`; `ring_0(adele_ring (m:A ring))`]
    THSG_DATUM_UPPER_TRIANGULAR) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> norm(family_sum (ring_carrier (m:A ring) DELETE ring_0 m)
                  (\z. (ev:X->thsg_adele->complex)
                       ((act:thsg_adele^2^2#thsg_adele->X->X)
                        (gg,ring_mul (adele_ring m) hb hc) v0)
                       (ring_mul (adele_ring m) (adele_map m z) w))) <=
            (sqrt yy * a0 * ee) * b4`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:thsg_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring (m:A ring)) w /\
      idelic_norm (k:A ring,m) I w = ring_1(adele_ring k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC USUM_NORM_LE THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `m:A ring`; `chi:thsg_adele->complex`; `S:X->bool`;
        `act:thsg_adele^2^2#thsg_adele->X->X`; `ev:X->thsg_adele->complex`;
        `eps:thsg_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
        `v0:X`;
        `(gg:thsg_adele^2^2),ring_mul (adele_ring (m:A ring)) hb hc`;
        `w:thsg_adele`; `ring_carrier (m:A ring) DELETE ring_0 m`]
        THSM_THETA_TRANSLATE_SUBSUM_NORM_LE) THEN
      ASM_REWRITE_TAC[DELETE_SUBSET] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum (t:A->bool)
        (\z. (sqrt yy * a0 * ee) *
             exp(--(c0 * c / &2) *
                 sum (complex_embeddings (m:A ring)) (\g. norm(g z) pow 2)) *
             hf(finite_adele_map (ring_of_integers m,m) I z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(z:A) IN ring_carrier m /\ ~(z = ring_0 m)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(t:A->bool) SUBSET ring_carrier m DELETE ring_0 m` THEN
        UNDISCH_TAC `(z:A) IN t` THEN SET_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "gg" THEN EXPAND_TAC "ee" THEN EXPAND_TAC "yy" THEN
      MATCH_MP_TAC THSG_NONZERO_TERM_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`chi:thsg_adele->complex`; `S:X->bool`; `eps:thsg_adele->complex`;
        `N:A->bool`; `s0:(A->bool)->bool`;
        `Cp:thsg_adele^2^2#thsg_adele->bool`; `W:thsg_adele->bool`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[SQRT_POS_LE; REAL_LT_IMP_LE];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `ring_carrier (m:A ring) DELETE ring_0 m` THEN
        ASM_REWRITE_TAC[DELETE_SUBSET]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thsg_adele->complex`; `s:A->A`;
    `mu:(thsg_adele)measure_space`; `d:thsg_adele->bool`; `S:X->bool`;
    `act:thsg_adele^2^2#thsg_adele->X->X`; `ev:X->thsg_adele->complex`;
    `eps:thsg_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `v0:X`; `gg:thsg_adele^2^2`; `ring_mul (adele_ring (m:A ring)) hb hc`;
    `W:thsg_adele->bool`; `(sqrt yy * a0 * ee) * b4`]
    THSG_LIFT_PAIRS_NONZERO_TERMS_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; SQRT_MUL] THEN
  SUBGOAL_THEN `sqrt(idele_norm (m:A ring) hc) <= sH` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `c1:thsg_adele^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `yy = sqrt yy * sqrt yy` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_2] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `ry = sqrt yy` THEN
  SUBGOAL_THEN `&0 <= ry` ASSUME_TAC THENL
   [EXPAND_TAC "ry" THEN MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV)
    [th]) THEN
  REWRITE_TAC[REAL_ARITH
   `(ry * sh) * mb * (ry * a0 * ee) * b4 =
    sh * (mb * a0 * b4 * (ry * ry) * ee) /\
    (sH * mb * a0 * b4) * (ry * ry) * ee =
    sH * (mb * a0 * b4 * (ry * ry) * ee)`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* S4: for a compact set Cp of pairs and c > 0 there are B >= 0 and c2 > 0   *)
(* with norm(lift at (n(x) (dg(Nm hb) c1), hb hc)) <= B * y * exp(--c2 * y   *)
(* rpow (&2 / &n)), y = idele_norm m hb, n the number of embeddings of m,    *)
(* for all adeles x of k, all (c1,hc) in Cp and all ideles hb of m with      *)
(* finite part 1 and c <= norm(FST hb e) pow 2 at the embeddings e of m. The *)
(* constants are those of the explicit form: B = abs(sH * mu(band) * a0 *    *)
(* b4), c2 = (c0 / &2 * &n) * (nu pow 2) rpow (&1 / &n).                     *)
(* ------------------------------------------------------------------------- *)

let THSG_LIFT_PAIRS_ESTIMATE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 Cp c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        compact_in
          (prod_topology
            (general_linear_topology (adele_ring k) (adele_topology k))
            (idele_topology m)) Cp /\
        Cp SUBSET theta_pairs (k,m) /\ &0 < c
        ==> ?B c2.
              &0 <= B /\ &0 < c2 /\
              !x hb c1 hc.
                x IN ring_carrier(adele_ring k) /\
                ring_unit (adele_ring m) hb /\
                SND hb = ring_1(finite_adele_ring(ring_of_integers m)) /\
                (!e. e IN complex_embeddings m
                     ==> c <= norm(FST hb e) pow 2) /\
                (c1,hc) IN Cp
                ==> norm(theta_lift_pairs (k,m) chi s mu d (act,ev) v0
                          (ring_matrix_mul (adele_ring k)
                             (ring_mat2 (ring_1(adele_ring k)) x
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k)))
                             (ring_matrix_mul (adele_ring k)
                                (ring_mat2 (idelic_norm (k,m) I hb)
                                           (ring_0(adele_ring k))
                                           (ring_0(adele_ring k))
                                           (ring_1(adele_ring k)))
                                c1),
                           ring_mul (adele_ring m) hb hc)) <=
                    B * idele_norm m hb *
                    exp(--c2 * idele_norm m hb rpow
                               (&2 / &(CARD(complex_embeddings m))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSG_DATUM_V0_EPS) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] IDELIC_NORM_ONE_COMPACT_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:thsg_adele->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thsg_adele->complex`; `S:X->bool`;
    `act:thsg_adele^2^2#thsg_adele->X->X`; `ev:X->thsg_adele->complex`;
    `eps:thsg_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `v0:X`; `Cp:thsg_adele^2^2#thsg_adele->bool`; `W:thsg_adele->bool`]
    THSM_THETA_TRANSLATE_MAJORANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:real` (X_CHOOSE_THEN `c0:real`
   (X_CHOOSE_THEN
     `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`
     STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`m:A ring`;
    `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`]
    THSM_NORM_PRODUCT_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`m:A ring`; `c0 * c / &2`;
    `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`]
    THSM_GAUSSIAN_LATTICE_SUM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `b4:real`) THEN
  SUBGOAL_THEN
   `?sH. !c1 hc. (c1:thsg_adele^2^2,hc:thsg_adele) IN Cp
                 ==> sqrt(idele_norm (m:A ring) hc) <= sH`
  (X_CHOOSE_TAC `sH:real`) THENL
   [MP_TAC(ISPECL
     [`prod_topology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
         (thsg_adele^2^2)topology)
        (idele_topology (m:A ring))`;
      `euclideanreal`;
      `idele_norm (m:A ring) o (SND:thsg_adele^2^2#thsg_adele->thsg_adele)`;
      `Cp:thsg_adele^2^2#thsg_adele->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `idele_topology (m:A ring)` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_SND; CONTINUOUS_MAP_IDELE_NORM];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM real_compact_def] THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE; o_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `bn:real`) THEN EXISTS_TAC `sqrt bn` THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(c1:thsg_adele^2^2),(hc:thsg_adele)`) THEN
    ASM_REWRITE_TAC[SND] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &(CARD(complex_embeddings (m:A ring)))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 0 < n`) THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                 COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC `n = CARD(complex_embeddings (m:A ring))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thsg_adele->complex`; `s:A->A`;
    `mu:(thsg_adele)measure_space`; `d:thsg_adele->bool`; `S:X->bool`;
    `act:thsg_adele^2^2#thsg_adele->X->X`; `ev:X->thsg_adele->complex`;
    `eps:thsg_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
    `Cp:thsg_adele^2^2#thsg_adele->bool`; `W:thsg_adele->bool`;
    `a0:real`; `c0:real`;
    `hf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->real`;
    `nu:real`; `b4:real`; `sH:real`; `c:real`]
    THSG_LIFT_PAIRS_ESTIMATE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC
   `abs(sH *
        measure_value (mu:(thsg_adele)measure_space)
         (d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                       &1 <= idele_norm m y /\ idele_norm m y <= &2}) *
        a0 * b4)` THEN
  EXISTS_TAC `(c0 / &2 * &n) * (nu pow 2) rpow (&1 / &n)` THEN
  REWRITE_TAC[REAL_ABS_POS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN MATCH_MP_TAC REAL_POW_LT THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`x:thsg_adele`; `hb:thsg_adele`; `c1:thsg_adele^2^2`; `hc:thsg_adele`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:thsg_adele`; `hb:thsg_adele`; `c1:thsg_adele^2^2`;
    `hc:thsg_adele`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `&0 < idele_norm (m:A ring) hb` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `yy = idele_norm (m:A ring) hb` THEN
  SUBGOAL_THEN
   `((nu * yy) pow 2) rpow (&1 / &n) =
    (nu pow 2) rpow (&1 / &n) * yy rpow (&2 / &n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; RPOW_MUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `--a * b * c = --(a * b) * c`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE]);;

(* ========================================================================= *)
(* S2, S3: compact sets of pairs over compact sets of GL2 of the adeles.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* S2 and S3 in one statement: over a compact set C of GL2 of the adeles     *)
(* there is a compact set Cp of pairs such that every g in C whose           *)
(* determinant is a Nm(h) (a in k^x, h an idele of m) has a pair (dg(a')^-1  *)
(* g,h') in Cp with a' in k^x. Proof: the g with such a determinant form a   *)
(* closed set (an open subgroup of the ideles is closed; det is continuous   *)
(* for the idele topology); the pairs are locally compact and their          *)
(* projection to GL2 is open, so every such g has an open neighbourhood V,   *)
(* an a and a compact set K of pairs with a point of K over dg(a)^-1 g' for  *)
(* all g' in V; finitely many V cover.                                       *)
(* ------------------------------------------------------------------------- *)

let THSG_COMPACT_PAIRS_COVER = prove
 (`!(k:A ring) (m:A ring) C.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                   C
        ==> ?Cp. compact_in
                  (prod_topology
                    (general_linear_topology (adele_ring k) (adele_topology k))
                    (idele_topology m)) Cp /\
                 Cp SUBSET theta_pairs (k,m) /\
                 !g a0 h0.
                    g IN C /\ ring_unit k a0 /\ ring_unit (adele_ring m) h0 /\
                    ring_matrix_det (adele_ring k) g =
                    ring_mul (adele_ring k) (adele_map k a0)
                                            (idelic_norm (k,m) I h0)
                    ==> ?a h. ring_unit k a /\
                              (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_map (adele_map k)
                                   (ring_mat2 (ring_inv k a) (ring_0 k)
                                              (ring_0 k) (ring_1 k)))
                                 g,h) IN Cp`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `glt:(thsg_adele^2^2)topology =
    general_linear_topology (adele_ring (k:A ring)) (adele_topology k)` THEN
  ABBREV_TAC
   `pt = prod_topology (glt:(thsg_adele^2^2)topology)
                       (idele_topology (m:A ring))` THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group (adele_ring (k:A ring)))
                      (glt:(thsg_adele^2^2)topology)`
  ASSUME_TAC THENL
   [EXPAND_TAC "glt" THEN MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    ASM_SIMP_TAC[GSYM topological_ring; TOPOLOGICAL_RING_ADELE_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `closed_in (idele_topology (k:A ring))
     {z:thsg_adele |
        ?a h. ring_unit (k:A ring) a /\
              ring_unit (adele_ring (m:A ring)) h /\
              z = ring_mul (adele_ring k) (adele_map k a)
                           (idelic_norm (k,m) I h)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `unit_group(adele_ring (k:A ring))` THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES;
                 SUBGROUP_OF_PRINCIPAL_IDELIC_NORMS;
                 OPEN_IN_PRINCIPAL_IDELIC_NORMS];
    ALL_TAC] THEN
  ABBREV_TAC
   `np = {z:thsg_adele |
           ?a h. ring_unit (k:A ring) a /\
                 ring_unit (adele_ring (m:A ring)) h /\
                 z = ring_mul (adele_ring k) (adele_map k a)
                              (idelic_norm (k,m) I h)}` THEN
  SUBGOAL_THEN
   `closed_in glt
     {g:thsg_adele^2^2 |
        g IN topspace glt /\ ring_matrix_det (adele_ring (k:A ring)) g IN np}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "glt" THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_MATRIX_DET_IDELE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `gp = {g:thsg_adele^2^2 |
            g IN topspace glt /\
            ring_matrix_det (adele_ring (k:A ring)) g IN np}` THEN
  SUBGOAL_THEN `compact_in glt (C INTER gp:thsg_adele^2^2->bool)` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_INTER_CLOSED_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [compact_in]) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{V:thsg_adele^2^2->bool |
      open_in glt V /\
      ?a Kc. ring_unit (k:A ring) a /\ compact_in pt Kc /\
            Kc SUBSET theta_pairs (k,m:A ring) /\
            !g. g IN V
                ==> ?h:thsg_adele.
                       (ring_matrix_mul (adele_ring k)
                          (ring_matrix_map (adele_map k)
                            (ring_mat2 (ring_inv k a) (ring_0 k)
                                       (ring_0 k) (ring_1 k)))
                          g,h) IN Kc}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; IN_INTER] THEN
    X_GEN_TAC `g0:thsg_adele^2^2` THEN EXPAND_TAC "gp" THEN
    EXPAND_TAC "np" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `h0:thsg_adele`
        STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `(g0:thsg_adele^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(g0:thsg_adele^2^2) IN topspace glt` THEN
      EXPAND_TAC "glt" THEN REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `g0:thsg_adele^2^2`; `a0:A`;
                   `h0:thsg_adele`] THLF_DIAG_PAIR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map (k:A ring))
        (ring_mat2 (ring_inv k a0) (ring_0 k) (ring_0 k) (ring_1 k)) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a0:A`] THLF_DIAG_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)] THEN
        MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
      MESON_TAC[THLF_GL_FACTS];
      ALL_TAC] THEN
    ABBREV_TAC
     `dgi:thsg_adele^2^2 =
      ring_matrix_map (adele_map (k:A ring))
        (ring_mat2 (ring_inv k a0) (ring_0 k) (ring_0 k) (ring_1 k))` THEN
    MP_TAC(ISPECL
     [`pt:(thsg_adele^2^2#thsg_adele)topology`;
      `theta_pairs (k:A ring,m:A ring)`]
      LOCALLY_COMPACT_SPACE_CLOSED_SUBSET) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "pt" THEN EXPAND_TAC "glt" THEN
      ASM_SIMP_TAC[THSM_LOCALLY_COMPACT_SPACE_PAIRS;
                   THSM_CLOSED_IN_THETA_PAIRS];
      ALL_TAC] THEN
    REWRITE_TAC[locally_compact_space; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
    DISCH_THEN(MP_TAC o SPEC
     `(ring_matrix_mul (adele_ring (k:A ring)) (dgi:thsg_adele^2^2)
                       (g0:thsg_adele^2^2),
       (h0:thsg_adele))`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `m:A ring`]
        THSM_THETA_PAIRS_SUBSET_TOPSPACE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:thsg_adele^2^2#thsg_adele->bool`
     (X_CHOOSE_THEN `Kc:thsg_adele^2^2#thsg_adele->bool`
        STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `{g:thsg_adele^2^2 |
        g IN topspace glt /\
        ring_matrix_mul (adele_ring (k:A ring)) (dgi:thsg_adele^2^2) g IN
        IMAGE FST (U:thsg_adele^2^2#thsg_adele->bool)}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `glt:(thsg_adele^2^2)topology` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`general_linear_group (adele_ring (k:A ring)):
           (thsg_adele^2^2)group`;
          `glt:(thsg_adele^2^2)topology`; `dgi:thsg_adele^2^2`]
          TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP HOMEOMORPHIC_IMP_CONTINUOUS_MAP o
                   CONJUNCT1) THEN
        REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP; ETA_AX];
        MP_TAC(ISPECL [`k:A ring`; `m:A ring`;
                       `U:thsg_adele^2^2#thsg_adele->bool`]
          THLF_PAIRS_FST_OPEN) THEN
        ASM_REWRITE_TAC[]];
      MAP_EVERY EXISTS_TAC
       [`a0:A`; `Kc:thsg_adele^2^2#thsg_adele->bool`] THEN
      ASM_REWRITE_TAC[GSYM SUBSET] THEN X_GEN_TAC `g:thsg_adele^2^2` THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `p:thsg_adele^2^2#thsg_adele` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `SND(p:thsg_adele^2^2#thsg_adele)` THEN
      ASM_REWRITE_TAC[PAIR] THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o check (fun th ->
        is_binary "SUBSET" (concl th) &&
        rand(concl th) = `Kc:thsg_adele^2^2#thsg_adele->bool`)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `(ring_matrix_mul (adele_ring (k:A ring)) (dgi:thsg_adele^2^2)
                         (g0:thsg_adele^2^2),
         (h0:thsg_adele))` THEN
      ASM_REWRITE_TAC[FST]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `VV:(thsg_adele^2^2->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!V. V IN VV
        ==> ?a Kc. ring_unit (k:A ring) a /\ compact_in pt Kc /\
                  Kc SUBSET theta_pairs (k,m:A ring) /\
                  !g. g IN V
                      ==> ?h:thsg_adele.
                             (ring_matrix_mul (adele_ring k)
                                (ring_matrix_map (adele_map k)
                                  (ring_mat2 (ring_inv k a) (ring_0 k)
                                             (ring_0 k) (ring_1 k)))
                                g,h) IN Kc`
  MP_TAC THENL
   [X_GEN_TAC `V:thsg_adele^2^2->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `V:thsg_adele^2^2->bool` o
      GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `af:(thsg_adele^2^2->bool)->A` MP_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `Kf:(thsg_adele^2^2->bool)->thsg_adele^2^2#thsg_adele->bool`
   ASSUME_TAC) THEN
  EXISTS_TAC
   `UNIONS (IMAGE (Kf:(thsg_adele^2^2->bool)->thsg_adele^2^2#thsg_adele->bool)
                  VV)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE];
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:thsg_adele^2^2`; `a0:A`; `h0:thsg_adele`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(g:thsg_adele^2^2) IN C INTER gp` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_INTER] THEN EXPAND_TAC "gp" THEN
      EXPAND_TAC "np" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE o
          check (fun th -> rand(concl th) = `C:thsg_adele^2^2->bool`)) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY EXISTS_TAC [`a0:A`; `h0:thsg_adele`] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      FIRST_X_ASSUM(MP_TAC o SPEC `g:thsg_adele^2^2` o
        GEN_REWRITE_RULE I [SUBSET] o check (fun th' ->
          is_binary "SUBSET" (concl th') &&
          rand(concl th') =
          `UNIONS (VV:(thsg_adele^2^2->bool)->bool)`)) THEN
      REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_UNIONS] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:thsg_adele^2^2->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `V:thsg_adele^2^2->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:thsg_adele^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `h:thsg_adele`) THEN
    MAP_EVERY EXISTS_TAC
     [`(af:(thsg_adele^2^2->bool)->A) V`; `h:thsg_adele`] THEN
    ASM_REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
    EXISTS_TAC `V:thsg_adele^2^2->bool` THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The lift on a translate of a Siegel set.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The absolute value of the central character at an idele of k with finite  *)
(* part 1 (such an idele is a norm from m, as k has no real embedding).      *)
(* ------------------------------------------------------------------------- *)

let THSG_CENTRAL_CHARACTER_NORM = prove
 (`!(k:A ring) (m:A ring) chi s (S:X->bool) act ev eps v0 N s0 z.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        ring_unit (adele_ring k) z /\
        SND z = ring_1(finite_adele_ring(ring_of_integers k))
        ==> norm(theta_central_character (k,m) chi eps z) = idele_norm k z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[theta_central_character; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `z:thsg_adele`]
    IDELIC_NORM_INFINITE_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `hz:thsg_adele` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s:A->A`; `hz:thsg_adele`]
    IDELIC_NORM_QUADRATIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (m:A ring)) (adele_transport (k:A ring,m) I z)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC THAV_ADELE_GALOIS_UNIT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `I:A->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  THSG_USE_TAC
   (ISPECL [`m:A ring`; `chi:thsg_adele->complex`] THSG_HECKE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSG_DATUM_V0_EPS) THEN
  SUBGOAL_THEN `norm((eps:thsg_adele->complex) z) = &1` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `z:thsg_adele`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm((chi:thsg_adele->complex)
          (adele_transport (k:A ring,m:A ring) I z)) = &1`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `!x. ring_unit (adele_ring (m:A ring)) x
          ==> norm((chi:thsg_adele->complex) x) = &1` THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LID] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < x ==> abs x = x`) THEN
  MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The lift at n(x) dg(Nm hb) c' through a pair over dg(a)^-1 c'.            *)
(* ------------------------------------------------------------------------- *)

let THSG_THETA_LIFT_UPPER_EQ_PAIRS = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    x hb c' a h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        x IN ring_carrier(adele_ring k) /\ ring_unit (adele_ring m) hb /\
        c' IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\
        (ring_matrix_mul (adele_ring k)
           (ring_matrix_map (adele_map k)
             (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
           c',h) IN theta_pairs (k,m)
        ==> theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                            (ring_1(adele_ring k)))
                 (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (idelic_norm (k,m) I hb)
                               (ring_0(adele_ring k)) (ring_0(adele_ring k))
                               (ring_1(adele_ring k)))
                    c')) =
            theta_lift_pairs (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k))
                    (ring_mul (adele_ring k)
                       (ring_inv (adele_ring k) (adele_map k a)) x)
                    (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                 (ring_matrix_mul (adele_ring k)
                    (ring_mat2 (idelic_norm (k,m) I hb)
                               (ring_0(adele_ring k)) (ring_0(adele_ring k))
                               (ring_1(adele_ring k)))
                    (ring_matrix_mul (adele_ring k)
                       (ring_matrix_map (adele_map k)
                         (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                                    (ring_1 k)))
                       c')),
               ring_mul (adele_ring m) hb h)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  THSG_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THSG_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  ABBREV_TAC `al:thsg_adele = adele_map (k:A ring) a` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (al:thsg_adele) /\
    adele_map k (ring_inv k a) = ring_inv (adele_ring k) al`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "al" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring))
      (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)) =
    ring_mat2 (ring_inv (adele_ring k) al) (ring_0(adele_ring k))
              (ring_0(adele_ring k)) (ring_1(adele_ring k))`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THENL
   [ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2]; ALL_TAC] THEN
  ABBREV_TAC `be:thsg_adele = ring_inv (adele_ring (k:A ring)) al` THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (be:thsg_adele)`
  ASSUME_TAC THENL
   [EXPAND_TAC "be" THEN ASM_SIMP_TAC[RING_UNIT_INV]; ALL_TAC] THEN
  ABBREV_TAC `nb:thsg_adele = idelic_norm (k:A ring,m:A ring) I hb` THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (nb:thsg_adele)`
  ASSUME_TAC THENL [EXPAND_TAC "nb" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `nmat:thsg_adele^2^2 =
    ring_mat2 (ring_1(adele_ring (k:A ring))) x (ring_0(adele_ring k))
              (ring_1(adele_ring k))` THEN
  ABBREV_TAC
   `dgm:thsg_adele^2^2 =
    ring_mat2 (nb:thsg_adele) (ring_0(adele_ring (k:A ring)))
              (ring_0(adele_ring k)) (ring_1(adele_ring k))` THEN
  ABBREV_TAC
   `dgb:thsg_adele^2^2 =
    ring_mat2 (be:thsg_adele) (ring_0(adele_ring (k:A ring)))
              (ring_0(adele_ring k)) (ring_1(adele_ring k))` THEN
  SUBGOAL_THEN
   `(nmat:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    ring_matrix_det (adele_ring k) nmat = ring_1(adele_ring k) /\
    (dgm:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_det (adele_ring k) dgm = nb /\
    (dgb:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_det (adele_ring k) dgb = be`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["nmat"; "dgm"; "dgb"] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG;
                 IN_GENERAL_LINEAR_GROUP_MAT2;
                 RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_LID;
                 RING_MUL_RZERO; RING_SUB_RZERO; RING_UNIT_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [THLF_IN_PAIRS] o check (fun th ->
    can (find_term (fun t -> t = `theta_pairs (k:A ring,m:A ring)`))
        (concl th))) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det (adele_ring (k:A ring)) (c':thsg_adele^2^2) IN
    ring_carrier(adele_ring k) /\
    (nb:thsg_adele) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  THSG_CTX_TAC (MP_TAC o SPECL
   [`ring_matrix_mul (adele_ring (k:A ring)) (nmat:thsg_adele^2^2)
       (ring_matrix_mul (adele_ring k) (dgm:thsg_adele^2^2)
                        (c':thsg_adele^2^2))`;
    `a:A`; `ring_mul (adele_ring (m:A ring)) hb h`])
   THETA_LIFT_EQ_PAIRS THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_MUL_LID; RING_MUL] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `be = ring_inv (adele_ring (k:A ring)) (al:thsg_adele)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC THSG_RING_UNIT_INSERT THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  MAP_EVERY EXPAND_TAC ["nmat"; "dgm"; "dgb"] THEN
  MATCH_MP_TAC THSG_DIAG_UNIPOTENT_COMMUTE THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* S2 to S4 together: for a compact set C of GL2 of the adeles and c > 0     *)
(* there are B >= 0 and c2 > 0 with norm(lift at n(x) (dg(Nm hb) c')) <= B * *)
(* y * exp(--c2 * y rpow (&2 / &n)), y = idele_norm m hb, n the number of    *)
(* embeddings of m, for all adeles x of k, all c' in C and all ideles hb of  *)
(* m with finite part 1 and c <= norm(FST hb e) pow 2 at the embeddings e of *)
(* m.                                                                        *)
(* ------------------------------------------------------------------------- *)

let THSG_THETA_LIFT_ESTIMATE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 C c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        compact_in (general_linear_topology (adele_ring k) (adele_topology k))
                   C /\
        &0 < c
        ==> ?B c2.
              &0 <= B /\ &0 < c2 /\
              !x hb c'.
                x IN ring_carrier(adele_ring k) /\
                ring_unit (adele_ring m) hb /\
                SND hb = ring_1(finite_adele_ring(ring_of_integers m)) /\
                (!e. e IN complex_embeddings m
                     ==> c <= norm(FST hb e) pow 2) /\
                c' IN C
                ==> norm(theta_lift (k,m) chi s mu d (act,ev) v0
                          (ring_matrix_mul (adele_ring k)
                             (ring_mat2 (ring_1(adele_ring k)) x
                                        (ring_0(adele_ring k))
                                        (ring_1(adele_ring k)))
                             (ring_matrix_mul (adele_ring k)
                                (ring_mat2 (idelic_norm (k,m) I hb)
                                           (ring_0(adele_ring k))
                                           (ring_0(adele_ring k))
                                           (ring_1(adele_ring k)))
                                c'))) <=
                    B * idele_norm m hb *
                    exp(--c2 * idele_norm m hb rpow
                               (&2 / &(CARD(complex_embeddings m))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `C:thsg_adele^2^2->bool`]
    THSG_COMPACT_PAIRS_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cp:thsg_adele^2^2#thsg_adele->bool`
    STRIP_ASSUME_TAC) THEN
  THSG_CTX_TAC (MP_TAC o SPECL
   [`Cp:thsg_adele^2^2#thsg_adele->bool`; `c:real`])
   THSG_LIFT_PAIRS_ESTIMATE THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c2:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`x:thsg_adele`; `hb:thsg_adele`; `c':thsg_adele^2^2`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < idele_norm (m:A ring) hb` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `?a h. ring_unit (k:A ring) a /\ ring_unit (adele_ring (m:A ring)) h /\
          ring_matrix_det (adele_ring k)
           (ring_matrix_mul (adele_ring k)
              (ring_mat2 (ring_1(adele_ring k)) (x:thsg_adele)
                         (ring_0(adele_ring k)) (ring_1(adele_ring k)))
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (idelic_norm (k,m) I hb) (ring_0(adele_ring k))
                            (ring_0(adele_ring k)) (ring_1(adele_ring k)))
                 (c':thsg_adele^2^2))) =
          ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[theta_lift; COMPLEX_NORM_0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_POS_LE]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a0:A` (X_CHOOSE_THEN `h0:thsg_adele`
    STRIP_ASSUME_TAC)) THEN
  THSG_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  THSG_USE_TAC(ISPEC `k:A ring` THLF_ADELE_MAP_FACTS) THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  SUBGOAL_THEN
   `(c':thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE o check (fun th ->
      rand(concl th) = `C:thsg_adele^2^2->bool`)) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `nb:thsg_adele = idelic_norm (k:A ring,m:A ring) I hb` THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (nb:thsg_adele)`
  ASSUME_TAC THENL [EXPAND_TAC "nb" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det (adele_ring (k:A ring)) (c':thsg_adele^2^2) =
    ring_mul (adele_ring k) (adele_map k a0)
      (idelic_norm (k,m:A ring) I
         (ring_mul (adele_ring m) (ring_inv (adele_ring m) hb) h0))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_INV] THEN
    MATCH_MP_TAC THSG_RING_DIV_EQ THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> t = `h0:thsg_adele`)) (rand(concl th)))) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG;
                 IN_GENERAL_LINEAR_GROUP_MAT2;
                 RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_LID;
                 RING_MUL_RZERO; RING_SUB_RZERO; RING_UNIT_1; RING_MUL;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`c':thsg_adele^2^2`; `a0:A`;
    `ring_mul (adele_ring (m:A ring)) (ring_inv (adele_ring m) hb) h0`] o
   check (fun th -> is_forall(concl th) &&
                    length(fst(strip_forall(concl th))) = 3 &&
                    is_exists(rand(snd(strip_forall(concl th)))))) THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thsg_adele`
    STRIP_ASSUME_TAC)) THEN
  THSG_CTX_TAC (MP_TAC o SPECL
   [`x:thsg_adele`; `hb:thsg_adele`; `c':thsg_adele^2^2`; `a:A`;
    `h:thsg_adele`]) THSG_THETA_LIFT_UPPER_EQ_PAIRS THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (k:A ring))
      (ring_inv (adele_ring k) (adele_map k a)) (x:thsg_adele) IN
    ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_INV THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "nb" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The majorant on a translated Siegel set: for x1 in GL2 of the adeles and  *)
(* c > 0 there are B >= 0 and c2 > 0 with, for all g in                      *)
(* centre_cut_siegel_set k c u d1 d2 and h = arch_height k (the infinite     *)
(* part of g) (the product of the local heights over the embeddings of k),   *)
(* norm(lift (g x1)) <= B * sqrt h * exp(--c2 * h rpow (&1 / &n)), n the     *)
(* number of embeddings of k. (With Y = sqrt h and r = n / 2, the number of  *)
(* complex places: B * Y * exp(--c2 * Y rpow (&1 / &r)), the form of the     *)
(* design.)                                                                  *)
(* ------------------------------------------------------------------------- *)

let THSG_THETA_LIFT_SIEGEL_MAJORANT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    c u d1 d2 x1.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        x1 IN group_carrier(general_linear_group(adele_ring k)) /\ &0 < c
        ==> ?B c2.
              &0 <= B /\ &0 < c2 /\
              !g. g IN centre_cut_siegel_set k c u d1 d2
                  ==> norm(theta_lift (k,m) chi s mu d (act,ev) v0
                            (ring_matrix_mul (adele_ring k) g x1)) <=
                      B * sqrt(arch_height k (ring_matrix_map FST g)) *
                      exp(--c2 * arch_height k (ring_matrix_map FST g) rpow
                                 (&1 / &(CARD(complex_embeddings k))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group (adele_ring (k:A ring)))
     (general_linear_topology (adele_ring k) (adele_topology k):
      (thsg_adele^2^2)topology)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    ASM_SIMP_TAC[GSYM topological_ring; TOPOLOGICAL_RING_ADELE_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `compact_in (general_linear_topology (adele_ring k) (adele_topology k))
     (IMAGE (\g:thsg_adele^2^2.
                ring_matrix_mul (adele_ring (k:A ring)) g
                                (x1:thsg_adele^2^2))
            (adelic_maximal_compact k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      (thsg_adele^2^2)topology` THEN
    ASM_SIMP_TAC[COMPACT_IN_ADELIC_MAXIMAL_COMPACT] THEN
    MP_TAC(ISPECL
     [`general_linear_group (adele_ring (k:A ring)):(thsg_adele^2^2)group`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
       (thsg_adele^2^2)topology`; `x1:thsg_adele^2^2`]
      TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
    ALL_TAC] THEN
  THSG_CTX_TAC (MP_TAC o SPECL
   [`IMAGE (\g:thsg_adele^2^2.
               ring_matrix_mul (adele_ring (k:A ring)) g (x1:thsg_adele^2^2))
           (adelic_maximal_compact k)`; `c:real`])
   THSG_THETA_LIFT_ESTIMATE THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_THEN `c2:real`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `dn = abs d2 pow CARD(complex_embeddings (k:A ring))` THEN
  MAP_EVERY EXISTS_TAC [`B * sqrt dn`; `c2:real`] THEN
  SUBGOAL_THEN `&0 <= dn` ASSUME_TAC THENL
   [EXPAND_TAC "dn" THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; SQRT_POS_LE] THEN
  X_GEN_TAC `g:thsg_adele^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `c:real`; `u:real`; `d1:real`; `d2:real`;
    `g:thsg_adele^2^2`] THSG_SIEGEL_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:thsg_adele` (X_CHOOSE_THEN `x:thsg_adele`
   (X_CHOOSE_THEN `hb:thsg_adele` (X_CHOOSE_THEN `kap:thsg_adele^2^2`
     STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> t = `arch_height (k:A ring)`)) (concl th))) THEN
  THSG_CTX_USE_TAC THLF_IDELIC_NORM_FACTS THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  ABBREV_TAC `yy = idele_norm (m:A ring) hb` THEN
  SUBGOAL_THEN `&0 < yy` ASSUME_TAC THENL
   [EXPAND_TAC "yy" THEN MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) z` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `zn = idele_norm (k:A ring) z` THEN
  ABBREV_TAC
   `nmat:thsg_adele^2^2 =
    ring_mat2 (ring_1(adele_ring (k:A ring))) x (ring_0(adele_ring k))
              (ring_1(adele_ring k))` THEN
  ABBREV_TAC
   `dgm:thsg_adele^2^2 =
    ring_mat2 (idelic_norm (k:A ring,m:A ring) I hb)
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k))` THEN
  SUBGOAL_THEN
   `(nmat:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (dgm:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    (kap:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_scalar (adele_ring k) (z:thsg_adele):thsg_adele^2^2 IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["nmat"; "dgm"] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG;
                 IN_GENERAL_LINEAR_GROUP_MAT2;
                 IN_GENERAL_LINEAR_GROUP_SCALAR; RING_0; RING_1;
                 RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO;
                 RING_UNIT_1] THEN
    UNDISCH_TAC `(kap:thsg_adele^2^2) IN adelic_maximal_compact k` THEN
    SIMP_TAC[adelic_maximal_compact; adelic_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `g:thsg_adele^2^2`)) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
         (ring_matrix_mul (adele_ring k) (nmat:thsg_adele^2^2)
            (ring_matrix_mul (adele_ring k) (dgm:thsg_adele^2^2)
               (kap:thsg_adele^2^2)))) (x1:thsg_adele^2^2) =
    ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
      (ring_matrix_mul (adele_ring k) nmat
         (ring_matrix_mul (adele_ring k) dgm
            (ring_matrix_mul (adele_ring k) kap x1)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(THSG_GL_RULE
     `group_mul G (group_mul G a (group_mul G b (group_mul G c d)))
                  (e:A^2^2) =
      group_mul G a (group_mul G b (group_mul G c (group_mul G d e)))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  THSG_CTX_TAC (MP_TAC o SPECL
   [`z:thsg_adele`;
    `ring_matrix_mul (adele_ring (k:A ring)) (nmat:thsg_adele^2^2)
       (ring_matrix_mul (adele_ring k) (dgm:thsg_adele^2^2)
          (ring_matrix_mul (adele_ring k) (kap:thsg_adele^2^2)
             (x1:thsg_adele^2^2)))`])
   THETA_LIFT_CENTRAL THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  THSG_CTX_TAC (MP_TAC o SPEC `z:thsg_adele`) THSG_CENTRAL_CHARACTER_NORM THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:thsg_adele`; `hb:thsg_adele`;
    `ring_matrix_mul (adele_ring (k:A ring)) (kap:thsg_adele^2^2)
                     (x1:thsg_adele^2^2)`] o
   check (fun th -> is_forall(concl th) &&
                    length(fst(strip_forall(concl th))) = 3)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `kap:thsg_adele^2^2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`]
    THSG_CARD_COMPLEX_EMBEDDINGS_QUADRATIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `&2 / &(2 * CARD(complex_embeddings (k:A ring))) =
    &1 / &(CARD(complex_embeddings k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    MATCH_MP_TAC(REAL_FIELD `~(x = &0) ==> &2 / (&2 * x) = &1 / x`) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                 COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  ABBREV_TAC
   `ee = exp(--c2 * yy rpow (&1 / &(CARD(complex_embeddings (k:A ring)))))`
  THEN
  SUBGOAL_THEN `&0 < ee` ASSUME_TAC THENL
   [EXPAND_TAC "ee" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `zn * sqrt yy <= sqrt dn` ASSUME_TAC THENL
   [SUBGOAL_THEN `zn * sqrt yy = sqrt(zn pow 2 * yy)` SUBST1_TAC THENL
     [REWRITE_TAC[SQRT_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC POW_2_SQRT THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `yy = sqrt yy * sqrt yy` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_2] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `ry = sqrt yy` THEN
  SUBGOAL_THEN `&0 <= ry` ASSUME_TAC THENL
   [EXPAND_TAC "ry" THEN MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o LAND_CONV) [th]) THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `zn * B * (ry * ry) * ee` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(zn * ry) * (B * ry * ee) <= sqrt dn * (B * ry * ee)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lift is bounded on a translate of a Siegel set.                       *)
(* ------------------------------------------------------------------------- *)

let THSG_THETA_LIFT_BOUNDED_SIEGEL_TRANSLATE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    c u d1 d2 x1.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        x1 IN group_carrier(general_linear_group(adele_ring k)) /\ &0 < c
        ==> ?Kb. !g. g IN centre_cut_siegel_set k c u d1 d2
                    ==> norm(theta_lift (k,m) chi s mu d (act,ev) v0
                              (ring_matrix_mul (adele_ring k) g x1)) <= Kb`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  THSG_CTX_TAC (MP_TAC o SPECL
   [`c:real`; `u:real`; `d1:real`; `d2:real`; `x1:thsg_adele^2^2`])
   THSG_THETA_LIFT_SIEGEL_MAJORANT THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_THEN `c2:real`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `ar = &1 / &(CARD(complex_embeddings (k:A ring)))` THEN
  SUBGOAL_THEN `&0 < ar` ASSUME_TAC THENL
   [EXPAND_TAC "ar" THEN MATCH_MP_TAC REAL_LT_DIV THEN
    REWRITE_TAC[REAL_LT_01; REAL_OF_NUM_LT] THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 0 < n`) THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                 COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  EXISTS_TAC `B * exp(--(&1 + log(&2 * ar * c2)) / (&2 * ar))` THEN
  X_GEN_TAC `g:thsg_adele^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:thsg_adele^2^2`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC THSG_SQRT_EXP_RPOW_BOUND THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[arch_height] THEN MATCH_MP_TAC PRODUCT_POS_LT THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  UNDISCH_TAC `(g:thsg_adele^2^2) IN centre_cut_siegel_set k c u d1 d2` THEN
  REWRITE_TAC[centre_cut_siegel_set; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `e:A->complex` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `((lambda i j. ((ring_matrix_map FST (g:thsg_adele^2^2):
                    ((A->complex)->complex)^2^2)$i$j) (e:A->complex))
     :complex^2^2) =
    (lambda i j. FST(g$i$j) e)`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT];
    ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* The statements: the lift with the level is bounded on a Siegel union,     *)
(* and square integrable there for a Haar measure of GL2 of the adeles.      *)
(* ========================================================================= *)

let THETA_LEVEL_LIFT_BOUNDED_SIEGEL = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    c u' d1 d2 t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        theta_unit_transversal (k,m) s0 R /\
        FINITE t /\
        t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
        &0 < c /\ &0 < d1
        ==> ?C. !g. g IN siegel_union k t c u' d1 d2
                    ==> norm(theta_level_lift (k,m) chi s mu d (act,ev) v0 R
                              g) <= C`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(R:thsg_adele->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `theta_unit_transversal (k:A ring,m:A ring) s0 R` THEN
    SIMP_TAC[theta_unit_transversal];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(ISPEC `adele_ring (k:A ring)` THLF_GL_FACTS) THEN
  MP_TAC(ISPECL
   [`(t:thsg_adele^2^2->bool) CROSS (R:thsg_adele->bool)`;
    `\g:thsg_adele^2^2. g IN centre_cut_siegel_set (k:A ring) c u' d1 d2`;
    `\(p:thsg_adele^2^2#thsg_adele) (g:thsg_adele^2^2).
        norm(theta_lift (k:A ring,m:A ring) chi s mu d
               ((act:thsg_adele^2^2#thsg_adele->X->X),
                (ev:X->thsg_adele->complex)) v0
               (ring_matrix_mul (adele_ring k) g
                  (ring_matrix_mul (adele_ring k) (FST p)
                     (ring_mat2 (SND p) (ring_0(adele_ring k))
                                (ring_0(adele_ring k))
                                (ring_1(adele_ring k))))))`]
    THSG_FINITE_UNIFORM_BOUND) THEN
  ASM_SIMP_TAC[FINITE_CROSS] THEN
  ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_CROSS; FST; SND; GSYM CONJ_ASSOC] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:thsg_adele^2^2`; `tt:thsg_adele`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`;
                   `R:thsg_adele->bool`; `tt:thsg_adele`]
      THLF_TRANSVERSAL_DIAG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    THSG_CTX_TAC MATCH_MP_TAC THSG_THETA_LIFT_BOUNDED_SIEGEL_TRANSLATE THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(x:thsg_adele^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `K0:real`) THEN
  EXISTS_TAC `&(CARD(R:thsg_adele->bool)) * K0` THEN
  X_GEN_TAC `g:thsg_adele^2^2` THEN
  REWRITE_TAC[siegel_union; IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:thsg_adele^2^2->bool`
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:thsg_adele^2^2` STRIP_ASSUME_TAC)
                    MP_TAC)) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:thsg_adele^2^2` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[theta_level_lift] THEN
  MP_TAC(ISPECL
   [`R:thsg_adele->bool`;
    `\tt:thsg_adele.
        theta_lift (k:A ring,m:A ring) chi s mu d
          ((act:thsg_adele^2^2#thsg_adele->X->X),
           (ev:X->thsg_adele->complex)) v0
          (ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k) (g0:thsg_adele^2^2)
                                             (x:thsg_adele^2^2))
             (ring_mat2 tt (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k))))`;
    `\tt:thsg_adele. K0:real`] VSUM_NORM_LE) THEN
  ASM_SIMP_TAC[SUM_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `tt:thsg_adele` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `s0:(A->bool)->bool`;
                 `R:thsg_adele->bool`; `tt:thsg_adele`]
    THLF_TRANSVERSAL_DIAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (g0:thsg_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(g0:thsg_adele^2^2) IN centre_cut_siegel_set k c u' d1 d2` THEN
    SIMP_TAC[centre_cut_siegel_set; adelic_level_zero; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (g0:thsg_adele^2^2) (x:thsg_adele^2^2))
      (ring_mat2 tt (ring_0(adele_ring k)) (ring_0(adele_ring k))
                 (ring_1(adele_ring k))) =
    ring_matrix_mul (adele_ring k) (g0:thsg_adele^2^2)
      (ring_matrix_mul (adele_ring k) x
         (ring_mat2 tt (ring_0(adele_ring k)) (ring_0(adele_ring k))
                    (ring_1(adele_ring k))))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:thsg_adele^2^2`; `tt:thsg_adele`; `g0:thsg_adele^2^2`]) THEN
  ASM_REWRITE_TAC[]);;

let THETA_LEVEL_LIFT_SQUARE_INTEGRABLE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    m0 c u' d1 d2 t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        theta_unit_transversal (k,m) s0 R /\
        haar_measure (general_linear_group (adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m0 /\
        FINITE t /\
        t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
        &0 < c /\ &0 < d1
        ==> (theta_level_lift (k,m) chi s mu d (act,ev) v0 R) IN
            measure_lp (restrict_measure m0 (siegel_union k t c u' d1 d2))
                       (&2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC
   `ff:thsg_adele^2^2->complex =
    theta_level_lift (k:A ring,m:A ring) chi s mu d
      ((act:thsg_adele^2^2#thsg_adele->X->X),(ev:X->thsg_adele->complex))
      v0 R` THEN
  ABBREV_TAC
   `uu:thsg_adele^2^2->bool = siegel_union (k:A ring) t c u' d1 d2` THEN
  SUBGOAL_THEN
   `(uu:thsg_adele^2^2->bool) IN
    measure_finite (m0:(thsg_adele^2^2)measure_space)`
  ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[siegel_union] THEN
    MATCH_MP_TAC MEASURE_FINITE_UNIONS_FINITE THEN
    ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:thsg_adele^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group (adele_ring (k:A ring)):(thsg_adele^2^2)group`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
       (thsg_adele^2^2)topology`;
      `m0:(thsg_adele^2^2)measure_space`; `x:thsg_adele^2^2`]
      HAAR_MODULUS_RIGHT_MUL) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `centre_cut_siegel_set (k:A ring) c u' d1 d2` o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m0:(thsg_adele^2^2)measure_space`; `c:real`; `u':real`;
      `d1:real`; `d2:real`] CENTRE_CUT_SIEGEL_SET_HAAR_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable (m0:(thsg_adele^2^2)measure_space)
                       (ff:thsg_adele^2^2->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC THAV_RADON_MEASURE_MEASURABLE_CONTINUOUS THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
      (thsg_adele^2^2)topology` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `haar_measure (general_linear_group (adele_ring (k:A ring)))
          (general_linear_topology (adele_ring k) (adele_topology k))
          (m0:(thsg_adele^2^2)measure_space)` THEN
      SIMP_TAC[haar_measure];
      EXPAND_TAC "ff" THEN
      THSG_CTX_TAC MATCH_MP_TAC THETA_LEVEL_LIFT_CONTINUOUS THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  THSG_CTX_TAC (MP_TAC o SPECL
   [`c:real`; `u':real`; `d1:real`; `d2:real`; `t:thsg_adele^2^2->bool`])
   THETA_LEVEL_LIFT_BOUNDED_SIEGEL THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `cb:real`) THEN
  REWRITE_TAC[measure_lp; IN_ELIM_THM; RPOW_POW] THEN
  ASM_SIMP_TAC[THSG_MEASURE_MEASURABLE_RESTRICT; MEASURE_FINITE_IMP_SETS] THEN
  MP_TAC(ISPECL
   [`m0:(thsg_adele^2^2)measure_space`; `uu:thsg_adele^2^2->bool`;
    `\x:thsg_adele^2^2. lift(norm((ff:thsg_adele^2^2->complex) x) pow 2)`;
    `abs cb pow 2`] THAV_MEASURE_INTEGRABLE_RESTRICT_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`m0:(thsg_adele^2^2)measure_space`; `ff:thsg_adele^2^2->complex`;
        `\z:complex. lift(norm z pow 2)`]
        MEASURE_MEASURABLE_COMPOSE_CONTINUOUS) THEN
      ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_LIFT_POW THEN
      MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_AT_ID];
      X_GEN_TAC `x:thsg_adele^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[NORM_LIFT; REAL_ABS_POW; REAL_ABS_NORM] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= c ==> x <= abs c`) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[measure_integrable; DIMINDEX_1; FORALL_1; GSYM drop;
                LIFT_DROP]]);;


remove_type_abbrev "thsg_adele";;
the_interface := thetasiegel_saved_interface;;
