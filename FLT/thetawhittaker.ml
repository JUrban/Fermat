(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the          *)
(* expansion of the theta lift of FLT/thetadatum.ml on the unipotent         *)
(* group, its Whittaker coefficients, the vanishing of its constant term and *)
(* its nonvanishing (first part).                                            *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k (the     *)
(* inclusion is I), s the conjugation of m over k, chi a Hecke character of  *)
(* m of finite order, mu a Haar measure of the ideles of m and d a           *)
(* fundamental domain of the principal ideles, (S,act,ev,eps,v0,N,s0) a      *)
(* theta kernel datum for (k,m) and chi, R a transversal of the unit ideles  *)
(* of k modulo norms (theta_unit_transversal). Notation of this header: A =  *)
(* adele_ring k, A_m = adele_ring m, G = GL2(A), Nm = idelic_norm (k,m) I,   *)
(* N = algebra_norm (k,m) I, psi = standard_adelic_character k, n(x) =       *)
(* [1 x; 0 1], dg(t) = [t 0; 0 1], H1 = the ideles u of m with Nm u = 1,     *)
(* AVG = theta_class_average m s mu d, FX = theta_lift (k,m) chi s mu d      *)
(* (act,ev) v0, FF = theta_level_lift (k,m) chi s mu d (act,ev) v0 R, and nu *)
(* = the measure n of the pins of FLT/cusprealization.ml: an additive        *)
(* Haar measure hm of A restricted to adelic_box k wb and scaled to mass 1   *)
(* (any hm, any integral basis wb).                                          *)
(*                                                                           *)
(* The statements:                                                           *)
(* THETA_LEVEL_LIFT_WHITTAKER_INTEGRABLE                                     *)
(*     x |-> FF(n(x) g) * psi(-(alpha x)) is integrable for nu (alpha in k,  *)
(*     g in G): clause (B2) of arith_bounded_genuine_cusp_realizable.        *)
(* THETA_LEVEL_LIFT_WHITTAKER_SUMMABLE                                       *)
(*     The finite sums over alpha in k of the norms of the Whittaker         *)
(*     coefficients of FF at (alpha,g) are bounded: clause (B3).             *)
(* THETA_LEVEL_LIFT_CONSTANT_TERM                                            *)
(*     If chi is not fixed by s, the constant term of FF along n(x) for nu   *)
(*     is 0 at every g in G.                                                 *)
(* THETA_LEVEL_LIFT_NONZERO                                                  *)
(*     FF is not 0 at some g in G.                                           *)
(*                                                                           *)
(* The expansion (steps a and b), for g in G with det g =                    *)
(* a * Nm h, a in k^x, h an idele of m, g' = dg(a)^-1 g, and with the        *)
(* coefficients                                                              *)
(*     A(xi) = sqrt |h| * AVG(u |-> chi(h u) * ev (act (g',h) v0) (xi u)),   *)
(*     xi in m:                                                              *)
(* THWH_THETA_LIFT_UNIPOTENT_EXPANSION, THWH_THETA_LIFT_EXPANSION_SUMMABLE   *)
(*     FX(n(x) g) = the sum over xi in m of A(xi) * psi((N(xi) / a) x) for   *)
(*     every adele x of k, and A is absolutely summable over m.              *)
(* THWH_THETA_LIFT_UNIPOTENT_FOURIER, THWH_THETA_LIFT_FOURIER_SUMMABLE       *)
(*     FX(n(x) g) = the sum over be in k of B(be) * psi(be x), B(be) = the   *)
(*     sum of the A(xi) with N(xi) = a * be, and B is absolutely summable    *)
(*     over k.                                                               *)
(* THWH_THETA_LIFT_PAIRS_UNIPOTENT, THWH_CLASS_AVERAGE_SHIFT_SUMMABLE        *)
(*     The same on the pairs: theta_lift_pairs at (n(b) g,h) is sqrt |h|     *)
(*     times the sum over x in m of psi(b * N(x)) * AVG(u |-> chi(h u) *     *)
(*     ev (act (g,h) v) (x u)), for every v in S and every pair (g,h).       *)
(* THWH_THETA_LIFT_UNIPOTENT_ZERO                                            *)
(*     FX(n(x) g) = 0 if det g is not of the form a * Nm h.                  *)
(* The Whittaker coefficients of FX (steps c and d):                         *)
(* THWH_THETA_LIFT_WHITTAKER_COEFFICIENT, _COEFFICIENT_AVERAGE               *)
(*     The coefficient at (alpha,g) is B(alpha); it is also sqrt |h| *       *)
(*     AVG(u |-> chi(h u) * the sum over the xi with N(xi) = a * alpha of    *)
(*     ev (act (g',h) v0) (xi u)).                                           *)
(* THWH_THETA_LIFT_WHITTAKER_ZERO, _INTEGRABLE, _SUMMABLE,                   *)
(* THWH_THETA_LIFT_CONSTANT_TERM, THWH_THETA_LIFT_UNIPOTENT_INTEGRABLE       *)
(*     The coefficients are 0 if det g is not a * Nm h; (B2) and (B3) for    *)
(*     FX; the integral of FX(n(x) g) for nu is 0 if chi is not fixed by s.  *)
(* The level lift (step e) and the nonvanishing (step f):                    *)
(* THWH_LEVEL_LIFT_UNIPOTENT, THWH_LEVEL_LIFT_WHITTAKER                      *)
(*     FF(n(x) g) and the Whittaker coefficients of FF at g are the sums     *)
(*     over t in R of those of FX at g dg(t).                                *)
(* THWH_THETA_LIFT_WHITTAKER_ONE_POS                                         *)
(*     The coefficient of FX at alpha = 1, g = 1 is real and positive.       *)
(* THWH_WHITTAKER_TRANSVERSAL_NORM, THWH_WHITTAKER_TRANSVERSAL_ZERO          *)
(*     For a unit idele t of k with infinite part 1 the coefficient of FX at *)
(*     alpha = 1, g = dg(t) is the one at g = 1 if t is the norm of a unit   *)
(*     idele of m with infinite part 1, and 0 if not.                        *)
(*                                                                           *)
(* Route. (a) THETA_LIFT_EQ_PAIRS and dg(a)^-1 n(x) g =                      *)
(* n(x / a) g' reduce FX(n(x) g) to theta_lift_pairs at (n(x / a) g',h);     *)
(* under the average the theta sum is the sum over xi in m of psi((x / a)    *)
(* N(xi)) * ev (act (g',h) v0) (xi u) (THSM_THETA_SUM_UNIPOTENT, THSM_DATUM_ *)
(* NORM_ONE_TRANSLATE, FLT/thetasum.ml). The average is exchanged with       *)
(* the sum by dominated convergence on the band of the average along a       *)
(* sequence of finite sets that exhausts m (THWH_MEASURE_INTEGRAL_USUM,      *)
(* THWH_CLASS_AVERAGE_USUM, THWH_CLASS_AVERAGE_SHIFT_USUM): the single terms *)
(* are continuous on H1 but not invariant under the elements of m of norm 1, *)
(* while the sum over m of their norms is a class function, hence bounded on *)
(* H1 (THWH_SHIFT_NORM_SUM_BOUND, by THAV_CLASS_FUNCTION_BOUNDED of          *)
(* FLT/thetaaverage.ml and the continuity theorems of thetasum.ml). (b)      *)
(* FAMILY_SUM_PARTITION for xi |-> N(xi) / a. (c) On the box, the integral   *)
(* of psi(be x) for nu is 1 for be = 0 and 0 for be in k^x                   *)
(* (THWH_ADELIC_BOX_CHARACTER_INTEGRAL, from ADELIC_BOX_FUNDAMENTAL_DOMAIN   *)
(* and IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0), so the       *)
(* coefficients of an absolutely convergent expansion are its integrals      *)
(* against the conjugate characters (THWH_ADELIC_BOX_FOURIER_COEFFICIENT).   *)
(* (d) (B2) comes from the continuity of the lift (THETA_LIFT_CONTINUOUS,    *)
(* THETA_LEVEL_LIFT_CONTINUOUS) and the compact set around the box           *)
(* (THWH_WHITTAKER_INTEGRABLE_CONTINUOUS). The constant term is B(0) = A(0)  *)
(* (only xi = 0 has norm 0) = a factor times AVG(chi) = 0                    *)
(* (THETA_CLASS_AVERAGE_CHARACTER). (f) At alpha = 1, g = 1 the second form  *)
(* of the coefficient is the average of u |-> the sum over the c in m of     *)
(* norm 1 of chi(c u) * ev v0 (c u), a class function that is not negative   *)
(* on H1 and positive at 1 by K12 (THETA_CLASS_AVERAGE_POS). The idele 1 is  *)
(* t1 * Nm e1 with t1 in R and e1 a unit idele; so t1 is the norm of an      *)
(* idele, hence of a unit idele (IDELIC_NORM_UNIT_IDELES), dg(t1) is in the  *)
(* level group and FX(g dg(t1)) = FX(g) (THETA_LIFT_LEVEL_NORM_INVARIANT).   *)
(* If t in R is not such a norm and t = a * Nm h, no xi has N(xi) = a (else  *)
(* t = Nm(xi h)), so the coefficient at dg(t) is an empty sum. The real part *)
(* of the coefficient of FF at (1,1) is therefore positive, while it would   *)
(* be 0 if FF vanished on G. No class field theory is used.                  *)
(*                                                                           *)
(* The proofs use theorems of FLT/quadideles.ml, thetaaverage.ml,            *)
(* thetasum.ml and thetalift.ml.                                             *)
(*                                                                           *)
(* The first section has the general lemmas (unordered sums, term by term    *)
(* integration, the measure of the box, expansions in the characters of the  *)
(* adeles modulo the field); they do not mention the theta notions.          *)
(*                                                                           *)
(* Loading: the needs line below (thetalift.ml, which loads the other three  *)
(* files); the text of this file loads with type_invention_error on. Six     *)
(* lemmas of FLT/spectralcuspintegral.ml are repeated here (THWH_            *)
(* copies in the first section) so that its chain is not needed. The file    *)
(* sets its numeral priorities and restores the interface at its end;        *)
(* thwh_adele is a type abbreviation (the adeles of a field on the type A)   *)
(* for this file only.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library                   *)
(* files below do not load with it. The value on entry is put back.          *)
(* thetalift.ml brings thetasum.ml (first in its chain), thetaaverage.ml and *)
(* quadideles.ml.                                                            *)
(* ------------------------------------------------------------------------- *)

let thetawhittaker_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetalift.ml";;
type_invention_error := thetawhittaker_saved_tie;;

let thetawhittaker_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The type of an adele of a field on the type A (an abbreviation for this   *)
(* file only: it is removed at the end).                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("thwh_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ------------------------------------------------------------------------- *)
(* The standard arguments of the theorems on the lift, for instantiations:   *)
(* k m chi s mu d S act ev eps v0 N s0, the same without s mu d, and those   *)
(* of the measure of the box.                                                *)
(* ------------------------------------------------------------------------- *)

let thwh_std =
 [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
  `mu:thwh_adele measure_space`; `d:thwh_adele->bool`; `S:X->bool`;
  `act:thwh_adele^2^2#thwh_adele->X->X`; `ev:X->thwh_adele->complex`;
  `eps:thwh_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`];;

let thwh_dat =
 [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
  `act:thwh_adele^2^2#thwh_adele->X->X`; `ev:X->thwh_adele->complex`;
  `eps:thwh_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`];;

let thwh_box =
 [`hm:thwh_adele measure_space`; `wb:num->A`;
  `n:thwh_adele measure_space`];;

let thwh_kbox = `k:A ring` :: thwh_box;;

(* ------------------------------------------------------------------------- *)
(* The hypothesis "n = measure_scale ..." on the measure of the box is       *)
(* turned round, so that rewriting with the assumptions keeps n.             *)
(* ------------------------------------------------------------------------- *)

let THWH_BOX_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if is_var l && fst(dest_var l) = "n" then ASSUME_TAC(SYM th)
    else failwith "THWH_BOX_TAC");;

(* ------------------------------------------------------------------------- *)
(* Witnesses for the existential quantifiers that MATCH_MP_TAC leaves, in    *)
(* whatever order they come (the terms must have different types).           *)
(* ------------------------------------------------------------------------- *)

let THWH_EXISTS_TAC (tms:term list) : tactic =
  REPEAT(FIRST(map EXISTS_TAC tms));;

(* ------------------------------------------------------------------------- *)
(* Goals "x IN s" (or conjunctions of such) from the assumptions of the      *)
(* forms "x IN t" and "t SUBSET s" alone, after rewriting these with the     *)
(* assumptions "measure_carrier n = t".                                      *)
(* ------------------------------------------------------------------------- *)

let THWH_IN_TAC : tactic =
  fun (asl,w) ->
    let is2 c tm =
      match tm with
        Comb(Comb(Const(c',_),_),_) -> c' = c
      | _ -> false in
    let ths = map snd asl in
    let eqs = filter (fun th ->
      match concl th with
        Comb(Comb(Const("=",_),Comb(Const("measure_carrier",_),_)),_) -> true
      | _ -> false) ths in
    let ins = filter (fun th ->
      is2 "IN" (concl th) || is2 "SUBSET" (concl th)) ths in
    MESON_TAC(SUBSET :: map (REWRITE_RULE eqs) ins) (asl,w);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Integrals for a scaled measure.                                           *)
(* ------------------------------------------------------------------------- *)

let THWH_MEASURE_SCALE_INTEGRAL = prove
 (`!(m:A measure_space) c (f:A->real^N).
        &0 < c
        ==> (measure_integrable (measure_scale c m) f <=>
             measure_integrable m f) /\
            measure_integral (measure_scale c m) f =
            c % measure_integral m f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_measurable (measure_scale c m) (f:A->real^N) <=>
    measure_measurable m f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_measurable; MEASURE_SCALE_COMPONENTS]; ALL_TAC] THEN
  ASM_CASES_TAC `measure_measurable m (f:A->real^N)` THENL
   [MATCH_MP_TAC APSB_AFP_VSCALE THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS];
    SUBGOAL_THEN
     `~measure_integrable m (f:A->real^N) /\
      ~measure_integrable (measure_scale c m) f`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[APSB_INTEGRABLE_IMP_MEASURABLE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[measure_integral; VECTOR_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* An unordered sum over a countable set is the limit of the sums over an    *)
(* ascending sequence of finite subsets that exhausts it (such sequences     *)
(* exist: Library/card.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let THWH_USUMS_EXHAUSTION = prove
 (`!(s:A->bool) (f:A->real^N) l t.
        (f family_sums l) s /\
        (!n. FINITE(t n) /\ t n SUBSET s) /\
        (!u. FINITE u /\ u SUBSET s
             ==> ?N. !n:num. N <= n ==> u SUBSET t n)
        ==> ((\n. vsum (t n) f) --> l) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[family_sums; LIM_SEQUENTIALLY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sums")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "exh"))) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "sums" (MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "exh" (MP_TAC o SPEC `t0:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unordered sums: the sums over the fibres of a map have norms with sum at  *)
(* most a bound of the finite partial sums of the norms; a sum of real       *)
(* numbers that are not negative is real and at least each term.             *)
(* ------------------------------------------------------------------------- *)

let THWH_USUM_FIBRES_NORM_LE = prove
 (`!(p:A->B) s (f:A->complex) b J.
        (!t. FINITE t /\ t SUBSET s ==> sum t (\x. norm(f x)) <= b) /\
        FINITE J
        ==> sum J (\i. norm(family_sum {x | x IN s /\ p x = i} f)) <= b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `family_summable s (f:A->complex)` ASSUME_TAC THENL
   [REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(GEN `i:B`
   (SPEC `family_sum {x | x IN s /\ (p:A->B) x = i} (f:A->complex)`
      COMPLEX_PHASE_EXISTS)) THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `f' = \x. (w:B->complex)((p:A->B) x) * (f:A->complex) x` THEN
  SUBGOAL_THEN
   `!t. FINITE t /\ t SUBSET s ==> sum t (\x. norm((f':A->complex) x)) <= b`
  ASSUME_TAC THENL
   [EXPAND_TAC "f'" THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `family_summable s (f':A->complex)` ASSUME_TAC THENL
   [REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:A->B`; `s:A->bool`; `f':A->complex`; `J:B->bool`]
    FAMILY_SUMS_FIBRES_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. family_sum {x | x IN s /\ (p:A->B) x = i} (f':A->complex) =
        Cx(norm(family_sum {x | x IN s /\ p x = i} (f:A->complex)))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `i:B` THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    MP_TAC(ISPECL
     [`{x | x IN s /\ (p:A->B) x = i}`; `f:A->complex`; `f':A->complex`;
      `(w:B->complex) i`] USUM_COMPLEX_LMUL_EQ_ON) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      EXPAND_TAC "f'" THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CX] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC(REAL_ARITH `n <= b ==> n = abs x ==> x <= b`) THEN
  MATCH_MP_TAC USUM_NORM_LE THEN CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]);;

let THWH_USUM_REAL_NONNEG = prove
 (`!(s:A->bool) (f:A->complex).
        family_summable s f /\ (!x. x IN s ==> real(f x) /\ &0 <= Re(f x))
        ==> real(family_sum s f) /\ &0 <= Re(family_sum s f) /\
            !a. a IN s ==> Re(f a) <= Re(family_sum s f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP USUMS_USUM) THEN
  SPEC_TAC(`family_sum s (f:A->complex)`,`l:complex`) THEN GEN_TAC THEN
  REWRITE_TAC[family_sums] THEN DISCH_THEN(LABEL_TAC "sums") THEN
  SUBGOAL_THEN
   `!u. FINITE u /\ u SUBSET s
        ==> Im(vsum u (f:A->complex)) = &0 /\ &0 <= Re(vsum u f) /\
            !a. a IN u ==> Re(f a) <= Re(vsum u f)`
  (LABEL_TAC "part") THENL
   [X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IM_VSUM; RE_VSUM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ_0 THEN ASM_MESON_TAC[real; SUBSET];
      MATCH_MP_TAC SUM_POS_LE THEN ASM_MESON_TAC[SUBSET];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`{a:A}`; `u:A->bool`; `\x. Re((f:A->complex) x)`]
        SUM_SUBSET_SIMPLE) THEN
      ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; IN_DIFF] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c t1. FINITE t1 /\ t1 SUBSET s /\
           (!u. FINITE u /\ t1 SUBSET u /\ u SUBSET s
                ==> c <= Re(vsum u (f:A->complex)))
           ==> c <= Re l`
  (LABEL_TAC "lim") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    REMOVE_THEN "sums" (MP_TAC o SPEC `c - Re l`) THEN
    ASM_REWRITE_TAC[REAL_SUB_LT] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t0 UNION t1:A->bool`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t0 UNION t1:A->bool`) THEN
    ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION] THEN
    REWRITE_TAC[dist] THEN
    MP_TAC(SPEC `vsum (t0 UNION t1) (f:A->complex) - l`
      COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[real] THEN
    MATCH_MP_TAC(REAL_ARITH `~(&0 < abs x) ==> x = &0`) THEN DISCH_TAC THEN
    REMOVE_THEN "sums" (MP_TAC o SPEC `abs(Im l)`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t0:A->bool`) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REMOVE_THEN "part" (MP_TAC o SPEC `t0:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[dist] THEN
    MP_TAC(SPEC `vsum t0 (f:A->complex) - l` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[IM_SUB] THEN REAL_ARITH_TAC;
    REMOVE_THEN "lim" (MP_TAC o SPECL [`&0`; `{}:A->bool`]) THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REMOVE_THEN "lim" (MP_TAC o SPECL [`Re((f:A->complex) a)`; `{a:A}`]) THEN
    ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Five ring identities.                                                     *)
(* ------------------------------------------------------------------------- *)

let THWH_RING_ALG_1 = prove
 (`!(r:B ring) x c u.
        x IN ring_carrier r /\ c IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_mul r x (ring_mul r c u) = ring_mul r (ring_mul r c x) u`,
  RING_TAC);;

let THWH_RING_ALG_2 = prove
 (`!(r:B ring) b a x.
        b IN ring_carrier r /\ a IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r (ring_sub r b a) x =
            ring_add r (ring_neg r (ring_mul r a x)) (ring_mul r b x)`,
  RING_TAC);;

let THWH_RING_ALG_3 = prove
 (`!(r:B ring) i x y.
        i IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_mul r i x) y = ring_mul r (ring_mul r y i) x`,
  RING_TAC);;

let THWH_RING_ALG_4 = prove
 (`!(r:B ring) a i y.
        a IN ring_carrier r /\ i IN ring_carrier r /\ y IN ring_carrier r /\
        ring_mul r a i = ring_1 r
        ==> ring_mul r a (ring_mul r y i) = y`,
  RING_TAC);;

let THWH_RING_ALG_5 = prove
 (`!(r:B ring) a i b.
        a IN ring_carrier r /\ i IN ring_carrier r /\ b IN ring_carrier r /\
        ring_mul r a i = ring_1 r
        ==> ring_mul r (ring_mul r a b) i = b`,
  RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Term by term integration of a series of complex functions on a finite     *)
(* measure space, when the finite partial sums of the norms have a common    *)
(* bound: the integrals are absolutely summable, and the integral of the     *)
(* sum is the sum of the integrals (dominated convergence along a sequence   *)
(* of finite sets that exhausts the index set).                              *)
(* ------------------------------------------------------------------------- *)

let THWH_MEASURE_INTEGRAL_NORM_SUM_LE = prove
 (`!(mu:X measure_space) (t:A->bool) (fam:A->X->complex) b.
        measure_carrier mu IN measure_finite mu /\ FINITE t /\
        (!a. a IN t ==> measure_integrable mu (fam a)) /\
        (!x. x IN measure_carrier mu ==> sum t (\a. norm(fam a x)) <= b)
        ==> sum t (\a. norm(measure_integral mu (fam a))) <=
            b * measure_value mu (measure_carrier mu)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `a:A`
   (SPEC `measure_integral mu ((fam:A->X->complex) a)`
      COMPLEX_PHASE_EXISTS)) THEN
  REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a. a IN t
        ==> measure_integrable mu (\x:X. (w:A->complex) a * fam a x) /\
            measure_integral mu (\x. w a * fam a x) =
            Cx(norm(measure_integral mu ((fam:A->X->complex) a)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM th]) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mu:X measure_space`; `\(a:A) (x:X). (w:A->complex) a * fam a x`;
    `t:A->bool`] MEASURE_INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`mu:X measure_space`;
    `\x:X. vsum t (\a:A. (w:A->complex) a * fam a x)`; `b:real`]
   THAV_MEASURE_INTEGRAL_NORM_BOUND_SHARP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum t (\a:A. norm((fam:A->X->complex) a x))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID; REAL_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_CX; COMPLEX_NORM_CX] THEN REAL_ARITH_TAC);;

let THWH_MEASURE_INTEGRAL_USUM = prove
 (`!(mu:X measure_space) (s:A->bool) (fam:A->X->complex) b.
        COUNTABLE s /\ measure_carrier mu IN measure_finite mu /\
        (!a. a IN s ==> measure_integrable mu (fam a)) /\
        measure_integrable mu (\x. family_sum s (\a. fam a x)) /\
        (!x t. x IN measure_carrier mu /\ FINITE t /\ t SUBSET s
               ==> sum t (\a. norm(fam a x)) <= b)
        ==> family_summable s (\a. measure_integral mu (fam a)) /\
            measure_integral mu (\x. family_sum s (\a. fam a x)) =
            family_sum s (\a. measure_integral mu (fam a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
    EXISTS_TAC
     `b * measure_value (mu:X measure_space) (measure_carrier mu)` THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC THWH_MEASURE_INTEGRAL_NORM_SUM_LE THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[SUBSET];
    DISCH_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t:num->A->bool` STRIP_ASSUME_TAC o
    MATCH_MP COUNTABLE_EXHAUSTION) THEN
  SUBGOAL_THEN
   `!n. measure_integrable mu
          (\x:X. vsum ((t:num->A->bool) n) (\a. (fam:A->X->complex) a x)) /\
        measure_integral mu (\x. vsum (t n) (\a. fam a x)) =
        vsum (t n) (\a. measure_integral mu (fam a))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`mu:X measure_space`; `fam:A->X->complex`; `(t:num->A->bool) n`]
     MEASURE_INTEGRAL_VSUM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET]; SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. measure_integral mu
         (\x:X. vsum ((t:num->A->bool) n) (\a. (fam:A->X->complex) a x))` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`mu:X measure_space`;
      `\n (x:X). vsum ((t:num->A->bool) n) (\a. (fam:A->X->complex) a x)`;
      `\x:X. family_sum s (\a:A. (fam:A->X->complex) a x)`;
      `\x:X. (b:real)`] MEASURE_DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_CONST] THEN CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum ((t:num->A->bool) n) (\a. norm((fam:A->X->complex) a x))` THEN
      ASM_SIMP_TAC[VSUM_NORM];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC THWH_USUMS_EXHAUSTION THEN EXISTS_TAC `s:A->bool` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC USUMS_USUM THEN
      REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN EXISTS_TAC `b:real` THEN
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC THWH_USUMS_EXHAUSTION THEN EXISTS_TAC `s:A->bool` THEN
    ASM_SIMP_TAC[USUMS_USUM]]);;

(* ------------------------------------------------------------------------- *)
(* Copies of six lemmas of FLT/spectralcuspintegral.ml on n(x) =             *)
(* [1 x; 0 1], on GL2 of the adeles as a topological group and on the adelic *)
(* box (that file is not loaded here: its chain of 55 further files is not   *)
(* needed otherwise, and it does not load before the one of thetasum.ml).    *)
(* The first has a new proof, by TOPOLOGICAL_GROUP_GENERAL_LINEAR.           *)
(* ------------------------------------------------------------------------- *)

let THWH_TOPOLOGICAL_GROUP_GL2_ADELE_RING = prove
 (`!k:A ring. number_field k
       ==> topological_group
            (general_linear_group (adele_ring k):((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
            (general_linear_topology (adele_ring k) (adele_topology k))`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  SIMP_TAC[topological_ring]);;

let THWH_RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP = prove
 (`!(r:A ring) x.
        x IN ring_carrier r
        ==> ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r) IN
            group_carrier(general_linear_group r)`,
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1]);;

let THWH_CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2 = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (adele_topology k,
              general_linear_topology (adele_ring k) (adele_topology k))
             (\x. ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                            (ring_1(adele_ring k)))`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               TOPSPACE_ADELE_TOPOLOGY;
                   THWH_RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\x. (ring_mat2 (ring_1(adele_ring k))
                      (ring_neg (adele_ring k) x) (ring_0(adele_ring k))
                      (ring_1(adele_ring (k:A ring))))$i$j` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; RING_MATRIX_INV_MAT2_DET_1;
                   RING_0; RING_1; RING_MUL_LID; RING_MUL_RZERO;
                   RING_SUB_RZERO; RING_NEG_0];
      ALL_TAC]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN
  (SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
    [ASM_ARITH_TAC; ALL_TAC]) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
               TOPSPACE_ADELE_TOPOLOGY; RING_0; RING_1;
               CONTINUOUS_MAP_RING_NEG; TOPOLOGICAL_RING_ADELE_RING]);;

let THWH_INFINITE_ADELE_BOX_NORM_BOUND = prove
   (`!(k:A ring) (w:num->A) (z:(A->complex)->complex) (g:A->complex).
       z IN infinite_adele_box k w /\ g IN complex_embeddings k
       ==> norm(z g) <=
           sum {i | i < extension_degree (subfield_generated k {},k)
               I}
               (\i. norm(g(w i)))`,
    REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_NORM_MUL;
                COMPLEX_NORM_CX] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC);;

let THWH_ADELIC_BOX_COMPACT_SUBSET = prove
   (`!(k:A ring) (w:num->A).
       number_field k
       ==> ?K. compact_in (adele_topology k) K /\ adelic_box k w SUBSET K`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `R = sum (complex_embeddings (k:A ring))
       (\g. sum {i | i < extension_degree (subfield_generated k {},k)
           I}
                (\i. norm((g:A->complex)((w:num->A) i))))` THEN
    EXISTS_TAC
     `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\
           !g. g IN complex_embeddings k ==> norm(z g) <= (R:real)} CROSS
      integral_finite_adeles(ring_of_integers (k:A ring))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
      REPEAT DISJ2_TAC THEN REWRITE_TAC[COMPACT_IN_INFINITE_ADELE_BOX] THEN
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                   RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
      ALL_TAC] THEN
    REWRITE_TAC[adelic_box; SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                FST; SND] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [infinite_adele_box])
         THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      EXPAND_TAC "R" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum {i | i < extension_degree (subfield_generated (k:A ring)
                                         {},k) I}
            (\i. norm((g:A->complex)((w:num->A) i)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC THWH_INFINITE_ADELE_BOX_NORM_BOUND THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
          `\g:A->complex.
             sum {i | i < extension_degree (subfield_generated (k:A ring)
                                              {},k) I}
                 (\i. norm(g((w:num->A) i)))`] SUM_SUBSET_SIMPLE) THEN
        ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                     EMPTY_SUBSET;
                     SUM_POS_LE; FINITE_NUMSEG_LT; NORM_POS_LE]]]);;

let THWH_ADELIC_BOX_HAAR_MEASURE_POS = prove
   (`!(k:A ring) (w:num->A)
      (m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                  (extension_degree (subfield_generated k {},k) I) w
                      /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
       ==> &0 < measure_value m (adelic_box k w)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!m':(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space.
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m'
        ==> adelic_box (k:A ring) w IN measure_sets m'`
    ASSUME_TAC THENL
     [REWRITE_TAC[haar_measure; radon_measure] THEN
      ASM_SMT_TAC[BOREL_IN_ADELIC_BOX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`]
      ADELIC_BOX_HAAR_MEASURE_NORMALIZED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `m0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`;
     `m0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space`;
     `m:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) measure_space`]
      ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `adelic_box (k:A ring) w`) THEN
    ASM_SIMP_TAC[REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Matrices: products in GL2 of a ring, n(x) = [1 x; 0 1] and dg(a) =        *)
(* [a 0; 0 1] (that dg(a) is in GL2 for a unit a is                          *)
(* IN_GENERAL_LINEAR_GROUP_MAT2_DIAG of FLT/thetalift.ml, the needs          *)
(* line of this file).                                                       *)
(* ------------------------------------------------------------------------- *)

let THWH_GL2_FACTS = prove
 (`!(r:B ring) (g:B^2^2) g'.
        g IN group_carrier(general_linear_group r) /\
        g' IN group_carrier(general_linear_group r)
        ==> ring_matrix r g /\ ring_unit r (ring_matrix_det r g) /\
            ring_matrix_mul r g g' IN
            group_carrier(general_linear_group r) /\
            ring_matrix_det r (ring_matrix_mul r g g') =
            ring_mul r (ring_matrix_det r g) (ring_matrix_det r g')`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_DET_MUL; RING_UNIT_MUL]);;

let THWH_UNIPOTENT_FACTS = prove
 (`!(r:B ring) x (g:B^2^2).
        x IN ring_carrier r /\ g IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r
              (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r)) g IN
            group_carrier(general_linear_group r) /\
            ring_matrix_det r
              (ring_matrix_mul r
                 (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r)) g) =
            ring_matrix_det r g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `x:B`]
    THWH_RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:B ring`; `ring_mat2 (ring_1 r) (x:B) (ring_0 r) (ring_1 r)`;
    `g:B^2^2`] THWH_GL2_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_LID;
               RING_MUL_RZERO; RING_SUB_RZERO; RING_MATRIX_DET]);;

let THWH_DIAG_UNIPOTENT_MUL = prove
 (`!(r:B ring) i x (g:B^2^2).
        i IN ring_carrier r /\ x IN ring_carrier r /\ ring_matrix r g
        ==> ring_matrix_mul r
              (ring_mat2 i (ring_0 r) (ring_0 r) (ring_1 r))
              (ring_matrix_mul r
                 (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r)) g) =
            ring_matrix_mul r
              (ring_mat2 (ring_1 r) (ring_mul r i x) (ring_0 r) (ring_1 r))
              (ring_matrix_mul r
                 (ring_mat2 i (ring_0 r) (ring_0 r) (ring_1 r)) g)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MAT2; RING_0; RING_1;
               RING_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MAT2_DIAG_UNIPOTENT_COMMUTE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The normalized measure of the adelic box (the measure n of the pins of    *)
(* FLT/cusprealization.ml): its carrier and total mass, integrals for        *)
(* it, the integrability of continuous functions.                            *)
(* ------------------------------------------------------------------------- *)

let THWH_ADELIC_BOX_MEASURE = prove
 (`!(k:A ring) hm wb n.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb))
        ==> adelic_box k wb IN measure_finite hm /\
            &0 < measure_value hm (adelic_box k wb) /\
            adelic_box k wb SUBSET ring_carrier(adele_ring k) /\
            measure_carrier n = adelic_box k wb /\
            measure_carrier n IN measure_finite n /\
            measure_value n (measure_carrier n) = &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`]
    THWH_ADELIC_BOX_COMPACT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:thwh_adele->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`; `hm:thwh_adele measure_space`]
    THWH_ADELIC_BOX_HAAR_MEASURE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `adelic_box (k:A ring) wb IN measure_sets hm` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC BOREL_IN_ADELIC_BOX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `adelic_box (k:A ring) wb IN measure_finite hm` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC `K:thwh_adele->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(measure_value hm (adelic_box (k:A ring) wb))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    SIMP_TAC[adelic_box; SUBSET; IN_ELIM_THM];
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; RESTRICT_MEASURE];
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; RESTRICT_MEASURE; IN_ELIM_THM;
                 SUBSET_REFL];
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; RESTRICT_MEASURE; SUBSET_REFL;
                 REAL_MUL_LINV; REAL_LT_IMP_NZ]]);;

let THWH_ADELIC_BOX_MEASURE_INTEGRAL = prove
 (`!(k:A ring) hm wb n (f:thwh_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb))
        ==> (measure_integrable n f <=>
             measure_integrable (restrict_measure hm (adelic_box k wb)) f) /\
            measure_integral n f =
            Cx(inv(measure_value hm (adelic_box k wb))) *
            measure_integral (restrict_measure hm (adelic_box k wb)) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`; `hm:thwh_adele measure_space`]
    THWH_ADELIC_BOX_HAAR_MEASURE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[THWH_MEASURE_SCALE_INTEGRAL; REAL_LT_INV_EQ; COMPLEX_CMUL]);;

let THWH_ADELIC_BOX_INTEGRABLE_CONTINUOUS = prove
 (`!(k:A ring) hm wb n (f:thwh_adele->complex).
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        continuous_map (adele_topology k,euclidean) f
        ==> measure_integrable n f`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`;
                 `n:thwh_adele measure_space`] THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`;
                 `n:thwh_adele measure_space`; `f:thwh_adele->complex`]
    THWH_ADELIC_BOX_MEASURE_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `wb:num->A`] THWH_ADELIC_BOX_COMPACT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:thwh_adele->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `compact_in euclidean (IMAGE (f:thwh_adele->complex) K)`
  MP_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC THAV_MEASURE_INTEGRABLE_RESTRICT_BOUNDED THEN
  EXISTS_TAC `b:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC THAV_RADON_MEASURE_MEASURABLE_CONTINUOUS THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    ASM_SMT_TAC[haar_measure];
    ASM_SMT_TAC[SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* Characters of the adeles modulo the field: x |-> psi(a x), a in k, psi    *)
(* the standard character. Continuity; orthogonality on the box.             *)
(* ------------------------------------------------------------------------- *)

let THWH_STANDARD_CHARACTER_MUL = prove
 (`!(k:A ring) a.
        number_field k /\ a IN ring_carrier k
        ==> adelic_additive_character k
             (\x. standard_adelic_character k
                    (ring_mul (adele_ring k) (adele_map k a) x)) /\
            (!x. x IN ring_carrier(adele_ring k)
                 ==> norm(standard_adelic_character k
                           (ring_mul (adele_ring k) (adele_map k a) x)) =
                     &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_FIELD_MUL THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]]);;

let THWH_ADELIC_BOX_CHARACTER_INTEGRAL = prove
 (`!(k:A ring) hm wb n be.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        be IN ring_carrier k
        ==> measure_integral n
              (\x. standard_adelic_character k
                     (ring_mul (adele_ring k) (adele_map k be) x)) =
            if be = ring_0 k then Cx(&1) else Cx(&0)`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`;
                 `n:thwh_adele measure_space`] THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "psi")
   (X_CHOOSE_THEN `x0:thwh_adele` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL
     [`n:thwh_adele measure_space`;
      `\x. standard_adelic_character (k:A ring)
             (ring_mul (adele_ring k) (adele_map k be) x)`;
      `\x:thwh_adele. Cx(&1)`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:thwh_adele) IN ring_carrier(adele_ring (k:A ring))`
      ASSUME_TAC THENL [THWH_IN_TAC; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 th; RING_MUL_LZERO]) THEN
      USE_THEN "psi" (MP_TAC o GEN_REWRITE_RULE I
        [adelic_additive_character]) THEN
      SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`n:thwh_adele measure_space`; `Cx(&1)`]
      MEASURE_INTEGRAL_CONST) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`;
    `n:thwh_adele measure_space`;
    `\x. standard_adelic_character (k:A ring)
           (ring_mul (adele_ring k) (adele_map k be) x)`]
   THWH_ADELIC_BOX_MEASURE_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC(COMPLEX_RING `z = Cx(&0) ==> c * z = Cx(&0)`) THEN
  MP_TAC(ISPECL
   [`ring_additive_group(adele_ring (k:A ring))`;
    `hm:thwh_adele measure_space`;
    `IMAGE (adele_map (k:A ring)) (ring_carrier k)`;
    `adelic_box (k:A ring) wb`;
    `\x. standard_adelic_character (k:A ring)
           (ring_mul (adele_ring k) (adele_map k be) x)`;
    `\x:thwh_adele. Cx(&1)`;
    `ring_mul (adele_ring (k:A ring)) (adele_map k (ring_inv k be))
              (x0:thwh_adele)`]
   IDELE_CLASS_CHARACTER_INTEGRAL_FUNDAMENTAL_DOMAIN_EQ_0) THEN
  REWRITE_TAC[COMPLEX_MUL_RID; ABELIAN_RING_ADDITIVE_GROUP;
              RING_ADDITIVE_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `be:A`] THWH_STANDARD_CHARACTER_MUL) THEN
  ASM_REWRITE_TAC[adelic_additive_character] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[COUNTABLE_IMAGE; NUMBER_FIELD_CARRIER_COUNTABLE;
               FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; FORALL_IN_IMAGE;
                IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]);
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 k:A` THEN
      REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_neg k a:A` THEN ASM_SIMP_TAC[RING_NEG] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_NEG];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_add k a b:A` THEN
      ASM_SIMP_TAC[RING_ADD] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_ADD]];
    MATCH_MP_TAC ADELIC_BOX_FUNDAMENTAL_DOMAIN THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY];
    ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER; RING_INV];
    SUBGOAL_THEN
     `ring_mul (adele_ring (k:A ring)) (adele_map k be)
        (ring_mul (adele_ring k) (adele_map k (ring_inv k be))
                  (x0:thwh_adele)) = x0`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[RING_MUL_ASSOC; APSB_ADELE_MAP_CARRIER; RING_INV;
                   GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   FIELD_MUL_RINV; RING_MUL_LID;
                   MATCH_MP RING_HOMOMORPHISM_1 th])]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of an absolutely convergent expansion in the characters  *)
(* x |-> psi(be x), be in k, on the box are given by the integrals against   *)
(* the conjugate characters.                                                 *)
(* ------------------------------------------------------------------------- *)

let THWH_ADELIC_BOX_FOURIER_COEFFICIENT = prove
 (`!(k:A ring) hm wb n (f:thwh_adele->complex) c alpha.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        family_summable (ring_carrier k) c /\
        (!x. x IN adelic_box k wb
             ==> f x =
                 family_sum (ring_carrier k)
                  (\be. c be *
                        standard_adelic_character k
                          (ring_mul (adele_ring k) (adele_map k be) x))) /\
        alpha IN ring_carrier k /\
        measure_integrable n
          (\x. f x *
               standard_adelic_character k
                 (ring_neg (adele_ring k)
                    (ring_mul (adele_ring k) (adele_map k alpha) x)))
        ==> measure_integral n
              (\x. f x *
                   standard_adelic_character k
                     (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) (adele_map k alpha) x))) =
            c alpha`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`;
                 `n:thwh_adele measure_space`] THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [adelic_additive_character] o
    CONJUNCT1) THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  ABBREV_TAC
   `fam = \be x. (c:A->complex) be *
               standard_adelic_character (k:A ring)
                 (ring_mul (adele_ring k)
                    (adele_map k (ring_sub k be alpha)) (x:thwh_adele))` THEN
  SUBGOAL_THEN
   `!x. x IN adelic_box (k:A ring) wb
        ==> (f:thwh_adele->complex) x *
            standard_adelic_character k
              (ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) (adele_map k alpha) x)) =
            family_sum (ring_carrier k)
                (\be. (fam:A->thwh_adele->complex) be x)`
  (LABEL_TAC "eq") THENL
   [X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:thwh_adele) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [THWH_IN_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN
    MP_TAC(ISPECL
     [`ring_carrier (k:A ring)`;
      `\be. (c:A->complex) be *
            standard_adelic_character (k:A ring)
              (ring_mul (adele_ring k) (adele_map k be) (x:thwh_adele))`;
      `\be. (fam:A->thwh_adele->complex) be x`;
      `standard_adelic_character (k:A ring)
        (ring_neg (adele_ring k)
           (ring_mul (adele_ring k) (adele_map k alpha) (x:thwh_adele)))`]
     USUM_COMPLEX_LMUL_EQ_ON) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC APSB_USUMMABLE_NORM_LE THEN
      THWH_EXISTS_TAC [`c:A->complex`; `&1`] THEN
      ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID] THEN
      X_GEN_TAC `be:A` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `be:A`] THWH_STANDARD_CHARACTER_MUL) THEN
      ASM_SIMP_TAC[REAL_MUL_RID; REAL_LE_REFL];
      X_GEN_TAC `be:A` THEN DISCH_TAC THEN EXPAND_TAC "fam" THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(COMPLEX_RING
       `(p:complex) = z * q ==> c * p = z * c * q`) THEN
      SUBGOAL_THEN
       `ring_mul (adele_ring (k:A ring))
          (adele_map k (ring_sub k be alpha)) (x:thwh_adele) =
        ring_add (adele_ring k)
          (ring_neg (adele_ring k)
             (ring_mul (adele_ring k) (adele_map k alpha) x))
          (ring_mul (adele_ring k) (adele_map k be) x)`
      SUBST1_TAC THENL
       [FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
        MATCH_MP_TAC THWH_RING_ALG_2 THEN
        ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER];
        SUBGOAL_THEN
         `ring_mul (adele_ring (k:A ring)) (adele_map k alpha)
                   (x:thwh_adele) IN ring_carrier(adele_ring k) /\
          ring_mul (adele_ring k) (adele_map k be) x IN
          ring_carrier(adele_ring k)`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_NEG]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `b:real` o GEN_REWRITE_RULE I
                [FAMILY_SUMMABLE_BOUNDED]) THEN
  MP_TAC(ISPECL
   [`n:thwh_adele measure_space`; `ring_carrier (k:A ring)`;
    `fam:A->thwh_adele->complex`; `b:real`] THWH_MEASURE_INTEGRAL_USUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_CARRIER_COUNTABLE] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `be:A` THEN DISCH_TAC THEN EXPAND_TAC "fam" THEN
      MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_COMPLEX_LMUL]
       `measure_integrable m (f:thwh_adele->complex)
        ==> measure_integrable m (\x. a * f x)`) THEN
      MATCH_MP_TAC THWH_ADELIC_BOX_INTEGRABLE_CONTINUOUS THEN
      THWH_EXISTS_TAC
       [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`k:A ring`; `ring_sub k be alpha:A`]
        THWH_STANDARD_CHARACTER_MUL) THEN
      ASM_SIMP_TAC[RING_SUB; adelic_additive_character];
      MP_TAC(ISPECL
       [`n:thwh_adele measure_space`;
        `\x. (f:thwh_adele->complex) x *
             standard_adelic_character (k:A ring)
               (ring_neg (adele_ring k)
                  (ring_mul (adele_ring k) (adele_map k alpha) x))`;
        `\x. family_sum (ring_carrier (k:A ring))
               (\be. (fam:A->thwh_adele->complex) be x)`]
       MEASURE_INTEGRAL_EQ_ON) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:thwh_adele`; `t:A->bool`] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum t (\be:A. norm((c:A->complex) be))` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `be:A` THEN DISCH_TAC THEN
      EXPAND_TAC "fam" THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
      MP_TAC(SPECL [`k:A ring`; `ring_sub k be alpha:A`]
        THWH_STANDARD_CHARACTER_MUL) THEN
      SUBGOAL_THEN `(be:A) IN ring_carrier k /\
                    (x:thwh_adele) IN ring_carrier(adele_ring (k:A ring))`
      STRIP_ASSUME_TAC THENL [THWH_IN_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB; REAL_MUL_RID]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`n:thwh_adele measure_space`;
    `\x. (f:thwh_adele->complex) x *
         standard_adelic_character (k:A ring)
           (ring_neg (adele_ring k)
              (ring_mul (adele_ring k) (adele_map k alpha) x))`;
    `\x. family_sum (ring_carrier (k:A ring))
           (\be. (fam:A->thwh_adele->complex) be x)`]
   MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`; `{alpha:A}`;
    `\be. measure_integral n ((fam:A->thwh_adele->complex) be)`;
    `(c:A->complex) alpha`] FAMILY_SUMS_SUPERSET) THEN
  SUBGOAL_THEN
   `!be. be IN ring_carrier k
         ==> measure_integral n ((fam:A->thwh_adele->complex) be) =
             if be = alpha then (c:A->complex) alpha else Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `be:A` THEN DISCH_TAC THEN EXPAND_TAC "fam" THEN
    MP_TAC(ISPECL
     [`n:thwh_adele measure_space`;
      `\x. standard_adelic_character (k:A ring)
             (ring_mul (adele_ring k)
                (adele_map k (ring_sub k be alpha)) (x:thwh_adele))`;
      `(c:A->complex) be`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC THWH_ADELIC_BOX_INTEGRABLE_CONTINUOUS THEN
      THWH_EXISTS_TAC
       [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`k:A ring`; `ring_sub k be alpha:A`]
        THWH_STANDARD_CHARACTER_MUL) THEN
      ASM_SIMP_TAC[RING_SUB; adelic_additive_character];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`;
                   `n:thwh_adele measure_space`; `ring_sub k be alpha:A`]
      THWH_ADELIC_BOX_CHARACTER_INTEGRAL) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SING_SUBSET; IN_SING; COMPLEX_VEC_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`{alpha:A}`; `\be. measure_integral n ((fam:A->thwh_adele->complex) be)`]
   FAMILY_SUMS_FINITE) THEN
  ASM_SIMP_TAC[FINITE_SING; VSUM_SING]);;

(* ------------------------------------------------------------------------- *)
(* Continuity in x of f(n(x) g), n(x) = [1 x; 0 1], and of psi(-(z x)); so   *)
(* the integrand of a Whittaker coefficient of a continuous function on GL2  *)
(* of the adeles is integrable for the measure of the box.                   *)
(* ------------------------------------------------------------------------- *)

let THWH_CONTINUOUS_MAP_UNIPOTENT_TRANSLATE = prove
 (`!(k:A ring) (f:thwh_adele^2^2->complex) g.
        number_field k /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f
        ==> continuous_map (adele_topology k,euclidean)
              (\x. f(ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (f:thwh_adele^2^2->complex)
           (ring_matrix_mul (adele_ring (k:A ring))
              (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                         (ring_1(adele_ring k))) g)) =
    f o (\x. ring_matrix_mul (adele_ring k)
              (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                         (ring_1(adele_ring k))) g)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
    (thwh_adele^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(thwh_adele^2^2)group`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
     (thwh_adele^2^2)topology`;
    `adele_topology (k:A ring)`;
    `\x. ring_mat2 (ring_1(adele_ring (k:A ring))) (x:thwh_adele)
                   (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
    `\x:thwh_adele. (g:thwh_adele^2^2)`] CONTINUOUS_MAP_GROUP_MUL) THEN
  ASM_SIMP_TAC[THWH_TOPOLOGICAL_GROUP_GL2_ADELE_RING;
               THWH_CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2; CONTINUOUS_MAP_CONST;
               TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
               CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))]);;

let THWH_CONTINUOUS_MAP_CHARACTER_NEG_MUL = prove
 (`!(k:A ring) z.
        number_field k /\ z IN ring_carrier(adele_ring k)
        ==> continuous_map (adele_topology k,euclidean)
              (\x. standard_adelic_character k
                     (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) z x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. standard_adelic_character (k:A ring)
           (ring_neg (adele_ring k) (ring_mul (adele_ring k) z x))) =
    standard_adelic_character k o
    (\x. ring_neg (adele_ring k) (ring_mul (adele_ring k) z x))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
      `adele_topology (k:A ring)`;
      `\x:thwh_adele. ring_mul (adele_ring (k:A ring)) z x`]
     CONTINUOUS_MAP_RING_NEG) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
      `adele_topology (k:A ring)`;
      `\x:thwh_adele. (z:thwh_adele)`; `\x:thwh_adele. x`]
     CONTINUOUS_MAP_RING_MUL) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; CONTINUOUS_MAP_CONST;
                 CONTINUOUS_MAP_ID; TOPSPACE_ADELE_TOPOLOGY];
    MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
    ASM_SIMP_TAC[adelic_additive_character]]);;

let THWH_WHITTAKER_INTEGRABLE_CONTINUOUS = prove
 (`!(k:A ring) hm wb n (f:thwh_adele^2^2->complex) alpha g.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f /\
        alpha IN ring_carrier k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable n
              (\x. f(ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) g) *
                   standard_adelic_character k
                     (ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) (adele_map k alpha) x)))`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  MATCH_MP_TAC THWH_ADELIC_BOX_INTEGRABLE_CONTINUOUS THEN
  THWH_EXISTS_TAC
   [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  ASM_SIMP_TAC[THWH_CONTINUOUS_MAP_UNIPOTENT_TRANSLATE;
               THWH_CONTINUOUS_MAP_CHARACTER_NEG_MUL;
               APSB_ADELE_MAP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke character of finite order after a translation: continuity, the    *)
(* norm, multiplicativity.                                                   *)
(* ------------------------------------------------------------------------- *)

let THWH_HECKE_CHARACTER_TRANSLATE = prove
 (`!(m:A ring) chi h.
        number_field m /\ finite_order_hecke_character m chi /\
        ring_unit (adele_ring m) h
        ==> continuous_map (idele_topology m,euclidean)
              (\u. chi(ring_mul (adele_ring m) h u)) /\
            (!u. ring_unit (adele_ring m) u
                 ==> ring_unit (adele_ring m) (ring_mul (adele_ring m) h u) /\
                     norm(chi(ring_mul (adele_ring m) h u)) = &1 /\
                     chi(ring_mul (adele_ring m) h u) = chi h * chi u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; HECKE_CHARACTER; UNIT_GROUP;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\u. (chi:thwh_adele->complex)(ring_mul (adele_ring (m:A ring)) h u)) =
      chi o (\u. ring_mul (adele_ring m) h u)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (m:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`unit_group(adele_ring (m:A ring))`; `idele_topology (m:A ring)`;
      `idele_topology (m:A ring)`; `\u:thwh_adele. (h:thwh_adele)`;
      `\u:thwh_adele. u`] CONTINUOUS_MAP_GROUP_MUL) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; CONTINUOUS_MAP_ID;
                 CONTINUOUS_MAP_CONST; TOPSPACE_IDELE_TOPOLOGY;
                 IN_ELIM_THM; UNIT_GROUP];
    SUBGOAL_THEN
     `!x. ring_unit (adele_ring (m:A ring)) x
          ==> norm((chi:thwh_adele->complex) x) = &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ abs x = &1 ==> x = &1`) THEN
      REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC REAL_POW_EQ_1_IMP THEN
      EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[GSYM COMPLEX_NORM_POW; COMPLEX_NORM_CX; REAL_ABS_NUM];
      ALL_TAC] THEN
    X_GEN_TAC `u:thwh_adele` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_MUL];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The idele 1 is a unit idele with infinite part 1. (The diagonal matrix of *)
(* such an idele is in the level group: ADELIC_LEVEL_ONE_FINITE_DIAG of      *)
(* FLT/thetalift.ml.)                                                        *)
(* ------------------------------------------------------------------------- *)

let THWH_UNIT_IDELES_ONE = prove
 (`!k:A ring.
        number_field k
        ==> ring_1(adele_ring k) IN unit_ideles_outside k {} /\
            FST(ring_1(adele_ring k)) = ring_1(infinite_adele_ring k)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ADELE_RING_FST_SND] THEN
  FIRST_ASSUM(MP_TAC o SPEC `{}:(A->bool)->bool` o
    MATCH_MP UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
  SIMP_TAC[subgroup_of; UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The norm of m over k: the facts used.                                     *)
(* ------------------------------------------------------------------------- *)

let THWH_ALGEBRA_NORM_FACTS = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I
        ==> algebra_norm (k,m) I (ring_1 m) = ring_1 k /\
            (!x. x IN ring_carrier m
                 ==> (algebra_norm (k,m) I x = ring_0 k <=> x = ring_0 m)) /\
            (!x y. x IN ring_carrier m /\ y IN ring_carrier m
                   ==> algebra_norm (k,m) I (ring_mul m x y) =
                       ring_mul k (algebra_norm (k,m) I x)
                                  (algebra_norm (k,m) I y)) /\
            (!x. x IN ring_carrier m
                 ==> idelic_norm (k,m) I (adele_map m x) =
                     adele_map k (algebra_norm (k,m) I x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ALGEBRA_NORM_MUL; IDELIC_NORM_ADELE_MAP] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    MP_TAC(SPEC `m:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; RING_1] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `ring_1 m:A`]
      IDELIC_NORM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `adele_map (k:A ring) (ring_1 k) = ring_1(adele_ring k) /\
      adele_map (m:A ring) (ring_1 m) = ring_1(adele_ring m)`
     (fun th -> REWRITE_TAC[th])
    THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC THSM_IDELIC_NORM_1 THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_NORM_EQ_0 THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* Unordered sums over the fibres of xi |-> N(xi) / a, for the norm N of a   *)
(* number field m over k and a in k^x: the fibre over be is the set of the   *)
(* xi with N(xi) = a * be; regrouping a sum of terms cf(xi) * psi(be x) with *)
(* be = N(xi) / a; the fibre sums of an absolutely summable family are       *)
(* absolutely summable.                                                      *)
(* ------------------------------------------------------------------------- *)

let THWH_NORM_FIBRE_EQ = prove
 (`!(k:A ring) (m:A ring) a be.
        number_field k /\ ring_unit k a /\ be IN ring_carrier k
        ==> {xi | xi IN ring_carrier m /\
                  ring_div k (algebra_norm (k,m) I xi) a = be} =
            {xi | xi IN ring_carrier m /\
                  algebra_norm (k,m) I xi = ring_mul k a be}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `xi:A` THEN AP_TERM_TAC THEN REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`] RING_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  EQ_TAC THENL
   [DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC THWH_RING_ALG_4;
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC THWH_RING_ALG_5] THEN
  ASM_SIMP_TAC[RING_INV; ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let THWH_NORM_FIBRE_REGROUP = prove
 (`!(k:A ring) (m:A ring) a x (cf:A->complex).
        number_field k /\ ring_unit k a /\
        x IN ring_carrier(adele_ring k) /\
        family_summable (ring_carrier m) cf
        ==> family_sum (ring_carrier m)
             (\xi. cf xi *
                   standard_adelic_character k
                    (ring_mul (adele_ring k)
                       (adele_map k
                          (ring_div k (algebra_norm (k,m) I xi) a)) x)) =
            family_sum (ring_carrier k)
             (\be. family_sum {xi | xi IN ring_carrier m /\
                              algebra_norm (k,m) I xi = ring_mul k a be} cf *
                   standard_adelic_character k
                    (ring_mul (adele_ring k) (adele_map k be) x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ABBREV_TAC
   `f = \xi. (cf:A->complex) xi *
             standard_adelic_character (k:A ring)
              (ring_mul (adele_ring k)
                 (adele_map k
                    (ring_div k (algebra_norm (k,m:A ring) I xi) a))
                 (x:thwh_adele))` THEN
  SUBGOAL_THEN
   `!xi. norm((f:A->complex) xi) = norm((cf:A->complex) xi)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MP_TAC(SPECL
     [`k:A ring`; `ring_div k (algebra_norm (k:A ring,m:A ring) I xi) a`]
     THWH_STANDARD_CHARACTER_MUL) THEN
    ASM_SIMP_TAC[RING_DIV; ALGEBRA_TRACE_NORM_IN_CARRIER; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `family_summable (ring_carrier (m:A ring)) (f:A->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `family_summable (ring_carrier (m:A ring)) (cf:A->complex)`
    THEN
    ASM_REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\xi. ring_div k (algebra_norm (k:A ring,m:A ring) I xi) a`;
    `ring_carrier (m:A ring)`; `ring_carrier (k:A ring)`; `f:A->complex`]
   FAMILY_SUM_PARTITION) THEN
  ASM_SIMP_TAC[RING_DIV; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `be:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `a:A`; `be:A`]
    THWH_NORM_FIBRE_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC RAND_CONV [COMPLEX_MUL_SYM] THEN
  MP_TAC(ISPECL
   [`{xi | xi IN ring_carrier (m:A ring) /\
           ring_div k (algebra_norm (k:A ring,m) I xi) a = be}`;
    `cf:A->complex`; `f:A->complex`;
    `standard_adelic_character (k:A ring)
      (ring_mul (adele_ring k) (adele_map k be) (x:thwh_adele))`]
   USUM_COMPLEX_LMUL_EQ_ON) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC `ring_carrier (m:A ring)` THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[];
    EXPAND_TAC "f" THEN SIMP_TAC[IN_ELIM_THM; COMPLEX_MUL_SYM]]);;

let THWH_NORM_FIBRE_SUMMABLE = prove
 (`!(k:A ring) (m:A ring) a (cf:A->complex).
        number_field k /\ ring_unit k a /\
        family_summable (ring_carrier m) cf
        ==> family_summable (ring_carrier k)
             (\be. family_sum {xi | xi IN ring_carrier m /\
                              algebra_norm (k,m) I xi = ring_mul k a be}
                        cf)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `b:real`))) THEN
  EXISTS_TAC `b:real` THEN X_GEN_TAC `J:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\xi. ring_div k (algebra_norm (k:A ring,m:A ring) I xi) a`;
    `ring_carrier (m:A ring)`; `cf:A->complex`; `b:real`; `J:A->bool`]
   THWH_USUM_FIBRES_NORM_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= b ==> x <= b`) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `be:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC THWH_NORM_FIBRE_EQ THEN
  ASM_MESON_TAC[SUBSET]);;

(* ========================================================================= *)
(* The class average of functions that are continuous and bounded on the     *)
(* ideles of norm 1, without invariance under the elements of norm 1 (the    *)
(* single terms of the theta sum are of this kind).                          *)
(* ========================================================================= *)

let THWH_NORM_ONE_CONJ_RATIO_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) s (J:thwh_adele->complex).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        continuous_map
          (subtopology (idele_topology m)
             {u | ring_unit (adele_ring m) u /\
                  idelic_norm (k,m) I u = ring_1(adele_ring k)},
           euclidean) J
        ==> continuous_map (idele_topology m,euclidean)
                           (\y. J(idele_conj_ratio m s y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `s:A->A`]
    IDELE_CONJ_RATIO_NORM_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\y. (J:thwh_adele->complex)(idele_conj_ratio (m:A ring) s y)) =
    J o idele_conj_ratio m s`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `subtopology (idele_topology (m:A ring))
      {u | ring_unit (adele_ring m) u /\
           idelic_norm (k:A ring,m) I u = ring_1(adele_ring k)}` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE;
               IN_ELIM_THM] THEN
  MATCH_MP_TAC IDELE_CONJ_RATIO_CONTINUOUS THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]);;

let THWH_CLASS_AVERAGE_INTEGRABLE_BOUNDED = prove
 (`!(k:A ring) (m:A ring) s mu d (J:thwh_adele->complex) b.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        continuous_map
          (subtopology (idele_topology m)
             {u | ring_unit (adele_ring m) u /\
                  idelic_norm (k,m) I u = ring_1(adele_ring k)},
           euclidean) J /\
        (!u. ring_unit (adele_ring m) u /\
             idelic_norm (k,m) I u = ring_1(adele_ring k)
             ==> norm(J u) <= b)
        ==> measure_integrable
             (restrict_measure mu
               (d INTER {y | ring_unit (adele_ring m) y /\
                             &1 <= idele_norm m y /\
                             idele_norm m y <= &2}))
             (\y. J(idele_conj_ratio m s y))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC THAV_MEASURE_INTEGRABLE_RESTRICT_BOUNDED THEN
  EXISTS_TAC `b:real` THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[THAV_CLASS_AVERAGE_BAND];
    MATCH_MP_TAC THAV_RADON_MEASURE_MEASURABLE_CONTINUOUS THEN
    EXISTS_TAC `idele_topology (m:A ring)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    MATCH_MP_TAC THWH_NORM_ONE_CONJ_RATIO_CONTINUOUS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:thwh_adele` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC IDELE_CONJ_RATIO_NORM_ONE THEN ASM_REWRITE_TAC[]]);;

let THWH_CLASS_AVERAGE_NORM_SUM_LE = prove
 (`!(k:A ring) (m:A ring) s mu d (t:B->bool) (fam:B->thwh_adele->complex) b.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        FINITE t /\
        (!a. a IN t
             ==> continuous_map
                   (subtopology (idele_topology m)
                      {u | ring_unit (adele_ring m) u /\
                           idelic_norm (k,m) I u = ring_1(adele_ring k)},
                    euclidean) (fam a)) /\
        (!u. ring_unit (adele_ring m) u /\
             idelic_norm (k,m) I u = ring_1(adele_ring k)
             ==> sum t (\a. norm(fam a u)) <= b)
        ==> sum t (\a. norm(theta_class_average m s mu d (fam a))) <=
            b * measure_value mu
                 (d INTER {y | ring_unit (adele_ring m) y /\
                               &1 <= idele_norm m y /\
                               idele_norm m y <= &2})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  MP_TAC(SPECL [`m:A ring`; `mu:thwh_adele measure_space`;
                `d:thwh_adele->bool`] THAV_CLASS_AVERAGE_BAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure (mu:thwh_adele measure_space)
       (d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                     &1 <= idele_norm m y /\
                     idele_norm m y <= &2})`;
    `t:B->bool`;
    `\(a:B) y. (fam:B->thwh_adele->complex) a
                 (idele_conj_ratio (m:A ring) s y)`;
    `b:real`] THWH_MEASURE_INTEGRAL_NORM_SUM_LE) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC THWH_CLASS_AVERAGE_INTEGRABLE_BOUNDED THEN
    THWH_EXISTS_TAC [`k:A ring`; `b:real`] THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum t (\a:B. norm((fam:B->thwh_adele->complex) a u))` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`{a:B}`; `t:B->bool`;
      `\a:B. norm((fam:B->thwh_adele->complex) a u)`] SUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; NORM_POS_LE];
    X_GEN_TAC `y:thwh_adele` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC IDELE_CONJ_RATIO_NORM_ONE THEN ASM_REWRITE_TAC[]]);;

let THWH_CLASS_AVERAGE_USUM = prove
 (`!(k:A ring) (m:A ring) s mu d (t:B->bool) (fam:B->thwh_adele->complex) b.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        COUNTABLE t /\
        (!a. a IN t
             ==> continuous_map
                   (subtopology (idele_topology m)
                      {u | ring_unit (adele_ring m) u /\
                           idelic_norm (k,m) I u = ring_1(adele_ring k)},
                    euclidean) (fam a)) /\
        continuous_map
          (subtopology (idele_topology m)
             {u | ring_unit (adele_ring m) u /\
                  idelic_norm (k,m) I u = ring_1(adele_ring k)},
           euclidean) (\u. family_sum t (\a. fam a u)) /\
        (!u t'. ring_unit (adele_ring m) u /\
                idelic_norm (k,m) I u = ring_1(adele_ring k) /\
                FINITE t' /\ t' SUBSET t
                ==> sum t' (\a. norm(fam a u)) <= b)
        ==> family_summable t (\a. theta_class_average m s mu d (fam a)) /\
            theta_class_average m s mu d (\u. family_sum t (\a. fam a u)) =
            family_sum t (\a. theta_class_average m s mu d (fam a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[theta_class_average] THEN
  MP_TAC(SPECL [`m:A ring`; `mu:thwh_adele measure_space`;
                `d:thwh_adele->bool`] THAV_CLASS_AVERAGE_BAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`restrict_measure (mu:thwh_adele measure_space)
       (d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                     &1 <= idele_norm m y /\
                     idele_norm m y <= &2})`;
    `t:B->bool`;
    `\(a:B) y. (fam:B->thwh_adele->complex) a
                 (idele_conj_ratio (m:A ring) s y)`;
    `b:real`] THWH_MEASURE_INTEGRAL_USUM) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC THWH_CLASS_AVERAGE_INTEGRABLE_BOUNDED THEN
    THWH_EXISTS_TAC [`k:A ring`; `b:real`] THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:thwh_adele`; `{a:B}`]) THEN
    ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; FINITE_SING];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `s:A->A`; `mu:thwh_adele measure_space`;
      `d:thwh_adele->bool`;
      `\u. family_sum t (\a:B. (fam:B->thwh_adele->complex) a u)`; `b:real`]
     THWH_CLASS_AVERAGE_INTEGRABLE_BOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    MATCH_MP_TAC USUM_NORM_LE THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`y:thwh_adele`; `t':B->bool`] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IDELE_CONJ_RATIO_NORM_ONE THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The average of the theta sum term by term.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The sum over m of the norms of the terms is bounded on the ideles of norm *)
(* 1: it is a class function (the single terms are not).                     *)
(* ------------------------------------------------------------------------- *)

let THWH_SHIFT_NORM_SUM_BOUND = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v p.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        v IN S /\ p IN theta_pairs (k,m)
        ==> ?b. !u t. ring_unit (adele_ring m) u /\
                      idelic_norm (k,m) I u = ring_1(adele_ring k) /\
                      FINITE t /\ t SUBSET ring_carrier m
                      ==> sum t
                           (\x. norm(ev (act p v)
                                  (ring_mul (adele_ring m)
                                            (adele_map m x) u))) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSM_DATUM_ACT) THEN
  SUBGOAL_THEN
   `((act:thwh_adele^2^2#thwh_adele->X->X) p v) IN S`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `tsum = \u. family_sum (ring_carrier (m:A ring))
              (\x. Cx(norm((ev:X->thwh_adele->complex)
                     ((act:thwh_adele^2^2#thwh_adele->X->X) p v)
                     (ring_mul (adele_ring m) (adele_map m x) u))))` THEN
  MP_TAC(SPEC `m:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `theta_class_function (k:A ring,m:A ring) tsum` ASSUME_TAC THENL
   [REWRITE_TAC[theta_class_function] THEN CONJ_TAC THENL
     [EXPAND_TAC "tsum" THEN
      MP_TAC(ISPECL
       [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
        `act:thwh_adele^2^2#thwh_adele->X->X`;
        `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
        `N:A->bool`; `s0:(A->bool)->bool`;
        `(act:thwh_adele^2^2#thwh_adele->X->X) p v`;
        `ring_carrier (m:A ring)`]
       THSM_THETA_SHIFT_NORM_SUBSUM_CONTINUOUS) THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      MAP_EVERY X_GEN_TAC [`c:A`; `u:thwh_adele`] THEN STRIP_TAC THEN
      EXPAND_TAC "tsum" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `field (m:A ring)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`m:A ring`; `c:A`;
        `\y. Cx(norm((ev:X->thwh_adele->complex)
                 ((act:thwh_adele^2^2#thwh_adele->X->X) p v)
                 (ring_mul (adele_ring (m:A ring)) (adele_map m y) u)))`]
       USUM_FIELD_MUL_REINDEX) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `ring_unit (m:A ring) c` THEN ASM_SIMP_TAC[FIELD_UNIT];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                     RING_UNIT_IN_CARRIER]) THEN
      MATCH_MP_TAC THWH_RING_ALG_1 THEN
      ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `tsum:thwh_adele->complex`]
    THAV_CLASS_FUNCTION_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:thwh_adele`; `t:A->bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((tsum:thwh_adele->complex) u)` THEN ASM_SIMP_TAC[] THEN
  EXPAND_TAC "tsum" THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `v:X`;
    `p:thwh_adele^2^2#thwh_adele`; `u:thwh_adele`;
    `ring_carrier (m:A ring)`]
   THSM_THETA_TRANSLATE_SUBSUM_NORM_LE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The terms u |-> chi(h u) * ev (act (g,h) v) (x u), x in m: continuity on  *)
(* the ideles of norm 1 and a common bound for the finite sums of the norms. *)
(* ------------------------------------------------------------------------- *)

let THWH_SHIFT_TERM_FACTS = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v g h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        v IN S /\ (g,h) IN theta_pairs (k,m)
        ==> (!x. x IN ring_carrier m
                 ==> continuous_map
                       (subtopology (idele_topology m)
                          {u | ring_unit (adele_ring m) u /\
                               idelic_norm (k,m) I u = ring_1(adele_ring k)},
                        euclidean)
                       (\u. chi(ring_mul (adele_ring m) h u) *
                            ev (act (g,h) v)
                               (ring_mul (adele_ring m)
                                         (adele_map m x) u))) /\
            (?b. !u t. ring_unit (adele_ring m) u /\
                       idelic_norm (k,m) I u = ring_1(adele_ring k) /\
                       FINITE t /\ t SUBSET ring_carrier m
                       ==> sum t
                            (\x. norm(chi(ring_mul (adele_ring m) h u) *
                                      ev (act (g,h) v)
                                         (ring_mul (adele_ring m)
                                                   (adele_map m x) u)))
                           <= b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSM_DATUM_ACT) THEN
  SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) (h:thwh_adele)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:thwh_adele^2^2,h:thwh_adele) IN theta_pairs (k:A ring,m:A ring)` THEN
    SIMP_TAC[theta_pairs; IN_ELIM_PAIR_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:A ring`; `chi:thwh_adele->complex`; `h:thwh_adele`]
    THWH_HECKE_CHARACTER_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
        `act:thwh_adele^2^2#thwh_adele->X->X`;
        `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
        `N:A->bool`; `s0:(A->bool)->bool`;
        `(act:thwh_adele^2^2#thwh_adele->X->X) (g,h) v`;
        `adele_map (m:A ring) x`] THSM_DATUM_SHIFT_CONTINUOUS) THEN
      ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
      `act:thwh_adele^2^2#thwh_adele->X->X`;
      `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
      `N:A->bool`; `s0:(A->bool)->bool`; `v:X`;
      `(g:thwh_adele^2^2,h:thwh_adele)`] THWH_SHIFT_NORM_SUM_BOUND) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `b:real` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`u:thwh_adele`; `t:A->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The averages of the terms are absolutely summable over m, and the average *)
(* of a sum of the terms with coefficients of norm at most 1 over a subset   *)
(* of m is the sum of the averages.                                          *)
(* ------------------------------------------------------------------------- *)

let THWH_CLASS_AVERAGE_SHIFT_SUMMABLE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v g h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        v IN S /\ (g,h) IN theta_pairs (k,m)
        ==> family_summable (ring_carrier m)
             (\x. theta_class_average m s mu d
                    (\u. chi(ring_mul (adele_ring m) h u) *
                         ev (act (g,h) v)
                            (ring_mul (adele_ring m) (adele_map m x) u)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `v:X`;
    `g:thwh_adele^2^2`; `h:thwh_adele`] THWH_SHIFT_TERM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `b:real`)) THEN
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  EXISTS_TAC
   `b * measure_value (mu:thwh_adele measure_space)
         (d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                       &1 <= idele_norm m y /\
                       idele_norm m y <= &2})` THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `s:A->A`; `mu:thwh_adele measure_space`;
    `d:thwh_adele->bool`; `t:A->bool`;
    `\x u. (chi:thwh_adele->complex)(ring_mul (adele_ring (m:A ring)) h u) *
           (ev:X->thwh_adele->complex)
             ((act:thwh_adele^2^2#thwh_adele->X->X) (g,h) v)
             (ring_mul (adele_ring m) (adele_map m x) u)`;
    `b:real`] THWH_CLASS_AVERAGE_NORM_SUM_LE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    THWH_IN_TAC;
    X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let THWH_CLASS_AVERAGE_SHIFT_USUM = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v g h
    (t:A->bool) c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        v IN S /\ (g,h) IN theta_pairs (k,m) /\
        t SUBSET ring_carrier m /\ (!x. x IN t ==> norm(c x) <= &1) /\
        continuous_map
          (subtopology (idele_topology m)
             {u | ring_unit (adele_ring m) u /\
                  idelic_norm (k,m) I u = ring_1(adele_ring k)},
           euclidean)
          (\u. family_sum t
                (\x. c x *
                     ev (act (g,h) v)
                        (ring_mul (adele_ring m) (adele_map m x) u)))
        ==> theta_class_average m s mu d
              (\u. chi(ring_mul (adele_ring m) h u) *
                   family_sum t
                    (\x. c x *
                         ev (act (g,h) v)
                            (ring_mul (adele_ring m) (adele_map m x) u))) =
            family_sum t
             (\x. c x *
                  theta_class_average m s mu d
                    (\u. chi(ring_mul (adele_ring m) h u) *
                         ev (act (g,h) v)
                            (ring_mul (adele_ring m) (adele_map m x) u)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `v:X`;
    `g:thwh_adele^2^2`; `h:thwh_adele`] THWH_SHIFT_TERM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cont") (X_CHOOSE_THEN `b:real`
    (LABEL_TAC "bound"))) THEN
  ABBREV_TAC
   `E = (ev:X->thwh_adele->complex)
          ((act:thwh_adele^2^2#thwh_adele->X->X) (g,h) v)` THEN
  SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) (h:thwh_adele)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:thwh_adele^2^2,h:thwh_adele) IN theta_pairs (k:A ring,m:A ring)` THEN
    SIMP_TAC[theta_pairs; IN_ELIM_PAIR_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:A ring`; `chi:thwh_adele->complex`; `h:thwh_adele`]
    THWH_HECKE_CHARACTER_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "chic") (LABEL_TAC "chi1")) THEN
  SUBGOAL_THEN
   `!u. ring_unit (adele_ring (m:A ring)) u /\
        idelic_norm (k:A ring,m) I u = ring_1(adele_ring k)
        ==> family_summable t
              (\x. (c:A->complex) x *
                   (E:thwh_adele->complex)
                     (ring_mul (adele_ring m) (adele_map m x) u)) /\
            (!t'. FINITE t' /\ t' SUBSET t
                  ==> sum t'
                       (\x. norm(c x *
                                 (chi:thwh_adele->complex)
                                   (ring_mul (adele_ring m) h u) *
                                 E(ring_mul (adele_ring m)
                                            (adele_map m x) u))) <= b)`
  (LABEL_TAC "summ") THENL
   [X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [X_GEN_TAC `t':A->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `sum t' (\x. norm((chi:thwh_adele->complex)
                           (ring_mul (adele_ring (m:A ring)) h u) *
                         (E:thwh_adele->complex)
                           (ring_mul (adele_ring m) (adele_map m x) u)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        GEN_REWRITE_TAC LAND_CONV [COMPLEX_NORM_MUL] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN THWH_IN_TAC;
        USE_THEN "bound" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `t:A->bool` THEN
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
      EXISTS_TAC `b:real` THEN
      X_GEN_TAC `t':A->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `t':A->bool`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= b ==> x <= b`) THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `s:A->A`; `mu:thwh_adele measure_space`;
    `d:thwh_adele->bool`; `t:A->bool`;
    `\x u. (c:A->complex) x *
           (chi:thwh_adele->complex)(ring_mul (adele_ring (m:A ring)) h u) *
           (E:thwh_adele->complex)
             (ring_mul (adele_ring m) (adele_map m x) u)`;
    `b:real`] THWH_CLASS_AVERAGE_USUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_SUBSET THEN
      EXISTS_TAC `ring_carrier (m:A ring)` THEN
      ASM_SIMP_TAC[NUMBER_FIELD_CARRIER_COUNTABLE];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
      USE_THEN "cont" MATCH_MP_TAC THEN THWH_IN_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `\u. (chi:thwh_adele->complex)
              (ring_mul (adele_ring (m:A ring)) h u) *
            family_sum t (\x. (c:A->complex) x *
                        (E:thwh_adele->complex)
                          (ring_mul (adele_ring m) (adele_map m x) u))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
        USE_THEN "summ" (MP_TAC o SPEC `u:thwh_adele`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP APSB_USUM_CMUL th)])
        THEN MATCH_MP_TAC APSB_USUM_EQ THEN REWRITE_TAC[] THEN
        REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`u:thwh_adele`; `t':A->bool`] THEN STRIP_TAC THEN
      USE_THEN "summ" (MP_TAC o SPEC `u:thwh_adele`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `t':A->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex) = a' /\ (b:complex) = b' ==> a' = b' ==> a = b`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    USE_THEN "summ" (MP_TAC o SPEC `u:thwh_adele`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP APSB_USUM_CMUL th)])
    THEN MATCH_MP_TAC APSB_USUM_EQ THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[theta_class_average] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`restrict_measure (mu:thwh_adele measure_space)
         (d INTER {y | ring_unit (adele_ring (m:A ring)) y /\
                       &1 <= idele_norm m y /\
                       idele_norm m y <= &2})`;
      `\y. (chi:thwh_adele->complex)
             (ring_mul (adele_ring (m:A ring)) h
                       (idele_conj_ratio m s y)) *
           (E:thwh_adele->complex)
             (ring_mul (adele_ring m) (adele_map m x)
                       (idele_conj_ratio m s y))`;
      `(c:A->complex) x`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `s:A->A`; `mu:thwh_adele measure_space`;
      `d:thwh_adele->bool`;
      `\u. (chi:thwh_adele->complex)
             (ring_mul (adele_ring (m:A ring)) h u) *
           (E:thwh_adele->complex)
             (ring_mul (adele_ring m) (adele_map m x) u)`;
      `b:real`] THWH_CLASS_AVERAGE_INTEGRABLE_BOUNDED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "cont" MATCH_MP_TAC THEN THWH_IN_TAC;
      X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
      USE_THEN "bound" (MP_TAC o SPECL [`u:thwh_adele`; `{x:A}`]) THEN
      REWRITE_TAC[SUM_SING; FINITE_SING; SING_SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN THWH_IN_TAC]]);;

(* ========================================================================= *)
(* The expansion of the lift on the unipotent group.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The theta sum at (n(b) g,h u), u of norm 1, in two forms.                 *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_SUM_UNIPOTENT_SHIFT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v b g h u.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        v IN S /\ b IN ring_carrier(adele_ring k) /\
        (g,h) IN theta_pairs (k,m) /\
        ring_unit (adele_ring m) u /\
        idelic_norm (k,m) I u = ring_1(adele_ring k)
        ==> theta_sum m
              (ev (act (ring_matrix_mul (adele_ring k)
                          (ring_mat2 (ring_1(adele_ring k)) b
                                     (ring_0(adele_ring k))
                                     (ring_1(adele_ring k))) g,
                        ring_mul (adele_ring m) h u) v)) =
            family_sum (ring_carrier m)
              (\x. standard_adelic_character k
                     (ring_mul (adele_ring k) b
                        (adele_map k (algebra_norm (k,m) I x))) *
                   ev (act (g,h) v)
                      (ring_mul (adele_ring m) (adele_map m x) u)) /\
            theta_sum m
              (ev (act (ring_matrix_mul (adele_ring k)
                          (ring_mat2 (ring_1(adele_ring k)) b
                                     (ring_0(adele_ring k))
                                     (ring_1(adele_ring k))) g,
                        ring_mul (adele_ring m) h u) v)) =
            family_sum (ring_carrier m)
              (\x. ev (act (ring_matrix_mul (adele_ring k)
                              (ring_mat2 (ring_1(adele_ring k)) b
                                         (ring_0(adele_ring k))
                                         (ring_1(adele_ring k))) g,h) v)
                      (ring_mul (adele_ring m) (adele_map m x) u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `g:thwh_adele^2^2`;
                 `h:thwh_adele`; `u:thwh_adele`]
    THSM_THETA_PAIRS_NORM_ONE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `b:thwh_adele`;
                 `g:thwh_adele^2^2`; `h:thwh_adele`]
    THSM_THETA_PAIRS_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
      `act:thwh_adele^2^2#thwh_adele->X->X`;
      `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
      `N:A->bool`; `s0:(A->bool)->bool`; `v:X`; `b:thwh_adele`;
      `g:thwh_adele^2^2`; `ring_mul (adele_ring (m:A ring)) h u`]
     THSM_THETA_SUM_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
      `act:thwh_adele^2^2#thwh_adele->X->X`;
      `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
      `N:A->bool`; `s0:(A->bool)->bool`; `v:X`; `g:thwh_adele^2^2`;
      `h:thwh_adele`; `u:thwh_adele`; `adele_map (m:A ring) x`]
     THSM_DATUM_NORM_ONE_TRANSLATE) THEN
    ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
      `act:thwh_adele^2^2#thwh_adele->X->X`;
      `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
      `N:A->bool`; `s0:(A->bool)->bool`; `v:X`;
      `ring_matrix_mul (adele_ring (k:A ring))
         (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                    (ring_1(adele_ring k))) (g:thwh_adele^2^2)`;
      `h:thwh_adele`; `u:thwh_adele`]
     THSM_THETA_SUM_NORM_ONE_TRANSLATE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Step a on the pairs: the lift at (n(b) g,h) as a sum over m.              *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_PAIRS_UNIPOTENT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v g h b.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        v IN S /\ (g,h) IN theta_pairs (k,m) /\
        b IN ring_carrier(adele_ring k)
        ==> theta_lift_pairs (k,m) chi s mu d (act,ev) v
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) g,h) =
            Cx(sqrt(idele_norm m h)) *
            family_sum (ring_carrier m)
             (\x. standard_adelic_character k
                    (ring_mul (adele_ring k) b
                       (adele_map k (algebra_norm (k,m) I x))) *
                  theta_class_average m s mu d
                    (\u. chi(ring_mul (adele_ring m) h u) *
                         ev (act (g,h) v)
                            (ring_mul (adele_ring m) (adele_map m x) u)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_lift_pairs] THEN AP_TERM_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSM_DATUM_ACT) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `b:thwh_adele`;
                 `g:thwh_adele^2^2`; `h:thwh_adele`]
    THSM_THETA_PAIRS_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `v:X`;
    `g:thwh_adele^2^2`; `h:thwh_adele`; `ring_carrier (m:A ring)`;
    `\x. standard_adelic_character (k:A ring)
           (ring_mul (adele_ring k) b
              (adele_map k (algebra_norm (k,m:A ring) I x)))`]
   THWH_CLASS_AVERAGE_SHIFT_USUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_STANDARD; RING_MUL;
                   APSB_ADELE_MAP_CARRIER; ALGEBRA_TRACE_NORM_IN_CARRIER];
      MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `\u. family_sum (ring_carrier (m:A ring))
             (\x. (ev:X->thwh_adele->complex)
                   ((act:thwh_adele^2^2#thwh_adele->X->X)
                     (ring_matrix_mul (adele_ring (k:A ring))
                        (ring_mat2 (ring_1(adele_ring k)) b
                                   (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))) g,h) v)
                   (ring_mul (adele_ring m) (adele_map m x) u))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
        MP_TAC(ISPECL
         [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
          `act:thwh_adele^2^2#thwh_adele->X->X`;
          `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
          `N:A->bool`; `s0:(A->bool)->bool`; `v:X`; `b:thwh_adele`;
          `g:thwh_adele^2^2`; `h:thwh_adele`; `u:thwh_adele`]
         THWH_THETA_SUM_UNIPOTENT_SHIFT) THEN
        ASM_REWRITE_TAC[] THEN SMT_TAC[];
        MP_TAC(ISPECL
         [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
          `act:thwh_adele^2^2#thwh_adele->X->X`;
          `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
          `N:A->bool`; `s0:(A->bool)->bool`;
          `(act:thwh_adele^2^2#thwh_adele->X->X)
             (ring_matrix_mul (adele_ring (k:A ring))
                (ring_mat2 (ring_1(adele_ring k)) b
                           (ring_0(adele_ring k))
                           (ring_1(adele_ring k))) g,h) v`;
          `ring_carrier (m:A ring)`]
         THSM_THETA_SHIFT_SUBSUM_CONTINUOUS) THEN
        ASM_SIMP_TAC[SUBSET_REFL]]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `v:X`; `b:thwh_adele`;
    `g:thwh_adele^2^2`; `h:thwh_adele`; `u:thwh_adele`]
   THWH_THETA_SUM_UNIPOTENT_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* ------------------------------------------------------------------------- *)
(* The pair that theta_lift uses at g with det g = a * Nm h: (dg(a)^-1 g,h), *)
(* dg(a)^-1 g = ring_matrix_map (adele_map k) [1/a 0; 0 1] times g.          *)
(* ------------------------------------------------------------------------- *)

let THWH_LIFT_PAIR = prove
 (`!(k:A ring) (m:A ring) g a h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)
        ==> ring_mat2 (adele_map k (ring_inv k a)) (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)) =
            ring_matrix_map (adele_map k)
              (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)) /\
            adele_map k (ring_inv k a) IN ring_carrier(adele_ring k) /\
            (ring_matrix_mul (adele_ring k)
               (ring_matrix_map (adele_map k)
                  (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                             (ring_1 k))) g,h) IN theta_pairs (k,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [RING_MATRIX_MAP_MAT2; MATCH_MP RING_HOMOMORPHISM_0 th;
    MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (adele_map k (ring_inv k a)) /\
    ring_unit (adele_ring k) (idelic_norm (k,m:A ring) I h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP; RING_UNIT_INV] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET;
                    FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`;
                 `adele_map (k:A ring) (ring_inv k a)`]
    IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `ring_mat2 (adele_map (k:A ring) (ring_inv k a)) (ring_0(adele_ring k))
               (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
    `g:thwh_adele^2^2`] THWH_GL2_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_UNIT_IN_CARRIER;
                 APSB_ADELE_MAP_CARRIER;
                 GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_INV;
                 RING_MUL_LINV; MATCH_MP RING_HOMOMORPHISM_1 th;
                 RING_MUL_LID]));;

(* ------------------------------------------------------------------------- *)
(* The clause K12 of the datum.                                              *)
(* ------------------------------------------------------------------------- *)

let THWH_DATUM_POSITIVE = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
        ==> v0 IN S /\
            (!u. ring_unit (adele_ring m) u /\
                 idelic_norm (k,m) I u = ring_1(adele_ring k)
                 ==> real(chi u * ev v0 u) /\ &0 <= Re(chi u * ev v0 u)) /\
            real(ev v0 (ring_1(adele_ring m))) /\
            &0 < Re(ev v0 (ring_1(adele_ring m)))`,
  REWRITE_TAC[theta_kernel_datum] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Step a: the expansion of the lift at n(x) g as a sum over m, for g with   *)
(* det g = a * Nm h; the coefficients are absolutely summable.               *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_EXPANSION_SUMMABLE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 g a h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)
        ==> family_summable (ring_carrier m)
             (\xi. Cx(sqrt(idele_norm m h)) *
                   theta_class_average m s mu d
                    (\u. chi(ring_mul (adele_ring m) h u) *
                         ev (act
                              (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_map (adele_map k)
                                    (ring_mat2 (ring_inv k a) (ring_0 k)
                                               (ring_0 k) (ring_1 k))) g,
                               h) v0)
                            (ring_mul (adele_ring m) (adele_map m xi) u)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `g:thwh_adele^2^2`; `a:A`;
                 `h:thwh_adele`] THWH_LIFT_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THWH_DATUM_POSITIVE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `v0:X`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_map (adele_map k)
          (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
       (g:thwh_adele^2^2)`;
    `h:thwh_adele`] THWH_CLASS_AVERAGE_SHIFT_SUMMABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(sqrt(idele_norm (m:A ring) h))` o
    MATCH_MP APSB_USUMMABLE_CMUL) THEN
  REWRITE_TAC[]);;

let THWH_THETA_LIFT_UNIPOTENT_EXPANSION = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 g a h x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h) /\
        x IN ring_carrier(adele_ring k)
        ==> theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) g) =
            family_sum (ring_carrier m)
             (\xi. (Cx(sqrt(idele_norm m h)) *
                    theta_class_average m s mu d
                     (\u. chi(ring_mul (adele_ring m) h u) *
                          ev (act
                               (ring_matrix_mul (adele_ring k)
                                  (ring_matrix_map (adele_map k)
                                     (ring_mat2 (ring_inv k a) (ring_0 k)
                                                (ring_0 k) (ring_1 k))) g,
                                h) v0)
                             (ring_mul (adele_ring m) (adele_map m xi) u))) *
                   standard_adelic_character k
                    (ring_mul (adele_ring k)
                       (adele_map k
                          (ring_div k (algebra_norm (k,m) I xi) a)) x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `g:thwh_adele^2^2`; `a:A`;
                 `h:thwh_adele`] THWH_LIFT_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THWH_DATUM_POSITIVE) THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:thwh_adele`;
                 `g:thwh_adele^2^2`] THWH_UNIPOTENT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                  (ring_1(adele_ring k))) (g:thwh_adele^2^2)`;
    `a:A`; `h:thwh_adele`] THETA_LIFT_EQ_PAIRS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring)) (g:thwh_adele^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:thwh_adele^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map (k:A ring) (ring_inv k a)`;
    `x:thwh_adele`; `g:thwh_adele^2^2`] THWH_DIAG_UNIPOTENT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `v0:X`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_map (adele_map k)
          (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
       (g:thwh_adele^2^2)`;
    `h:thwh_adele`;
    `ring_mul (adele_ring (k:A ring)) (adele_map k (ring_inv k a))
              (x:thwh_adele)`]
   THWH_THETA_LIFT_PAIRS_UNIPOTENT) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `v0:X`;
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_map (adele_map k)
          (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
       (g:thwh_adele^2^2)`;
    `h:thwh_adele`] THWH_CLASS_AVERAGE_SHIFT_SUMMABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!xi. xi IN ring_carrier m
         ==> ring_mul (adele_ring (k:A ring))
               (ring_mul (adele_ring k) (adele_map k (ring_inv k a))
                         (x:thwh_adele))
               (adele_map k (algebra_norm (k,m:A ring) I xi)) =
             ring_mul (adele_ring k)
               (adele_map k (ring_div k (algebra_norm (k,m) I xi) a)) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_INV;
                   RING_UNIT_IN_CARRIER; ALGEBRA_TRACE_NORM_IN_CARRIER]) THEN
    MATCH_MP_TAC THWH_RING_ALG_3 THEN
    ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER; ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_carrier (m:A ring)`;
    `\xi. standard_adelic_character (k:A ring)
            (ring_mul (adele_ring k)
               (ring_mul (adele_ring k) (adele_map k (ring_inv k a))
                         (x:thwh_adele))
               (adele_map k (algebra_norm (k,m:A ring) I xi))) *
          theta_class_average m s mu d
            (\u. (chi:thwh_adele->complex)(ring_mul (adele_ring m) h u) *
                 (ev:X->thwh_adele->complex)
                   ((act:thwh_adele^2^2#thwh_adele->X->X)
                     (ring_matrix_mul (adele_ring k)
                        (ring_matrix_map (adele_map k)
                           (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                                      (ring_1 k))) g,h) v0)
                   (ring_mul (adele_ring m) (adele_map m xi) u))`;
    `Cx(sqrt(idele_norm (m:A ring) h))`] APSB_USUM_CMUL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC APSB_USUMMABLE_NORM_LE THEN
    THWH_EXISTS_TAC
     [`\xi. theta_class_average (m:A ring) s mu d
            (\u. (chi:thwh_adele->complex)(ring_mul (adele_ring m) h u) *
                 (ev:X->thwh_adele->complex)
                   ((act:thwh_adele^2^2#thwh_adele->X->X)
                     (ring_matrix_mul (adele_ring (k:A ring))
                        (ring_matrix_map (adele_map k)
                           (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                                      (ring_1 k))) g,h) v0)
                   (ring_mul (adele_ring m) (adele_map m xi) u))`;
      `&1`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `xi:A` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_STANDARD; RING_MUL;
                 APSB_ADELE_MAP_CARRIER; ALGEBRA_TRACE_NORM_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `xi:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Step b: grouping the sum over m by be = N(xi) / a in k (THWH_NORM_FIBRE_  *)
(* REGROUP): the expansion of the lift at n(x) g in the characters x |->     *)
(* psi(be x), with absolutely summable coefficients.                         *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_UNIPOTENT_FOURIER = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 g a h x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h) /\
        x IN ring_carrier(adele_ring k)
        ==> theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) g) =
            family_sum (ring_carrier k)
             (\be. family_sum {xi | xi IN ring_carrier m /\
                              algebra_norm (k,m) I xi = ring_mul k a be}
                    (\xi. Cx(sqrt(idele_norm m h)) *
                          theta_class_average m s mu d
                           (\u. chi(ring_mul (adele_ring m) h u) *
                                ev (act
                                     (ring_matrix_mul (adele_ring k)
                                        (ring_matrix_map (adele_map k)
                                           (ring_mat2 (ring_inv k a)
                                              (ring_0 k) (ring_0 k)
                                              (ring_1 k))) g,
                                      h) v0)
                                   (ring_mul (adele_ring m)
                                             (adele_map m xi) u))) *
                   standard_adelic_character k
                    (ring_mul (adele_ring k) (adele_map k be) x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `g:thwh_adele^2^2`; `a:A`;
    `h:thwh_adele`; `x:thwh_adele`]
   THWH_THETA_LIFT_UNIPOTENT_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `g:thwh_adele^2^2`; `a:A`;
    `h:thwh_adele`] THWH_THETA_LIFT_EXPANSION_SUMMABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `a:A`; `x:thwh_adele`;
    `\xi. Cx(sqrt(idele_norm (m:A ring) h)) *
          theta_class_average m s mu d
           (\u. (chi:thwh_adele->complex)(ring_mul (adele_ring m) h u) *
                (ev:X->thwh_adele->complex)
                  ((act:thwh_adele^2^2#thwh_adele->X->X)
                    (ring_matrix_mul (adele_ring (k:A ring))
                       (ring_matrix_map (adele_map k)
                          (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                                     (ring_1 k))) g,h) v0)
                  (ring_mul (adele_ring m) (adele_map m xi) u))`]
   THWH_NORM_FIBRE_REGROUP) THEN
  ASM_REWRITE_TAC[]);;

let THWH_THETA_LIFT_FOURIER_SUMMABLE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 g a h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)
        ==> family_summable (ring_carrier k)
             (\be. family_sum {xi | xi IN ring_carrier m /\
                              algebra_norm (k,m) I xi = ring_mul k a be}
                    (\xi. Cx(sqrt(idele_norm m h)) *
                          theta_class_average m s mu d
                           (\u. chi(ring_mul (adele_ring m) h u) *
                                ev (act
                                     (ring_matrix_mul (adele_ring k)
                                        (ring_matrix_map (adele_map k)
                                           (ring_mat2 (ring_inv k a)
                                              (ring_0 k) (ring_0 k)
                                              (ring_1 k))) g,
                                      h) v0)
                                   (ring_mul (adele_ring m)
                                             (adele_map m xi) u))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC THWH_NORM_FIBRE_SUMMABLE THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   (thwh_std @ [`g:thwh_adele^2^2`; `a:A`; `h:thwh_adele`])
   THWH_THETA_LIFT_EXPANSION_SUMMABLE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the coefficients over a subset of m is the average of the      *)
(* partial theta sum over this subset.                                       *)
(* ------------------------------------------------------------------------- *)

let THWH_CLASS_AVERAGE_SHIFT_SUBSUM = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 v g h
    (t:A->bool).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        v IN S /\ (g,h) IN theta_pairs (k,m) /\ t SUBSET ring_carrier m
        ==> family_sum t
             (\x. theta_class_average m s mu d
                   (\u. chi(ring_mul (adele_ring m) h u) *
                        ev (act (g,h) v)
                           (ring_mul (adele_ring m) (adele_map m x) u))) =
            theta_class_average m s mu d
              (\u. chi(ring_mul (adele_ring m) h u) *
                   family_sum t
                    (\x. ev (act (g,h) v)
                            (ring_mul (adele_ring m) (adele_map m x) u)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSM_DATUM_ACT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`; `v:X`;
    `g:thwh_adele^2^2`; `h:thwh_adele`; `t:A->bool`;
    `\x:A. Cx(&1)`] THWH_CLASS_AVERAGE_SHIFT_USUM) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_NORM_CX; REAL_ABS_NUM;
                  REAL_LE_REFL] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `S:X->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`;
    `ev:X->thwh_adele->complex`; `eps:thwh_adele->complex`; `v0:X`;
    `N:A->bool`; `s0:(A->bool)->bool`;
    `(act:thwh_adele^2^2#thwh_adele->X->X) (g,h) v`; `t:A->bool`]
   THSM_THETA_SHIFT_SUBSUM_CONTINUOUS) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The Whittaker coefficients of the lift (steps c and d).                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Integrability of the integrand of the Whittaker coefficients (clause B2   *)
(* for the lift), from the continuity of the lift.                           *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_WHITTAKER_INTEGRABLE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    hm wb n alpha g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        alpha IN ring_carrier k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable n
             (\x. theta_lift (k,m) chi s mu d (act,ev) v0
                    (ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) g) *
                  standard_adelic_character k
                    (ring_neg (adele_ring k)
                       (ring_mul (adele_ring k) (adele_map k alpha) x)))`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  MP_TAC(ISPECL
   (thwh_kbox @
    [`theta_lift (k:A ring,m:A ring) chi s mu d
        ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0`;
     `alpha:A`; `g:thwh_adele^2^2`])
   THWH_WHITTAKER_INTEGRABLE_CONTINUOUS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL thwh_std THETA_LIFT_CONTINUOUS) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Step d: the Whittaker coefficient of the lift at alpha in k and g with    *)
(* det g = a * Nm h is the sum of the coefficients of the expansion over the *)
(* xi in m with N(xi) = a * alpha; it is also the average of the partial     *)
(* theta sum over these xi.                                                  *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_WHITTAKER_COEFFICIENT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    hm wb n g a h alpha.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h) /\
        alpha IN ring_carrier k
        ==> whittaker_coefficient (adele_ring k) n
              (standard_adelic_character k)
              (theta_lift (k,m) chi s mu d (act,ev) v0)
              (adele_map k alpha) g =
            family_sum {xi | xi IN ring_carrier m /\
                       algebra_norm (k,m) I xi = ring_mul k a alpha}
             (\xi. Cx(sqrt(idele_norm m h)) *
                   theta_class_average m s mu d
                    (\u. chi(ring_mul (adele_ring m) h u) *
                         ev (act
                              (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_map (adele_map k)
                                    (ring_mat2 (ring_inv k a) (ring_0 k)
                                               (ring_0 k) (ring_1 k))) g,
                               h) v0)
                            (ring_mul (adele_ring m) (adele_map m xi) u)))`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  REWRITE_TAC[whittaker_coefficient] THEN
  MP_TAC(ISPECL
   (thwh_kbox @
    [`\x. theta_lift (k:A ring,m:A ring) chi s mu d
            ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0
            (ring_matrix_mul (adele_ring k)
               (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                          (ring_1(adele_ring k))) g)`;
     `\be. family_sum {xi | xi IN ring_carrier (m:A ring) /\
                      algebra_norm (k:A ring,m) I xi = ring_mul k a be}
            (\xi. Cx(sqrt(idele_norm m h)) *
                  theta_class_average m s mu d
                   (\u. (chi:thwh_adele->complex)
                          (ring_mul (adele_ring m) h u) *
                        (ev:X->thwh_adele->complex)
                          ((act:thwh_adele^2^2#thwh_adele->X->X)
                            (ring_matrix_mul (adele_ring k)
                               (ring_matrix_map (adele_map k)
                                  (ring_mat2 (ring_inv k a) (ring_0 k)
                                             (ring_0 k) (ring_1 k))) g,
                             h) v0)
                          (ring_mul (adele_ring m) (adele_map m xi) u)))`;
     `alpha:A`])
   THWH_ADELIC_BOX_FOURIER_COEFFICIENT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL thwh_kbox THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   (thwh_std @ [`g:thwh_adele^2^2`; `a:A`; `h:thwh_adele`])
   THWH_THETA_LIFT_FOURIER_SUMMABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   (thwh_std @ thwh_box @ [`alpha:A`; `g:thwh_adele^2^2`])
   THWH_THETA_LIFT_WHITTAKER_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   (thwh_std @ [`g:thwh_adele^2^2`; `a:A`; `h:thwh_adele`;
                `x:thwh_adele`])
   THWH_THETA_LIFT_UNIPOTENT_FOURIER) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN THWH_IN_TAC);;

let THWH_THETA_LIFT_WHITTAKER_COEFFICIENT_AVERAGE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    hm wb n g a h alpha.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit k a /\ ring_unit (adele_ring m) h /\
        ring_matrix_det (adele_ring k) g =
        ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h) /\
        alpha IN ring_carrier k
        ==> whittaker_coefficient (adele_ring k) n
              (standard_adelic_character k)
              (theta_lift (k,m) chi s mu d (act,ev) v0)
              (adele_map k alpha) g =
            Cx(sqrt(idele_norm m h)) *
            theta_class_average m s mu d
             (\u. chi(ring_mul (adele_ring m) h u) *
                  family_sum {xi | xi IN ring_carrier m /\
                             algebra_norm (k,m) I xi = ring_mul k a alpha}
                   (\xi. ev (act
                              (ring_matrix_mul (adele_ring k)
                                 (ring_matrix_map (adele_map k)
                                    (ring_mat2 (ring_inv k a) (ring_0 k)
                                               (ring_0 k) (ring_1 k))) g,
                               h) v0)
                            (ring_mul (adele_ring m) (adele_map m xi) u)))`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  MP_TAC(ISPECL
   (thwh_std @ thwh_box @
    [`g:thwh_adele^2^2`; `a:A`; `h:thwh_adele`; `alpha:A`])
   THWH_THETA_LIFT_WHITTAKER_COEFFICIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `g:thwh_adele^2^2`; `a:A`;
                 `h:thwh_adele`] THWH_LIFT_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THWH_DATUM_POSITIVE) THEN
  ABBREV_TAC
   `t = {xi | xi IN ring_carrier (m:A ring) /\
              algebra_norm (k:A ring,m) I xi = ring_mul k a alpha}` THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET ring_carrier m` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   (thwh_std @
    [`v0:X`;
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_map (adele_map k)
           (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
        (g:thwh_adele^2^2)`;
     `h:thwh_adele`; `t:A->bool`])
   THWH_CLASS_AVERAGE_SHIFT_SUBSUM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC APSB_USUM_CMUL THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
  EXISTS_TAC `ring_carrier (m:A ring)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   (thwh_std @
    [`v0:X`;
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_map (adele_map k)
           (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k) (ring_1 k)))
        (g:thwh_adele^2^2)`;
     `h:thwh_adele`])
   THWH_CLASS_AVERAGE_SHIFT_SUMMABLE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Outside the g with determinant in k^x Nm(J(m)) the lift is 0 on n(x) g,   *)
(* and so are its Whittaker coefficients.                                    *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_UNIPOTENT_ZERO = prove
 (`!(k:A ring) (m:A ring) chi s mu d
    (act:thwh_adele^2^2#thwh_adele->X->X) ev v g x.
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        x IN ring_carrier(adele_ring k) /\
        ~(?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                ring_matrix_det (adele_ring k) g =
                ring_mul (adele_ring k) (adele_map k a)
                         (idelic_norm (k,m) I h))
        ==> theta_lift (k,m) chi s mu d (act,ev) v
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) g) = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_lift] THEN
  ASM_SIMP_TAC[THWH_UNIPOTENT_FACTS]);;

let THWH_THETA_LIFT_WHITTAKER_ZERO = prove
 (`!(k:A ring) (m:A ring) chi s mu d
    (act:thwh_adele^2^2#thwh_adele->X->X) ev v hm wb n g z.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ~(?a h. ring_unit k a /\ ring_unit (adele_ring m) h /\
                ring_matrix_det (adele_ring k) g =
                ring_mul (adele_ring k) (adele_map k a)
                         (idelic_norm (k,m) I h))
        ==> whittaker_coefficient (adele_ring k) n
              (standard_adelic_character k)
              (theta_lift (k,m) chi s mu d (act,ev) v) z g = Cx(&0)`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  REWRITE_TAC[whittaker_coefficient] THEN
  MP_TAC(ISPECL thwh_kbox THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`n:thwh_adele measure_space`;
    `\x. theta_lift (k:A ring,m:A ring) chi s mu d
            ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v
            (ring_matrix_mul (adele_ring k)
               (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                          (ring_1(adele_ring k))) g) *
         standard_adelic_character k
           (ring_neg (adele_ring k) (ring_mul (adele_ring k) z x))`;
    `\x:thwh_adele. (vec 0:complex)`] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
      `mu:thwh_adele measure_space`; `d:thwh_adele->bool`;
      `act:thwh_adele^2^2#thwh_adele->X->X`;
      `ev:X->thwh_adele->complex`; `v:X`; `g:thwh_adele^2^2`;
      `x:thwh_adele`] THWH_THETA_LIFT_UNIPOTENT_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN THWH_IN_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[MEASURE_INTEGRAL_0; COMPLEX_VEC_0]]);;

(* ------------------------------------------------------------------------- *)
(* Clause B3 for the lift: the Whittaker coefficients at the alpha in k are  *)
(* absolutely summable.                                                      *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_WHITTAKER_SUMMABLE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    hm wb n g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ?B. !t. FINITE t /\ t SUBSET ring_carrier k
                    ==> sum t
                         (\alpha.
                            norm(whittaker_coefficient (adele_ring k) n
                                   (standard_adelic_character k)
                                   (theta_lift (k,m) chi s mu d (act,ev) v0)
                                   (adele_map k alpha) g)) <= B`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  ASM_CASES_TAC
   `?a h. ring_unit (k:A ring) a /\ ring_unit (adele_ring (m:A ring)) h /\
          ring_matrix_det (adele_ring k) (g:thwh_adele^2^2) =
          ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thwh_adele`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     (thwh_std @ [`g:thwh_adele^2^2`; `a:A`; `h:thwh_adele`])
     THWH_THETA_LIFT_FOURIER_SUMMABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `B:real` THEN DISCH_TAC THEN X_GEN_TAC `t:A->bool` THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> y <= b ==> x <= b`) THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `alpha:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     (thwh_std @ thwh_box @
      [`g:thwh_adele^2^2`; `a:A`; `h:thwh_adele`; `alpha:A`])
     THWH_THETA_LIFT_WHITTAKER_COEFFICIENT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN THWH_IN_TAC;
    EXISTS_TAC `&0` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `alpha:A` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_ZERO] THEN
    MATCH_MP_TAC THWH_THETA_LIFT_WHITTAKER_ZERO THEN
    THWH_EXISTS_TAC
     [`hm:thwh_adele measure_space`; `wb:num->A`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The constant term of the lift along n(x) is 0 when chi is not fixed by    *)
(* the conjugation: only xi = 0 has norm 0, the term at 0 does not depend on *)
(* u, and the average of chi is 0 (THETA_CLASS_AVERAGE_CHARACTER).           *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_UNIPOTENT_INTEGRABLE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    hm wb n g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable n
             (\x. theta_lift (k,m) chi s mu d (act,ev) v0
                    (ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) g))`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  MATCH_MP_TAC THWH_ADELIC_BOX_INTEGRABLE_CONTINUOUS THEN
  THWH_EXISTS_TAC
   [`k:A ring`; `hm:thwh_adele measure_space`; `wb:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `theta_lift (k:A ring,m:A ring) chi s mu d
       ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0`;
    `g:thwh_adele^2^2`] THWH_CONTINUOUS_MAP_UNIPOTENT_TRANSLATE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL thwh_std THETA_LIFT_CONTINUOUS) THEN ASM_REWRITE_TAC[]);;

let THWH_THETA_LIFT_CONSTANT_TERM = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    hm wb n g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integral n
             (\x. theta_lift (k,m) chi s mu d (act,ev) v0
                    (ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) g)) = Cx(&0)`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  MP_TAC(ISPECL thwh_kbox THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `adele_map (k:A ring) (ring_0 k) = ring_0(adele_ring k) /\
    adele_map (m:A ring) (ring_0 m) = ring_0(adele_ring m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral n
     (\x. theta_lift (k:A ring,m:A ring) chi s mu d
            ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0
            (ring_matrix_mul (adele_ring k)
               (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                          (ring_1(adele_ring k))) g)) =
    whittaker_coefficient (adele_ring k) n (standard_adelic_character k)
      (theta_lift (k,m) chi s mu d (act,ev) v0)
      (adele_map k (ring_0 k)) g`
  SUBST1_TAC THENL
   [REWRITE_TAC[whittaker_coefficient] THEN
    MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> (f:thwh_adele->complex) x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
    X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:thwh_adele) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL [THWH_IN_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_NEG_0] THEN
    MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
    ASM_REWRITE_TAC[adelic_additive_character] THEN
    SIMP_TAC[COMPLEX_MUL_RID];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?a h. ring_unit (k:A ring) a /\ ring_unit (adele_ring (m:A ring)) h /\
          ring_matrix_det (adele_ring k) (g:thwh_adele^2^2) =
          ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)`
  THENL
   [ALL_TAC;
    MATCH_MP_TAC THWH_THETA_LIFT_WHITTAKER_ZERO THEN
    THWH_EXISTS_TAC
     [`hm:thwh_adele measure_space`; `wb:num->A`] THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thwh_adele`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   (thwh_std @ thwh_box @
    [`g:thwh_adele^2^2`; `a:A`; `h:thwh_adele`; `ring_0 (k:A ring)`])
   THWH_THETA_LIFT_WHITTAKER_COEFFICIENT_AVERAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING `z = Cx(&0) ==> c * z = Cx(&0)`) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{xi | xi IN ring_carrier (m:A ring) /\
          algebra_norm (k:A ring,m) I xi = ring_mul k a (ring_0 k)} =
    {ring_0 m}`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `xi:A` THEN
    MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `m:A ring`; `xi:A`]
      ALGEBRA_NORM_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    MESON_TAC[RING_0];
    ALL_TAC] THEN
  SIMP_TAC[FAMILY_SUM_FINITE; FINITE_SING; VSUM_SING] THEN
  MP_TAC(SPECL [`m:A ring`; `chi:thwh_adele->complex`; `h:thwh_adele`]
    THWH_HECKE_CHARACTER_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `e0 = (ev:X->thwh_adele->complex)
           ((act:thwh_adele^2^2#thwh_adele->X->X)
             (ring_matrix_mul (adele_ring (k:A ring))
                (ring_matrix_map (adele_map k)
                   (ring_mat2 (ring_inv k a) (ring_0 k) (ring_0 k)
                              (ring_1 k))) g,h) v0)
           (ring_0(adele_ring (m:A ring)))` THEN
  TRANS_TAC EQ_TRANS
   `theta_class_average (m:A ring) s mu d
      (\u. ((chi:thwh_adele->complex) h * e0) * chi u)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_UNIT_IN_CARRIER] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `s:A->A`; `mu:thwh_adele measure_space`;
    `d:thwh_adele->bool`; `(chi:thwh_adele->complex) h * e0`;
    `chi:thwh_adele->complex`] THAV_CLASS_AVERAGE_CMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC THAV_CLASS_FUNCTION_HECKE_CHARACTER THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `finite_order_hecke_character (m:A ring)
        (chi:thwh_adele->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING `z = Cx(&0) ==> c * z = Cx(&0)`) THEN
  MATCH_MP_TAC THETA_CLASS_AVERAGE_CHARACTER THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `y:thwh_adele` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The level lift (the sum over the transversal): the statements on its      *)
(* Whittaker coefficients and its constant term.                             *)
(* ========================================================================= *)

let THWH_TRANSVERSAL_FACTS = prove
 (`!(k:A ring) (m:A ring) s0 R.
        theta_unit_transversal (k,m) s0 R
        ==> FINITE R /\
            !t. t IN R
                ==> t IN unit_ideles_outside k {} /\
                    FST t = ring_1(infinite_adele_ring k) /\
                    ring_unit (adele_ring k) t /\
                    ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                              (ring_1(adele_ring k)) IN
                    group_carrier(general_linear_group(adele_ring k)) /\
                    ring_matrix_det (adele_ring k)
                      (ring_mat2 t (ring_0(adele_ring k))
                                 (ring_0(adele_ring k))
                                 (ring_1(adele_ring k))) = t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_unit_transversal] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:thwh_adele` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(t:thwh_adele) IN unit_ideles_outside (k:A ring) {} /\
    FST t = ring_1(infinite_adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (t:thwh_adele)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(t:thwh_adele) IN unit_ideles_outside (k:A ring) {}` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG]]);;

let THWH_LEVEL_LIFT_UNIPOTENT = prove
 (`!(k:A ring) (m:A ring) chi s mu d
    (act:thwh_adele^2^2#thwh_adele->X->X) ev v s0 R g x.
        theta_unit_transversal (k,m) s0 R /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        x IN ring_carrier(adele_ring k)
        ==> (!t. t IN R
                 ==> ring_matrix_mul (adele_ring k) g
                       (ring_mat2 t (ring_0(adele_ring k))
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) IN
                     group_carrier(general_linear_group(adele_ring k))) /\
            theta_level_lift (k,m) chi s mu d (act,ev) v R
              (ring_matrix_mul (adele_ring k)
                 (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                            (ring_1(adele_ring k))) g) =
            vsum R
             (\t. theta_lift (k,m) chi s mu d (act,ev) v
                   (ring_matrix_mul (adele_ring k)
                      (ring_mat2 (ring_1(adele_ring k)) x
                                 (ring_0(adele_ring k))
                                 (ring_1(adele_ring k)))
                      (ring_matrix_mul (adele_ring k) g
                         (ring_mat2 t (ring_0(adele_ring k))
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THWH_TRANSVERSAL_FACTS) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `g:thwh_adele^2^2`;
      `ring_mat2 (t:thwh_adele) (ring_0(adele_ring (k:A ring)))
                 (ring_0(adele_ring k)) (ring_1(adele_ring k))`]
     THWH_GL2_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[theta_level_lift] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `t:thwh_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1; RING_UNIT_IN_CARRIER] THEN
  UNDISCH_TAC
   `(g:thwh_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
  SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]);;

let THETA_LEVEL_LIFT_WHITTAKER_INTEGRABLE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    hm wb n alpha g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        alpha IN ring_carrier k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integrable n
             (\x. theta_level_lift (k,m) chi s mu d (act,ev) v0 R
                    (ring_matrix_mul (adele_ring k)
                       (ring_mat2 (ring_1(adele_ring k)) x
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k))) g) *
                  standard_adelic_character k
                    (ring_neg (adele_ring k)
                       (ring_mul (adele_ring k) (adele_map k alpha) x)))`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  MP_TAC(ISPECL
   (thwh_kbox @
    [`theta_level_lift (k:A ring,m:A ring) chi s mu d
        ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0 R`;
     `alpha:A`; `g:thwh_adele^2^2`])
   THWH_WHITTAKER_INTEGRABLE_CONTINUOUS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL (thwh_std @ [`R:thwh_adele->bool`])
    THETA_LEVEL_LIFT_CONTINUOUS) THEN
  ASM_REWRITE_TAC[]);;

let THWH_LEVEL_LIFT_WHITTAKER = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    hm wb n alpha g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        alpha IN ring_carrier k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> whittaker_coefficient (adele_ring k) n
              (standard_adelic_character k)
              (theta_level_lift (k,m) chi s mu d (act,ev) v0 R)
              (adele_map k alpha) g =
            vsum R
             (\t. whittaker_coefficient (adele_ring k) n
                    (standard_adelic_character k)
                    (theta_lift (k,m) chi s mu d (act,ev) v0)
                    (adele_map k alpha)
                    (ring_matrix_mul (adele_ring k) g
                       (ring_mat2 t (ring_0(adele_ring k))
                                  (ring_0(adele_ring k))
                                  (ring_1(adele_ring k)))))`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  REWRITE_TAC[whittaker_coefficient] THEN
  MP_TAC(ISPECL thwh_kbox THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THWH_TRANSVERSAL_FACTS) THEN
  MP_TAC(ISPECL
   [`n:thwh_adele measure_space`;
    `\(t:thwh_adele) (x:thwh_adele).
        theta_lift (k:A ring,m:A ring) chi s mu d
          ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0
          (ring_matrix_mul (adele_ring k)
             (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                        (ring_1(adele_ring k)))
             (ring_matrix_mul (adele_ring k) g
                (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                           (ring_1(adele_ring k))))) *
        standard_adelic_character k
          (ring_neg (adele_ring k)
             (ring_mul (adele_ring k) (adele_map k alpha) x))`;
    `R:thwh_adele->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:thwh_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     (thwh_std @ thwh_box @
      [`alpha:A`;
       `ring_matrix_mul (adele_ring (k:A ring)) (g:thwh_adele^2^2)
          (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))`])
     THWH_THETA_LIFT_WHITTAKER_INTEGRABLE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `g:thwh_adele^2^2`;
      `ring_mat2 (t:thwh_adele) (ring_0(adele_ring (k:A ring)))
                 (ring_0(adele_ring k)) (ring_1(adele_ring k))`]
     THWH_GL2_FACTS) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f:thwh_adele->complex) x = g x)
    ==> measure_integral m f = measure_integral m g`) THEN
  X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`; `ev:X->thwh_adele->complex`;
    `v0:X`; `s0:(A->bool)->bool`; `R:thwh_adele->bool`;
    `g:thwh_adele^2^2`; `x:thwh_adele`] THWH_LEVEL_LIFT_UNIPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN THWH_IN_TAC; SIMP_TAC[]]);;

let THETA_LEVEL_LIFT_WHITTAKER_SUMMABLE = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    hm wb n g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ?B. !t. FINITE t /\ t SUBSET ring_carrier k
                    ==> sum t
                         (\alpha.
                            norm(whittaker_coefficient (adele_ring k) n
                                   (standard_adelic_character k)
                                   (theta_level_lift (k,m) chi s mu d
                                      (act,ev) v0 R)
                                   (adele_map k alpha) g)) <= B`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THWH_TRANSVERSAL_FACTS) THEN
  SUBGOAL_THEN
   `!t. ?B. t IN R
            ==> !a. FINITE a /\ a SUBSET ring_carrier k
                    ==> sum a
                         (\alpha.
                            norm(whittaker_coefficient
                                   (adele_ring (k:A ring)) n
                                   (standard_adelic_character k)
                                   (theta_lift (k,m:A ring) chi s mu d
                                     ((act:thwh_adele^2^2#thwh_adele->X->X),
                                      ev) v0)
                                   (adele_map k alpha)
                                   (ring_matrix_mul (adele_ring k) g
                                      (ring_mat2 (t:thwh_adele)
                                         (ring_0(adele_ring k))
                                         (ring_0(adele_ring k))
                                         (ring_1(adele_ring k)))))) <= B`
  MP_TAC THENL
   [X_GEN_TAC `t:thwh_adele` THEN
    ASM_CASES_TAC `(t:thwh_adele) IN R` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     (thwh_std @ thwh_box @
      [`ring_matrix_mul (adele_ring (k:A ring)) (g:thwh_adele^2^2)
          (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))`])
     THWH_THETA_LIFT_WHITTAKER_SUMMABLE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `g:thwh_adele^2^2`;
      `ring_mat2 (t:thwh_adele) (ring_0(adele_ring (k:A ring)))
                 (ring_0(adele_ring k)) (ring_1(adele_ring k))`]
     THWH_GL2_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:thwh_adele->real`) THEN
  EXISTS_TAC `sum R (B:thwh_adele->real)` THEN
  X_GEN_TAC `a:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum a
     (\alpha.
        sum R
         (\t. norm(whittaker_coefficient (adele_ring (k:A ring)) n
                     (standard_adelic_character k)
                     (theta_lift (k,m:A ring) chi s mu d
                        ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0)
                     (adele_map k alpha)
                     (ring_matrix_mul (adele_ring k) g
                        (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                           (ring_0(adele_ring k))
                           (ring_1(adele_ring k)))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `alpha:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     (thwh_std @ [`R:thwh_adele->bool`] @ thwh_box @
      [`alpha:A`; `g:thwh_adele^2^2`]) THWH_LEVEL_LIFT_WHITTAKER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN THWH_IN_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_NORM THEN ASM_REWRITE_TAC[];
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[]]);;

let THETA_LEVEL_LIFT_CONSTANT_TERM = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    hm wb n g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        theta_unit_transversal (k,m) s0 R /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> constant_term (general_linear_group (adele_ring k)) n
              (\x. ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                             (ring_1(adele_ring k)))
              (theta_level_lift (k,m) chi s mu d (act,ev) v0 R) g =
            Cx(&0)`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  REWRITE_TAC[constant_term;
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  MP_TAC(ISPECL thwh_kbox THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THWH_TRANSVERSAL_FACTS) THEN
  SUBGOAL_THEN
   `!t. t IN R
        ==> ring_matrix_mul (adele_ring (k:A ring)) (g:thwh_adele^2^2)
              (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))) IN
            group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `g:thwh_adele^2^2`;
      `ring_mat2 (t:thwh_adele) (ring_0(adele_ring (k:A ring)))
                 (ring_0(adele_ring k)) (ring_1(adele_ring k))`]
     THWH_GL2_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n:thwh_adele measure_space`;
    `\(t:thwh_adele) (x:thwh_adele).
        theta_lift (k:A ring,m:A ring) chi s mu d
          ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0
          (ring_matrix_mul (adele_ring k)
             (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                        (ring_1(adele_ring k)))
             (ring_matrix_mul (adele_ring k) g
                (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                           (ring_1(adele_ring k)))))`;
    `R:thwh_adele->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:thwh_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     (thwh_std @ thwh_box @
      [`ring_matrix_mul (adele_ring (k:A ring)) (g:thwh_adele^2^2)
          (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))`])
     THWH_THETA_LIFT_UNIPOTENT_INTEGRABLE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `vsum R
     (\t. measure_integral n
           (\x. theta_lift (k:A ring,m:A ring) chi s mu d
                  ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0
                  (ring_matrix_mul (adele_ring k)
                     (ring_mat2 (ring_1(adele_ring k)) x
                                (ring_0(adele_ring k))
                                (ring_1(adele_ring k)))
                     (ring_matrix_mul (adele_ring k) g
                        (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                                   (ring_0(adele_ring k))
                                   (ring_1(adele_ring k))))))) =
    Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `t:thwh_adele` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL
     (thwh_std @ thwh_box @
      [`ring_matrix_mul (adele_ring (k:A ring)) (g:thwh_adele^2^2)
          (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                     (ring_0(adele_ring k)) (ring_1(adele_ring k)))`])
     THWH_THETA_LIFT_CONSTANT_TERM) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    EXISTS_TAC `y:thwh_adele` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f:thwh_adele->complex) x = g x)
    ==> measure_integral m f = measure_integral m g`) THEN
  X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:thwh_adele->complex`; `s:A->A`;
    `mu:thwh_adele measure_space`; `d:thwh_adele->bool`;
    `act:thwh_adele^2^2#thwh_adele->X->X`; `ev:X->thwh_adele->complex`;
    `v0:X`; `s0:(A->bool)->bool`; `R:thwh_adele->bool`;
    `g:thwh_adele^2^2`; `x:thwh_adele`] THWH_LEVEL_LIFT_UNIPOTENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN THWH_IN_TAC; SIMP_TAC[]]);;

(* ========================================================================= *)
(* The level lift is not identically 0.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The partial theta sum over the xi in m of a given norm is a class         *)
(* function of the idele of norm 1.                                          *)
(* ------------------------------------------------------------------------- *)

let THWH_NORM_FIBRE_SUM_CLASS_FUNCTION = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 v y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        v IN S
        ==> theta_class_function (k,m)
             (\u. family_sum {xi | xi IN ring_carrier m /\
                             algebra_norm (k,m) I xi = y}
                   (\xi. ev v (ring_mul (adele_ring m) (adele_map m xi) u)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_class_function] THEN
  ABBREV_TAC
   `t = {xi | xi IN ring_carrier (m:A ring) /\
              algebra_norm (k:A ring,m) I xi = y}` THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET ring_carrier m` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL (thwh_dat @ [`v:X`; `t:A->bool`])
      THSM_THETA_SHIFT_SUBSUM_CONTINUOUS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `u:thwh_adele`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THWH_ALGEBRA_NORM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (m:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier m /\ ~(c = ring_0 m)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (m:A ring) c` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (ring_mul m (c:A)) t = t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
    CONJ_TAC THEN X_GEN_TAC `xi:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[RING_MUL; RING_MUL_LID; ALGEBRA_TRACE_NORM_IN_CARRIER];
      EXISTS_TAC `ring_mul m (ring_inv m c) (xi:A)` THEN
      SUBGOAL_THEN
       `algebra_norm (k:A ring,m:A ring) I (ring_inv m c) = ring_1 k`
      ASSUME_TAC THENL
       [TRANS_TAC EQ_TRANS
         `algebra_norm (k:A ring,m:A ring) I
            (ring_mul m (ring_inv m c) c)` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_INV; RING_MUL_RID;
                       ALGEBRA_TRACE_NORM_IN_CARRIER];
          SUBGOAL_THEN `ring_mul m (ring_inv m c) (c:A) = ring_1 m`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[FIELD_MUL_LINV]; ASM_REWRITE_TAC[]]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_ASSOC; FIELD_MUL_RINV;
                   RING_MUL_LID; ALGEBRA_TRACE_NORM_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_mul m (c:A)`; `t:A->bool`;
    `\xi. (ev:X->thwh_adele->complex) v
            (ring_mul (adele_ring (m:A ring)) (adele_map m xi) u)`]
   FAMILY_SUM_REINDEX) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `x':A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    THWH_EXISTS_TAC [`m:A ring`; `c:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN THWH_IN_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC APSB_USUM_EQ THEN X_GEN_TAC `xi:A` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(xi:A) IN ring_carrier m` ASSUME_TAC THENL
   [THWH_IN_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  MATCH_MP_TAC THWH_RING_ALG_1 THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER; RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The lift is right invariant under dg(t) for a unit idele t of k with      *)
(* infinite part 1 that is the norm of such an idele of m.                   *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_LEVEL_SHIFT = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 g t e.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        t IN unit_ideles_outside k {} /\
        FST t = ring_1(infinite_adele_ring k) /\
        e IN unit_ideles_outside m {} /\
        FST e = ring_1(infinite_adele_ring m) /\
        idelic_norm (k,m) I e = t
        ==> theta_lift (k,m) chi s mu d (act,ev) v0
              (ring_matrix_mul (adele_ring k) g
                 (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                            (ring_1(adele_ring k)))) =
            theta_lift (k,m) chi s mu d (act,ev) v0 g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   (thwh_std @
    [`g:thwh_adele^2^2`;
     `ring_mat2 (t:thwh_adele) (ring_0(adele_ring (k:A ring)))
                (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
     `e:thwh_adele`]) THETA_LIFT_LEVEL_NORM_INVARIANT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ADELIC_LEVEL_ONE_FINITE_DIAG THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `t:thwh_adele`]
      IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    UNDISCH_TAC `(t:thwh_adele) IN unit_ideles_outside (k:A ring) {}` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The Whittaker coefficient of the lift at alpha = 1, g = 1 is real and     *)
(* positive: it is the average of u |-> the sum over the c in m of norm 1 of *)
(* chi(c u) * ev v0 (c u), which is not negative by K12 and positive at 1.   *)
(* ------------------------------------------------------------------------- *)

let THWH_THETA_LIFT_WHITTAKER_ONE_POS = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    hm wb n.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb))
        ==> real(whittaker_coefficient (adele_ring k) n
                   (standard_adelic_character k)
                   (theta_lift (k,m) chi s mu d (act,ev) v0)
                   (adele_map k (ring_1 k)) (ring_matrix_1(adele_ring k))) /\
            &0 < Re(whittaker_coefficient (adele_ring k) n
                      (standard_adelic_character k)
                      (theta_lift (k,m) chi s mu d (act,ev) v0)
                      (adele_map k (ring_1 k))
                      (ring_matrix_1(adele_ring k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN THWH_BOX_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `adele_map (k:A ring) (ring_1 k) = ring_1(adele_ring k) /\
    adele_map k (ring_0 k) = ring_0(adele_ring k) /\
    adele_map (m:A ring) (ring_1 m) = ring_1(adele_ring m)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THWH_ALGEBRA_NORM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "n0") STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THSM_IDELIC_NORM_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THWH_DATUM_POSITIVE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THSM_DATUM_ACT) THEN
  SUBGOAL_THEN
   `(ring_matrix_1(adele_ring (k:A ring)):thwh_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_1; RING_MATRIX_DET_1;
                RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (thwh_std @ thwh_box @
    [`ring_matrix_1(adele_ring (k:A ring)):thwh_adele^2^2`;
     `ring_1 (k:A ring)`; `ring_1(adele_ring (m:A ring))`;
     `ring_1 (k:A ring)`])
   THWH_THETA_LIFT_WHITTAKER_COEFFICIENT_AVERAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_UNIT_1; RING_1; RING_MATRIX_DET_1] THEN
    SIMP_TAC[RING_MUL_LID; RING_1];
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[THSM_IDELE_NORM_1; SQRT_1; COMPLEX_MUL_LID; RING_MUL_LID;
               RING_1; RING_INV_1] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_map (adele_map k)
         (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (ring_1 k)))
      (ring_matrix_1(adele_ring k)) =
    (ring_matrix_1(adele_ring k):thwh_adele^2^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
    ASM_REWRITE_TAC[GSYM RING_MATRIX_1_MAT2] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_LID THEN REWRITE_TAC[RING_MATRIX_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = {xi | xi IN ring_carrier (m:A ring) /\
              algebra_norm (k:A ring,m) I xi = ring_1 k}` THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET ring_carrier m /\ ring_1 m IN t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_1(adele_ring (k:A ring)):thwh_adele^2^2,
     ring_1(adele_ring (m:A ring))) IN theta_pairs (k,m)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM; RING_UNIT_1;
                    RING_MATRIX_DET_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_character (m:A ring) chi` ASSUME_TAC THENL
   [UNDISCH_TAC
     `finite_order_hecke_character (m:A ring)
        (chi:thwh_adele->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HECKE_CHARACTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `!xi u. xi IN t /\ ring_unit (adele_ring (m:A ring)) u /\
           idelic_norm (k:A ring,m) I u = ring_1(adele_ring k)
           ==> ring_unit (adele_ring m)
                 (ring_mul (adele_ring m) (adele_map m xi) u) /\
               idelic_norm (k,m) I
                 (ring_mul (adele_ring m) (adele_map m xi) u) =
               ring_1(adele_ring k) /\
               (chi:thwh_adele->complex)
                 (ring_mul (adele_ring m) (adele_map m xi) u) = chi u`
  (LABEL_TAC "tu") THENL
   [MAP_EVERY X_GEN_TAC [`xi:A`; `u:thwh_adele`] THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit (m:A ring) xi` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD] THEN
      USE_THEN "n0" (MP_TAC o SPEC `xi:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIELD_NONTRIVIAL THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring (m:A ring)) (adele_map m xi) /\
      adele_map m xi IN principal_ideles m`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP] THEN
      REWRITE_TAC[principal_ideles] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; COMPLEX_MUL_LID] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`adele_map (m:A ring) xi`; `u:thwh_adele`] o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `Jf = \u. (chi:thwh_adele->complex) u *
            family_sum t
             (\xi. (ev:X->thwh_adele->complex)
                     ((act:thwh_adele^2^2#thwh_adele->X->X)
                        (ring_matrix_1(adele_ring (k:A ring)),
                         ring_1(adele_ring (m:A ring))) v0)
                     (ring_mul (adele_ring m) (adele_map m xi) u))` THEN
  SUBGOAL_THEN
   `theta_class_average (m:A ring) s mu d
     (\u. (chi:thwh_adele->complex)
            (ring_mul (adele_ring m) (ring_1(adele_ring m)) u) *
          family_sum t
           (\xi. (ev:X->thwh_adele->complex)
                   ((act:thwh_adele^2^2#thwh_adele->X->X)
                      (ring_matrix_1(adele_ring (k:A ring)),
                       ring_1(adele_ring m)) v0)
                   (ring_mul (adele_ring m) (adele_map m xi) u))) =
    theta_class_average m s mu d Jf`
  SUBST1_TAC THENL
   [MATCH_MP_TAC THAV_CLASS_AVERAGE_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    EXPAND_TAC "Jf" THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_LID THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. ring_unit (adele_ring (m:A ring)) u /\
        idelic_norm (k:A ring,m) I u = ring_1(adele_ring k)
        ==> family_summable t
             (\xi. (chi:thwh_adele->complex)
                     (ring_mul (adele_ring m) (adele_map m xi) u) *
                   (ev:X->thwh_adele->complex) v0
                     (ring_mul (adele_ring m) (adele_map m xi) u)) /\
            (Jf:thwh_adele->complex) u =
            family_sum t
             (\xi. chi(ring_mul (adele_ring m) (adele_map m xi) u) *
                   ev v0 (ring_mul (adele_ring m) (adele_map m xi) u))`
  (LABEL_TAC "Jf") THENL
   [X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     (thwh_dat @
      [`v0:X`;
       `(ring_matrix_1(adele_ring (k:A ring)):thwh_adele^2^2,
         ring_1(adele_ring (m:A ring)))`;
       `u:thwh_adele`; `t:A->bool`])
     THSM_THETA_TRANSLATE_SUBSUM_NORM_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`t:A->bool`;
      `\xi. (ev:X->thwh_adele->complex)
              ((act:thwh_adele^2^2#thwh_adele->X->X)
                 (ring_matrix_1(adele_ring (k:A ring)),
                  ring_1(adele_ring (m:A ring))) v0)
              (ring_mul (adele_ring m) (adele_map m xi) u)`;
      `\xi. (chi:thwh_adele->complex)
              (ring_mul (adele_ring (m:A ring)) (adele_map m xi) u) *
            (ev:X->thwh_adele->complex) v0
              (ring_mul (adele_ring m) (adele_map m xi) u)`;
      `(chi:thwh_adele->complex) u`] USUM_COMPLEX_LMUL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `xi:A` THEN DISCH_TAC THEN
      USE_THEN "tu" (MP_TAC o SPECL [`xi:A`; `u:thwh_adele`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       (thwh_dat @
        [`v0:X`;
         `ring_mul (adele_ring (m:A ring)) (adele_map m xi)
                   (u:thwh_adele)`])
       THSM_DATUM_UNIT_PAIR) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      EXPAND_TAC "Jf" THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC THETA_CLASS_AVERAGE_POS THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "Jf" THEN MATCH_MP_TAC THAV_CLASS_FUNCTION_MUL THEN
    ASM_SIMP_TAC[THAV_CLASS_FUNCTION_HECKE_CHARACTER] THEN
    EXPAND_TAC "t" THEN
    MP_TAC(ISPECL
     (thwh_dat @
      [`(act:thwh_adele^2^2#thwh_adele->X->X)
          (ring_matrix_1(adele_ring (k:A ring)),
           ring_1(adele_ring (m:A ring))) v0`;
       `ring_1 (k:A ring)`]) THWH_NORM_FIBRE_SUM_CLASS_FUNCTION) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `u:thwh_adele` THEN STRIP_TAC THEN
    USE_THEN "Jf" (MP_TAC o SPEC `u:thwh_adele`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`t:A->bool`;
      `\xi. (chi:thwh_adele->complex)
              (ring_mul (adele_ring (m:A ring)) (adele_map m xi) u) *
            (ev:X->thwh_adele->complex) v0
              (ring_mul (adele_ring m) (adele_map m xi) u)`]
     THWH_USUM_REAL_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `xi:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    USE_THEN "Jf" (MP_TAC o SPEC `ring_1(adele_ring (m:A ring))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`t:A->bool`;
      `\xi. (chi:thwh_adele->complex)
              (ring_mul (adele_ring (m:A ring)) (adele_map m xi)
                        (ring_1(adele_ring m))) *
            (ev:X->thwh_adele->complex) v0
              (ring_mul (adele_ring m) (adele_map m xi)
                        (ring_1(adele_ring m)))`]
     THWH_USUM_REAL_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `xi:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_UNIT_1];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (m:A ring)` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> x <= y ==> &0 < y`) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1] THEN
    SUBGOAL_THEN
     `(chi:thwh_adele->complex) (ring_1(adele_ring (m:A ring))) = Cx(&1)`
     (fun th -> ASM_REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[principal_ideles] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `ring_1 (m:A ring)` THEN REWRITE_TAC[RING_UNIT_1] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Whittaker coefficient of the lift at alpha = 1 and g = dg(t), t a     *)
(* unit idele of k with infinite part 1: it is the one at g = 1 if t is the  *)
(* norm of a unit idele of m with infinite part 1, and 0 otherwise (if t =   *)
(* a * Nm h and N(xi) = a, then t = Nm(xi h) is the norm of an idele, hence  *)
(* of a unit idele: IDELIC_NORM_UNIT_IDELES).                                *)
(* ------------------------------------------------------------------------- *)

let THWH_WHITTAKER_TRANSVERSAL_NORM = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    hm wb n t e z.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        t IN unit_ideles_outside k {} /\
        FST t = ring_1(infinite_adele_ring k) /\
        e IN unit_ideles_outside m {} /\
        FST e = ring_1(infinite_adele_ring m) /\
        idelic_norm (k,m) I e = t
        ==> whittaker_coefficient (adele_ring k) n
              (standard_adelic_character k)
              (theta_lift (k,m) chi s mu d (act,ev) v0) z
              (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                         (ring_1(adele_ring k))) =
            whittaker_coefficient (adele_ring k) n
              (standard_adelic_character k)
              (theta_lift (k,m) chi s mu d (act,ev) v0) z
              (ring_matrix_1(adele_ring k))`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  REWRITE_TAC[whittaker_coefficient] THEN
  MP_TAC(ISPECL thwh_kbox THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC(SMT[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f:thwh_adele->complex) x = g x)
    ==> measure_integral m f = measure_integral m g`) THEN
  X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(x:thwh_adele) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL [THWH_IN_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `x:thwh_adele`]
    THWH_RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_mat2 (ring_1(adele_ring k)) (x:thwh_adele)
                 (ring_0(adele_ring k)) (ring_1(adele_ring k)))
      (ring_matrix_1(adele_ring k)) =
    ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
              (ring_1(adele_ring k))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (thwh_std @
    [`ring_mat2 (ring_1(adele_ring (k:A ring))) (x:thwh_adele)
                (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
     `t:thwh_adele`; `e:thwh_adele`]) THWH_THETA_LIFT_LEVEL_SHIFT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let THWH_WHITTAKER_TRANSVERSAL_ZERO = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0
    hm wb n t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        t IN unit_ideles_outside k {} /\
        FST t = ring_1(infinite_adele_ring k) /\
        ~(?e. e IN unit_ideles_outside m {} /\
              FST e = ring_1(infinite_adele_ring m) /\
              idelic_norm (k,m) I e = t)
        ==> whittaker_coefficient (adele_ring k) n
              (standard_adelic_character k)
              (theta_lift (k,m) chi s mu d (act,ev) v0)
              (adele_map k (ring_1 k))
              (ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                         (ring_1(adele_ring k))) = Cx(&0)`,
  REPEAT STRIP_TAC THEN THWH_BOX_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (t:thwh_adele)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(t:thwh_adele) IN unit_ideles_outside (k:A ring) {}` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (t:thwh_adele) (ring_0(adele_ring (k:A ring)))
              (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG]; ALL_TAC] THEN
  ASM_CASES_TAC
   `?a h. ring_unit (k:A ring) a /\ ring_unit (adele_ring (m:A ring)) h /\
          ring_matrix_det (adele_ring k)
            (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                       (ring_0(adele_ring k)) (ring_1(adele_ring k))) =
          ring_mul (adele_ring k) (adele_map k a) (idelic_norm (k,m) I h)`
  THENL
   [ALL_TAC;
    MATCH_MP_TAC THWH_THETA_LIFT_WHITTAKER_ZERO THEN
    THWH_EXISTS_TAC
     [`hm:thwh_adele measure_space`; `wb:num->A`] THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `h:thwh_adele`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   (thwh_std @ thwh_box @
    [`ring_mat2 (t:thwh_adele) (ring_0(adele_ring (k:A ring)))
                (ring_0(adele_ring k)) (ring_1(adele_ring k))`;
     `a:A`; `h:thwh_adele`; `ring_1 (k:A ring)`])
   THWH_THETA_LIFT_WHITTAKER_COEFFICIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `{xi | xi IN ring_carrier (m:A ring) /\
          algebra_norm (k:A ring,m) I xi = ring_mul k a (ring_1 k)} = {}`
   (fun th -> SIMP_TAC[th; FAMILY_SUM_FINITE; FINITE_EMPTY; VSUM_CLAUSES;
                       COMPLEX_VEC_0]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  X_GEN_TAC `xi:A` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RID] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THWH_ALGEBRA_NORM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "n0") STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_unit (m:A ring) xi` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD] THEN
    USE_THEN "n0" (MP_TAC o SPEC `xi:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_unit (k:A ring) a` THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idelic_norm (k:A ring,m:A ring) I
      (ring_mul (adele_ring m) (adele_map m xi) h) = (t:thwh_adele)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_mul (adele_ring (k:A ring)) (adele_map k a)
               (idelic_norm (k,m:A ring) I h)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
        GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
      ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o
        SPECL [`adele_map (m:A ring) xi`; `h:thwh_adele`] o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_UNIT_ADELE_MAP];
      MP_TAC(ISPECL [`adele_ring (k:A ring)`; `t:thwh_adele`]
        IN_GENERAL_LINEAR_GROUP_MAT2_DIAG) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `t:thwh_adele`;
    `ring_mul (adele_ring (m:A ring)) (adele_map m xi) (h:thwh_adele)`]
   IDELIC_NORM_UNIT_IDELES) THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_ADELE_MAP]);;

(* ------------------------------------------------------------------------- *)
(* THETA_LEVEL_LIFT_NONZERO: the Whittaker coefficient of the level lift at  *)
(* alpha = 1, g = 1 (for some Haar measure and some integral basis) is a sum *)
(* over the transversal of numbers that are 0 or the positive coefficient of *)
(* the lift, and the latter occurs at the t that represents the class of 1.  *)
(* ------------------------------------------------------------------------- *)

let THETA_LEVEL_LIFT_NONZERO = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        real_embeddings k = {} /\ finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group (adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R
        ==> ?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
                ~(theta_level_lift (k,m) chi s mu d (act,ev) v0 R g =
                  Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` ADELE_RING_HAAR_EXISTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `hm:thwh_adele measure_space`) THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_FREE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `wb:num->A`) THEN
  ABBREV_TAC
   `n = measure_scale (inv(measure_value hm (adelic_box (k:A ring) wb)))
                      (restrict_measure hm (adelic_box k wb))` THEN
  REWRITE_TAC[MESON[]
   `(?g:thwh_adele^2^2. P g /\ ~Q g) <=> ~(!g. P g ==> Q g)`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL thwh_kbox THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THWH_TRANSVERSAL_FACTS) THEN
  SUBGOAL_THEN
   `(ring_matrix_1(adele_ring (k:A ring)):thwh_adele^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_1; RING_MATRIX_DET_1;
                RING_UNIT_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `w1 = whittaker_coefficient (adele_ring (k:A ring)) n
           (standard_adelic_character k)
           (theta_lift (k,m:A ring) chi s mu d
              ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0)
           (adele_map k (ring_1 k)) (ring_matrix_1(adele_ring k))` THEN
  MP_TAC(ISPECL (thwh_std @ thwh_box) THWH_THETA_LIFT_WHITTAKER_ONE_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   (thwh_std @ [`R:thwh_adele->bool`] @ thwh_box @
    [`ring_1 (k:A ring)`;
     `ring_matrix_1(adele_ring (k:A ring)):thwh_adele^2^2`])
   THWH_LEVEL_LIFT_WHITTAKER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `whittaker_coefficient (adele_ring (k:A ring)) n
      (standard_adelic_character k)
      (theta_level_lift (k,m:A ring) chi s mu d
         ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0 R)
      (adele_map k (ring_1 k)) (ring_matrix_1(adele_ring k)) = Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[whittaker_coefficient] THEN
    MP_TAC(ISPECL
     [`n:thwh_adele measure_space`;
      `\x. theta_level_lift (k:A ring,m:A ring) chi s mu d
             ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0 R
             (ring_matrix_mul (adele_ring k)
                (ring_mat2 (ring_1(adele_ring k)) x (ring_0(adele_ring k))
                           (ring_1(adele_ring k)))
                (ring_matrix_1(adele_ring k))) *
           standard_adelic_character k
             (ring_neg (adele_ring k)
                (ring_mul (adele_ring k) (adele_map k (ring_1 k)) x))`;
      `\x:thwh_adele. (vec 0:complex)`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `x:thwh_adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `theta_level_lift (k:A ring,m:A ring) chi s mu d
          ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0 R
          (ring_matrix_mul (adele_ring k)
             (ring_mat2 (ring_1(adele_ring k)) (x:thwh_adele)
                        (ring_0(adele_ring k)) (ring_1(adele_ring k)))
             (ring_matrix_1(adele_ring k))) = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_VEC_0]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`adele_ring (k:A ring)`; `x:thwh_adele`;
        `ring_matrix_1(adele_ring (k:A ring)):thwh_adele^2^2`]
       THWH_UNIPOTENT_FACTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN THWH_IN_TAC; SIMP_TAC[]];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[MEASURE_INTEGRAL_0; COMPLEX_VEC_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN R
        ==> ring_matrix_mul (adele_ring (k:A ring))
              (ring_matrix_1(adele_ring k))
              (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring k))) =
            ring_mat2 t (ring_0(adele_ring k)) (ring_0(adele_ring k))
                      (ring_1(adele_ring k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
  ASM_SIMP_TAC[RE_VSUM; RE_CX] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(&0 = x)`) THEN
  SUBGOAL_THEN
   `!t. t IN R
        ==> &0 <= Re(whittaker_coefficient (adele_ring (k:A ring)) n
                       (standard_adelic_character k)
                       (theta_lift (k,m:A ring) chi s mu d
                          ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0)
                       (adele_map k (ring_1 k))
                       (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                          (ring_0(adele_ring k)) (ring_1(adele_ring k)))) /\
            ((?e. e IN unit_ideles_outside m {} /\
                  FST e = ring_1(infinite_adele_ring m) /\
                  idelic_norm (k,m) I e = t)
             ==> whittaker_coefficient (adele_ring k) n
                   (standard_adelic_character k)
                   (theta_lift (k,m) chi s mu d (act,ev) v0)
                   (adele_map k (ring_1 k))
                   (ring_mat2 t (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (ring_1(adele_ring k))) = w1)`
  (LABEL_TAC "wt") THENL
   [X_GEN_TAC `t:thwh_adele` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT
     `(p ==> q) /\ ((p ==> q) ==> r) ==> r /\ (p ==> q)`) THEN
    CONJ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `e:thwh_adele` STRIP_ASSUME_TAC) THEN
      EXPAND_TAC "w1" THEN
      MP_TAC(ISPECL
       (thwh_std @ thwh_box @
        [`t:thwh_adele`; `e:thwh_adele`;
         `adele_map (k:A ring) (ring_1 k)`])
       THWH_WHITTAKER_TRANSVERSAL_NORM) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_CASES_TAC
       `?e. e IN unit_ideles_outside (m:A ring) {} /\
            FST e = ring_1(infinite_adele_ring m) /\
            idelic_norm (k:A ring,m) I e = (t:thwh_adele)`
      THEN ASM_REWRITE_TAC[] THENL
       [DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        MP_TAC(ISPECL (thwh_std @ thwh_box @ [`t:thwh_adele`])
          THWH_WHITTAKER_TRANSVERSAL_ZERO) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RE_CX; REAL_LE_REFL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t1. t1 IN R /\
         ?e. e IN unit_ideles_outside (m:A ring) {} /\
             FST e = ring_1(infinite_adele_ring m) /\
             idelic_norm (k:A ring,m) I e = (t1:thwh_adele)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `theta_unit_transversal (k:A ring,m:A ring) s0 R` THEN
    REWRITE_TAC[theta_unit_transversal] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1(adele_ring (k:A ring))` o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[THWH_UNIT_IDELES_ONE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [EXISTS_UNIQUE_THM]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t1:thwh_adele` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `e1:thwh_adele`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit (adele_ring (m:A ring)) (e1:thwh_adele)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(e1:thwh_adele) IN unit_ideles_outside (m:A ring) {}` THEN
      SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `e1:thwh_adele` o
      MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `e1:thwh_adele` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (t1:thwh_adele)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (adele_ring (k:A ring))
        (idelic_norm (k,m:A ring) I e1) = (t1:thwh_adele)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_LINV_UNIQUE THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `t1:thwh_adele`;
      `ring_inv (adele_ring (m:A ring)) (e1:thwh_adele)`]
     IDELIC_NORM_UNIT_IDELES) THEN
    ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC
   `sum {t1:thwh_adele}
     (\t. Re(whittaker_coefficient (adele_ring (k:A ring)) n
               (standard_adelic_character k)
               (theta_lift (k,m:A ring) chi s mu d
                  ((act:thwh_adele^2^2#thwh_adele->X->X),ev) v0)
               (adele_map k (ring_1 k))
               (ring_mat2 (t:thwh_adele) (ring_0(adele_ring k))
                  (ring_0(adele_ring k)) (ring_1(adele_ring k)))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUM_SING] THEN
    USE_THEN "wt" (MP_TAC o SPEC `t1:thwh_adele`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ANTS_TAC THENL
     [EXISTS_TAC `e:thwh_adele` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_DIFF] THEN
    X_GEN_TAC `t:thwh_adele` THEN STRIP_TAC THEN
    USE_THEN "wt" (MP_TAC o SPEC `t:thwh_adele`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

remove_type_abbrev "thwh_adele";;

the_interface := thetawhittaker_saved_interface;;
