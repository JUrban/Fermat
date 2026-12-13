(* ========================================================================= *)
(* Lattice sums of Gaussian majorants uniform in the idele, and Poisson      *)
(* summation for tensors on two copies of the adeles of a number field k     *)
(* (Langlands-Tunnell).                                                      *)
(*                                                                           *)
(* Notation of this header: A = adele_ring k, |u| = idele_norm k u for an    *)
(* idele u (a unit of A), |x|^2 = the sum over the complex embeddings e of k *)
(* of norm(FST x e) pow 2 for an adele x, O^ = integral_finite_adeles        *)
(* (ring_of_integers k). A Gaussian majorant is a pair (c,h) with c > 0 and  *)
(* h >= 0 on the finite adeles such that (\y. Cx(h y)) is schwartz_bruhat;   *)
(* its value at x is exp(--c * |x|^2) * h(SND x). The Gaussian tensor with   *)
(* parameters c > 0, d a finite idele and p a finite adele is                *)
(* x |-> Cx(exp(--c * |x|^2)) * (the indicator of SND x in p + d O^). The    *)
(* Fourier transform of f for a character psi and a Haar measure m is        *)
(* w |-> measure_integral m (\v. psi(--(v * w)) * f v).                      *)
(*                                                                           *)
(* The main statements:                                                      *)
(*                                                                           *)
(* ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND                                *)
(*     For f in adelic_schwartz_bruhat k the finite partial sums over a in k *)
(*     of norm(f(x + a)) are bounded by one constant for all adeles x.       *)
(* ADELIC_GAUSSIAN_LATTICE_SUM_IDELE_BOUND                                   *)
(*     For a Gaussian majorant the finite partial sums over a in k of its    *)
(*     values at (a + x) * u are at most b * (1 + inv |u|), for all adeles x *)
(*     and all ideles u.                                                     *)
(* ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND                           *)
(*     For r >= 1 the finite partial sums over the nonzero a in k of its     *)
(*     values at a * u are at most b * |u| rpow (--r).                       *)
(* ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_PAIR                             *)
(*     For f1, f2 in adelic_schwartz_bruhat k, an adele x0 and ideles u1,    *)
(*     u2: the sum over (a1,a2) in k x k of f1(a1 * u1) * f2((a1 * x0 + a2)  *)
(*     * u2) is inv(vol) pow 2 * inv(|u1| * |u2|) times the sum over         *)
(*     (b1,b2) of the transform of f1 at (b1 - b2 * x0) / u1 times the       *)
(*     transform of f2 at b2 / u2; both families are summable. Here vol is   *)
(*     the measure of the adelic box of an integral basis.                   *)
(* SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR                              *)
(*     The indicator of a coset p + d O^ is schwartz_bruhat.                 *)
(* ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT                                    *)
(*     A Gaussian tensor is in adelic_schwartz_bruhat k.                     *)
(* ADELIC_GAUSSIAN_TENSOR_FOURIER_MAJORANT                                   *)
(*     The transform of a Gaussian tensor is bounded by a Gaussian majorant. *)
(* ADELIC_GAUSSIAN_TENSOR_INTEGRAL                                           *)
(*     The integral of a Gaussian tensor does not depend on the coset.       *)
(* ADELIC_GAUSSIAN_TENSOR_PAIR_MAXIMAL_COMPACT                               *)
(*     For kp in adelic_maximal_compact k the product of two Gaussian        *)
(*     tensors (the same c and d) at the two entries of (x,y) kp is the      *)
(*     product of two Gaussian tensors at x and y, with cosets from a finite *)
(*     list that does not depend on kp.                                      *)
(*                                                                           *)
(* General lemmas, in the section before the Poisson summation for tensors:  *)
(*                                                                           *)
(* SCHWARTZ_BRUHAT_MUL_LOCALLY_CONSTANT                                      *)
(*     A Schwartz-Bruhat function times a function all of whose preimages    *)
(*     are open is Schwartz-Bruhat.                                          *)
(* ADELIC_SCHWARTZ_BRUHAT_MUL_CHARACTER                                      *)
(*     For f in adelic_schwartz_bruhat k, an adelic additive character psi   *)
(*     and an adele z0 the function x |-> f x * psi(x * z0) is in            *)
(*     adelic_schwartz_bruhat k.                                             *)
(*                                                                           *)
(* The routes are described at the head of each section. Loading: the needs  *)
(* lines below in this order (thetasum.ml first: its chain contains          *)
(* 100/fourier.ml, which loads only early); the file sets its numeral        *)
(* priorities and restores the interface at its end. One block of lemmas     *)
(* (before the transform of the Gaussian tensor; thirteen of its lemmas      *)
(* stand before the multiplication by a character) is a renamed copy of      *)
(* local lemmas of FLT/adelicinversion.ml and is read with the numeral       *)
(* priorities of that file.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below       *)
(* them do not load with it. The value on entry is put back at the end of    *)
(* the file; the text of this file is read with the flag on.                 *)
(* ------------------------------------------------------------------------- *)

let cbd_rs_lattice_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
needs "Multivariate/realanalysis_lemmas.ml";;
type_invention_error := true;;

let cbd_rs_lattice_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Type abbreviations of this file (removed at its end): the adeles and the  *)
(* finite adeles of a ring on the type A.                                    *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("rst_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rst_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

new_type_abbrev("rst_ms",`:(J->real)#(J->complex)`);;

(* ========================================================================= *)
(* Topological rings and Schwartz-Bruhat functions.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In a topological ring a translation and the multiplication by a unit are  *)
(* homeomorphisms (with their inverses). These are the local lemmas          *)
(* APT_TOPOLOGICAL_RING_TRANSLATE and APT_TOPOLOGICAL_RING_MUL_UNIT of       *)
(* FLT/adelicschwartz.ml, word for word.                                     *)
(* ------------------------------------------------------------------------- *)

let TOPOLOGICAL_RING_TRANSLATE_HOMEOMORPHIC_MAPS = prove
 (`!(r:A ring) top b.
     topological_ring r top /\ b IN ring_carrier r
     ==> homeomorphic_maps (top,top)
          ((\a. ring_add r a b),(\a. ring_add r a (ring_neg r b)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r
                    ==> continuous_map (top,top) (\a:A. ring_add r a c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\a:A. ring_add r a c) =
                  (\z. ring_add r (FST z) (SND z)) o (\a. a,c)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST] THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[homeomorphic_maps; RING_NEG] THEN
  ASM_SIMP_TAC[GSYM RING_ADD_ASSOC; RING_NEG; RING_ADD_RNEG; RING_ADD_LNEG;
               RING_ADD_RZERO]);;

let CBDRST_TOPOLOGICAL_RING_MUL_UNIT = prove
 (`!(r:A ring) top u.
     topological_ring r top /\ ring_unit r u
     ==> homeomorphic_maps (top,top)
          ((\a. ring_mul r u a),(\a. ring_mul r (ring_inv r u) a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r
                    ==> continuous_map (top,top) (\a:A. ring_mul r c a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\a:A. ring_mul r c a) =
                  (\z. ring_mul r (FST z) (SND z)) o (\a. c,a)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST] THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_unit]) THEN
  ASM_SIMP_TAC[homeomorphic_maps; RING_INV] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
               RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The image of a set s under z |-> p + d * z, d a unit: membership.         *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_AFFINE_IMAGE_MEMBER = prove
 (`!(r:A ring) d p s x.
     ring_unit r d /\ p IN ring_carrier r /\ s SUBSET ring_carrier r /\
     x IN ring_carrier r
     ==> ((?z. z IN s /\ x = ring_add r p (ring_mul r d z)) <=>
          ring_mul r (ring_inv r d) (ring_add r x (ring_neg r p)) IN s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MUL_LINV) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MUL_RINV) THEN
  SUBGOAL_THEN `ring_inv r (d:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `d' = ring_inv r (d:A)` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r d' (ring_add r (ring_add r p (ring_mul r d z))
                                (ring_neg r p)) = (z:A)`
    SUBST1_TAC THENL
     [MP_TAC(SPEC_ALL(RING_RULE
       `ring_mul r d' d = ring_1 r
        ==> ring_mul r d' (ring_add r (ring_add r p (ring_mul r d z))
                                      (ring_neg r p)) = (z:A)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    EXISTS_TAC `ring_mul r d' (ring_add r x (ring_neg r p)):A` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_mul r d d' = ring_1 r
      ==> (x:A) = ring_add r p (ring_mul r d
                    (ring_mul r d' (ring_add r x (ring_neg r p))))`)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* schwartz_bruhat depends on the values on the space only; the indicator of *)
(* a compact open and closed set is schwartz_bruhat.                         *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_EQ_ON = prove
 (`!(top:A topology) f h.
     (!x. x IN topspace top ==> f x = h x) /\ schwartz_bruhat top f
     ==> schwartz_bruhat top h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!s. {x:A | x IN topspace top /\ (h:A->complex) x IN s} =
         {x | x IN topspace top /\ (f:A->complex) x IN s}) /\
    {x:A | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))} =
    {x | x IN topspace top /\ ~((f:A->complex) x = Cx(&0))}`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let SCHWARTZ_BRUHAT_INDICATOR = prove
 (`!(top:A topology) c.
     open_in top c /\ closed_in top c /\ compact_in top c
     ==> schwartz_bruhat top (\x. if x IN c then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
  REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN
    ASM_CASES_TAC `Cx(&1) IN s` THEN ASM_CASES_TAC `Cx(&0) IN s` THENL
     [SUBGOAL_THEN
       `{x:A | x IN topspace top /\
               (if x IN c then Cx(&1) else Cx(&0)) IN s} = topspace top`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
        ASM_CASES_TAC `(x:A) IN c` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[OPEN_IN_TOPSPACE]];
      SUBGOAL_THEN
       `{x:A | x IN topspace top /\
               (if x IN c then Cx(&1) else Cx(&0)) IN s} = c`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
        ASM_CASES_TAC `(x:A) IN c` THEN ASM_REWRITE_TAC[] THEN
        ASM SET_TAC[];
        ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `{x:A | x IN topspace top /\
               (if x IN c then Cx(&1) else Cx(&0)) IN s} =
        topspace top DIFF c`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF] THEN
        X_GEN_TAC `x:A` THEN
        ASM_CASES_TAC `(x:A) IN c` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC OPEN_IN_DIFF THEN ASM_REWRITE_TAC[OPEN_IN_TOPSPACE]];
      SUBGOAL_THEN
       `{x:A | x IN topspace top /\
               (if x IN c then Cx(&1) else Cx(&0)) IN s} = {}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        X_GEN_TAC `x:A` THEN
        ASM_CASES_TAC `(x:A) IN c` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[OPEN_IN_EMPTY]]];
    SUBGOAL_THEN
     `{x:A | x IN topspace top /\
             ~((if x IN c then Cx(&1) else Cx(&0)) = Cx(&0))} = c`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN c` THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN ASM SET_TAC[];
      SUBGOAL_THEN `(top:A topology) closure_of c = c` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[CLOSURE_OF_EQ]; ASM_REWRITE_TAC[]]]]);;

(* ========================================================================= *)
(* The indicator of a coset p0 + d O^ of the finite adeles (d a finite       *)
(* idele) is Schwartz-Bruhat: O^ is compact, open and closed, and            *)
(* y |-> inv d * (y - p0) is a homeomorphism.                                *)
(* ========================================================================= *)

let SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR = prove
 (`!(k:A ring) d (p0:rst_fa).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> schwartz_bruhat (finite_adele_topology (ring_of_integers k))
           (\y. if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                       y = ring_add (finite_adele_ring(ring_of_integers k)) p0
                             (ring_mul (finite_adele_ring(ring_of_integers k))
                                d z)
                then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `far = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `fat = finite_adele_topology(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oh = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  MATCH_MP_TAC SCHWARTZ_BRUHAT_EQ_ON THEN
  EXISTS_TAC
   `\y:rst_fa. if ring_mul far (ring_inv far d)
                    (ring_add far y (ring_neg far p0)) IN oh
               then Cx(&1) else Cx(&0)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:rst_fa` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`far:rst_fa ring`; `d:rst_fa`; `p0:rst_fa`; `oh:rst_fa->bool`;
      `x:rst_fa`] RING_UNIT_AFFINE_IMAGE_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fat:rst_fa topology`;
    `\x:rst_fa. if x IN oh then Cx(&1) else Cx(&0)`;
    `\y:rst_fa. ring_mul far (ring_inv far d)
                  (ring_add far y (ring_neg far p0))`;
    `\y:rst_fa. ring_add far (ring_mul far (ring_inv far (ring_inv far d)) y)
                  (ring_neg far (ring_neg far p0))`]
   SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`fat:rst_fa topology`; `fat:rst_fa topology`; `fat:rst_fa topology`;
      `\a:rst_fa. ring_add far a (ring_neg far p0)`;
      `\a:rst_fa. ring_mul far (ring_inv far d) a`;
      `\a:rst_fa. ring_add far a (ring_neg far (ring_neg far p0))`;
      `\a:rst_fa. ring_mul far (ring_inv far (ring_inv far d)) a`]
     HOMEOMORPHIC_MAPS_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_RING_TRANSLATE_HOMEOMORPHIC_MAPS THEN
      ASM_SIMP_TAC[RING_NEG];
      MATCH_MP_TAC CBDRST_TOPOLOGICAL_RING_MUL_UNIT THEN
      ASM_SIMP_TAC[RING_UNIT_INV]];
    MATCH_MP_TAC SCHWARTZ_BRUHAT_INDICATOR THEN
    MAP_EVERY EXPAND_TAC ["fat"; "oh"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTEGRAL_FINITE_ADELES THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CLOSED_IN_INTEGRAL_FINITE_ADELES THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* The Gaussian on a mixed space is a Schwartz function in the sense of      *)
(* mixed_shape_schwartz (FLT/adelicschwartz.ml).                             *)
(*                                                                           *)
(* Route: the criterion MIXED_SHAPE_SCHWARTZ_CLOSURE (a class of functions   *)
(* that contains g, is closed under directional derivatives and has the      *)
(* decay bounds) for the smallest class that contains the Gaussian and is    *)
(* closed under sums, constant multiples and multiplication by the linear    *)
(* forms x |-> B(x,e) of the polar form B of the exponent. Along a line the  *)
(* exponent is a quadratic polynomial in the parameter and B(.,e) is affine; *)
(* every member of the class is bounded by a constant times a Gaussian.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Real and complex analysis in one variable. The first two are the lemmas   *)
(* WARC_GAUSS_DECAY and WARC_CX_AFFINE_DERIV of FLT/weilarch.ml (a file      *)
(* that this one does not load), word for word.                              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_POW_GAUSS_DECAY = prove
 (`!a n. &0 < a
         ==> ?bd. !t. &0 <= t ==> t pow n * exp(--(a * t pow 2)) <= bd`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `exp(&n pow 2 / (&4 * a))` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:real`; `n:num`; `t:real`] GAUSSIAN_DECAY_POW) THEN
  SUBGOAL_THEN `&0 < (&1 + abs(t:real)) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(x:real) * e <= e * y ==> e * y <= b ==> x * e <= b`) THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

let CBDRST_CX_AFFINE_DERIV = prove
 (`!(a:complex) b t.
     ((\t. a + Cx(drop t) * b) has_vector_derivative b) (at t)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. a + Cx(drop t) * b) = (\t. (\z. a + z * b) (Cx(drop t)))`
  SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;

(* The exponential of a quadratic polynomial along the real line: the        *)
(* derivative at parameter 0.                                                *)

let CBDRST_QUADRATIC_CEXP_LINE_DERIV = prove
 (`!a0 b0 c0.
     ((\t. cexp(--(a0 + Cx(drop t) * b0 + (Cx(drop t) * Cx(drop t)) * c0)))
      has_vector_derivative (--b0 * cexp(--a0))) (at (vec 0))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!z. ((\z. cexp(--(a0 + z * b0 + (z * z) * c0))) has_complex_derivative
         (--(b0 + Cx(&2) * z * c0) * cexp(--(a0 + z * b0 + (z * z) * c0))))
        (at z)`
   (MP_TAC o SPEC `Cx(drop(vec 0:real^1))`) THENL
   [GEN_TAC THEN COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
  REWRITE_TAC[DROP_VEC; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              COMPLEX_ADD_RID]);;

(* The square of the norm along a real line in C.                            *)

let CBDRST_NORM_LINE_POW_2 = prove
 (`!z w t. norm(z + Cx t * w) pow 2 =
           norm z pow 2 + t * (&2 * Re(z * cnj w)) + (t * t) * norm w pow 2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_SQNORM; complex_mul; RE; IM; RE_ADD; IM_ADD; RE_CX;
              IM_CX; RE_CNJ; IM_CNJ] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* A criterion for mixed_shape_schwartz (a class of functions that           *)
(* contains g, is closed under directional derivatives and has the decay     *)
(* bounds). This is WARC_SCHWARTZ_CLOSURE of FLT/weilarch.ml (the            *)
(* local lemma msi_closure of FLT/adelicinversion.ml), word for word;        *)
(* and the point of a line at parameter 0 (WARC_MIXED_LINE_0 there).         *)
(* ------------------------------------------------------------------------- *)

let MIXED_SHAPE_SCHWARTZ_CLOSURE = prove
 (`!(rpl:J->bool) (cpl:J->bool) (g0:(J->real)#(J->complex)->complex) s.
       g0 IN s /\
       (!f e. f IN s
              ==> ?f'. f' IN s /\
                       !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
                           ==> ((\t. f (RESTRICTION rpl
                                          (\v. FST x v + drop t * FST e v),
                                        RESTRICTION cpl
                                          (\v. SND x v +
                                               Cx(drop t) * SND e v)))
                                has_vector_derivative f' x) (at (vec 0))) /\
       (!f n v. f IN s
                ==> ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
                            ==> (v IN rpl
                                 ==> abs(FST x v) pow n * norm(f x) <= b) /\
                                (v IN cpl
                                 ==> norm(SND x v) pow n * norm(f x) <= b))
       ==> mixed_shape_schwartz rpl cpl g0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    ASSUME_TAC)) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `drv:((J->real)#(J->complex)->complex)->
        (J->real)#(J->complex)->
        (J->real)#(J->complex)->complex`) THEN
  REWRITE_TAC[mixed_shape_schwartz] THEN
  MP_TAC(prove_recursive_functions_exist list_RECURSION
   `(d:((J->real)#(J->complex))list->
       (J->real)#(J->complex)->complex) [] = g0 /\
    (!e l. d (CONS e l) = drv (d l) e)`) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `d:((J->real)#(J->complex))list->
      (J->real)#(J->complex)->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `d:((J->real)#(J->complex))list->
      (J->real)#(J->complex)->complex` THEN
  SUBGOAL_THEN
   `!l. (d:((J->real)#(J->complex))list->
          (J->real)#(J->complex)->complex) l IN s`
  ASSUME_TAC THENL [LIST_INDUCT_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let CBDRST_MIXED_LINE_0 = prove
 (`!(rpl:J->bool) (cpl:J->bool) x e.
     x IN ring_carrier(mixed_shape_ring rpl cpl)
     ==> (RESTRICTION rpl (\v. FST x v + drop(vec 0) * FST e v),
          RESTRICTION cpl (\v. SND x v + Cx(drop(vec 0)) * SND e v)) = x`,
  REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
              IN_CROSS; IN_CARTESIAN_PRODUCT; FST; SND; PAIR_EQ;
              RESTRICTION_UNIQUE; DROP_VEC; REAL_MUL_LZERO;
              COMPLEX_MUL_LZERO; REAL_ADD_RID; COMPLEX_ADD_RID] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The smallest class of functions that contains g0 and is closed under      *)
(* sums, constant multiples and multiplication by the functions m e (the     *)
(* pattern of WARC_COORD_CLASS of FLT/weilarch.ml).                          *)
(* ------------------------------------------------------------------------- *)

let CBDRST_MULTIPLIER_CLASS = prove
 (`!(m:B->A->complex) (g0:A->complex).
     ?s. g0 IN s /\
         (!p q. p IN s /\ q IN s ==> (\x. p x + q x) IN s) /\
         (!c p. p IN s ==> (\x. c * p x) IN s) /\
         (!e p. p IN s ==> (\x. m e x * p x) IN s) /\
         (!u. g0 IN u /\
              (!p q. p IN u /\ q IN u ==> (\x. p x + q x) IN u) /\
              (!c p. p IN u ==> (\x. c * p x) IN u) /\
              (!e p. p IN u ==> (\x. m e x * p x) IN u)
              ==> s SUBSET u)`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC
   `{h:A->complex |
     !u. g0 IN u /\
         (!p q. p IN u /\ q IN u ==> (\x. p x + q x) IN u) /\
         (!c p. p IN u ==> (\x. c * p x) IN u) /\
         (!e p. p IN u ==> (\x. (m:B->A->complex) e x * p x) IN u)
         ==> h IN u}` THEN
  REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The exponent of the Gaussian and its polar form along a line of a mixed   *)
(* shape: a quadratic polynomial and an affine function of the parameter.    *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSS_EXPONENT_LINE = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b (x:rst_ms) (e:rst_ms) t.
     FINITE rpl /\ FINITE cpl
     ==> a * sum rpl
               (\v. RESTRICTION rpl (\v. FST x v + t * FST e v) v pow 2) +
         b * sum cpl
               (\v. norm(RESTRICTION cpl
                           (\v. SND x v + Cx t * SND e v) v) pow 2) =
         (a * sum rpl (\v. FST x v pow 2) +
          b * sum cpl (\v. norm(SND x v) pow 2)) +
         t * (a * sum rpl (\v. &2 * FST x v * FST e v) +
              b * sum cpl (\v. &2 * Re(SND x v * cnj(SND e v)))) +
         (t * t) * (a * sum rpl (\v. FST e v pow 2) +
                    b * sum cpl (\v. norm(SND e v) pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum rpl
      (\v:J. RESTRICTION rpl
               (\v. FST (x:rst_ms) v + t * FST (e:rst_ms) v) v pow 2) =
    sum rpl (\v. FST x v pow 2) +
    t * sum rpl (\v. &2 * FST x v * FST e v) +
    (t * t) * sum rpl (\v. FST e v pow 2) /\
    sum cpl
      (\v:J. norm(RESTRICTION cpl
                    (\v. SND (x:rst_ms) v + Cx t * SND (e:rst_ms) v) v)
             pow 2) =
    sum cpl (\v. norm(SND x v) pow 2) +
    t * sum cpl (\v. &2 * Re(SND x v * cnj(SND e v))) +
    (t * t) * sum cpl (\v. norm(SND e v) pow 2)`
   (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN CONJ_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:J` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; CBDRST_NORM_LINE_POW_2] THEN
  REAL_ARITH_TAC);;

let CBDRST_GAUSS_FORM_LINE = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b (x:rst_ms) (e:rst_ms) (ey:rst_ms) t.
     FINITE rpl /\ FINITE cpl
     ==> a * sum rpl
               (\v. &2 * RESTRICTION rpl (\v. FST x v + t * FST e v) v *
                         FST ey v) +
         b * sum cpl
               (\v. &2 * Re(RESTRICTION cpl
                              (\v. SND x v + Cx t * SND e v) v *
                            cnj(SND ey v))) =
         (a * sum rpl (\v. &2 * FST x v * FST ey v) +
          b * sum cpl (\v. &2 * Re(SND x v * cnj(SND ey v)))) +
         t * (a * sum rpl (\v. &2 * FST e v * FST ey v) +
              b * sum cpl (\v. &2 * Re(SND e v * cnj(SND ey v))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sum rpl
      (\v:J. &2 * RESTRICTION rpl
                    (\v. FST (x:rst_ms) v + t * FST (e:rst_ms) v) v *
                  FST (ey:rst_ms) v) =
    sum rpl (\v. &2 * FST x v * FST ey v) +
    t * sum rpl (\v. &2 * FST e v * FST ey v) /\
    sum cpl
      (\v:J. &2 * Re(RESTRICTION cpl
                       (\v. SND (x:rst_ms) v + Cx t * SND (e:rst_ms) v) v *
                     cnj(SND (ey:rst_ms) v))) =
    sum cpl (\v. &2 * Re(SND x v * cnj(SND ey v))) +
    t * sum cpl (\v. &2 * Re(SND e v * cnj(SND ey v)))`
   (fun th -> REWRITE_TAC[th] THEN REAL_ARITH_TAC) THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN CONJ_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:J` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; COMPLEX_ADD_RDISTRIB; RE_ADD;
                  GSYM COMPLEX_MUL_ASSOC; RE_MUL_CX] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The derivative of the Gaussian along a line, at parameter 0.              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSS_LINE_DERIV = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b (x:rst_ms) (e:rst_ms).
     FINITE rpl /\ FINITE cpl
     ==> ((\t. Cx(exp(--(a * sum rpl
                               (\v. RESTRICTION rpl
                                      (\v. FST x v + drop t * FST e v) v
                                    pow 2) +
                         b * sum cpl
                               (\v. norm(RESTRICTION cpl
                                           (\v. SND x v +
                                                Cx(drop t) * SND e v) v)
                                    pow 2)))))
          has_vector_derivative
          (--Cx(a * sum rpl (\v. &2 * FST x v * FST e v) +
                b * sum cpl (\v. &2 * Re(SND x v * cnj(SND e v)))) *
           Cx(exp(--(a * sum rpl (\v. FST x v pow 2) +
                     b * sum cpl (\v. norm(SND x v) pow 2))))))
         (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Cx(a * sum rpl (\v:J. FST (x:rst_ms) v pow 2) +
        b * sum cpl (\v. norm(SND x v) pow 2))`;
    `Cx(a * sum rpl (\v:J. &2 * FST (x:rst_ms) v * FST (e:rst_ms) v) +
        b * sum cpl (\v. &2 * Re(SND x v * cnj(SND e v))))`;
    `Cx(a * sum rpl (\v:J. FST (e:rst_ms) v pow 2) +
        b * sum cpl (\v. norm(SND e v) pow 2))`]
   CBDRST_QUADRATIC_CEXP_LINE_DERIV) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; GSYM CX_NEG; GSYM CX_EXP] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDRST_GAUSS_EXPONENT_LINE THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[CX_EXP; CX_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* The polar form is bounded by a constant times 1 + the square of the norm. *)
(* ------------------------------------------------------------------------- *)

let CBDRST_ABS_TWICE_MUL_LE = prove
 (`!p q. abs(&2 * p * q) <= p pow 2 + q pow 2`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `p - q:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `p + q:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let CBDRST_FORM_BOUND_ARITH = prove
 (`!a b s0 t0 sx tx se te.
     &0 < a /\ &0 < b /\ &0 <= sx /\ &0 <= tx /\ &0 <= se /\ &0 <= te /\
     abs s0 <= sx + se /\ abs t0 <= tx + te
     ==> abs(a * s0 + b * t0) <=
         ((a + b) + (a * se + b * te)) * (&1 + (sx + tx))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= b * sx /\ &0 <= a * tx /\
    &0 <= (a * se + b * te) * (sx + tx)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_ADD; REAL_LE_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `a * (sx + se) + b * (tx + te)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `abs(a * s) <= a * p /\ abs(b * t) <= b * q
      ==> abs(a * s + b * t) <= a * p + b * q`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < a ==> abs a = a`] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_REAL_ARITH_TAC]);;

let CBDRST_GAUSS_FORM_BOUND = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b (ey:rst_ms).
     FINITE rpl /\ FINITE cpl /\ &0 < a /\ &0 < b
     ==> ?kb. &0 <= kb /\
              !x:rst_ms.
                abs(a * sum rpl (\v. &2 * FST x v * FST ey v) +
                    b * sum cpl (\v. &2 * Re(SND x v * cnj(SND ey v)))) <=
                kb * (&1 + (sum rpl (\v. FST x v pow 2) +
                            sum cpl (\v. norm(SND x v) pow 2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:rst_ms.
      abs(sum rpl (\v:J. &2 * FST x v * FST (ey:rst_ms) v)) <=
      sum rpl (\v. FST x v pow 2) + sum rpl (\v. FST ey v pow 2) /\
      abs(sum cpl (\v:J. &2 * Re(SND x v * cnj(SND ey v)))) <=
      sum cpl (\v. norm(SND x v) pow 2) +
      sum cpl (\v. norm(SND ey v) pow 2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:rst_ms` THEN ASM_SIMP_TAC[GSYM SUM_ADD] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUM_ABS_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:J` THEN DISCH_TAC THEN
    REWRITE_TAC[CBDRST_ABS_TWICE_MUL_LE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `abs(&2 * norm(SND (x:rst_ms) (v:J)) * norm(SND (ey:rst_ms) v))` THEN
    REWRITE_TAC[CBDRST_ABS_TWICE_MUL_LE] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_NORM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MP_TAC(SPEC `SND (x:rst_ms) (v:J) * cnj(SND (ey:rst_ms) v)`
      COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:rst_ms. &0 <= sum rpl (\v:J. FST y v pow 2) /\
               &0 <= sum cpl (\v:J. norm(SND y v) pow 2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  EXISTS_TAC
   `(a + b) + (a * sum rpl (\v:J. FST (ey:rst_ms) v pow 2) +
               b * sum cpl (\v:J. norm(SND ey v) pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    X_GEN_TAC `x:rst_ms` THEN MATCH_MP_TAC CBDRST_FORM_BOUND_ARITH THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Real inequalities for the decay bounds.                                   *)
(* ------------------------------------------------------------------------- *)

let CBDRST_EXP_NEG_MONO = prove
 (`!bd c1 c2 r.
     &0 <= bd /\ c2 <= c1 /\ &0 <= r
     ==> bd * exp(--(c1 * r)) <= bd * exp(--(c2 * r))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]);;

let CBDRST_LINEAR_EXP_DECAY = prove
 (`!d r. &0 < d /\ &0 <= r
         ==> (&1 + r) * exp(--(d * r)) <=
             (&1 + &2 / d) * exp(--(d / &2 * r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `--(d * r) = --(d / &2 * r) + --(d / &2 * r)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
  REWRITE_TAC[REAL_EXP_NEG; GSYM real_div] THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 + &2 / d) * (&1 + d / &2 * r)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(&1 + &2 / d) * (&1 + d / &2 * r) =
      (&1 + r) + (d / &2 * r + &2 / d)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= u /\ &0 <= w ==> x <= x + (u + w)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_LE_X] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]);;

let CBDRST_DECAY_STEP_ARITH = prove
 (`!kb b1 d1 r.
     &0 <= kb /\ &0 <= b1 /\ &0 < d1 /\ &0 <= r
     ==> (kb * (&1 + r)) * (b1 * exp(--(d1 * r))) <=
         ((kb * (&1 + &2 / d1)) * b1) * exp(--(d1 / &2 * r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d1:real`; `r:real`] CBDRST_LINEAR_EXP_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= kb * b1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`kb * b1:real`; `(&1 + r) * exp(--(d1 * r))`;
    `(&1 + &2 / d1) * exp(--(d1 / &2 * r))`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* A square of a coordinate is at most the sum of the squares.               *)

let CBDRST_SQUARE_LE_SUMS = prove
 (`!(rpl:J->bool) (cpl:J->bool) (x:rst_ms) v.
     FINITE rpl /\ FINITE cpl
     ==> (v IN rpl
          ==> FST x v pow 2 <=
              sum rpl (\v. FST x v pow 2) +
              sum cpl (\v. norm(SND x v) pow 2)) /\
         (v IN cpl
          ==> norm(SND x v) pow 2 <=
              sum rpl (\v. FST x v pow 2) +
              sum cpl (\v. norm(SND x v) pow 2))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `y <= s1 /\ &0 <= s2 ==> y <= s1 + s2`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`{v:J}`; `rpl:J->bool`; `\v:J. FST (x:rst_ms) v pow 2`]
        SUM_SUBSET_SIMPLE) THEN
      ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; REAL_LE_POW_2];
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2]];
    MATCH_MP_TAC(REAL_ARITH `y <= s2 /\ &0 <= s1 ==> y <= s1 + s2`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`{v:J}`; `cpl:J->bool`; `\v:J. norm(SND (x:rst_ms) v) pow 2`]
        SUM_SUBSET_SIMPLE) THEN
      ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; REAL_LE_POW_2];
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2]]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian on a mixed shape is a Schwartz function.                     *)
(* ------------------------------------------------------------------------- *)

let MIXED_SHAPE_SCHWARTZ_GAUSSIAN = prove
 (`!(rpl:J->bool) (cpl:J->bool) a b.
     FINITE rpl /\ FINITE cpl /\ &0 < a /\ &0 < b
     ==> mixed_shape_schwartz rpl cpl
          (\x. Cx(exp(--(a * sum rpl (\v. FST x v pow 2) +
                         b * sum cpl (\v. norm(SND x v) pow 2)))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `gf = \x:rst_ms. Cx(exp(--(a * sum rpl (\v:J. FST x v pow 2) +
                              b * sum cpl (\v:J. norm(SND x v) pow 2))))` THEN
  SUBGOAL_THEN
   `!x:rst_ms. &0 <= sum rpl (\v:J. FST x v pow 2) +
                     sum cpl (\v:J. norm(SND x v) pow 2)`
  (LABEL_TAC "rpos") THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  X_CHOOSE_THEN `s:(rst_ms->complex)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "gin") (CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "cmul") (CONJUNCTS_THEN2 (LABEL_TAC "mult")
       (LABEL_TAC "ind")))))
   (BETA_RULE(ISPECL
     [`\(e:rst_ms) (x:rst_ms).
          Cx(a * sum rpl (\v:J. &2 * FST x v * FST e v) +
             b * sum cpl (\v:J. &2 * Re(SND x v * cnj(SND e v))))`;
      `gf:rst_ms->complex`] CBDRST_MULTIPLIER_CLASS)) THEN
  MATCH_MP_TAC MIXED_SHAPE_SCHWARTZ_CLOSURE THEN
  EXISTS_TAC `s:(rst_ms->complex)->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* closed under directional derivatives *)
    ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `e:rst_ms` THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `{f:rst_ms->complex |
       f IN s /\
       ?f'. f' IN s /\
            !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
                ==> ((\t. f (RESTRICTION rpl
                               (\v:J. FST x v + drop t * FST (e:rst_ms) v),
                             RESTRICTION cpl
                               (\v:J. SND x v + Cx(drop t) * SND e v)))
                     has_vector_derivative f' x) (at (vec 0))}`) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(fun th -> GEN_TAC THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o MATCH_MP th))] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [(* the Gaussian *)
      EXISTS_TAC
       `\x:rst_ms.
          --Cx(&1) *
          (Cx(a * sum rpl (\v:J. &2 * FST x v * FST (e:rst_ms) v) +
              b * sum cpl (\v:J. &2 * Re(SND x v * cnj(SND e v)))) *
           (gf:rst_ms->complex) x)` THEN
      CONJ_TAC THENL
       [USE_THEN "cmul" MATCH_MP_TAC THEN USE_THEN "mult" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:rst_ms` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      EXPAND_TAC "gf" THEN REWRITE_TAC[FST; SND] THEN
      MP_TAC(ISPECL
       [`rpl:J->bool`; `cpl:J->bool`; `a:real`; `b:real`; `x:rst_ms`;
        `e:rst_ms`] CBDRST_GAUSS_LINE_DERIV) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      (* sums *)
      MAP_EVERY X_GEN_TAC [`p:rst_ms->complex`; `q:rst_ms->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `p':rst_ms->complex` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `q':rst_ms->complex` STRIP_ASSUME_TAC))) THEN
      CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:rst_ms. (p' x:complex) + q' x` THEN
      CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN ASM_SIMP_TAC[];
      (* constant multiples *)
      MAP_EVERY X_GEN_TAC [`c:complex`; `p:rst_ms->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `p':rst_ms->complex` STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [USE_THEN "cmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\x:rst_ms. (c:complex) * p' x` THEN
      CONJ_TAC THENL
       [USE_THEN "cmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN ASM_SIMP_TAC[];
      (* multiples by the linear forms *)
      MAP_EVERY X_GEN_TAC [`ey:rst_ms`; `p:rst_ms->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
          `p':rst_ms->complex` STRIP_ASSUME_TAC)) THEN
      CONJ_TAC THENL
       [USE_THEN "mult" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXISTS_TAC
       `\x:rst_ms.
          Cx(a * sum rpl
                   (\v:J. &2 * FST (e:rst_ms) v * FST (ey:rst_ms) v) +
             b * sum cpl (\v:J. &2 * Re(SND e v * cnj(SND ey v)))) *
          (p:rst_ms->complex) x +
          Cx(a * sum rpl (\v:J. &2 * FST x v * FST ey v) +
             b * sum cpl (\v:J. &2 * Re(SND x v * cnj(SND ey v)))) *
          (p':rst_ms->complex) x` THEN
      CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "cmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "mult" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      X_GEN_TAC `x:rst_ms` THEN DISCH_TAC THEN REWRITE_TAC[FST; SND] THEN
      MP_TAC(ISPECL
       [`( * ):complex->complex->complex`;
        `\t:real^1.
           Cx(a * sum rpl
                    (\v:J. &2 * FST (x:rst_ms) v * FST (ey:rst_ms) v) +
              b * sum cpl (\v:J. &2 * Re(SND x v * cnj(SND ey v)))) +
           Cx(drop t) *
           Cx(a * sum rpl
                    (\v:J. &2 * FST (e:rst_ms) v * FST (ey:rst_ms) v) +
              b * sum cpl (\v:J. &2 * Re(SND e v * cnj(SND ey v))))`;
        `\t:real^1. (p:rst_ms->complex)
                    (RESTRICTION rpl
                       (\v:J. FST (x:rst_ms) v + drop t * FST (e:rst_ms) v),
                     RESTRICTION cpl
                       (\v:J. SND x v + Cx(drop t) * SND e v))`;
        `Cx(a * sum rpl
                  (\v:J. &2 * FST (e:rst_ms) v * FST (ey:rst_ms) v) +
            b * sum cpl (\v:J. &2 * Re(SND e v * cnj(SND ey v))))`;
        `(p':rst_ms->complex) x`;
        `vec 0:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
      ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; CBDRST_CX_AFFINE_DERIV;
                   CBDRST_MIXED_LINE_0] THEN
      REWRITE_TAC[DROP_VEC; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
        REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD] THEN AP_TERM_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDRST_GAUSS_FORM_LINE THEN
        ASM_REWRITE_TAC[];
        CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  (* every member of the class is dominated by a Gaussian *)
  SUBGOAL_THEN
   `!f:rst_ms->complex.
      f IN s
      ==> ?bd c1. &0 <= bd /\ &0 < c1 /\
                  !x. norm(f x) <=
                      bd * exp(--(c1 * (sum rpl (\v:J. FST x v pow 2) +
                                        sum cpl (\v:J. norm(SND x v) pow 2))))`
  (LABEL_TAC "dom") THENL
   [USE_THEN "ind" (MP_TAC o SPEC
     `{f:rst_ms->complex |
       ?bd c1. &0 <= bd /\ &0 < c1 /\
               !x. norm(f x) <=
                   bd * exp(--(c1 * (sum rpl (\v:J. FST x v pow 2) +
                                     sum cpl (\v:J. norm(SND x v) pow 2))))}`)
    THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `&1` THEN EXISTS_TAC `min a b` THEN
      REWRITE_TAC[REAL_POS; REAL_LT_MIN] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:rst_ms` THEN EXPAND_TAC "gf" THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_EXP; REAL_MUL_LID;
                  REAL_EXP_MONO_LE; REAL_LE_NEG2; REAL_ADD_LDISTRIB] THEN
      MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      (CONJ_TAC THENL
        [REAL_ARITH_TAC;
         MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_LE_POW_2]]);
      MAP_EVERY X_GEN_TAC [`p:rst_ms->complex`; `q:rst_ms->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `b1:real` (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC))
       (X_CHOOSE_THEN `b2:real` (X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC)))
      THEN
      EXISTS_TAC `b1 + b2:real` THEN EXISTS_TAC `min d1 d2` THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_LT_MIN] THEN X_GEN_TAC `x:rst_ms` THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `norm((p:rst_ms->complex) x) + norm((q:rst_ms->complex) x)` THEN
      REWRITE_TAC[NORM_TRIANGLE; REAL_ADD_RDISTRIB] THEN
      MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         `b1 * exp(--(d1 * (sum rpl (\v:J. FST (x:rst_ms) v pow 2) +
                            sum cpl (\v:J. norm(SND x v) pow 2))))` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDRST_EXP_NEG_MONO THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         `b2 * exp(--(d2 * (sum rpl (\v:J. FST (x:rst_ms) v pow 2) +
                            sum cpl (\v:J. norm(SND x v) pow 2))))` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDRST_EXP_NEG_MONO THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      MAP_EVERY X_GEN_TAC [`c:complex`; `p:rst_ms->complex`] THEN
      DISCH_THEN(X_CHOOSE_THEN `b1:real`
       (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `norm(c:complex) * b1` THEN EXISTS_TAC `d1:real` THEN
      ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE] THEN X_GEN_TAC `x:rst_ms` THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MAP_EVERY X_GEN_TAC [`ey:rst_ms`; `p:rst_ms->complex`] THEN
      DISCH_THEN(X_CHOOSE_THEN `b1:real`
       (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL
       [`rpl:J->bool`; `cpl:J->bool`; `a:real`; `b:real`; `ey:rst_ms`]
       CBDRST_GAUSS_FORM_BOUND) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `kb:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(kb * (&1 + &2 / d1)) * b1` THEN
      EXISTS_TAC `d1 / &2` THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC;
        X_GEN_TAC `x:rst_ms` THEN
        REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         `(kb * (&1 + (sum rpl (\v:J. FST (x:rst_ms) v pow 2) +
                       sum cpl (\v:J. norm(SND x v) pow 2)))) *
          (b1 * exp(--(d1 * (sum rpl (\v:J. FST x v pow 2) +
                             sum cpl (\v:J. norm(SND x v) pow 2)))))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL2 THEN
          ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE];
          MATCH_MP_TAC CBDRST_DECAY_STEP_ARITH THEN ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  (* the decay bounds of the definition *)
  MAP_EVERY X_GEN_TAC [`f:rst_ms->complex`; `n:num`; `v:J`] THEN
  DISCH_TAC THEN
  USE_THEN "dom" (MP_TAC o SPEC `f:rst_ms->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real`
   (X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`c1:real`; `n:num`] CBDRST_POW_GAUSS_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bg:real`) THEN
  EXISTS_TAC `bd * bg:real` THEN X_GEN_TAC `x:rst_ms` THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`rpl:J->bool`; `cpl:J->bool`; `x:rst_ms`; `v:J`]
    CBDRST_SQUARE_LE_SUMS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT
   `(p ==> p') /\ (q ==> q')
    ==> (r1 ==> p) /\ (r2 ==> q) ==> (r1 ==> p') /\ (r2 ==> q')`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `abs(FST (x:rst_ms) (v:J)) pow n *
      (bd * exp(--(c1 * abs(FST x v) pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `bd * exp(--(c1 * (sum rpl (\v:J. FST (x:rst_ms) v pow 2) +
                          sum cpl (\v:J. norm(SND x v) pow 2))))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW2_ABS];
      GEN_REWRITE_TAC LAND_CONV
       [REAL_ARITH `t * bd * ex = bd * (t * ex):real`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_ABS_POS]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `norm(SND (x:rst_ms) (v:J)) pow n *
      (bd * exp(--(c1 * norm(SND x v) pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[REAL_POW_LE; NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `bd * exp(--(c1 * (sum rpl (\v:J. FST (x:rst_ms) v pow 2) +
                          sum cpl (\v:J. norm(SND x v) pow 2))))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      GEN_REWRITE_TAC LAND_CONV
       [REAL_ARITH `t * bd * ex = bd * (t * ex):real`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian on the mixed space of a number field; the sum over the       *)
(* complex embeddings of the squares of the norms of the components of an    *)
(* infinite adele in mixed coordinates (the pattern of APSB_MSI_TR_SUM of    *)
(* FLT/adelicpoissonsb.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let MIXED_SCHWARTZ_GAUSSIAN = prove
 (`!(k:A ring) a b.
     number_field k /\ &0 < a /\ &0 < b
     ==> mixed_schwartz k
          (\x. Cx(exp(--(a * sum (real_infinite_places k)
                                 (\v. FST x v pow 2) +
                         b * sum (complex_infinite_places k)
                                 (\v. norm(SND x v) pow 2)))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MIXED_SCHWARTZ_SHAPE] THEN
  MATCH_MP_TAC MIXED_SHAPE_SCHWARTZ_GAUSSIAN THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                REAL_COMPLEX_INFINITE_PLACES_SUBSET]);;

let INFINITE_ADELE_NORM_SUM_MIXED = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> sum (complex_embeddings k) (\e. norm(z e) pow 2) =
         sum (real_infinite_places k)
             (\v. FST(mixed_space_map k z) v pow 2) +
         sum (complex_infinite_places k)
             (\v. &2 * norm(SND(mixed_space_map k z) v) pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN `FINITE(infinite_places(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[infinite_places; FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\h:A->complex. \y:A. norm(h y)`;
                 `\h:A->complex. norm((z:(A->complex)->complex) h) pow 2`;
                 `complex_embeddings(k:A ring)`; `infinite_places(k:A ring)`]
         SUM_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[infinite_places; SUBSET_REFL]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `infinite_places(k:A ring) =
    real_infinite_places k UNION complex_infinite_places k /\
    DISJOINT (real_infinite_places k) (complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[complex_infinite_places] THEN
    MP_TAC(ISPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                FINITE(complex_infinite_places(k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_UNION] THEN
  BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[mixed_space_map; RESTRICTION] THEN
  (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
   ABBREV_TAC `s = infinite_place_embedding (k:A ring) v` THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
   ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDINGS])
  THENL
   [SUBGOAL_THEN `(s:A->complex) IN real_embeddings k` MP_TAC THENL
     [ASM_MESON_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
    DISCH_THEN(fun th -> SUBST1_TAC(CONJUNCT2 th) THEN
                         ASSUME_TAC(CONJUNCT2 th)) THEN
    REWRITE_TAC[SET_RULE `{a:A->complex,a} = {a}`; SUM_SING] THEN
    UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->complex` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CNJ; IM_CNJ; COMPLEX_SQNORM] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP (REAL_ARITH `x = --x ==> x = &0`)) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `~((s:A->complex) IN real_embeddings k)` MP_TAC THENL
     [ASM_MESON_TAC[COMPLEX_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY; REAL_ADD_RID] THEN
    SUBGOAL_THEN
     `(z:(A->complex)->complex) (RESTRICTION (ring_carrier k) (cnj o s)) =
      cnj(z s)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[COMPLEX_NORM_CNJ] THEN REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* A Gaussian tensor is a pure tensor, hence in the adelic Schwartz-Bruhat   *)
(* space.                                                                    *)
(* ========================================================================= *)

let CBDRST_GAUSSIAN_MIXED_FORM = prove
 (`!(k:A ring) c (x:rst_ad).
     number_field k /\ x IN ring_carrier(adele_ring k)
     ==> --c * sum (complex_embeddings k) (\e. norm(FST x e) pow 2) =
         --(c * sum (real_infinite_places k)
                    (\v. FST(mixed_space_map k (FST x)) v pow 2) +
            (&2 * c) * sum (complex_infinite_places k)
                    (\v. norm(SND(mixed_space_map k (FST x)) v) pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(x:rst_ad)`]
    INFINITE_ADELE_NORM_SUM_MIXED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:rst_ad) IN ring_carrier(adele_ring k)` THEN
    SPEC_TAC(`x:rst_ad`,`x:rst_ad`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
    SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
    REAL_ARITH_TAC]);;

let CBDRST_GAUSSIAN_TENSOR_PURE = prove
 (`!(k:A ring) c d (p0:rst_fa).
     number_field k /\ &0 < c /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> adelic_pure_tensor k
          (\x:rst_ad.
             Cx(exp(--c * sum (complex_embeddings k)
                              (\e. norm(FST x e) pow 2))) *
             (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                     SND x = ring_add (finite_adele_ring(ring_of_integers k))
                               p0
                               (ring_mul
                                 (finite_adele_ring(ring_of_integers k)) d z)
              then Cx(&1) else Cx(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adelic_pure_tensor] THEN
  EXISTS_TAC
   `\y:((A->real)->real)#((A->real)->complex).
      Cx(exp(--(c * sum (real_infinite_places (k:A ring))
                        (\v. FST y v pow 2) +
                (&2 * c) * sum (complex_infinite_places k)
                               (\v. norm(SND y v) pow 2))))` THEN
  EXISTS_TAC
   `\y:rst_fa.
      if ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
             y = ring_add (finite_adele_ring(ring_of_integers k)) p0
                   (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
      then Cx(&1) else Cx(&0)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MIXED_SCHWARTZ_GAUSSIAN THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:rst_ad` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBDRST_GAUSSIAN_MIXED_FORM THEN ASM_REWRITE_TAC[]]);;

let ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) c d (p0:rst_fa).
     number_field k /\ &0 < c /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> (\x:rst_ad.
            (Cx(exp(--c * sum (complex_embeddings k)
                             (\e. norm(FST(x) e) pow 2))) *
             (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                     SND(x) =
                     ring_add (finite_adele_ring(ring_of_integers k)) p0
                       (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
              then Cx(&1) else Cx(&0)))) IN adelic_schwartz_bruhat k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
  MATCH_MP_TAC CBDRST_GAUSSIAN_TENSOR_PURE THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The integral of a Gaussian tensor does not depend on the coset: the       *)
(* translation by (0,p0 - p0') carries one tensor to the other, and a Haar   *)
(* measure is invariant (ADELE_HAAR_INTEGRAL_TRANSLATE).                     *)
(* ========================================================================= *)

(* The carrier of a Haar measure of the adeles; the components of sums and   *)
(* products of adeles (twins: HAAR_MEASURE_CARRIER, IN_ADELE_RING_CARRIER    *)
(* and ADELE_RING_PROJECTIONS, the local lemmas APT_ADELE_PARTS of           *)
(* FLT/adelicschwartz.ml; their files are not loaded here).                  *)

let CBDRST_HAAR_MEASURE_CARRIER = prove
 (`!(k:A ring) (m:(rst_ad)measure_space).
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m
     ==> measure_carrier m = ring_carrier(adele_ring k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CBDRST_ADELE_PARTS = prove
 (`!(k:A ring) (x:rst_ad) (y:rst_ad).
     (x IN ring_carrier(adele_ring k) <=>
      FST x IN ring_carrier(infinite_adele_ring k) /\
      SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))) /\
     FST(ring_add (adele_ring k) x y) =
     ring_add (infinite_adele_ring k) (FST x) (FST y) /\
     SND(ring_add (adele_ring k) x y) =
     ring_add (finite_adele_ring(ring_of_integers k)) (SND x) (SND y) /\
     FST(ring_mul (adele_ring k) x y) =
     ring_mul (infinite_adele_ring k) (FST x) (FST y) /\
     SND(ring_mul (adele_ring k) x y) =
     ring_mul (finite_adele_ring(ring_of_integers k)) (SND x) (SND y)`,
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

let CBDRST_RING_COSET_SHIFT = prove
 (`!(r:A ring) p p' x w.
     p IN ring_carrier r /\ p' IN ring_carrier r /\ x IN ring_carrier r /\
     w IN ring_carrier r
     ==> (ring_add r (ring_sub r p p') x = ring_add r p w <=>
          x = ring_add r p' w)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_add r (ring_sub r p p') x = ring_add r p w
      ==> x = ring_add r p' (w:A)`)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_add r (ring_sub r p p') (ring_add r p' w) = ring_add r p (w:A)`))
    THEN ASM_REWRITE_TAC[]]);;

let ADELIC_GAUSSIAN_TENSOR_INTEGRAL = prove
 (`!(k:A ring) m c d (p0:rst_fa) (p0':rst_fa).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     &0 < c /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     p0' IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> measure_integral m
          (\x:rst_ad.
             (Cx(exp(--c * sum (complex_embeddings k)
                              (\e. norm(FST(x) e) pow 2))) *
              (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      SND(x) =
                      ring_add (finite_adele_ring(ring_of_integers k)) p0
                        (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
               then Cx(&1) else Cx(&0)))) =
         measure_integral m
          (\x:rst_ad.
             (Cx(exp(--c * sum (complex_embeddings k)
                              (\e. norm(FST(x) e) pow 2))) *
              (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      SND(x) =
                      ring_add (finite_adele_ring(ring_of_integers k)) p0'
                        (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
               then Cx(&1) else Cx(&0))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDRST_HAAR_MEASURE_CARRIER) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`;
    `(ring_0(infinite_adele_ring (k:A ring)),
      ring_sub (finite_adele_ring(ring_of_integers k)) p0 p0'):rst_ad`;
    `\x:rst_ad.
       (Cx(exp(--c * sum (complex_embeddings (k:A ring))
                        (\e. norm(FST(x) e) pow 2))) *
        (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                SND(x) =
                ring_add (finite_adele_ring(ring_of_integers k)) p0
                  (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
         then Cx(&1) else Cx(&0)))`] ADELE_HAAR_INTEGRAL_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CBDRST_ADELE_PARTS; FST; SND] THEN
    ASM_SIMP_TAC[RING_0; RING_SUB];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:rst_ad` THEN REWRITE_TAC[CBDRST_ADELE_PARTS; FST; SND] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN MATCH_MP_TAC CBDRST_RING_COSET_SHIFT THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER];
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of] THEN ASM SET_TAC[]]);;

(* ========================================================================= *)
(* The product of two Gaussian tensors at the entries of (x,y) kp, kp in the *)
(* maximal compact subgroup.                                                 *)
(*                                                                           *)
(* Route: at an embedding the matrix of kp is a row isometry, so the product *)
(* of the two Gaussians is the product of the Gaussians of x and y. The      *)
(* finite part K of kp and its inverse M have integral entries, so (a,b) K   *)
(* lies in (v1,v2) + (d O^)^2 exactly when (a,b) lies in (v1,v2) M +         *)
(* (d O^)^2. The points (v1,v2) M lie in the compact set v1 O^ + v2 O^,      *)
(* which finitely many cosets of d O^ cover; a coset is not changed when its *)
(* base point is replaced by another one of its points.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Ring algebra: cosets p + d s of a subring s under a matrix K with inverse *)
(* M, both with entries in s; change of the base point of a coset.           *)
(* ------------------------------------------------------------------------- *)

let CBDRST_COSET_PAIR_MATRIX = prove
 (`!(r:A ring) s d v1 v2 k11 k12 k21 k22 m11 m12 m21 m22 a b.
     s subring_of r /\
     d IN ring_carrier r /\ v1 IN ring_carrier r /\ v2 IN ring_carrier r /\
     a IN ring_carrier r /\ b IN ring_carrier r /\
     k11 IN s /\ k12 IN s /\ k21 IN s /\ k22 IN s /\
     m11 IN s /\ m12 IN s /\ m21 IN s /\ m22 IN s /\
     ring_add r (ring_mul r k11 m11) (ring_mul r k12 m21) = ring_1 r /\
     ring_add r (ring_mul r k11 m12) (ring_mul r k12 m22) = ring_0 r /\
     ring_add r (ring_mul r k21 m11) (ring_mul r k22 m21) = ring_0 r /\
     ring_add r (ring_mul r k21 m12) (ring_mul r k22 m22) = ring_1 r /\
     ring_add r (ring_mul r m11 k11) (ring_mul r m12 k21) = ring_1 r /\
     ring_add r (ring_mul r m11 k12) (ring_mul r m12 k22) = ring_0 r /\
     ring_add r (ring_mul r m21 k11) (ring_mul r m22 k21) = ring_0 r /\
     ring_add r (ring_mul r m21 k12) (ring_mul r m22 k22) = ring_1 r
     ==> ((?z. z IN s /\
               ring_add r (ring_mul r a k11) (ring_mul r b k21) =
               ring_add r v1 (ring_mul r d z)) /\
          (?z. z IN s /\
               ring_add r (ring_mul r a k12) (ring_mul r b k22) =
               ring_add r v2 (ring_mul r d z)) <=>
          (?z. z IN s /\
               a = ring_add r (ring_add r (ring_mul r v1 m11)
                                          (ring_mul r v2 m21))
                              (ring_mul r d z)) /\
          (?z. z IN s /\
               b = ring_add r (ring_add r (ring_mul r v1 m12)
                                          (ring_mul r v2 m22))
                              (ring_mul r d z)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(k11:A) IN ring_carrier r /\ k12 IN ring_carrier r /\
    k21 IN ring_carrier r /\ k22 IN ring_carrier r /\
    m11 IN ring_carrier r /\ m12 IN ring_carrier r /\
    m21 IN ring_carrier r /\ m22 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `z1:A` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `z2:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(z1:A) IN ring_carrier r /\ z2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_add r (ring_mul r z1 m11) (ring_mul r z2 m21):A` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC_ALL(RING_RULE
       `ring_add r (ring_mul r a k11) (ring_mul r b k21) =
        ring_add r v1 (ring_mul r d z1) /\
        ring_add r (ring_mul r a k12) (ring_mul r b k22) =
        ring_add r v2 (ring_mul r d z2) /\
        ring_add r (ring_mul r k11 m11) (ring_mul r k12 m21) = ring_1 r /\
        ring_add r (ring_mul r k21 m11) (ring_mul r k22 m21) = ring_0 r
        ==> (a:A) =
            ring_add r (ring_add r (ring_mul r v1 m11) (ring_mul r v2 m21))
              (ring_mul r d
                 (ring_add r (ring_mul r z1 m11) (ring_mul r z2 m21)))`))
      THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_add r (ring_mul r z1 m12) (ring_mul r z2 m22):A` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC_ALL(RING_RULE
       `ring_add r (ring_mul r a k11) (ring_mul r b k21) =
        ring_add r v1 (ring_mul r d z1) /\
        ring_add r (ring_mul r a k12) (ring_mul r b k22) =
        ring_add r v2 (ring_mul r d z2) /\
        ring_add r (ring_mul r k11 m12) (ring_mul r k12 m22) = ring_0 r /\
        ring_add r (ring_mul r k21 m12) (ring_mul r k22 m22) = ring_1 r
        ==> (b:A) =
            ring_add r (ring_add r (ring_mul r v1 m12) (ring_mul r v2 m22))
              (ring_mul r d
                 (ring_add r (ring_mul r z1 m12) (ring_mul r z2 m22)))`))
      THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `z1:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
     (X_CHOOSE_THEN `z2:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    SUBGOAL_THEN `(z1:A) IN ring_carrier r /\ z2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_add r (ring_mul r z1 k11) (ring_mul r z2 k21):A` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC_ALL(RING_RULE
       `ring_add r (ring_mul r m11 k11) (ring_mul r m12 k21) = ring_1 r /\
        ring_add r (ring_mul r m21 k11) (ring_mul r m22 k21) = ring_0 r
        ==> ring_add r
             (ring_mul r
               (ring_add r (ring_add r (ring_mul r v1 m11)
                                       (ring_mul r v2 m21))
                           (ring_mul r d z1)) k11)
             (ring_mul r
               (ring_add r (ring_add r (ring_mul r v1 m12)
                                       (ring_mul r v2 m22))
                           (ring_mul r d z2)) k21) =
            ring_add r v1
              (ring_mul r d
                 (ring_add r (ring_mul r z1 k11) (ring_mul r z2 k21)):A)`))
      THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_add r (ring_mul r z1 k12) (ring_mul r z2 k22):A` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC_ALL(RING_RULE
       `ring_add r (ring_mul r m11 k12) (ring_mul r m12 k22) = ring_0 r /\
        ring_add r (ring_mul r m21 k12) (ring_mul r m22 k22) = ring_1 r
        ==> ring_add r
             (ring_mul r
               (ring_add r (ring_add r (ring_mul r v1 m11)
                                       (ring_mul r v2 m21))
                           (ring_mul r d z1)) k12)
             (ring_mul r
               (ring_add r (ring_add r (ring_mul r v1 m12)
                                       (ring_mul r v2 m22))
                           (ring_mul r d z2)) k22) =
            ring_add r v2
              (ring_mul r d
                 (ring_add r (ring_mul r z1 k12) (ring_mul r z2 k22)):A)`))
      THEN ASM_REWRITE_TAC[]]]);;

let CBDRST_COSET_REPRESENTATIVE = prove
 (`!(r:A ring) s d p q z0 y.
     s subring_of r /\ d IN ring_carrier r /\ q IN ring_carrier r /\
     z0 IN s /\ p = ring_add r q (ring_mul r d z0)
     ==> ((?z. z IN s /\ y = ring_add r p (ring_mul r d z)) <=>
          (?z. z IN s /\ y = ring_add r q (ring_mul r d z)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN `(z0:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  (SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC])
  THENL
   [EXISTS_TAC `ring_add r z0 z:A` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_add r (ring_add r q (ring_mul r d z0)) (ring_mul r d z) =
      ring_add r q (ring_mul r d (ring_add r z0 (z:A)))`)) THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_add r z (ring_neg r z0):A` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_add r q (ring_mul r d z) =
      ring_add r (ring_add r q (ring_mul r d z0))
        (ring_mul r d (ring_add r z (ring_neg r (z0:A))))`)) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Products of two indicators with values in C.                              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_INDICATOR_PAIR_EQ = prove
 (`!a1 a2 b1 b2.
     (a1 /\ a2 <=> b1 /\ b2)
     ==> (if a1 then Cx(&1) else Cx(&0)) * (if a2 then Cx(&1) else Cx(&0)) =
         (if b1 then Cx(&1) else Cx(&0)) * (if b2 then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`a1:bool`; `a2:bool`; `b1:bool`; `b2:bool`] THEN
  REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let CBDRST_INDICATOR_EQ_1 = prove
 (`!p. (if p then Cx(&1) else Cx(&0)) = Cx(&1) <=> p`,
  GEN_TAC THEN BOOL_CASES_TAC `p:bool` THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The maximal compact subgroup: the finite part of an element and of its    *)
(* inverse are integral, and inverse to each other entry by entry; at an     *)
(* embedding the matrix is a row isometry.                                   *)
(* ------------------------------------------------------------------------- *)

let CBDRST_MAXIMAL_COMPACT_FINITE_PART = prove
 (`!(k:A ring) (kp:(rst_ad)^2^2).
     number_field k /\ kp IN adelic_maximal_compact k
     ==> ?(m11:rst_fa) (m12:rst_fa) (m21:rst_fa) (m22:rst_fa).
           SND(kp$1$1) IN integral_finite_adeles(ring_of_integers k) /\
           SND(kp$1$2) IN integral_finite_adeles(ring_of_integers k) /\
           SND(kp$2$1) IN integral_finite_adeles(ring_of_integers k) /\
           SND(kp$2$2) IN integral_finite_adeles(ring_of_integers k) /\
           m11 IN integral_finite_adeles(ring_of_integers k) /\
           m12 IN integral_finite_adeles(ring_of_integers k) /\
           m21 IN integral_finite_adeles(ring_of_integers k) /\
           m22 IN integral_finite_adeles(ring_of_integers k) /\
           ring_add (finite_adele_ring(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               (SND(kp$1$1)) m11)
            (ring_mul (finite_adele_ring(ring_of_integers k))
               (SND(kp$1$2)) m21) =
           ring_1 (finite_adele_ring(ring_of_integers k)) /\
           ring_add (finite_adele_ring(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               (SND(kp$1$1)) m12)
            (ring_mul (finite_adele_ring(ring_of_integers k))
               (SND(kp$1$2)) m22) =
           ring_0 (finite_adele_ring(ring_of_integers k)) /\
           ring_add (finite_adele_ring(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               (SND(kp$2$1)) m11)
            (ring_mul (finite_adele_ring(ring_of_integers k))
               (SND(kp$2$2)) m21) =
           ring_0 (finite_adele_ring(ring_of_integers k)) /\
           ring_add (finite_adele_ring(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               (SND(kp$2$1)) m12)
            (ring_mul (finite_adele_ring(ring_of_integers k))
               (SND(kp$2$2)) m22) =
           ring_1 (finite_adele_ring(ring_of_integers k)) /\
           ring_add (finite_adele_ring(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               m11 (SND(kp$1$1)))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               m12 (SND(kp$2$1))) =
           ring_1 (finite_adele_ring(ring_of_integers k)) /\
           ring_add (finite_adele_ring(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               m11 (SND(kp$1$2)))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               m12 (SND(kp$2$2))) =
           ring_0 (finite_adele_ring(ring_of_integers k)) /\
           ring_add (finite_adele_ring(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               m21 (SND(kp$1$1)))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               m22 (SND(kp$2$1))) =
           ring_0 (finite_adele_ring(ring_of_integers k)) /\
           ring_add (finite_adele_ring(ring_of_integers k))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               m21 (SND(kp$1$2)))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               m22 (SND(kp$2$2))) =
           ring_1 (finite_adele_ring(ring_of_integers k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adelic_maximal_compact; adelic_level_zero; finite_level_zero;
              finite_level_zero_matrix; IN_ELIM_THM; GENERAL_LINEAR_GROUP;
              FORALL_1_2_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
  ABBREV_TAC
   `mf = ring_matrix_inv (finite_adele_ring(ring_of_integers (k:A ring)))
           ((lambda i j. SND((kp:(rst_ad)^2^2)$i$j)):(rst_fa)^2^2)` THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers (k:A ring)))
                (mf:(rst_fa)^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "mf" THEN REWRITE_TAC[RING_MATRIX_INV]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(mf:(rst_fa)^2^2)$1$1`; `(mf:(rst_fa)^2^2)$1$2`;
    `(mf:(rst_fa)^2^2)$2$1`; `(mf:(rst_fa)^2^2)$2$2`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `(lambda i j. SND((kp:(rst_ad)^2^2)$i$j)):(rst_fa)^2^2`;
    `mf:(rst_fa)^2^2`] RING_MATRIX_MUL_2) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `mf:(rst_fa)^2^2`;
    `(lambda i j. SND((kp:(rst_ad)^2^2)$i$j)):(rst_fa)^2^2`]
   RING_MATRIX_MUL_2) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `(lambda i j. SND((kp:(rst_ad)^2^2)$i$j)):(rst_fa)^2^2`]
   RING_MATRIX_MUL_RINV) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `(lambda i j. SND((kp:(rst_ad)^2^2)$i$j)):(rst_fa)^2^2`]
   RING_MATRIX_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_MATRIX_1_COMPONENT; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN ASM_REWRITE_TAC[]);;

let CBDRST_MAXIMAL_COMPACT_ISOMETRY = prove
 (`!(k:A ring) (kp:(rst_ad)^2^2) e x y.
     kp IN adelic_maximal_compact k /\ e IN complex_embeddings k
     ==> norm(x * FST(kp$1$1) e + y * FST(kp$2$1) e) pow 2 +
         norm(x * FST(kp$1$2) e + y * FST(kp$2$2) e) pow 2 =
         norm x pow 2 + norm y pow 2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adelic_maximal_compact; IN_ELIM_THM; complex_row_isometry] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:A->complex`) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:complex`; `y:complex`] o CONJUNCT2) THEN
  REWRITE_TAC[]);;

let CBDRST_GAUSSIAN_PAIR_MAXIMAL_COMPACT = prove
 (`!(k:A ring) c (kp:(rst_ad)^2^2) (x:rst_ad) (y:rst_ad).
     number_field k /\ kp IN adelic_maximal_compact k
     ==> Cx(exp(--c * sum (complex_embeddings k)
            (\e. norm(FST(ring_add (adele_ring k)
                       (ring_mul (adele_ring k) x (kp$1$1))
                       (ring_mul (adele_ring k) y (kp$2$1))) e) pow 2))) *
         Cx(exp(--c * sum (complex_embeddings k)
            (\e. norm(FST(ring_add (adele_ring k)
                       (ring_mul (adele_ring k) x (kp$1$2))
                       (ring_mul (adele_ring k) y (kp$2$2))) e) pow 2))) =
         Cx(exp(--c * sum (complex_embeddings k)
                          (\e. norm(FST x e) pow 2))) *
         Cx(exp(--c * sum (complex_embeddings k)
                          (\e. norm(FST y e) pow 2)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM REAL_EXP_ADD; GSYM REAL_ADD_LDISTRIB] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_ADD; FINITE_COMPLEX_EMBEDDINGS] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[ADELE_RING_FST_COMPONENTS] THEN
  MATCH_MP_TAC CBDRST_MAXIMAL_COMPACT_ISOMETRY THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many cosets of d O^ cover the compact set v1 O^ + v2 O^.         *)
(* ------------------------------------------------------------------------- *)

let CBDRST_COSET_FINITE_COVER = prove
 (`!(k:A ring) d (v1:rst_fa) (v2:rst_fa).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     v2 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ?rs. FINITE rs /\
              rs SUBSET ring_carrier(finite_adele_ring(ring_of_integers k)) /\
              !a b. a IN integral_finite_adeles(ring_of_integers k) /\
                    b IN integral_finite_adeles(ring_of_integers k)
                    ==> ?q z0. q IN rs /\
                               z0 IN integral_finite_adeles
                                       (ring_of_integers k) /\
                               ring_add (finite_adele_ring(ring_of_integers k))
                                (ring_mul
                                  (finite_adele_ring(ring_of_integers k))
                                  v1 a)
                                (ring_mul
                                  (finite_adele_ring(ring_of_integers k))
                                  v2 b) =
                               ring_add (finite_adele_ring(ring_of_integers k))
                                q
                                (ring_mul
                                  (finite_adele_ring(ring_of_integers k))
                                  d z0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    COMPACT_IN_INTEGRAL_FINITE_ADELES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ABBREV_TAC `far = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `fat = finite_adele_topology(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oh = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC
   `cs = IMAGE (\p:rst_fa#rst_fa.
                  ring_add far (ring_mul far v1 (FST p))
                               (ring_mul far v2 (SND p)))
               (oh CROSS oh)` THEN
  SUBGOAL_THEN `compact_in fat (cs:rst_fa->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `prod_topology (fat:rst_fa topology) fat` THEN
    ASM_REWRITE_TAC[COMPACT_IN_CROSS] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; ETA_AX; CONTINUOUS_MAP_FST;
                    CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE o
    check (fun th -> rand(concl th) = `cs:rst_fa->bool`)) THEN
  ABBREV_TAC
   `cf = \q:rst_fa.
           {x | x IN topspace fat /\
                (if ?z. z IN oh /\ x = ring_add far q (ring_mul far d z)
                 then Cx(&1) else Cx(&0)) IN {Cx(&1)}}` THEN
  FIRST_ASSUM(MP_TAC o SPEC `IMAGE (cf:rst_fa->rst_fa->bool) cs` o
    CONJUNCT2 o GEN_REWRITE_RULE I [compact_in] o
    check (fun th -> rand(concl th) = `cs:rst_fa->bool`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `q:rst_fa` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `d:rst_fa`; `q:rst_fa`]
        SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[schwartz_bruhat] THEN
      DISCH_THEN(MP_TAC o SPEC `{Cx(&1)}` o CONJUNCT1) THEN
      EXPAND_TAC "cf" THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:rst_fa` THEN DISCH_TAC THEN
      EXISTS_TAC `x:rst_fa` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "cf" THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING; CBDRST_INDICATOR_EQ_1] THEN
      SUBGOAL_THEN `(x:rst_fa) IN ring_carrier far` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_0 far:rst_fa` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vfam:(rst_fa->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`cf:rst_fa->rst_fa->bool`; `cs:rst_fa->bool`;
    `vfam:(rst_fa->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:rst_fa->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rs:rst_fa->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:rst_fa`; `b:rst_fa`] THEN STRIP_TAC THEN
  UNDISCH_TAC `(cs:rst_fa->bool) SUBSET UNIONS vfam` THEN
  ASM_REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_add far (ring_mul far v1 a) (ring_mul far v2 b):rst_fa`) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(a:rst_fa),(b:rst_fa)` THEN
    ASM_REWRITE_TAC[IN_CROSS; FST; SND];
    ALL_TAC] THEN
  EXPAND_TAC "cf" THEN
  REWRITE_TAC[IN_ELIM_THM; IN_SING; CBDRST_INDICATOR_EQ_1] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)

let ADELIC_GAUSSIAN_TENSOR_PAIR_MAXIMAL_COMPACT = prove
 (`!(k:A ring) c d (v1:rst_fa) (v2:rst_fa).
     number_field k /\ &0 < c /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     v1 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     v2 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ?t. FINITE t /\
             !kp. kp IN adelic_maximal_compact k
                  ==> ?(p1:rst_fa) (p2:rst_fa).
                        (p1,p2) IN t /\
                        p1 IN ring_carrier
                               (finite_adele_ring(ring_of_integers k)) /\
                        p2 IN ring_carrier
                               (finite_adele_ring(ring_of_integers k)) /\
                        !x y. x IN ring_carrier(adele_ring k) /\
                              y IN ring_carrier(adele_ring k)
                              ==> (Cx(exp(--c * sum (complex_embeddings k)
                                     (\e. norm(FST(ring_add (adele_ring k)
                                           (ring_mul (adele_ring k) (x)
                                              (kp$1$1))
                                           (ring_mul (adele_ring k) (y)
                                              (kp$2$1))) e) pow 2))) *
                                   (if ?z. z IN integral_finite_adeles
                                                  (ring_of_integers k) /\
                                           SND(ring_add (adele_ring k)
                                                (ring_mul (adele_ring k) (x)
                                                   (kp$1$1))
                                                (ring_mul (adele_ring k) (y)
                                                   (kp$2$1))) =
                                           ring_add (finite_adele_ring
                                                      (ring_of_integers k))
                                             v1
                                             (ring_mul (finite_adele_ring
                                                         (ring_of_integers k))
                                                d z)
                                    then Cx(&1) else Cx(&0))) *
                                  (Cx(exp(--c * sum (complex_embeddings k)
                                     (\e. norm(FST(ring_add (adele_ring k)
                                           (ring_mul (adele_ring k) (x)
                                              (kp$1$2))
                                           (ring_mul (adele_ring k) (y)
                                              (kp$2$2))) e) pow 2))) *
                                   (if ?z. z IN integral_finite_adeles
                                                  (ring_of_integers k) /\
                                           SND(ring_add (adele_ring k)
                                                (ring_mul (adele_ring k) (x)
                                                   (kp$1$2))
                                                (ring_mul (adele_ring k) (y)
                                                   (kp$2$2))) =
                                           ring_add (finite_adele_ring
                                                      (ring_of_integers k))
                                             v2
                                             (ring_mul (finite_adele_ring
                                                         (ring_of_integers k))
                                                d z)
                                    then Cx(&1) else Cx(&0))) =
                                  (Cx(exp(--c * sum (complex_embeddings k)
                                             (\e. norm(FST(x) e) pow 2))) *
                                   (if ?z. z IN integral_finite_adeles
                                                  (ring_of_integers k) /\
                                           SND(x) =
                                           ring_add (finite_adele_ring
                                                      (ring_of_integers k))
                                             p1
                                             (ring_mul (finite_adele_ring
                                                         (ring_of_integers k))
                                                d z)
                                    then Cx(&1) else Cx(&0))) *
                                  (Cx(exp(--c * sum (complex_embeddings k)
                                             (\e. norm(FST(y) e) pow 2))) *
                                   (if ?z. z IN integral_finite_adeles
                                                  (ring_of_integers k) /\
                                           SND(y) =
                                           ring_add (finite_adele_ring
                                                      (ring_of_integers k))
                                             p2
                                             (ring_mul (finite_adele_ring
                                                         (ring_of_integers k))
                                                d z)
                                    then Cx(&1) else Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:rst_fa`; `v1:rst_fa`; `v2:rst_fa`]
    CBDRST_COSET_FINITE_COVER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:rst_fa->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "cov")))) THEN
  EXISTS_TAC `(rs:rst_fa->bool) CROSS rs` THEN
  ASM_SIMP_TAC[FINITE_CROSS] THEN
  X_GEN_TAC `kp:(rst_ad)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `kp:(rst_ad)^2^2`]
    CBDRST_MAXIMAL_COMPACT_FINITE_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m11:rst_fa` (X_CHOOSE_THEN `m12:rst_fa`
   (X_CHOOSE_THEN `m21:rst_fa` (X_CHOOSE_THEN `m22:rst_fa`
     STRIP_ASSUME_TAC)))) THEN
  USE_THEN "cov" (MP_TAC o SPECL [`m11:rst_fa`; `m21:rst_fa`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:rst_fa`
   (X_CHOOSE_THEN `w1:rst_fa` STRIP_ASSUME_TAC)) THEN
  USE_THEN "cov" (MP_TAC o SPECL [`m12:rst_fa`; `m22:rst_fa`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:rst_fa`
   (X_CHOOSE_THEN `w2:rst_fa` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(q1:rst_fa) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
    (q2:rst_fa) IN ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`q1:rst_fa`; `q2:rst_fa`] THEN
  ASM_REWRITE_TAC[IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`x:rst_ad`; `y:rst_ad`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SND(x:rst_ad) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
    SND(y:rst_ad) IN ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ADELE_RING_CARRIER_SND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(g1:complex) * g2 = gx * gy /\ (i1:complex) * i2 = j1 * j2
    ==> (g1 * i1) * (g2 * i2) = (gx * j1) * (gy * j2)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDRST_GAUSSIAN_PAIR_MAXIMAL_COMPACT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDRST_INDICATOR_PAIR_EQ THEN
  REWRITE_TAC[CBDRST_ADELE_PARTS] THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `integral_finite_adeles(ring_of_integers (k:A ring))`;
    `d:rst_fa`; `v1:rst_fa`; `v2:rst_fa`;
    `SND((kp:(rst_ad)^2^2)$1$1)`; `SND((kp:(rst_ad)^2^2)$1$2)`;
    `SND((kp:(rst_ad)^2^2)$2$1)`; `SND((kp:(rst_ad)^2^2)$2$2)`;
    `m11:rst_fa`; `m12:rst_fa`; `m21:rst_fa`; `m22:rst_fa`;
    `SND(x:rst_ad)`; `SND(y:rst_ad)`] CBDRST_COSET_PAIR_MATRIX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN BINOP_TAC THEN
  MATCH_MP_TAC CBDRST_COSET_REPRESENTATIVE THENL
   [EXISTS_TAC `w1:rst_fa`; EXISTS_TAC `w2:rst_fa`] THEN
  ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING]);;

(* ========================================================================= *)
(* The sums of the translates of an adelic Schwartz-Bruhat function over k   *)
(* are bounded uniformly in the translate.                                   *)
(*                                                                           *)
(* Route: induction over the span. For a pure tensor g (x) h the sum is      *)
(* k-periodic in the translate x, so x may be taken in the adelic box of an  *)
(* integral basis: its finite part is integral and its components at the     *)
(* embeddings are bounded. Then norm(h) at the finite part of x + a is at    *)
(* most hh'(a) for one majorant hh' (THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES),   *)
(* and the value of g is at most a constant times the weight                 *)
(* prod (1 + v a)^-N of a (the sup decay APSB_AP_MIXED_SUP_DECAY of a        *)
(* Schwartz function, kept uniform over the bounded translates); the weights *)
(* are summable over a fractional ideal                                      *)
(* (MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND).                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The norm of a Schwartz-Bruhat function is one.                            *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_NORM = prove
 (`!(top:A topology) h.
     schwartz_bruhat top h ==> schwartz_bruhat top (\y. Cx(norm(h y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{c:complex | Cx(norm c) IN s}`) THEN
    REWRITE_TAC[IN_ELIM_THM];
    SUBGOAL_THEN
     `{x:A | x IN topspace top /\ ~(Cx(norm((h:A->complex) x)) = Cx(&0))} =
      {x | x IN topspace top /\ ~(h x = Cx(&0))}`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; CX_INJ; COMPLEX_NORM_ZERO]]);;

(* ------------------------------------------------------------------------- *)
(* From the sup decay to the product weights, with a bounded shift r.        *)
(* ------------------------------------------------------------------------- *)

let CBDRST_SUP_DECAY_ARITH = prove
 (`!c0 su r m1 m2 gy p1 p2.
     &0 <= su /\ &0 <= r /\ &0 <= gy /\
     (&1 + su) pow (m1 + m2) * gy <= c0 /\
     inv((&1 + (su + r)) pow m1) <= p1 /\
     inv((&1 + (su + r)) pow m2) <= p2
     ==> gy <= (abs c0 * (&1 + r) pow (m1 + m2)) * p1 * p2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < (&1 + (su + r)) pow m1 /\ &0 < (&1 + (su + r)) pow m2 /\
    &0 < (&1 + (su + r)) pow (m1 + m2) /\
    &0 <= (&1 + r) pow (m1 + m2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC REAL_POW_LT ORELSE MATCH_MP_TAC REAL_POW_LE) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gy * (&1 + (su + r)) pow (m1 + m2) <=
    abs c0 * (&1 + r) pow (m1 + m2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `gy * ((&1 + r) * (&1 + su)) pow (m1 + m2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= r * su ==> &1 + (su + r) <= (&1 + r) * (&1 + su)`) THEN
      ASM_SIMP_TAC[REAL_LE_MUL];
      REWRITE_TAC[REAL_POW_MUL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `(&1 + r) pow (m1 + m2) * c0` THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[REAL_ARITH `gy * a * b = a * (b * gy):real`] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs c0 * (&1 + r) pow (m1 + m2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  ABBREV_TAC `kc = abs c0 * (&1 + r) pow (m1 + m2)` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `kc * inv((&1 + (su + r)) pow (m1 + m2))` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
    REWRITE_TAC[REAL_POW_ADD; REAL_INV_MUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]]);;

(* ------------------------------------------------------------------------- *)
(* A Schwartz function at a principal point shifted by a bounded infinite    *)
(* adele is bounded by a constant times the weight of the principal point.   *)
(* ------------------------------------------------------------------------- *)

let CBDRST_MIXED_SCHWARTZ_TRANSLATE_WEIGHT = prove
 (`!(k:A ring) gs r nw.
     number_field k /\ mixed_schwartz k gs /\ &0 <= r
     ==> ?cb. &0 <= cb /\
              !a s. a IN ring_carrier k /\
                    s IN ring_carrier(infinite_adele_ring k) /\
                    (!e. e IN complex_embeddings k ==> norm(s e) <= r)
                    ==> norm(gs(mixed_space_map k
                               (ring_add (infinite_adele_ring k)
                                  (infinite_adele_map k a) s))) <=
                        cb * product (real_infinite_places k)
                                     (\v. inv((&1 + v a) pow nw)) *
                             product (complex_infinite_places k)
                                     (\v. inv((&1 + v a) pow (2 * nw)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gs:((A->real)->real)#((A->real)->complex)->complex`;
    `nw * CARD(real_infinite_places (k:A ring)) +
     (2 * nw) * CARD(complex_infinite_places k)`]
   APSB_AP_MIXED_SUP_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  EXISTS_TAC
   `abs c0 * (&1 + r) pow
      (nw * CARD(real_infinite_places (k:A ring)) +
       (2 * nw) * CARD(complex_infinite_places k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:(A->complex)->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(real_infinite_places (k:A ring)) /\
    FINITE(complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `zs = ring_add (infinite_adele_ring k)
           (infinite_adele_map k (a:A)) s` THEN
  SUBGOAL_THEN
   `!f. f IN complex_embeddings (k:A ring)
        ==> (zs:(A->complex)->complex) f = f a + s f`
  ASSUME_TAC THENL
   [EXPAND_TAC "zs" THEN
    REWRITE_TAC[INFINITE_ADELE_RING; infinite_adele_map] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(zs:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "zs" THEN MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `y = mixed_space_map k (zs:(A->complex)->complex)` THEN
  SUBGOAL_THEN
   `(y:((A->real)->real)#((A->real)->complex)) IN
    topspace(mixed_space_topology k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                GSYM MIXED_SPACE_RING_SHAPE] THEN
    EXPAND_TAC "y" THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `y:((A->real)->real)#((A->real)->complex)`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:((A->real)->real)#((A->real)->complex)`]
    APSB_ADH_L198_SUPF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `su = sup({abs(FST (y:((A->real)->real)#((A->real)->complex)) v) |
              v IN real_infinite_places (k:A ring)} UNION
             {norm(SND y w) | w IN complex_infinite_places k})` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  (* each place of a is at most su + r *)
  SUBGOAL_THEN
   `(!v. v IN real_infinite_places (k:A ring)
         ==> &0 <= v (a:A) /\ v a <= su + r) /\
    (!v. v IN complex_infinite_places (k:A ring)
         ==> &0 <= v (a:A) /\ v a <= su + r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
      [ASM_SMT_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
       ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
     ABBREV_TAC `f = infinite_place_embedding (k:A ring) v` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
     REWRITE_TAC[NORM_POS_LE] THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `f:A->complex` o
       check (fun th -> is_forall(concl th) &&
                        free_in `r:real` (concl th))) THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC)
    THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((f:A->complex) x)` o
        check (fun th -> is_forall(concl th) &&
                 free_in `real_infinite_places (k:A ring)` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "y" THEN
      REWRITE_TAC[mixed_space_map] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `real((f:A->complex) a)` MP_TAC THENL
       [SUBGOAL_THEN `(f:A->complex) IN real_embeddings k` MP_TAC THENL
         [ASM_SMT_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
        REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_NORM) THEN
      REWRITE_TAC[RE_ADD] THEN
      MP_TAC(SPEC `(s:(A->complex)->complex) f` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((f:A->complex) x)` o
        check (fun th -> is_forall(concl th) &&
                 free_in `complex_infinite_places (k:A ring)` (concl th)))
      THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "y" THEN
      REWRITE_TAC[mixed_space_map] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      UNDISCH_TAC `norm((s:(A->complex)->complex) f) <= r` THEN
      CONV_TAC NORM_ARITH];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDRST_SUP_DECAY_ARITH THEN EXISTS_TAC `su:real` THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THEN
  MATCH_MP_TAC THSM_PRODUCT_INV_POW_LOWER THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The weights times a majorant on the finite adeles have bounded finite     *)
(* partial sums over k (the pattern of THSM_GAUSSIAN_LATTICE_SUM_BOUND of    *)
(* FLT/thetasum.ml, with the weight in place of the Gaussian).               *)
(* ------------------------------------------------------------------------- *)

let CBDRST_WEIGHT_LE_1 = prove
 (`!(k:A ring) n m x.
     number_field k
     ==> &0 <= product (real_infinite_places k)
                       (\v. inv((&1 + v x) pow n)) *
               product (complex_infinite_places k)
                       (\v. inv((&1 + v x) pow m)) /\
         product (real_infinite_places k) (\v. inv((&1 + v x) pow n)) *
         product (complex_infinite_places k) (\v. inv((&1 + v x) pow m))
         <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(real_infinite_places (k:A ring)) /\
    FINITE(complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j v. v IN infinite_places (k:A ring)
          ==> &0 <= inv((&1 + v (x:A)) pow j) /\
              inv((&1 + v x) pow j) <= &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_places; FORALL_IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `f:A->complex`] THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_LE_INV_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN
      MP_TAC(ISPEC `(f:A->complex) x` NORM_POS_LE) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
      MP_TAC(ISPEC `(f:A->complex) x` NORM_POS_LE) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j v. v IN real_infinite_places (k:A ring)
           ==> &0 <= inv((&1 + v (x:A)) pow j) /\
               inv((&1 + v x) pow j) <= &1) /\
    (!j v. v IN complex_infinite_places (k:A ring)
           ==> &0 <= inv((&1 + v (x:A)) pow j) /\
               inv((&1 + v x) pow j) <= &1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= product (real_infinite_places (k:A ring))
                  (\v. inv((&1 + v (x:A)) pow n)) /\
    product (real_infinite_places k) (\v. inv((&1 + v x) pow n)) <= &1 /\
    &0 <= product (complex_infinite_places k)
                  (\v. inv((&1 + v x) pow m)) /\
    product (complex_infinite_places k) (\v. inv((&1 + v x) pow m)) <= &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC PRODUCT_POS_LE ORELSE MATCH_MP_TAC PRODUCT_LE_1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]);;

let CBDRST_WEIGHT_LATTICE_SUM = prove
 (`!(k:A ring) hh.
     number_field k /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y))
     ==> ?nw bd.
           !t. FINITE t /\ t SUBSET ring_carrier k
               ==> sum t (\a. (product (real_infinite_places k)
                                       (\v. inv((&1 + v a) pow nw)) *
                               product (complex_infinite_places k)
                                       (\v. inv((&1 + v a) pow (2 * nw)))) *
                              hh(finite_adele_map (ring_of_integers k,k) I a))
                   <= bd`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\y:rst_fa. Cx(hh y)`]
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
          ==> hh(finite_adele_map (ring_of_integers k,k) I x) <= bh`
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
     `(hh:rst_fa->real)
      (finite_adele_map (ring_of_integers k,k) I (ring_0 k:A))` THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `jj0 = {x:A | x IN ring_carrier k /\
                 ring_mul k d x IN ring_carrier(ring_of_integers k)}` THEN
  MP_TAC(ISPECL [`k:A ring`; `jj0:A->bool`; `0`; `0`; `&1`]
    MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN EXPAND_TAC "jj0" THEN
    MATCH_MP_TAC THSM_FRACTIONAL_IDEAL_DENOMINATOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o SPEC `n0:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cwt:real` (MP_TAC o SPEC `&1`)) THEN
  REWRITE_TAC[REAL_LE_REFL; real_pow; REAL_MUL_LID; REAL_INV_1;
              REAL_MUL_RID] THEN
  DISCH_THEN(LABEL_TAC "wt") THEN
  MAP_EVERY EXISTS_TAC [`n0:num`; `bh + bh * cwt`] THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\x:A. (if x = ring_0 k then bh else &0) +
                 bh *
                 (if x IN jj0 /\ ~(x = ring_0 k)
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
    MP_TAC(ISPECL [`k:A ring`; `n0:num`; `2 * n0`; `x:A`]
      CBDRST_WEIGHT_LE_1) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `wx = product (real_infinite_places (k:A ring))
                   (\v. inv((&1 + v (x:A)) pow n0)) *
           product (complex_infinite_places k)
                   (\v. inv((&1 + v x) pow (2 * n0)))` THEN
    ABBREV_TAC
     `hx = (hh:rst_fa->real)
           (finite_adele_map (ring_of_integers k,k) I (x:A))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= hx /\ hx <= bh` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "hx" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LID] THEN COND_CASES_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `hx = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        UNDISCH_TAC `~((x:A) IN jj0)` THEN EXPAND_TAC "jj0" THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]]];
    ASM_SIMP_TAC[SUM_ADD; SUM_LMUL] THEN REWRITE_TAC[SUM_DELTA] THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= bh /\ b <= c ==> a + b <= bh + c`) THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "wt" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_RESTRICT] THEN SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The points of the adelic box: integral finite part, bounded components.   *)
(* ------------------------------------------------------------------------- *)

let CBDRST_ADELIC_BOX_BOUNDS = prove
 (`!(k:A ring) (w:num->A).
     number_field k
     ==> ?r. &0 <= r /\
             !x. x IN adelic_box k w
                 ==> x IN ring_carrier(adele_ring k) /\
                     SND x IN integral_finite_adeles(ring_of_integers k) /\
                     !e. e IN complex_embeddings k ==> norm(FST x e) <= r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k) (I:A->A)` THEN
  EXISTS_TAC
   `sum {i | i < n}
        (\i. sum (complex_embeddings k)
                 (\e:A->complex. norm(e((w:num->A) i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[adelic_box; infinite_adele_box; IN_ELIM_THM] THEN
  X_GEN_TAC `x:rst_ad` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:A->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((e:A->complex) ((w:num->A) i))` THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL
     [`{e:A->complex}`; `complex_embeddings (k:A ring)`;
      `\e:A->complex. norm(e((w:num->A) i))`] SUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* A translate by a principal adele, rewritten with another base point.      *)
(* ------------------------------------------------------------------------- *)

let CBDRST_ADELE_TRANSLATE_SHIFT = prove
 (`!(k:A ring) (x:rst_ad) y a.
     number_field k /\ x IN ring_carrier(adele_ring k) /\
     y IN ring_carrier k /\ a IN ring_carrier k
     ==> ring_add (adele_ring k) x (adele_map k a) =
         ring_add (adele_ring k)
           (ring_add (adele_ring k) (adele_map k y) x)
           (adele_map k (ring_sub k a y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map k (y:A)`; `x:rst_ad`;
    `adele_map k (a:A)`]
   (RING_RULE
    `!r (p:A) q s.
       ring_add r q s = ring_add r (ring_add r p q) (ring_sub r s p)`)) THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The bound for a pure tensor.                                              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PURE_TENSOR_TRANSLATE_SUM_BOUND = prove
 (`!(k:A ring) (f:rst_ad->complex).
     number_field k /\ adelic_pure_tensor k f
     ==> ?b. !x t. x IN ring_carrier(adele_ring k) /\
                   FINITE t /\ t SUBSET ring_carrier k
                   ==> sum t (\a. norm(f(ring_add (adele_ring k) x
                                           (adele_map k a)))) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`] CBDRST_ADELIC_BOX_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "box"))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adelic_pure_tensor]) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `gs:((A->real)->real)#((A->real)->complex)->complex`
   (X_CHOOSE_THEN `h:rst_fa->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ten"))))) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* a majorant hh for the translates of norm(h) by integral adeles *)
  MP_TAC(ISPECL
   [`finite_adele_topology (ring_of_integers (k:A ring))`;
    `finite_adele_topology (ring_of_integers (k:A ring))`;
    `\(x:rst_fa) (u:rst_fa).
        ring_add (finite_adele_ring(ring_of_integers (k:A ring))) x u`;
    `\(x:rst_fa) (u:rst_fa).
        ring_sub (finite_adele_ring(ring_of_integers (k:A ring))) x u`;
    `integral_finite_adeles (ring_of_integers (k:A ring))`;
    `\y:rst_fa. norm((h:rst_fa->complex) y)`]
   THSM_SCHWARTZ_BRUHAT_SUP_TRANSLATES) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY;
                 COMPACT_IN_INTEGRAL_FINITE_ADELES; NORM_POS_LE;
                 SCHWARTZ_BRUHAT_NORM] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
      SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_add r x u) u = (x:A)`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:rst_fa->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sup")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `hh:rst_fa->real`]
    CBDRST_WEIGHT_LATTICE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nw:num`
   (X_CHOOSE_THEN `bd:real` (LABEL_TAC "wsum"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gs:((A->real)->real)#((A->real)->complex)->complex`;
    `r:real`; `nw:num`] CBDRST_MIXED_SCHWARTZ_TRANSLATE_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cb:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gw"))) THEN
  EXISTS_TAC `cb * bd:real` THEN
  MAP_EVERY X_GEN_TAC [`x:rst_ad`; `t:A->bool`] THEN STRIP_TAC THEN
  (* the translate of x in the box *)
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`; `x:rst_ad`]
    ADELIC_BOX_UNIQUE_TRANSLATE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "box" (MP_TAC o SPEC
   `ring_add (adele_ring k) (adele_map k (y:A)) (x:rst_ad)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `x' = ring_add (adele_ring k) (adele_map k (y:A)) (x:rst_ad)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> adele_map k a IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  (* the bound for each term *)
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> norm((f:rst_ad->complex)
                   (ring_add (adele_ring k) x (adele_map k a))) <=
              cb *
              (product (real_infinite_places k)
                       (\v. inv((&1 + v (ring_sub k a y)) pow nw)) *
               product (complex_infinite_places k)
                       (\v. inv((&1 + v (ring_sub k a y)) pow (2 * nw)))) *
              hh(finite_adele_map (ring_of_integers k,k) I
                   (ring_sub k a y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ABBREV_TAC `b:A = ring_sub k a y` THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:rst_ad`; `y:A`; `a:A`]
      CBDRST_ADELE_TRANSLATE_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_add (adele_ring k) x' (adele_map k (b:A)) IN
      ring_carrier(adele_ring k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    USE_THEN "ten" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; CBDRST_ADELE_PARTS; adele_map; FST; SND]
    THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    SUBGOAL_THEN
     `FST(x':rst_ad) IN ring_carrier(infinite_adele_ring k) /\
      SND x' IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
      infinite_adele_map k (b:A) IN ring_carrier(infinite_adele_ring k) /\
      finite_adele_map (ring_of_integers k,k) I b IN
      ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `x':rst_ad`; `x':rst_ad`]
        CBDRST_ADELE_PARTS) THEN
      MP_TAC(ISPECL [`k:A ring`; `adele_map k (b:A)`; `x':rst_ad`]
        CBDRST_ADELE_PARTS) THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[adele_map; FST; SND] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`infinite_adele_ring (k:A ring)`; `FST(x':rst_ad)`;
        `infinite_adele_map k (b:A)`] RING_ADD_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "gw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`finite_adele_ring (ring_of_integers (k:A ring))`;
        `SND(x':rst_ad)`;
        `finite_adele_map (ring_of_integers k,k) I (b:A)`]
        RING_ADD_SYM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\a:A. cb *
                 (\b. (product (real_infinite_places k)
                               (\v. inv((&1 + v b) pow nw)) *
                       product (complex_infinite_places k)
                               (\v. inv((&1 + v b) pow (2 * nw)))) *
                      hh(finite_adele_map (ring_of_integers k,k) I b))
                 (ring_sub k a (y:A)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\a:A. ring_sub k a (y:A)`;
    `\b:A. (product (real_infinite_places k)
                    (\v. inv((&1 + v b) pow nw)) *
            product (complex_infinite_places k)
                    (\v. inv((&1 + v b) pow (2 * nw)))) *
           (hh:rst_fa->real)
           (finite_adele_map (ring_of_integers k,k) I b)`;
    `t:A->bool`] SUM_IMAGE) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `y:A`]
     (RING_RULE
       `!r (p:A) q s. ring_sub r p s = ring_sub r q s ==> p = q`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "wsum" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB THEN ASM_SMT_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The main statement: induction over the span.                              *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND = prove
 (`!(k:A ring) (f:rst_ad->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k
     ==> ?b. !x t. x IN ring_carrier(adele_ring k) /\
                   FINITE t /\ t SUBSET ring_carrier k
                   ==> sum t (\a. norm(f(ring_add (adele_ring k) (x)
                                           (adele_map k a)))) <= b`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`f:rst_ad->complex`,`f:rst_ad->complex`) THEN
  MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:rst_ad->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDRST_PURE_TENSOR_TRANSLATE_SUM_BOUND THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `&0` THEN
    REWRITE_TAC[COMPLEX_NORM_0; SUM_0; REAL_LE_REFL];
    MAP_EVERY X_GEN_TAC [`f:rst_ad->complex`; `f':rst_ad->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b1:real`)
      (X_CHOOSE_TAC `b2:real`)) THEN
    EXISTS_TAC `b1 + b2:real` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum t (\a:A. norm((f:rst_ad->complex)
                        (ring_add (adele_ring k) x (adele_map k a)))) +
      sum t (\a:A. norm((f':rst_ad->complex)
                        (ring_add (adele_ring k) x (adele_map k a))))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
      ASM_REWRITE_TAC[NORM_TRIANGLE];
      MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`c:complex`; `f:rst_ad->complex`] THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
    EXISTS_TAC `norm(c:complex) * b1` THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]]);;

(* ========================================================================= *)
(* Lattice sums of Gaussian majorants, uniform in the idele.                 *)
(*                                                                           *)
(* Route. An idele is c0 * w * r_y with c0 principal, w in a fixed compact   *)
(* set of norm-one ideles (NORM_ONE_IDELE_COMPACT_COVER) and r_y the scalar  *)
(* idele (y at the infinite places, 1 at the finite ones), of norm y pow n.  *)
(* The sum over k is unchanged by c0, and THSM_MAJORANT_IDELE_TRANSLATE      *)
(* removes w. For r_y with y >= 1 a term is at most the term for y = 1, and  *)
(* the translates of an adelic Schwartz-Bruhat function have bounded sums    *)
(* (the statement above). For y <= 1 the Poisson summation formula of        *)
(* FLT/adelicpoissonsb.ml turns the sum into inv(y pow n) times a sum        *)
(* of the Fourier transform at the points a * r_(1/y), and the sums of a     *)
(* Schwartz-Bruhat function over the points a * r_y, y >= 1, are bounded     *)
(* uniformly in y (the weights at scale y are summable uniformly in y >= 1:  *)
(* MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND). For the nonzero a the    *)
(* product of the norm(e a) is bounded below (THSM_NORM_PRODUCT_LOWER_       *)
(* BOUND), which gives the decay in the norm of the idele.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The weights at a scale y (THSM_PRODUCT_INV_POW_LOWER of FLT/              *)
(* thetasum.ml for a general function of the place).                         *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PRODUCT_INV_POW_LOWER = prove
 (`!(s:B->bool) (f:B->real) r n.
      FINITE s /\ (!v. v IN s ==> &0 <= f v /\ f v <= r)
      ==> inv((&1 + r) pow (n * CARD s))
          <= product s (\v. inv((&1 + f v) pow n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_POW_POW; REAL_INV_POW] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_CONST] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:B`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= inv(&1 + r)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_LE] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  ASM_REAL_ARITH_TAC);;

let CBDRST_SCALED_WEIGHT_LE_1 = prove
 (`!(k:A ring) n m y x.
     number_field k /\ &0 <= y
     ==> &0 <= product (real_infinite_places k)
                       (\v. inv((&1 + y * v x) pow n)) *
               product (complex_infinite_places k)
                       (\v. inv((&1 + y * v x) pow m)) /\
         product (real_infinite_places k) (\v. inv((&1 + y * v x) pow n)) *
         product (complex_infinite_places k)
                 (\v. inv((&1 + y * v x) pow m)) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(real_infinite_places (k:A ring)) /\
    FINITE(complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j v. v IN infinite_places (k:A ring)
          ==> &0 <= inv((&1 + y * v (x:A)) pow j) /\
              inv((&1 + y * v x) pow j) <= &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[infinite_places; FORALL_IN_IMAGE] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `f:A->complex`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= y * norm((f:A->complex) x)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_LE_INV_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j v. v IN real_infinite_places (k:A ring)
           ==> &0 <= inv((&1 + y * v (x:A)) pow j) /\
               inv((&1 + y * v x) pow j) <= &1) /\
    (!j v. v IN complex_infinite_places (k:A ring)
           ==> &0 <= inv((&1 + y * v (x:A)) pow j) /\
               inv((&1 + y * v x) pow j) <= &1)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= product (real_infinite_places (k:A ring))
                  (\v. inv((&1 + y * v (x:A)) pow n)) /\
    product (real_infinite_places k)
            (\v. inv((&1 + y * v x) pow n)) <= &1 /\
    &0 <= product (complex_infinite_places k)
                  (\v. inv((&1 + y * v x) pow m)) /\
    product (complex_infinite_places k)
            (\v. inv((&1 + y * v x) pow m)) <= &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC PRODUCT_POS_LE ORELSE MATCH_MP_TAC PRODUCT_LE_1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A Schwartz function at y times a principal point is bounded by a constant *)
(* times the weight at scale y.                                              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_MIXED_SCHWARTZ_SCALE_WEIGHT = prove
 (`!(k:A ring) gs nw.
     number_field k /\ mixed_schwartz k gs
     ==> ?cb. &0 <= cb /\
              !a y zs. a IN ring_carrier k /\ &0 <= y /\
                       zs IN ring_carrier(infinite_adele_ring k) /\
                       (!e. e IN complex_embeddings k ==> zs e = e a * Cx y)
                       ==> norm(gs(mixed_space_map k zs)) <=
                           cb * product (real_infinite_places k)
                                        (\v. inv((&1 + y * v a) pow nw)) *
                                product (complex_infinite_places k)
                                        (\v. inv((&1 + y * v a) pow
                                                 (2 * nw)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gs:((A->real)->real)#((A->real)->complex)->complex`;
    `nw * CARD(real_infinite_places (k:A ring)) +
     (2 * nw) * CARD(complex_infinite_places k)`]
   APSB_AP_MIXED_SUP_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  EXISTS_TAC
   `abs c0 * (&1 + &0) pow
      (nw * CARD(real_infinite_places (k:A ring)) +
       (2 * nw) * CARD(complex_infinite_places k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `y:real`; `zs:(A->complex)->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(real_infinite_places (k:A ring)) /\
    FINITE(complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `ym = mixed_space_map k (zs:(A->complex)->complex)` THEN
  SUBGOAL_THEN
   `(ym:((A->real)->real)#((A->real)->complex)) IN
    topspace(mixed_space_topology k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MIXED_SPACE_TOPOLOGY_SHAPE; TOPSPACE_MIXED_SHAPE;
                GSYM MIXED_SPACE_RING_SHAPE] THEN
    EXPAND_TAC "ym" THEN
    MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ym:((A->real)->real)#((A->real)->complex)`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ym:((A->real)->real)#((A->real)->complex)`]
    APSB_ADH_L198_SUPF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `su = sup({abs(FST (ym:((A->real)->real)#((A->real)->complex)) v) |
              v IN real_infinite_places (k:A ring)} UNION
             {norm(SND ym w) | w IN complex_infinite_places k})` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!v. v IN real_infinite_places (k:A ring)
         ==> &0 <= y * v (a:A) /\ y * v a <= su + &0) /\
    (!v. v IN complex_infinite_places (k:A ring)
         ==> &0 <= y * v (a:A) /\ y * v a <= su + &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
      [ASM_SMT_TAC[REAL_COMPLEX_INFINITE_PLACES_SUBSET; SUBSET];
       ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
     ABBREV_TAC `f = infinite_place_embedding (k:A ring) v` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
     REWRITE_TAC[] THEN CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
       ALL_TAC])
    THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((f:A->complex) x)` o
        check (fun th -> is_forall(concl th) &&
                 free_in `real_infinite_places (k:A ring)` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "ym" THEN
      REWRITE_TAC[mixed_space_map] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      SUBGOAL_THEN `real((f:A->complex) a)` MP_TAC THENL
       [SUBGOAL_THEN `(f:A->complex) IN real_embeddings k` MP_TAC THENL
         [ASM_SMT_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
        REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_NORM) THEN
      REWRITE_TAC[RE_MUL_CX; REAL_ABS_MUL; REAL_ADD_RID] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= y ==> abs y = y`] THEN
      REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `\x:A. norm((f:A->complex) x)` o
        check (fun th -> is_forall(concl th) &&
                 free_in `complex_infinite_places (k:A ring)` (concl th)))
      THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "ym" THEN
      REWRITE_TAC[mixed_space_map] THEN ASM_SIMP_TAC[RESTRICTION] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ADD_RID] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= y ==> abs y = y`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDRST_SUP_DECAY_ARITH THEN EXISTS_TAC `su:real` THEN
  ASM_REWRITE_TAC[NORM_POS_LE; REAL_LE_REFL] THEN CONJ_TAC THEN
  MATCH_MP_TAC CBDRST_PRODUCT_INV_POW_LOWER THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The weights at scale y >= 1 times a majorant on the finite adeles have    *)
(* finite partial sums over k bounded uniformly in y.                        *)
(* ------------------------------------------------------------------------- *)

let CBDRST_SCALED_WEIGHT_LATTICE_SUM = prove
 (`!(k:A ring) hh.
     number_field k /\ (!y. &0 <= hh y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(hh y))
     ==> ?nw bd.
           !y t. &1 <= y /\ FINITE t /\ t SUBSET ring_carrier k
                 ==> sum t (\a. (product (real_infinite_places k)
                                   (\v. inv((&1 + y * v a) pow nw)) *
                                 product (complex_infinite_places k)
                                   (\v. inv((&1 + y * v a) pow (2 * nw)))) *
                                hh(finite_adele_map (ring_of_integers k,k)
                                     I a))
                     <= bd`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\y:rst_fa. Cx(hh y)`]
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
          ==> hh(finite_adele_map (ring_of_integers k,k) I x) <= bh`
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
     `(hh:rst_fa->real)
      (finite_adele_map (ring_of_integers k,k) I (ring_0 k:A))` THEN
    ASM_SIMP_TAC[RING_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `jj0 = {x:A | x IN ring_carrier k /\
                 ring_mul k d x IN ring_carrier(ring_of_integers k)}` THEN
  MP_TAC(ISPECL [`k:A ring`; `jj0:A->bool`; `0`; `0`; `&1`]
    MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN EXPAND_TAC "jj0" THEN
    MATCH_MP_TAC THSM_FRACTIONAL_IDEAL_DENOMINATOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o SPEC `n0:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `cwt:real` MP_TAC) THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID; REAL_INV_1; REAL_MUL_RID] THEN
  DISCH_THEN(LABEL_TAC "wt") THEN
  MAP_EVERY EXISTS_TAC [`n0:num`; `bh + bh * cwt`] THEN
  MAP_EVERY X_GEN_TAC [`y:real`; `t:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= y` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\x:A. (if x = ring_0 k then bh else &0) +
                 bh *
                 (if x IN jj0 /\ ~(x = ring_0 k)
                  then product (real_infinite_places k)
                               (\v. inv((&1 + y * v x) pow n0)) *
                       product (complex_infinite_places k)
                               (\v. inv((&1 + y * v x) pow (2 * n0)))
                  else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n0:num`; `2 * n0`; `y:real`; `x:A`]
      CBDRST_SCALED_WEIGHT_LE_1) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `wx = product (real_infinite_places (k:A ring))
                   (\v. inv((&1 + y * v (x:A)) pow n0)) *
           product (complex_infinite_places k)
                   (\v. inv((&1 + y * v x) pow (2 * n0)))` THEN
    ABBREV_TAC
     `hx = (hh:rst_fa->real)
           (finite_adele_map (ring_of_integers k,k) I (x:A))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= hx /\ hx <= bh` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "hx" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_LID] THEN COND_CASES_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `hx = &0` SUBST1_TAC THENL
       [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
        UNDISCH_TAC `~((x:A) IN jj0)` THEN EXPAND_TAC "jj0" THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]]];
    ASM_SIMP_TAC[SUM_ADD; SUM_LMUL] THEN REWRITE_TAC[SUM_DELTA] THEN
    REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= bh /\ b <= c ==> a + b <= bh + c`) THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "wt" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_RESTRICT] THEN SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The scalar idele: y > 0 at every infinite place, 1 at the finite places.  *)
(* (IDELE_NORM_CONTINUOUS_SECTION of FLT/ideles.ml has such a section        *)
(* under an existential quantifier; here the components are needed.)         *)
(* ------------------------------------------------------------------------- *)

let CBDRST_SCALAR_IDELE = prove
 (`!(k:A ring) y.
     number_field k /\ &0 < y
     ==> ring_unit (adele_ring k)
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
           ring_1(finite_adele_ring(ring_of_integers k))) /\
         idele_norm k
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
           ring_1(finite_adele_ring(ring_of_integers k))) =
         y pow CARD(complex_embeddings k) /\
         ring_mul (adele_ring k)
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
           ring_1(finite_adele_ring(ring_of_integers k)))
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx(inv y)),
           ring_1(finite_adele_ring(ring_of_integers k))) =
         ring_1(adele_ring k)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
    REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_CX; CX_INJ;
                 REAL_LT_IMP_NZ];
    REWRITE_TAC[idele_norm; FST; SND] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`;
                   `ring_1(finite_adele_ring(ring_of_integers(k:A ring)))`]
                  FINITE_IDELE_NORM_INTEGRAL_UNITS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
      MESON_TAC[RING_UNIT_1; SUBRING_GENERATED];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RID]] THEN
    REWRITE_TAC[infinite_idele_norm] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `product (complex_embeddings k) (\e:A->complex. y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_EQ THEN
      ASM_SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX;
                   REAL_ARITH `&0 < y ==> abs y = y`];
      ASM_SIMP_TAC[PRODUCT_CONST; FINITE_COMPLEX_EMBEDDINGS]];
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ] THEN
    SIMP_TAC[RING_MUL_LID; RING_1] THEN
    REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; GSYM CX_MUL] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ]]);;

let CBDRST_SCALAR_IDELE_MUL = prove
 (`!(k:A ring) y (z:rst_ad).
     number_field k /\ &0 < y /\ z IN ring_carrier(adele_ring k)
     ==> ring_mul (adele_ring k) z
          (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
           ring_1(finite_adele_ring(ring_of_integers k)))
         IN ring_carrier(adele_ring k) /\
         FST(ring_mul (adele_ring k) z
              (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
               ring_1(finite_adele_ring(ring_of_integers k))))
         IN ring_carrier(infinite_adele_ring k) /\
         (!e. e IN complex_embeddings k
              ==> FST(ring_mul (adele_ring k) z
                       (RESTRICTION (complex_embeddings k)
                          (\e:A->complex. Cx y),
                        ring_1(finite_adele_ring(ring_of_integers k)))) e =
                  FST z e * Cx y) /\
         SND(ring_mul (adele_ring k) z
              (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
               ring_1(finite_adele_ring(ring_of_integers k)))) = SND z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (z:rst_ad)
     (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
      ring_1(finite_adele_ring(ring_of_integers k)))
    IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
  UNDISCH_TAC `(z:rst_ad) IN ring_carrier(adele_ring k)` THEN
  REWRITE_TAC[CBDRST_ADELE_PARTS; FST; SND] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_RID] THEN
  REWRITE_TAC[INFINITE_ADELE_RING] THEN ASM_SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The sums of an adelic Schwartz-Bruhat function over the principal adeles  *)
(* times the scalar idele of y >= 1 are bounded uniformly in y.              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PURE_TENSOR_SCALED_SUM_BOUND = prove
 (`!(k:A ring) (f:rst_ad->complex).
     number_field k /\ adelic_pure_tensor k f
     ==> ?b. !y t. &1 <= y /\ FINITE t /\ t SUBSET ring_carrier k
                   ==> sum t (\a. norm(f(ring_mul (adele_ring k)
                                (adele_map k a)
                                (RESTRICTION (complex_embeddings k)
                                   (\e:A->complex. Cx y),
                                 ring_1(finite_adele_ring
                                         (ring_of_integers k)))))) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adelic_pure_tensor]) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `gs:((A->real)->real)#((A->real)->complex)->complex`
   (X_CHOOSE_THEN `h:rst_fa->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ten"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `\y:rst_fa. norm((h:rst_fa->complex) y)`]
    CBDRST_SCALED_WEIGHT_LATTICE_SUM) THEN
  ASM_SIMP_TAC[NORM_POS_LE; SCHWARTZ_BRUHAT_NORM] THEN
  DISCH_THEN(X_CHOOSE_THEN `nw:num`
   (X_CHOOSE_THEN `bd:real` (LABEL_TAC "wsum"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `gs:((A->real)->real)#((A->real)->complex)->complex`;
    `nw:num`] CBDRST_MIXED_SCHWARTZ_SCALE_WEIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cb:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gw"))) THEN
  EXISTS_TAC `cb * bd:real` THEN
  MAP_EVERY X_GEN_TAC [`y:real`; `t:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= y /\ &0 < y` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\a:A. cb *
                 (product (real_infinite_places k)
                          (\v. inv((&1 + y * v a) pow nw)) *
                  product (complex_infinite_places k)
                          (\v. inv((&1 + y * v a) pow (2 * nw)))) *
                 norm((h:rst_fa->complex)
                      (finite_adele_map (ring_of_integers k,k) I a)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `y:real`; `adele_map k (a:A)`]
      CBDRST_SCALAR_IDELE_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    ABBREV_TAC
     `z = ring_mul (adele_ring k) (adele_map k (a:A))
           (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
            ring_1(finite_adele_ring(ring_of_integers k)))` THEN
    REWRITE_TAC[adele_map; FST; SND; infinite_adele_map] THEN
    SIMP_TAC[RESTRICTION] THEN STRIP_TAC THEN
    USE_THEN "ten" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    USE_THEN "gw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "wsum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CBDRST_SCALED_SUM_BOUND = prove
 (`!(k:A ring) (f:rst_ad->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k
     ==> ?b. !y t. &1 <= y /\ FINITE t /\ t SUBSET ring_carrier k
                   ==> sum t (\a. norm(f(ring_mul (adele_ring k)
                                (adele_map k a)
                                (RESTRICTION (complex_embeddings k)
                                   (\e:A->complex. Cx y),
                                 ring_1(finite_adele_ring
                                         (ring_of_integers k)))))) <= b`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`f:rst_ad->complex`,`f:rst_ad->complex`) THEN
  MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:rst_ad->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDRST_PURE_TENSOR_SCALED_SUM_BOUND THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `&0` THEN
    REWRITE_TAC[COMPLEX_NORM_0; SUM_0; REAL_LE_REFL];
    MAP_EVERY X_GEN_TAC [`f:rst_ad->complex`; `f':rst_ad->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b1:real`)
      (X_CHOOSE_TAC `b2:real`)) THEN
    EXISTS_TAC `b1 + b2:real` THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum t (\a:A. norm((f:rst_ad->complex)
                        (ring_mul (adele_ring k) (adele_map k a)
                          (RESTRICTION (complex_embeddings k)
                             (\e:A->complex. Cx y),
                           ring_1(finite_adele_ring
                                   (ring_of_integers k)))))) +
      sum t (\a:A. norm((f':rst_ad->complex)
                        (ring_mul (adele_ring k) (adele_map k a)
                          (RESTRICTION (complex_embeddings k)
                             (\e:A->complex. Cx y),
                           ring_1(finite_adele_ring
                                   (ring_of_integers k))))))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
      ASM_REWRITE_TAC[NORM_TRIANGLE];
      MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`c:complex`; `f:rst_ad->complex`] THEN
    DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
    EXISTS_TAC `norm(c:complex) * b1` THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; SUM_LMUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* A Gaussian times a Schwartz-Bruhat function of the finite part is in the  *)
(* adelic Schwartz-Bruhat space (the majorants of FLT/thetasum.ml).          *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_MAJORANT_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) c h.
     number_field k /\ &0 < c /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(h y))
     ==> (\x:rst_ad.
            Cx(exp(--c * sum (complex_embeddings k)
                             (\e. norm(FST x e) pow 2)) *
               h(SND x))) IN adelic_schwartz_bruhat k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
  REWRITE_TAC[adelic_pure_tensor] THEN
  EXISTS_TAC
   `\y:((A->real)->real)#((A->real)->complex).
      Cx(exp(--(c * sum (real_infinite_places (k:A ring))
                        (\v. FST y v pow 2) +
                (&2 * c) * sum (complex_infinite_places k)
                               (\v. norm(SND y v) pow 2))))` THEN
  EXISTS_TAC `\y:rst_fa. Cx(h y)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MIXED_SCHWARTZ_GAUSSIAN THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:rst_ad` THEN DISCH_TAC THEN REWRITE_TAC[CX_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBDRST_GAUSSIAN_MIXED_FORM THEN ASM_REWRITE_TAC[]]);;

(* ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT of FLT/adelicschwartz.ml with IN.         *)

let CBDRST_SCHWARTZ_BRUHAT_MUL_UNIT = prove
 (`!(k:A ring) y (f:rst_ad->complex).
     number_field k /\ ring_unit (adele_ring k) y /\
     f IN adelic_schwartz_bruhat k
     ==> (\x. f(ring_mul (adele_ring k) y x)) IN adelic_schwartz_bruhat k`,
  REWRITE_TAC[IN; ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of a function composed with the scalar idele.       *)
(* ------------------------------------------------------------------------- *)

let CBDRST_FOURIER_SCALAR_IDELE = prove
 (`!(k:A ring) m (psi:rst_ad->complex) (f:rst_ad->complex) y w.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     &0 < y /\ w IN ring_carrier(adele_ring k)
     ==> measure_integral m
          (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
               f(ring_mul (adele_ring k)
                  (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
                   ring_1(finite_adele_ring(ring_of_integers k))) v)) =
         Cx(inv(y pow CARD(complex_embeddings k))) *
         measure_integral m
          (\v. psi(ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) v
                   (ring_mul (adele_ring k) w
                     (RESTRICTION (complex_embeddings k)
                        (\e:A->complex. Cx(inv y)),
                      ring_1(finite_adele_ring(ring_of_integers k)))))) *
               f v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:real`] CBDRST_SCALAR_IDELE) THEN
  MP_TAC(ISPECL [`k:A ring`; `inv y:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  ABBREV_TAC
   `ry:rst_ad =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  ABBREV_TAC
   `ri:rst_ad =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx(inv y)),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
    `f:rst_ad->complex`; `ry:rst_ad`; `w:rst_ad`]
   ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[HAAR_MODULUS_ADELE_MUL] THEN
  SUBGOAL_THEN `ring_inv (adele_ring k) (ry:rst_ad) = ri` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (ri:rst_ad) w = ring_mul (adele_ring k) w ri`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Small scales: by the Poisson summation formula the sum of the values of a *)
(* nonnegative Schwartz-Bruhat function at r_y * (x + a), y <= 1, is at most *)
(* a constant times inv(y pow n).                                            *)
(* ------------------------------------------------------------------------- *)

let CBDRST_POISSON_SCALE_SUM_BOUND = prove
 (`!(k:A ring) (f:rst_ad->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k /\
     (!z. Cx(norm(f z)) = f z)
     ==> ?b. &0 <= b /\
             !x y t.
               x IN ring_carrier(adele_ring k) /\ &0 < y /\ y <= &1 /\
               FINITE t /\ t SUBSET ring_carrier k
               ==> sum t (\a. norm(f(ring_mul (adele_ring k)
                        (RESTRICTION (complex_embeddings k)
                           (\e:A->complex. Cx y),
                         ring_1(finite_adele_ring(ring_of_integers k)))
                        (ring_add (adele_ring k) x (adele_map k a)))))
                   <= b * inv(y pow CARD(complex_embeddings k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m:(rst_ad)measure_space` o
    MATCH_MP ADELE_RING_HAAR_EXISTS) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ABBREV_TAC `psi:rst_ad->complex = standard_adelic_character (k:A ring)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(!x:rst_ad. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
    `f:rst_ad->complex`] ADELIC_FOURIER_SCHWARTZ_BRUHAT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ft = \w:rst_ad.
           measure_integral m
            (\v. (psi:rst_ad->complex)
                 (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                 (f:rst_ad->complex) v)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ft:rst_ad->complex`]
    CBDRST_SCALED_SUM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:real` (LABEL_TAC "sc")) THEN
  ABBREV_TAC `vbx = measure_value m (adelic_box (k:A ring) w)` THEN
  EXISTS_TAC `norm(inv(Cx vbx)) * abs b0` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:rst_ad`; `y:real`; `t:A->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ry:rst_ad =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(\z:rst_ad. (f:rst_ad->complex)(ring_mul (adele_ring k) ry z)) IN
    adelic_schwartz_bruhat k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBDRST_SCHWARTZ_BRUHAT_MUL_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:num->A`; `m:(rst_ad)measure_space`;
    `psi:rst_ad->complex`;
    `\z:rst_ad. (f:rst_ad->complex)(ring_mul (adele_ring k) ry z)`;
    `x:rst_ad`] ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
   (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "pe"))) THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`;
    `\a:A. (f:rst_ad->complex)
           (ring_mul (adele_ring k) ry
             (ring_add (adele_ring k) x (adele_map k a)))`]
   THSM_USUM_NORM_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC USUM_NORM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum u (\a:A. inv(y pow CARD(complex_embeddings (k:A ring))) *
                 norm((ft:rst_ad->complex)
                      (ring_mul (adele_ring k) (adele_map k a)
                        (RESTRICTION (complex_embeddings k)
                           (\e:A->complex. Cx(inv y)),
                         ring_1(finite_adele_ring
                                 (ring_of_integers k))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `adele_map k (a:A) IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(u:A->bool) SUBSET ring_carrier k` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `psi:rst_ad->complex`;
      `ring_mul (adele_ring k) (adele_map k (a:A)) x`]
     ADELIC_ADDITIVE_CHARACTER_NORM) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[REAL_MUL_RID] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
      `f:rst_ad->complex`; `y:real`; `adele_map k (a:A)`]
     CBDRST_FOURIER_SCALAR_IDELE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV;
                REAL_ABS_POW] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < y ==> abs y = y`] THEN
    EXPAND_TAC "ft" THEN REWRITE_TAC[];
    REWRITE_TAC[SUM_LMUL] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LE THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= abs b`) THEN
      USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Large scales: the Gaussian majorant only decreases.                       *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_SCALE_LE = prove
 (`!(k:A ring) c y hval (s1:(A->complex)->complex) s2.
     number_field k /\ &0 < c /\ &1 <= y /\ &0 <= hval /\
     (!e. e IN complex_embeddings k ==> s2 e = s1 e * Cx y)
     ==> exp(--c * sum (complex_embeddings k) (\e. norm(s2 e) pow 2)) * hval
         <= exp(--c * sum (complex_embeddings k) (\e. norm(s1 e) pow 2)) *
            hval`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_ARITH `--c * a <= --c * b <=> c * b <= c * a`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN
  REWRITE_TAC[NORM_POS_LE; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The lattice sums of a Gaussian majorant at the scalar ideles.             *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_LATTICE_SUM_SCALAR_BOUND = prove
 (`!(k:A ring) c h.
     number_field k /\ &0 < c /\ (!y. &0 <= h y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(h y))
     ==> ?b. &0 <= b /\
             !x y t.
               x IN ring_carrier(adele_ring k) /\ &0 < y /\
               FINITE t /\ t SUBSET ring_carrier k
               ==> sum t (\a.
                     exp(--c * sum (complex_embeddings k)
                          (\e. norm(FST(ring_mul (adele_ring k)
                                 (ring_add (adele_ring k) (adele_map k a) x)
                                 (RESTRICTION (complex_embeddings k)
                                    (\e:A->complex. Cx y),
                                  ring_1(finite_adele_ring
                                          (ring_of_integers k)))) e)
                               pow 2)) *
                     h(SND(ring_mul (adele_ring k)
                            (ring_add (adele_ring k) (adele_map k a) x)
                            (RESTRICTION (complex_embeddings k)
                               (\e:A->complex. Cx y),
                             ring_1(finite_adele_ring
                                     (ring_of_integers k))))))
                   <= b * (&1 + inv(y pow CARD(complex_embeddings k)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `gf = \z:rst_ad.
           Cx(exp(--c * sum (complex_embeddings (k:A ring))
                            (\e. norm(FST z e) pow 2)) *
              h(SND z))` THEN
  SUBGOAL_THEN `(gf:rst_ad->complex) IN adelic_schwartz_bruhat k`
  ASSUME_TAC THENL
   [EXPAND_TAC "gf" THEN
    MATCH_MP_TAC CBDRST_GAUSSIAN_MAJORANT_SCHWARTZ_BRUHAT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:rst_ad.
      norm((gf:rst_ad->complex) z) =
      exp(--c * sum (complex_embeddings (k:A ring))
                    (\e. norm(FST z e) pow 2)) *
      h(SND z)`
  (LABEL_TAC "gn") THENL
   [GEN_TAC THEN EXPAND_TAC "gf" THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_EXP] THEN
    AP_TERM_TAC THEN ASM_REWRITE_TAC[REAL_ABS_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:rst_ad. Cx(norm((gf:rst_ad->complex) z)) = gf z`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "gf" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gf:rst_ad->complex`]
    CBDRST_POISSON_SCALE_SUM_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gf:rst_ad->complex`]
    ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "gn" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real` (LABEL_TAC "big")) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "small"))) THEN
  EXISTS_TAC `abs b1 + b2` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:rst_ad`; `y:real`; `t:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < inv(y pow CARD(complex_embeddings (k:A ring)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN t ==> adele_map k a IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(t:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `&1 <= y \/ y <= &1`) THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b1:real` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(REAL_ARITH
       `b1 <= bx /\ &0 <= bx * i ==> b1 <= bx * (&1 + i)`) THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `sum t (\a:A.
        exp(--c * sum (complex_embeddings k)
                  (\e. norm(FST(ring_add (adele_ring k) x (adele_map k a)) e)
                       pow 2)) *
        h(SND(ring_add (adele_ring k) x (adele_map k a))))` THEN
    CONJ_TAC THENL
     [ALL_TAC; USE_THEN "big" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_add (adele_ring k) x (adele_map k (a:A)) =
      ring_add (adele_ring k) (adele_map k a) x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (adele_ring k) (adele_map k (a:A)) x IN
      ring_carrier(adele_ring k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    ABBREV_TAC
     `z:rst_ad = ring_add (adele_ring k) (adele_map k (a:A)) x` THEN
    MP_TAC(ISPECL [`k:A ring`; `y:real`; `z:rst_ad`]
      CBDRST_SCALAR_IDELE_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDRST_GAUSSIAN_SCALE_LE THEN
    EXISTS_TAC `y:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `b2 * inv(y pow CARD(complex_embeddings (k:A ring)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\a:A.
      exp(--c * sum (complex_embeddings k)
            (\e. norm(FST(ring_mul (adele_ring k)
                   (RESTRICTION (complex_embeddings k)
                      (\e:A->complex. Cx y),
                    ring_1(finite_adele_ring(ring_of_integers k)))
                   (ring_add (adele_ring k) x (adele_map k a))) e)
                 pow 2)) *
      h(SND(ring_mul (adele_ring k)
             (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
              ring_1(finite_adele_ring(ring_of_integers k)))
             (ring_add (adele_ring k) x (adele_map k a)))))` THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "small" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map k (a:A)`; `x:rst_ad`;
    `(RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
      ring_1(finite_adele_ring(ring_of_integers (k:A ring)))):rst_ad`]
   (RING_RULE
     `!r (p:A) q s.
        ring_mul r (ring_add r p q) s = ring_mul r s (ring_add r q p)`)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Every idele is a principal idele times a scalar idele times an element of *)
(* a fixed compact set (NORM_ONE_IDELE_COMPACT_COVER of FLT/ideles.ml).      *)
(* ------------------------------------------------------------------------- *)

let CBDRST_IDELE_DECOMPOSITION = prove
 (`!k:A ring.
     number_field k
     ==> ?w0. compact_in (idele_topology k) w0 /\
              !u. ring_unit (adele_ring k) u
                  ==> ?c0 w y.
                        ring_unit k c0 /\ w IN w0 /\ &0 < y /\
                        y pow CARD(complex_embeddings k) = idele_norm k u /\
                        w IN ring_carrier(adele_ring k) /\
                        u = ring_mul (adele_ring k)
                              (ring_mul (adele_ring k) (adele_map k c0)
                                (RESTRICTION (complex_embeddings k)
                                   (\e:A->complex. Cx y),
                                 ring_1(finite_adele_ring
                                         (ring_of_integers k))))
                              w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w0:rst_ad->bool` STRIP_ASSUME_TAC o
    MATCH_MP NORM_ONE_IDELE_COMPACT_COVER) THEN
  EXISTS_TAC `w0:rst_ad->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:rst_ad` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(CARD(complex_embeddings (k:A ring)) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0; FINITE_COMPLEX_EMBEDDINGS;
                 COMPLEX_EMBEDDINGS_NONEMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:rst_ad`] IDELE_NORM_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring) u rpow inv(&(CARD(complex_embeddings k))) /\
    (idele_norm (k:A ring) u rpow inv(&(CARD(complex_embeddings k)))) pow
    CARD(complex_embeddings k) = idele_norm k u`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM RPOW_POW] THEN
      ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE; REAL_MUL_LINV;
                   REAL_OF_NUM_EQ] THEN
      REWRITE_TAC[RPOW_POW; REAL_POW_1]];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = idele_norm (k:A ring) u rpow inv(&(CARD(complex_embeddings k)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:real`] CBDRST_SCALAR_IDELE) THEN
  MP_TAC(ISPECL [`k:A ring`; `inv y:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  ABBREV_TAC
   `ry:rst_ad =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  ABBREV_TAC
   `ri:rst_ad =
    (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx(inv y)),
     ring_1(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (ring_mul (adele_ring k) u (ri:rst_ad)) /\
    idele_norm k (ring_mul (adele_ring k) u ri) = &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[IDELE_NORM_MUL] THEN
    REWRITE_TAC[REAL_POW_INV] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (adele_ring k) u (ri:rst_ad)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  SUBGOAL_THEN
   `(c1:A) IN ring_carrier k /\ ring_inv k c1 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (adele_map k (ring_inv k (c1:A)))
                            (adele_map k c1) =
    ring_1(adele_ring k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    ASM_SIMP_TAC[RING_MUL_LINV] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_inv k (c1:A)`;
    `ring_mul (adele_ring k) (adele_map k (c1:A))
       (ring_mul (adele_ring k) u (ri:rst_ad))`;
    `y:real`] THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL; RING_UNIT_IN_CARRIER;
               APSB_ADELE_MAP_CARRIER] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map k (ring_inv k (c1:A))`;
    `adele_map k (c1:A)`; `ry:rst_ad`; `ri:rst_ad`; `u:rst_ad`]
   (RING_RULE
     `!r (p:A) q s s' x.
        ring_mul r p q = ring_1 r /\ ring_mul r s s' = ring_1 r
        ==> x = ring_mul r (ring_mul r p s)
                  (ring_mul r q (ring_mul r x s'))`)) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; APSB_ADELE_MAP_CARRIER]);;

(* The translate of a principal adele times a decomposed idele.              *)

let CBDRST_IDELE_TRANSLATE_SHAPE = prove
 (`!(k:A ring) a c0 (x:rst_ad) s w.
     number_field k /\ a IN ring_carrier k /\ c0 IN ring_carrier k /\
     x IN ring_carrier(adele_ring k) /\ s IN ring_carrier(adele_ring k) /\
     w IN ring_carrier(adele_ring k)
     ==> ring_mul (adele_ring k)
           (ring_add (adele_ring k) (adele_map k a) x)
           (ring_mul (adele_ring k)
             (ring_mul (adele_ring k) (adele_map k c0) s) w) =
         ring_mul (adele_ring k)
           (ring_mul (adele_ring k)
             (ring_add (adele_ring k) (adele_map k (ring_mul k a c0))
               (ring_mul (adele_ring k) x (adele_map k c0))) s) w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map k (a:A)`; `adele_map k (c0:A)`;
    `x:rst_ad`; `s:rst_ad`; `w:rst_ad`]
   (RING_RULE
     `!r (p:A) q x s w.
        ring_mul r (ring_add r p x) (ring_mul r (ring_mul r q s) w) =
        ring_mul r
          (ring_mul r (ring_add r (ring_mul r p q) (ring_mul r x q)) s)
          w`)) THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)

let ADELIC_GAUSSIAN_LATTICE_SUM_IDELE_BOUND = prove
 (`!(k:A ring) c h.
     number_field k /\ &0 < c /\ (!y. &0 <= h y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(h y))
     ==> ?b. !x u t.
            x IN ring_carrier(adele_ring k) /\
            ring_unit (adele_ring k) u /\
            FINITE t /\ t SUBSET ring_carrier k
            ==> sum t (\a.
                  exp(--c * sum (complex_embeddings k)
                       (\e. norm(FST(ring_mul (adele_ring k)
                              (ring_add (adele_ring k) (adele_map k a) (x))
                              (u)) e) pow 2)) *
                  h(SND(ring_mul (adele_ring k)
                         (ring_add (adele_ring k) (adele_map k a) (x))
                         (u))))
                <= b * (&1 + inv(idele_norm k u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w0:rst_ad->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec")) o
   MATCH_MP CBDRST_IDELE_DECOMPOSITION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `h:rst_fa->real`; `w0:rst_ad->bool`]
   THSM_MAJORANT_IDELE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `h1:rst_fa->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "maj")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:real`; `h1:rst_fa->real`]
    CBDRST_GAUSSIAN_LATTICE_SUM_SCALAR_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sca"))) THEN
  EXISTS_TAC `b:real` THEN
  MAP_EVERY X_GEN_TAC [`x:rst_ad`; `u:rst_ad`; `t:A->bool`] THEN
  STRIP_TAC THEN
  USE_THEN "dec" (MP_TAC o SPEC `u:rst_ad`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` (X_CHOOSE_THEN `w:rst_ad`
   (X_CHOOSE_THEN `y:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))))) THEN
  SUBGOAL_THEN `(c0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN t ==> a IN ring_carrier k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1) THEN
  SUBGOAL_THEN `adele_map k (c0:A) IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) x (adele_map k (c0:A)) IN
    ring_carrier(adele_ring k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\a:A.
      exp(--c1 * sum (complex_embeddings k)
           (\e. norm(FST(ring_mul (adele_ring k)
                  (ring_add (adele_ring k) (adele_map k (ring_mul k a c0))
                    (ring_mul (adele_ring k) x (adele_map k c0)))
                  (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
                   ring_1(finite_adele_ring(ring_of_integers k)))) e)
                pow 2)) *
      h1(SND(ring_mul (adele_ring k)
              (ring_add (adele_ring k) (adele_map k (ring_mul k a c0))
                (ring_mul (adele_ring k) x (adele_map k c0)))
              (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
               ring_1(finite_adele_ring(ring_of_integers k))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `a:A`; `c0:A`; `x:rst_ad`;
      `(RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
        ring_1(finite_adele_ring(ring_of_integers (k:A ring)))):rst_ad`;
      `w:rst_ad`] CBDRST_IDELE_TRANSLATE_SHAPE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `adele_map k (ring_mul k (a:A) c0) IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    USE_THEN "maj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\a:A. ring_mul k a (c0:A)`;
    `\a:A.
      exp(--c1 * sum (complex_embeddings k)
           (\e. norm(FST(ring_mul (adele_ring k)
                  (ring_add (adele_ring k) (adele_map k a)
                    (ring_mul (adele_ring k) x (adele_map k (c0:A))))
                  (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
                   ring_1(finite_adele_ring(ring_of_integers k)))) e)
                pow 2)) *
      (h1:rst_fa->real)
      (SND(ring_mul (adele_ring k)
            (ring_add (adele_ring k) (adele_map k a)
              (ring_mul (adele_ring k) x (adele_map k c0)))
            (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
             ring_1(finite_adele_ring(ring_of_integers k)))))`;
    `t:A->bool`] SUM_IMAGE) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c0:A`; `ring_inv k (c0:A)`; `a1:A`; `a2:A`]
     (RING_RULE
       `!r (c:A) ci p q.
          ring_mul r c ci = ring_1 r /\ ring_mul r p c = ring_mul r q c
          ==> p = q`)) THEN
    ASM_SIMP_TAC[RING_MUL_RINV; RING_INV];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "sca" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE; RING_MUL; APSB_ADELE_MAP_CARRIER; SUBSET;
               FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The sums over the nonzero principal adeles.                               *)
(*                                                                           *)
(* For a nonzero a of k at which the finite majorant does not vanish the     *)
(* product of the norm(e a) is bounded below (THSM_NORM_PRODUCT_LOWER_BOUND  *)
(* of FLT/thetasum.ml), so the sum of their squares is bounded below.        *)
(* ------------------------------------------------------------------------- *)

let CBDRST_NONZERO_SQUARE_SUM_LOWER = prove
 (`!(k:A ring) h.
     number_field k /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(h y))
     ==> ?s0. &0 < s0 /\
              !a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                  ~(h(finite_adele_map (ring_of_integers k,k) I a) = &0)
                  ==> s0 <= sum (complex_embeddings k)
                                (\e. norm(e a) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:rst_fa->real`]
    THSM_NORM_PRODUCT_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nu"))) THEN
  ABBREV_TAC `q = min (&1) nu / &2` THEN
  SUBGOAL_THEN `&0 < q /\ q <= &1 /\ q < nu` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `q pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN
   `!e:A->complex. e IN complex_embeddings k
                   ==> &0 <= norm(e (a:A)) /\ norm(e a) <= q`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`{e:A->complex}`; `complex_embeddings (k:A ring)`;
      `\e:A->complex. norm(e (a:A)) pow 2`] SUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[SUM_SING; SING_SUBSET; REAL_LE_POW_2] THEN
    MP_TAC(ISPECL [`2`; `q:real`; `norm((e:A->complex) a)`]
      REAL_POW_LT2) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "nu" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `!p q nu. p <= q /\ q < nu ==> ~(nu <= p)`) THEN
  EXISTS_TAC `q:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `product (complex_embeddings (k:A ring)) (\e. q)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[PRODUCT_CONST] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`;
                 CARD_EQ_0; COMPLEX_EMBEDDINGS_NONEMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* A Gaussian in y beats every power of y pow n, at both ends.               *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSS_NORM_POWER_DECAY = prove
 (`!d n r. &0 < d /\ &1 <= r
           ==> ?bd. &0 <= bd /\
                    !y. &0 < y
                        ==> exp(--(d * y pow 2)) * (&1 + inv(y pow n))
                            <= bd * (y pow n) rpow (--r)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `m:num` (SPEC `r:real` REAL_ARCH_SIMPLE) THEN
  MP_TAC(SPECL [`d:real`; `n * m:num`] CBDRST_POW_GAUSS_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `bd0:real`) THEN
  EXISTS_TAC `&2 + &2 * abs bd0` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_POW] THEN
  SUBGOAL_THEN `&0 < y pow n` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < exp(--(d * y pow 2)) /\ exp(--(d * y pow 2)) <= &1`
  MP_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LT] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[REAL_ARITH `--x <= &0 <=> &0 <= x`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  ABBREV_TAC `yn = y pow n` THEN
  ABBREV_TAC `ex = exp(--(d * y pow 2))` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < yn rpow r` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + inv yn) * yn rpow r <= &2 + &2 * yn pow m`
  MP_TAC THENL
   [DISJ_CASES_TAC(REAL_ARITH `&1 <= yn \/ yn <= &1`) THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * yn pow m` THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
        MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &1 + x <= &2`) THEN
        MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_LE THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
      SUBGOAL_THEN `yn rpow r <= yn` ASSUME_TAC THENL
       [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
        REWRITE_TAC[GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_INV THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `inv yn * yn rpow r <= &1` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv yn * yn` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN
          ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
          MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC REAL_MUL_LINV THEN
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      MP_TAC(SPECL [`yn:real`; `m:num`] REAL_POW_LE) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG; GSYM real_div] THEN
  ABBREV_TAC `wr = yn rpow r` THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `ex * (&2 + &2 * yn pow m)` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The majorant at a principal adele times a scalar idele, and the shape of  *)
(* a principal adele times a decomposed idele.                               *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_SCALAR_PRINCIPAL = prove
 (`!(k:A ring) c h y a.
     number_field k /\ &0 < y /\ a IN ring_carrier k
     ==> exp(--c * sum (complex_embeddings k)
              (\e. norm(FST(ring_mul (adele_ring k) (adele_map k a)
                     (RESTRICTION (complex_embeddings k)
                        (\e:A->complex. Cx y),
                      ring_1(finite_adele_ring(ring_of_integers k)))) e)
                   pow 2)) *
         h(SND(ring_mul (adele_ring k) (adele_map k a)
                (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
                 ring_1(finite_adele_ring(ring_of_integers k))))) =
         exp(--c * (y pow 2 * sum (complex_embeddings k)
                                  (\e. norm(e a) pow 2))) *
         h(finite_adele_map (ring_of_integers k,k) I a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:real`; `adele_map k (a:A)`]
    CBDRST_SCALAR_IDELE_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[adele_map; FST; SND; infinite_adele_map] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL;
              REAL_POW2_ABS] THEN
  REAL_ARITH_TAC);;

let CBDRST_IDELE_PRINCIPAL_SHAPE = prove
 (`!(k:A ring) a c0 (s:rst_ad) w.
     number_field k /\ a IN ring_carrier k /\ c0 IN ring_carrier k /\
     s IN ring_carrier(adele_ring k) /\ w IN ring_carrier(adele_ring k)
     ==> ring_mul (adele_ring k) (adele_map k a)
           (ring_mul (adele_ring k)
             (ring_mul (adele_ring k) (adele_map k c0) s) w) =
         ring_mul (adele_ring k)
           (ring_mul (adele_ring k) (adele_map k (ring_mul k a c0)) s) w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map k (a:A)`; `adele_map k (c0:A)`;
    `s:rst_ad`; `w:rst_ad`]
   (RING_RULE
     `!r (p:A) q s w.
        ring_mul r p (ring_mul r (ring_mul r q s) w) =
        ring_mul r (ring_mul r (ring_mul r p q) s) w`)) THEN
  ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]);;

(* Arithmetic of the splitting of the Gaussian.                              *)

let CBDRST_GAUSS_SPLIT_ARITH = prove
 (`!c1 s0 y2 s hv.
     &0 < c1 /\ &0 <= y2 /\ &0 <= hv /\ (~(hv = &0) ==> s0 <= s)
     ==> exp(--c1 * (y2 * s)) * hv
         <= exp(--((c1 / &2 * s0) * y2)) *
            (exp(--(c1 / &2) * (y2 * s)) * hv)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `hv = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_LE_REFL]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(c1 / &2 * y2) * s0 <= (c1 / &2 * y2) * s
    ==> --c1 * (y2 * s) <=
        --((c1 / &2 * s0) * y2) + --(c1 / &2) * (y2 * s)`) THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

let CBDRST_LMUL_SWAP_LE = prove
 (`!e b1 i bd rv.
     &0 <= b1 /\ e * i <= bd * rv ==> e * (b1 * i) <= (b1 * bd) * rv`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `e * (b1 * i) = b1 * (e * i) /\ (b1 * bd) * rv = b1 * (bd * rv)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)

let ADELIC_GAUSSIAN_LATTICE_SUM_NONZERO_IDELE_BOUND = prove
 (`!(k:A ring) c h r.
     number_field k /\ &0 < c /\ (!y. &0 <= h y) /\
     schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                     (\y. Cx(h y)) /\
     &1 <= r
     ==> ?b. !u t.
            ring_unit (adele_ring k) u /\
            FINITE t /\ t SUBSET ring_carrier k /\ ~(ring_0 k IN t)
            ==> sum t (\a.
                  exp(--c * sum (complex_embeddings k)
                       (\e. norm(FST(ring_mul (adele_ring k)
                              (adele_map k a) (u)) e) pow 2)) *
                  h(SND(ring_mul (adele_ring k) (adele_map k a) (u))))
                <= b * idele_norm k u rpow (--r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `w0:rst_ad->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec")) o
   MATCH_MP CBDRST_IDELE_DECOMPOSITION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `h:rst_fa->real`; `w0:rst_ad->bool`]
   THSM_MAJORANT_IDELE_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `h1:rst_fa->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "maj")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h1:rst_fa->real`]
    CBDRST_NONZERO_SQUARE_SUM_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `c1 / &2`; `h1:rst_fa->real`]
    CBDRST_GAUSSIAN_LATTICE_SUM_SCALAR_BOUND) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sca"))) THEN
  MP_TAC(SPECL
   [`c1 / &2 * s0`; `CARD(complex_embeddings (k:A ring))`; `r:real`]
   CBDRST_GAUSS_NORM_POWER_DECAY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_HALF];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dcy"))) THEN
  EXISTS_TAC `b1 * bd:real` THEN
  MAP_EVERY X_GEN_TAC [`u:rst_ad`; `t:A->bool`] THEN STRIP_TAC THEN
  USE_THEN "dec" (MP_TAC o SPEC `u:rst_ad`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` (X_CHOOSE_THEN `w:rst_ad`
   (X_CHOOSE_THEN `y:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))))) THEN
  SUBGOAL_THEN `(c0:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN t ==> a IN ring_carrier k /\ ~(a = ring_0 k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(t:A->bool) SUBSET ring_carrier k` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(ring_0 (k:A ring) IN t)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `y:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1) THEN
  (* the sums at the scalar idele, without translate *)
  SUBGOAL_THEN
   `!t':A->bool.
      FINITE t' /\ t' SUBSET ring_carrier k
      ==> sum t' (\a. exp(--(c1 / &2) *
                          (y pow 2 * sum (complex_embeddings k)
                                         (\e. norm(e a) pow 2))) *
                      h1(finite_adele_map (ring_of_integers k,k) I a))
          <= b1 * (&1 + inv(y pow CARD(complex_embeddings k)))`
  (LABEL_TAC "sc0") THENL
   [X_GEN_TAC `t':A->bool` THEN STRIP_TAC THEN
    USE_THEN "sca" (MP_TAC o SPECL
     [`ring_0(adele_ring (k:A ring))`; `y:real`; `t':A->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(t':A->bool) SUBSET ring_carrier k` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_RZERO; APSB_ADELE_MAP_CARRIER] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CBDRST_GAUSSIAN_SCALAR_PRINCIPAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum t (\a:A.
      exp(--((c1 / &2 * s0) * y pow 2)) *
      (exp(--(c1 / &2) *
           (y pow 2 * sum (complex_embeddings k)
                          (\e. norm(e (ring_mul k a c0)) pow 2))) *
       h1(finite_adele_map (ring_of_integers k,k) I (ring_mul k a c0))))`
  THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ ~(a = ring_0 k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (a:A) c0 IN ring_carrier k /\
      ~(ring_mul k a c0 = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `c0:A`; `ring_inv k (c0:A)`; `a:A`]
       (RING_RULE
         `!r (c:A) ci p.
            ring_mul r c ci = ring_1 r /\ ring_mul r p c = ring_0 r
            ==> p = ring_0 r`)) THEN
      ASM_SIMP_TAC[RING_MUL_RINV; RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `a:A`; `c0:A`;
      `(RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
        ring_1(finite_adele_ring(ring_of_integers (k:A ring)))):rst_ad`;
      `w:rst_ad`] CBDRST_IDELE_PRINCIPAL_SHAPE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `exp(--c1 * sum (complex_embeddings k)
            (\e. norm(FST(ring_mul (adele_ring k)
                   (adele_map k (ring_mul k (a:A) c0))
                   (RESTRICTION (complex_embeddings k)
                      (\e:A->complex. Cx y),
                    ring_1(finite_adele_ring(ring_of_integers k)))) e)
                 pow 2)) *
      (h1:rst_fa->real)
      (SND(ring_mul (adele_ring k) (adele_map k (ring_mul k a c0))
            (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx y),
             ring_1(finite_adele_ring(ring_of_integers k)))))` THEN
    CONJ_TAC THENL
     [USE_THEN "maj" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c1:real`; `h1:rst_fa->real`; `y:real`;
      `ring_mul k (a:A) c0`] CBDRST_GAUSSIAN_SCALAR_PRINCIPAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC CBDRST_GAUSS_SPLIT_ARITH THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN DISCH_TAC THEN
    USE_THEN "low" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MP_TAC(ISPECL
   [`\a:A. ring_mul k a (c0:A)`;
    `\a:A. exp(--(c1 / &2) *
               (y pow 2 * sum (complex_embeddings (k:A ring))
                              (\e. norm(e a) pow 2))) *
           (h1:rst_fa->real)
           (finite_adele_map (ring_of_integers k,k) I a)`;
    `t:A->bool`] SUM_IMAGE) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `c0:A`; `ring_inv k (c0:A)`; `a1:A`; `a2:A`]
     (RING_RULE
       `!r (c:A) ci p q.
          ring_mul r c ci = ring_1 r /\ ring_mul r p c = ring_mul r q c
          ==> p = q`)) THEN
    ASM_SIMP_TAC[RING_MUL_RINV; RING_INV];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `exp(--((c1 / &2 * s0) * y pow 2)) *
    (b1 * (&1 + inv(y pow CARD(complex_embeddings (k:A ring)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    USE_THEN "sc0" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE; RING_MUL];
    MATCH_MP_TAC CBDRST_LMUL_SWAP_LE THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "dcy" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The adelic Schwartz-Bruhat space is closed under the multiplication       *)
(* by a character x |-> psi(x * z0).                                         *)
(*                                                                           *)
(* Route. A Schwartz-Bruhat function times a function with open preimages is *)
(* Schwartz-Bruhat. A continuous additive character of the finite adeles is  *)
(* trivial on some N! O^ (FLT/adelicpoisson.ml), whose cosets are open,      *)
(* so it has open preimages. An adelic character is the product of its       *)
(* infinite and its finite part; for a character with the standard infinite  *)
(* part the infinite part of psi(x * z0) is a character of the mixed space   *)
(* in the coordinates of x, and a mixed Schwartz function times such a       *)
(* character is mixed Schwartz. So a pure tensor times psi(. * z0) is a pure *)
(* tensor, and the span follows by linearity. Every nontrivial character is  *)
(* a character with the standard infinite part composed with the             *)
(* multiplication by an element of k; a trivial one changes nothing.         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function of mixed_shape_schwartz times a character of the mixed space.  *)
(* These thirteen lemmas belong to the copy of local lemmas of FLT/          *)
(* adelicinversion.ml that is described at the head of the section on the    *)
(* Fourier transform of the Gaussian majorant below; they stand here because *)
(* this section needs the last of them, and they are read with the numeral   *)
(* priorities of that copy.                                                  *)
(* ------------------------------------------------------------------------- *)

prioritize_complex();;
prioritize_num();;
prioritize_int();;
prioritize_real();;

let CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT = prove
 (`!(c:complex) (f:real^1->complex) f' x.
     (f has_vector_derivative f') (at x)
     ==> ((\t. c * f t) has_vector_derivative c * f') (at x)`,
  (* Multivariate/canal.ml *)
  MATCH_ACCEPT_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL);;

let CBDRST_CX_AFFINE_HAS_VECTOR_DERIVATIVE = prove
 (`!c r. ((\t. Cx(c + drop t * r)) has_vector_derivative Cx r) (at (vec 0))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\x:real^1 y:complex. drop x % y`; `\t:real^1. t`;
                 `\t:real^1. Cx r`; `vec 1:real^1`; `vec 0:complex`;
                 `vec 0:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  BETA_TAC THEN
  REWRITE_TAC[BILINEAR_DROP_MUL; HAS_VECTOR_DERIVATIVE_ID;
              HAS_VECTOR_DERIVATIVE_CONST] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_ADD o
    CONJ (ISPECL [`Cx c`; `at(vec 0:real^1)`]
      HAS_VECTOR_DERIVATIVE_CONST)) THEN
  REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_MUL_LID; VECTOR_ADD_LID] THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_ADD; CX_MUL]);;

let CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL = prove
 (`!G (m:A measure_space) a (h:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
             measure_integrable m h) /\
            measure_integral m (\x. h(group_mul G a x)) =
            measure_integral m h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (measure_real_integrable m (\x. (h:A->real^N)(group_mul G a x)$i) <=>
         measure_real_integrable m (\x. h x$i)) /\
        measure_real_integral m (\x. h(group_mul G a x)$i) =
        measure_real_integral m (\x. h x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                   `\x. (h:A->real^N) x$i`]
           LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[measure_integrable; measure_integral]]);;

let CBDRST_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE = prove
 (`!a r. ((\t. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r))))
   has_vector_derivative
          cexp(--(Cx(&2 * pi) * ii * Cx a)) * --(Cx(&2 * pi) * ii * Cx r))
            (at (vec 0))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r)))) =
    (\t. (\z. cexp(--(Cx(&2 * pi) * ii * (Cx a + z * Cx r)))) (Cx(drop t)))`
   SUBST1_TAC THENL [REWRITE_TAC[CX_ADD; CX_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN
  REWRITE_TAC[DROP_VEC; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  CONV_TAC COMPLEX_RING);;

let CBDRST_NORM_CEXP_TRACE_CHAR = prove
 (`!r. norm(cexp(--(Cx(&2 * pi) * ii * Cx r))) = &1`,
  REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
              REAL_MUL_RZERO; REAL_EXP_0]);;

let CBDRST_CEXP_AFFINE_LIPSCHITZ = prove
 (`!a r (t:real^1).
     norm(cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r))) -
          cexp(--(Cx(&2 * pi) * ii * Cx a))) <= &2 * pi * abs r * norm t`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r)))`;
    `\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r))) *
                --(Cx(&2 * pi) * ii * Cx r)`;
    `(:real^1)`; `&2 * pi * abs r`] VECTOR_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `s:real^1` THEN
      SUBGOAL_THEN
       `(\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r)))) =
        (\t. (\z. cexp(--(Cx(&2 * pi) * ii * (Cx a + z * Cx r)))) (Cx(drop
          t)))`
       SUBST1_TAC THENL [REWRITE_TAC[CX_ADD; CX_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
      COMPLEX_DIFF_TAC THEN REWRITE_TAC[CX_ADD; CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      GEN_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; CBDRST_NORM_CEXP_TRACE_CHAR; NORM_NEG;
                  COMPLEX_NORM_CX; COMPLEX_NORM_II] THEN
      MP_TAC PI_POS THEN SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NUM;
        REAL_ARITH `(&0:real) < x ==> abs x = x`] THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_MUL_ASSOC; REAL_LE_REFL]];
    DISCH_THEN(MP_TAC o SPECL [`t:real^1`; `vec 0:real^1`]) THEN
    REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO; REAL_ADD_RID; VECTOR_SUB_RZERO;
                GSYM REAL_MUL_ASSOC]]);;

let CBDRST_MIXED_ACHAIN_HAS_VECTOR_DERIVATIVE = prove
 (`!(A:(B)list->((B)list->cvf->complex)->cvf->complex) (c:B->complex)
   (p:real^1->cvf) x.
     (!d. A [] d = d []) /\
     (!e l d. A (CONS e l) d = \z. c e * A l d z + A l (\m. d (CONS e m)) z)
     ==> !l d d'. (!m. ((\t. d m (p t)) has_vector_derivative d' m x) (at
       (vec 0)))
                  ==> ((\t. A l d (p t)) has_vector_derivative A l d' x) (at
                    (vec 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN BETA_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let CBDRST_MIXED_ACHAIN_DECAY = prove
 (`!(A:(B)list->((B)list->cvf->complex)->cvf->complex) (c:B->complex)
   (s:cvf->bool)
   (q:cvf->real).
     (!d. A [] d = d []) /\
     (!e l d. A (CONS e l) d = \z. c e * A l d z + A l (\m. d (CONS e m)) z)
       /\
     (!x. x IN s ==> &0 <= q x)
     ==> !l d. (!m. ?b. !x. x IN s ==> q x * norm(d m x) <= b)
               ==> ?b. !x. x IN s ==> q x * norm(A l d x) <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC list_INDUCT THEN
    CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `e:B` THEN X_GEN_TAC `l:(B)list` THEN DISCH_TAC THEN
  X_GEN_TAC `d:(B)list->cvf->complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[]
    THEN
  FIRST_X_ASSUM(fun ih ->
    MP_TAC(SPEC `d:(B)list->cvf->complex` ih) THEN
    MP_TAC(SPEC `\m. (d:(B)list->cvf->complex) (CONS e m)` ih)) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN DISCH_THEN(X_CHOOSE_TAC
    `b1:real`) THEN
  EXISTS_TAC `norm((c:B->complex) e) * b1 + b2` THEN
  X_GEN_TAC `x:cvf` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (q:cvf->real) x` ASSUME_TAC THENL [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((c:B->complex) e) *
              ((q:cvf->real) x *
               norm((A:(B)list->((B)list->cvf->complex)->cvf->complex) l d x))
                 +
              q x * norm(A l (\m. (d:(B)list->cvf->complex) (CONS e m)) x)`
                THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_RING `n * (q * a) + q * b = q * (n * a + b:real)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_NORM_MUL; NORM_TRIANGLE];
    MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[REAL_LE_LMUL;
      NORM_POS_LE]]);;

let CBDRST_MIXED_ACHAIN_SCHWARTZ_DECAY = prove
 (`!(chv:((I->real)#(I->complex))list->
       (((I->real)#(I->complex))list->
        (I->real)#(I->complex)->complex)->
       (I->real)#(I->complex)->complex) c (rpl:I->bool) (cpl:I->bool).
     (!d. chv [] d = d []) /\
     (!e l d. chv (CONS e l) d = \z. c e * chv l d z + chv l (\m. d (CONS e m))
       z)
     ==> !d. (!l n v. ?b. !x.
               x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
               ==> (v IN (rpl:I->bool)
                    ==> abs(FST x v) pow n * norm(d l x) <= b) /\
                   (v IN (cpl:I->bool)
                    ==> norm(SND x v) pow n * norm(d l x) <= b))
             ==> (!l n v. ?b. !x.
               x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
               ==> (v IN (rpl:I->bool)
                    ==> abs(FST x v) pow n * norm(chv l d x) <= b) /\
                   (v IN (cpl:I->bool)
                    ==> norm(SND x v) pow n * norm(chv l d x) <= b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `l:((I->real)#(I->complex))list` THEN X_GEN_TAC
    `n:num` THEN X_GEN_TAC `v:I` THEN
  SUBGOAL_THEN `?b1. !x:(I->real)#(I->complex). x IN
    ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      ==> ((v:I) IN (rpl:I->bool) ==> abs(FST x v) pow n *
        norm((chv:((I->real)#(I->complex))list->(((I->real)#(I->
            complex))list->(I->real)#(I->complex)->complex)->(I->real)#(I->
                complex)->
              complex) (l:((I->real)#(I->complex))list)
                (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                    complex) x) <= b1)`
   (X_CHOOSE_THEN `b1:real` (LABEL_TAC "b1")) THENL
   [ASM_CASES_TAC `(v:I) IN (rpl:I->bool)` THEN
     ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`chv:(((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
          real)#(I->complex)->complex)->(I->real)#(I->complex)->
            complex)`;
      `c:(I->real)#(I->complex)->complex`;
        `ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`;
      `\x:(I->real)#(I->complex). abs(FST x v) pow n`]
        CBDRST_MIXED_ACHAIN_DECAY)) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; NORM_POS_LE] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC
      `m:((I->real)#(I->complex))list` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`m:((I->real)#(I->complex))list`; `n:num`;
        `v:I`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?b2. !x:(I->real)#(I->complex). x IN
    ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      ==> ((v:I) IN (cpl:I->bool) ==> norm(SND x v) pow n *
        norm((chv:((I->real)#(I->complex))list->(((I->real)#(I->
            complex))list->(I->real)#(I->complex)->complex)->(I->real)#(I->
                complex)->
              complex) (l:((I->real)#(I->complex))list)
                (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                    complex) x) <= b2)`
   (X_CHOOSE_THEN `b2:real` (LABEL_TAC "b2")) THENL
   [ASM_CASES_TAC `(v:I) IN (cpl:I->bool)` THEN
     ASM_REWRITE_TAC[] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`chv:(((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
          real)#(I->complex)->complex)->(I->real)#(I->complex)->
            complex)`;
      `c:(I->real)#(I->complex)->complex`;
        `ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`;
      `\x:(I->real)#(I->complex). norm(SND x v) pow n`]
        CBDRST_MIXED_ACHAIN_DECAY)) THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; NORM_POS_LE] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC
      `m:((I->real)#(I->complex))list` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`m:((I->real)#(I->complex))list`; `n:num`;
        `v:I`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `max (b1:real) b2` THEN X_GEN_TAC
    `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
  REMOVE_THEN "b1" (MP_TAC o SPEC
    `x:(I->real)#(I->complex)`) THEN
  REMOVE_THEN "b2" (MP_TAC o SPEC
    `x:(I->real)#(I->complex)`) THEN
  ASM_REWRITE_TAC[REAL_LE_MAX] THEN MESON_TAC[]);;

let CBDRST_MIXED_PATH_AT_0 = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:(I->real)#(I->complex)) a.
   x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
   ==> (RESTRICTION ((rpl:I->bool)) (\v. FST x v + drop (vec
     0:real^1) * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop (vec
          0:real^1)) * SND a v)) = x`,
  REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING] THEN
  REWRITE_TAC[IN_CROSS; IN_CARTESIAN_PRODUCT; FST; SND; DROP_VEC;
              REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID; PAIR_EQ; ETA_AX] THEN
  SIMP_TAC[RESTRICTION_FIXPOINT] THEN REWRITE_TAC[IN] THEN MESON_TAC[]);;

let CBDRST_MIXED_SCHWARTZ_WEIGHT_TOWER = prove
 (`!(rpl:I->bool) (cpl:I->bool) (w:(I->real)#(I->complex)->complex)
   (c:(I->real)#(I->complex)->complex)
     (gvf:(I->real)#(I->complex)->complex)
       (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex).
   (!x e. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
       x IN
     ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      ==> ((\t. w (RESTRICTION ((rpl:I->bool)) (\v. FST
        (x:(I->real)#(I->complex)) v + drop t * FST
          (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v))) has_vector_derivative w x * c e) (at (vec 0))) /\
   (!x. norm(w x) = &1) /\ d [] = gvf /\
   (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
       /\ x IN
     ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      ==> ((\t. d l (RESTRICTION ((rpl:I->bool)) (\v. FST
        (x:(I->real)#(I->complex)) v + drop t * FST
          (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v)))
           has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
   (!l n v. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool))
      ==> (v IN (rpl:I->bool) ==> abs(FST x v) pow n * norm(d l x)
        <= b) /\
          (v IN (cpl:I->bool) ==> norm(SND x v) pow n * norm(d l
            x) <= b))
   ==> ?dh. dh [] = (\x. w x * gvf x) /\
        (!e. dh [e] = (\x. w x * (c e * gvf x + d [e] x))) /\
        (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool)
            (cpl:I->bool)) /\ x IN
          ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      ==> ((\t. dh l (RESTRICTION ((rpl:I->bool)) (\v. FST
        (x:(I->real)#(I->complex)) v + drop t * FST
          (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v)))
           has_vector_derivative dh (CONS e l) x) (at (vec 0))) /\
        (!l. mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (dh l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(prove_recursive_functions_exist list_RECURSION
   `(!d.
     (chv:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
         real)#(I->complex)->
         complex)->(I->real)#(I->complex)->complex) [] d = d
           []) /\
    (!e l d. chv (CONS e l) d = \z.
      (c:(I->real)#(I->complex)->complex) e * chv l d z + chv l
        (\m. d (CONS e m)) z)`) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `chv:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
        real)#(I->complex)->
        complex)->(I->real)#(I->complex)->complex`
          STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
       /\ x IN
     ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      ==> ((\t. (w:(I->real)#(I->complex)->complex)
        (RESTRICTION ((rpl:I->bool)) (\v. FST
          (x:(I->real)#(I->complex)) v + drop t * FST
            (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v)) *
            (chv:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->
                (I->real)#(I->complex)->complex)->(I->real)#(I->complex)->
                  complex) l
                    (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                        complex)
                        (RESTRICTION ((rpl:I->bool)) (\v.
                          FST (x:(I->real)#(I->complex)) v +
                            drop t * FST
                              (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v))) has_vector_derivative
           (w:(I->real)#(I->complex)->complex) x * chv (CONS e
             l) d x) (at (vec 0))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
     `e:(I->real)#(I->complex)`;
       `x:(I->real)#(I->complex)`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `\t:real^1.
      (w:(I->real)#(I->complex)->complex) (RESTRICTION
        ((rpl:I->bool)) (\v. FST
          (x:(I->real)#(I->complex)) v + drop t * FST
            (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v))`;
      `\t:real^1.
        (chv:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
            real)#(I->complex)->complex)->(I->real)#(I->complex)->
              complex) l
                (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                    complex) (RESTRICTION
                    ((rpl:I->bool)) (\v. FST
                      (x:(I->real)#(I->complex)) v + drop t *
                        FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v))`; `(w:(I->real)#(I->complex)->complex) x
            * (c:(I->real)#(I->complex)->complex) e`;
      `(chv:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
          real)#(I->complex)->
          complex)->(I->real)#(I->complex)->complex) l (\m.
            (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
                (CONS e m)) x`; `vec
                0:real^1`]
      HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MP_TAC(BETA_RULE(ISPECL
          [`chv:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->
              (I->real)#(I->complex)->complex)->(I->real)#(I->complex)->
                complex`; `\e:(I->real)#(I->complex).
                  (c:(I->real)#(I->complex)->complex) e`;
                    `\t:real^1. (RESTRICTION ((rpl:I->bool)) (\v. FST
                        (x:(I->real)#(I->complex)) v + drop t
                          * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v))`; `x:(I->real)#(I->complex)`]
          CBDRST_MIXED_ACHAIN_HAS_VECTOR_DERIVATIVE)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CBDRST_MIXED_PATH_AT_0] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`chv:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
        real)#(I->complex)->
        complex)->(I->real)#(I->complex)->complex`;
          `\e:(I->real)#(I->complex).
            (c:(I->real)#(I->complex)->complex) e`; `rpl:I->bool`;
                `cpl:I->bool`] CBDRST_MIXED_ACHAIN_SCHWARTZ_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC
    `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dec") THEN
  EXISTS_TAC `\l x:(I->real)#(I->complex).
    (w:(I->real)#(I->complex)->complex) x *
      (chv:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
          real)#(I->complex)->
          complex)->(I->real)#(I->complex)->complex) l
            (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
                x` THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l0:((I->real)#(I->complex))list` THEN
    REWRITE_TAC[mixed_shape_schwartz] THEN
  EXISTS_TAC `\l x:(I->real)#(I->complex).
    (w:(I->real)#(I->complex)->complex) x *
      (chv:((I->real)#(I->complex))list->(((I->real)#(I->complex))list->(I->
          real)#(I->complex)->
          complex)->(I->real)#(I->complex)->complex) (APPEND
            l l0)
              (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                  complex) x` THEN
  REWRITE_TAC[APPEND] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
     `e:(I->real)#(I->complex)`;
       `x:(I->real)#(I->complex)`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID] THEN
  MAP_EVERY X_GEN_TAC [`m:((I->real)#(I->complex))list`;
    `n:num`; `v:I`] THEN
  USE_THEN "dec" (MP_TAC o SPECL [`APPEND
    (m:((I->real)#(I->complex))list) l0`; `n:num`;
      `v:I`]) THEN
  REWRITE_TAC[]);;

let CBDRST_MIXED_TRACE_PATH = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:(I->real)#(I->complex)) a e t.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)
   ==> sum ((rpl:I->bool)) (\v. FST (RESTRICTION
     ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v)) v * FST e v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND (RESTRICTION
         ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v)) v * SND e v)) =
       (sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) +
         drop t * (sum ((rpl:I->bool)) (\v. FST a v * FST e v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND a v * SND e v)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN
  MATCH_MP_TAC(REAL_ARITH `a:real = a1 + t * a2 /\ b = b1 + t * b2
                           ==> a + b = (a1 + b1) + t * (a2 + b2)`) THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN CONJ_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB; RE_ADD; GSYM COMPLEX_MUL_ASSOC;
    RE_MUL_CX] THEN
  REAL_ARITH_TAC);;

let CBDRST_MIXED_SCHWARTZ_CHAR_MUL = prove
 (`!(rpl:I->bool) (cpl:I->bool) (gvf:(I->real)#(I->complex)->complex)
   (y:(I->real)#(I->complex)).
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ mixed_shape_schwartz
       (rpl:I->bool) (cpl:I->bool) gvf
   ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (\x. cexp(--(Cx(&2 *
       pi) * ii * Cx(sum
     ((rpl:I->bool)) (\v. FST x v * FST
       (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:(I->real)#(I->complex)) v))))) * gvf x)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN
    `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
        STRIP_ASSUME_TAC o
        REWRITE_RULE[mixed_shape_schwartz]) THEN
  MP_TAC(BETA_RULE(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
      Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
        (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:(I->real)#(I->complex)) v)))))`;
           `\e:(I->real)#(I->complex). --(Cx(&2 * pi) * ii *
             Cx(sum ((rpl:I->bool)) (\v. FST e v * FST
               (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
         (y:(I->real)#(I->complex)) v))))`;
    `gvf:(I->real)#(I->complex)->complex`;
      `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`]
          CBDRST_MIXED_SCHWARTZ_WEIGHT_TOWER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CBDRST_NORM_CEXP_TRACE_CHAR] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[] CBDRST_MIXED_TRACE_PATH;
      CBDRST_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
        STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `[]:((I->real)#(I->complex))list`) THEN
      ASM_REWRITE_TAC[]);;

prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A Schwartz-Bruhat function times a function all of whose preimages are    *)
(* open (a locally constant function) is Schwartz-Bruhat.                    *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_MUL_LOCALLY_CONSTANT = prove
 (`!(top:X topology) (hf:X->complex) (cc:X->complex).
     schwartz_bruhat top hf /\
     (!s. open_in top {x | x IN topspace top /\ cc x IN s})
     ==> schwartz_bruhat top (\x. hf x * cc x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN
    GEN_REWRITE_TAC I [OPEN_IN_SUBOPEN] THEN
    X_GEN_TAC `x0:X` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    EXISTS_TAC
     `{x:X | x IN topspace top /\ (hf:X->complex) x IN {hf x0}} INTER
      {x | x IN topspace top /\ (cc:X->complex) x IN {cc x0}}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_SING];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC
     `top closure_of
      {x:X | x IN topspace top /\ ~((hf:X->complex) x = Cx(&0))}` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MONO THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A nonzero natural number is a unit of the finite adeles of a number       *)
(* field (the image of a unit of the field).                                 *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_RING_OF_NUM_UNIT = prove
 (`!(k:A ring) n.
     number_field k /\ ~(n = 0)
     ==> ring_unit (finite_adele_ring(ring_of_integers k))
                   (ring_of_num (finite_adele_ring(ring_of_integers k)) n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
  MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM; NUMBER_FIELD_RING_OF_NUM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A continuous additive character of the finite adeles of a number field is *)
(* locally constant: it is trivial on N! O^ for some N, and the cosets of    *)
(* that subgroup are open.                                                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_CHARACTER_LOCALLY_CONSTANT = prove
 (`!(k:A ring) (f:rst_fa->complex).
     number_field k /\
     (!x y. x IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
            y IN ring_carrier(finite_adele_ring(ring_of_integers k))
            ==> f(ring_add (finite_adele_ring(ring_of_integers k)) x y) =
                f x * f y) /\
     f(ring_0(finite_adele_ring(ring_of_integers k))) = Cx(&1) /\
     continuous_map (finite_adele_topology(ring_of_integers k),euclidean) f
     ==> !s. open_in (finite_adele_topology(ring_of_integers k))
              {x | x IN topspace(finite_adele_topology(ring_of_integers k)) /\
                   f x IN s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:rst_fa->complex`]
    FINITE_ADELE_CHARACTER_TRIVIAL_FACT_INTEGRAL) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` MP_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `FACT N`] FINITE_ADELE_RING_OF_NUM_UNIT) THEN
  ASM_REWRITE_TAC[FACT_NZ] THEN
  ABBREV_TAC
   `d = ring_of_num (finite_adele_ring(ring_of_integers (k:A ring)))
                    (FACT N)` THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "triv") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of; SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  X_GEN_TAC `s:complex->bool` THEN
  GEN_REWRITE_TAC I [OPEN_IN_SUBOPEN] THEN
  X_GEN_TAC `x1:rst_fa` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:rst_fa`; `x1:rst_fa`]
    SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR) THEN
  ASM_REWRITE_TAC[schwartz_bruhat] THEN
  DISCH_THEN(MP_TAC o SPEC `{Cx(&1)}` o CONJUNCT1) THEN
  DISCH_THEN(fun th -> EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING;
    prove(`!p. (if p then Cx(&1) else Cx(&0)) = Cx(&1) <=> p`,
          GEN_TAC THEN COND_CASES_TAC THEN
          ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ])] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO];
    X_GEN_TAC `y:rst_fa` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z:rst_fa`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) d z IN
      ring_carrier(finite_adele_ring(ring_of_integers k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* An adelic additive character is the product of its infinite part and its  *)
(* finite part.                                                              *)
(* ------------------------------------------------------------------------- *)

let ADELIC_ADDITIVE_CHARACTER_SPLIT = prove
 (`!(k:A ring) (psi:rst_ad->complex) x.
     adelic_additive_character k psi /\ x IN ring_carrier(adele_ring k)
     ==> psi x =
         psi(FST x,ring_0(finite_adele_ring(ring_of_integers k))) *
         psi(ring_0(infinite_adele_ring k),SND x)`,
  REWRITE_TAC[adelic_additive_character] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(x:rst_ad) IN ring_carrier(infinite_adele_ring(k:A ring)) /\
    SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:rst_ad) IN ring_carrier(adele_ring(k:A ring))` THEN
    REWRITE_TAC[adele_ring; PROD_RING] THEN SMT_TAC[IN_CROSS; PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:rst_ad) =
    ring_add (adele_ring k)
      (FST x,ring_0(finite_adele_ring(ring_of_integers (k:A ring))))
      (ring_0(infinite_adele_ring k),SND x)`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[adele_ring; PROD_RING] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO; PAIR];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
    ASM_REWRITE_TAC[RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* The finite part of an adelic additive character, composed with the        *)
(* multiplication by a finite adele, is locally constant.                    *)
(* ------------------------------------------------------------------------- *)

let ADELIC_CHARACTER_FINITE_PART_LOCALLY_CONSTANT = prove
 (`!(k:A ring) (psi:rst_ad->complex) y0 s.
     number_field k /\ adelic_additive_character k psi /\
     y0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> open_in (finite_adele_topology(ring_of_integers k))
          {y | y IN topspace(finite_adele_topology(ring_of_integers k)) /\
               psi(ring_0(infinite_adele_ring k),
                   ring_mul (finite_adele_ring(ring_of_integers k)) y y0)
               IN s}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))
  THEN REWRITE_TAC[adelic_additive_character] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\y:rst_fa. (psi:rst_ad->complex)
                (ring_0(infinite_adele_ring k),
                 ring_mul (finite_adele_ring(ring_of_integers k)) y y0)`]
   FINITE_ADELE_CHARACTER_LOCALLY_CONSTANT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:rst_fa`; `y:rst_fa`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB] THEN
    SUBGOAL_THEN
     `(ring_0(infinite_adele_ring k),
       ring_add (finite_adele_ring(ring_of_integers k))
         (ring_mul (finite_adele_ring(ring_of_integers k)) x y0)
         (ring_mul (finite_adele_ring(ring_of_integers k)) y y0)):rst_ad =
      ring_add (adele_ring (k:A ring))
        (ring_0(infinite_adele_ring k),
         ring_mul (finite_adele_ring(ring_of_integers k)) x y0)
        (ring_0(infinite_adele_ring k),
         ring_mul (finite_adele_ring(ring_of_integers k)) y y0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[adele_ring; PROD_RING] THEN
      SIMP_TAC[RING_ADD_LZERO; RING_0];
      USE_THEN "add" MATCH_MP_TAC THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      ASM_SIMP_TAC[RING_0; RING_MUL]];
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    SUBGOAL_THEN
     `(ring_0(infinite_adele_ring k),
       ring_0(finite_adele_ring(ring_of_integers k))):rst_ad =
      ring_0(adele_ring (k:A ring))`
    SUBST1_TAC THENL
     [REWRITE_TAC[adele_ring; PROD_RING]; ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `(\y:rst_fa. (psi:rst_ad->complex)
                  (ring_0(infinite_adele_ring k),
                   ring_mul (finite_adele_ring(ring_of_integers k)) y y0)) =
      psi o
      (\y. ring_0(infinite_adele_ring (k:A ring)),
           ring_mul (finite_adele_ring(ring_of_integers k)) y y0)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_CONST; RING_0;
        REWRITE_RULE[topological_ring] TOPOLOGICAL_RING_INFINITE_ADELE_RING];
      MP_TAC(ISPECL
       [`finite_adele_ring(ring_of_integers (k:A ring))`;
        `finite_adele_topology(ring_of_integers (k:A ring))`;
        `finite_adele_topology(ring_of_integers (k:A ring))`;
        `\y:rst_fa. y`; `\y:rst_fa. (y0:rst_fa)`]
       CONTINUOUS_MAP_RING_MUL) THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                   TOPSPACE_FINITE_ADELE_TOPOLOGY]]]);;

(* ------------------------------------------------------------------------- *)
(* A Schwartz function on the mixed space of a number field times a          *)
(* character of the mixed space is a Schwartz function.                      *)
(* ------------------------------------------------------------------------- *)

let MIXED_SCHWARTZ_MUL_CHARACTER = prove
 (`!(k:A ring) g y.
     number_field k /\ mixed_schwartz k g
     ==> mixed_schwartz k
          (\x. cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum (real_infinite_places k)
                              (\v. FST x v * FST y v) +
                          sum (complex_infinite_places k)
                              (\v. &2 * Re(SND x v * SND y v))))) *
               g x)`,
  REWRITE_TAC[MIXED_SCHWARTZ_SHAPE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CBDRST_MIXED_SCHWARTZ_CHAR_MUL THEN
  ASM_SIMP_TAC[NUMBER_FIELD_MIXED_SHAPE]);;

(* ------------------------------------------------------------------------- *)
(* A pure tensor times x |-> psi(x * z0) is a pure tensor, for a character   *)
(* psi with the standard infinite part.                                      *)
(* ------------------------------------------------------------------------- *)

let ADELIC_PURE_TENSOR_MUL_CHARACTER = prove
 (`!(k:A ring) (psi:rst_ad->complex) (f:rst_ad->complex) z0.
     number_field k /\ adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0(finite_adele_ring(ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     adelic_pure_tensor k f /\ z0 IN ring_carrier(adele_ring k)
     ==> adelic_pure_tensor k
          (\v. f v * psi(ring_mul (adele_ring k) v z0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "std")
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  REWRITE_TAC[adelic_pure_tensor] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `g:((A->real)->real)#((A->real)->complex)->complex`
   (X_CHOOSE_THEN `h:rst_fa->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `z0:rst_ad`; `z0:rst_ad`]
    CBDRST_ADELE_PARTS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier(infinite_adele_ring (k:A ring))
        ==> (psi:rst_ad->complex)
            (ring_mul (infinite_adele_ring k) u (FST(z0:rst_ad)),
             ring_0(finite_adele_ring(ring_of_integers k))) =
            cexp(--(Cx(&2 * pi) * ii *
                    Cx(sum (real_infinite_places k)
                        (\v. FST(mixed_space_map k u) v *
                             FST(mixed_space_map k
                                  (ring_neg (infinite_adele_ring k)
                                            (FST z0))) v) +
                       sum (complex_infinite_places k)
                        (\v. &2 * Re(SND(mixed_space_map k u) v *
                                     SND(mixed_space_map k
                                          (ring_neg (infinite_adele_ring k)
                                                    (FST z0))) v)))))`
  (LABEL_TAC "inf") THENL
   [X_GEN_TAC `u:(A->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `psi:rst_ad->complex`; `u:(A->complex)->complex`;
      `ring_neg (infinite_adele_ring (k:A ring)) (FST(z0:rst_ad))`]
     APSB_MSI_PSI_INF) THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL_RNEG; RING_NEG_NEG; RING_MUL];
    ALL_TAC] THEN
  REMOVE_THEN "std" (K ALL_TAC) THEN
  EXISTS_TAC
   `\x:((A->real)->real)#((A->real)->complex).
      cexp(--(Cx(&2 * pi) * ii *
              Cx(sum (real_infinite_places (k:A ring))
                  (\v. FST x v *
                       FST(mixed_space_map k
                            (ring_neg (infinite_adele_ring k)
                                      (FST(z0:rst_ad)))) v) +
                 sum (complex_infinite_places k)
                  (\v. &2 * Re(SND x v *
                               SND(mixed_space_map k
                                    (ring_neg (infinite_adele_ring k)
                                              (FST z0))) v))))) *
      (g:((A->real)->real)#((A->real)->complex)->complex) x` THEN
  EXISTS_TAC
   `\y:rst_fa.
      (h:rst_fa->complex) y *
      (psi:rst_ad->complex)
      (ring_0(infinite_adele_ring k),
       ring_mul (finite_adele_ring(ring_of_integers k)) y (SND(z0:rst_ad)))`
  THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MIXED_SCHWARTZ_MUL_CHARACTER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SCHWARTZ_BRUHAT_MUL_LOCALLY_CONSTANT THEN
    ASM_REWRITE_TAC[ETA_AX] THEN X_GEN_TAC `s:complex->bool` THEN
    MP_TAC(ISPECL
     [`k:A ring`; `psi:rst_ad->complex`; `SND(z0:rst_ad)`;
      `s:complex->bool`] ADELIC_CHARACTER_FINITE_PART_LOCALLY_CONSTANT) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:rst_ad` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT1(ISPECL [`k:A ring`; `x:rst_ad`; `x:rst_ad`]
      CBDRST_ADELE_PARTS)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `psi:rst_ad->complex`;
      `ring_mul (adele_ring k) (x:rst_ad) z0`]
     ADELIC_ADDITIVE_CHARACTER_SPLIT) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2
      (ISPECL [`k:A ring`; `x:rst_ad`; `z0:rst_ad`] CBDRST_ADELE_PARTS)))]
    THEN USE_THEN "inf" (fun th -> ASM_SIMP_TAC[th]) THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The adelic Schwartz-Bruhat space is closed under the multiplication by    *)
(* x |-> psi(x * z0), for every adelic additive character psi and every      *)
(* adele z0.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_MUL_CHARACTER = prove
 (`!(k:A ring) (psi:rst_ad->complex) (f:rst_ad->complex) z0.
     number_field k /\ adelic_additive_character k psi /\
     f IN adelic_schwartz_bruhat k /\ z0 IN ring_carrier(adele_ring k)
     ==> (\v. f v * psi(ring_mul (adele_ring k) v z0)) IN
         adelic_schwartz_bruhat k`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `!x. x IN ring_carrier(adele_ring (k:A ring))
        ==> (psi:rst_ad->complex) x = Cx(&1)`
  THENL
   [MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
    EXISTS_TAC `f:rst_ad->complex` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:rst_ad` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(psa:rst_ad->complex) z1.
      adelic_additive_character (k:A ring) psa /\
      (!z. z IN ring_carrier(infinite_adele_ring k)
           ==> psa(z,ring_0(finite_adele_ring(ring_of_integers k))) =
               cexp(Cx(&2 * pi) * ii *
                    Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
      z1 IN ring_carrier(adele_ring k)
      ==> !p. p IN adelic_schwartz_bruhat k
              ==> (\v. p v * psa(ring_mul (adele_ring k) v z1)) IN
                  adelic_schwartz_bruhat k`
  (LABEL_TAC "sc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `p:rst_ad->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES)))
      THEN MATCH_MP_TAC ADELIC_PURE_TENSOR_MUL_CHARACTER THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_MUL_LZERO; ADELIC_SCHWARTZ_BRUHAT_RULES];
      REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
      MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES)))
      THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
      MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES)))
      THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `psi:rst_ad->complex`]
    ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "std")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map k (a:A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  USE_THEN "sc" (MP_TAC o ISPECL
   [`\y:rst_ad. (psi:rst_ad->complex)
                (ring_mul (adele_ring k) (adele_map k (a:A)) y)`;
    `ring_mul (adele_ring k)
       (ring_inv (adele_ring k) (adele_map k (a:A))) (z0:rst_ad)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_FIELD_MUL THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `psi:rst_ad->complex`; `a:A`;
        `z:(A->complex)->complex`] APSB_FIELD_MUL_CHAR_INFINITE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "std" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL; RING_INV]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `f:rst_ad->complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
    EXISTS_TAC(rand(rator(concl th))) THEN REWRITE_TAC[th]) THEN
  X_GEN_TAC `v:rst_ad` THEN DISCH_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_map k (a:A)`;
    `ring_inv (adele_ring k) (adele_map k (a:A))`; `v:rst_ad`; `z0:rst_ad`]
   (RING_RULE
     `!r (p:A) q v z.
        ring_mul r p q = ring_1 r
        ==> ring_mul r v z =
            ring_mul r p (ring_mul r v (ring_mul r q z))`)) THEN
  ASM_SIMP_TAC[RING_MUL_RINV; RING_INV]);;

(* ========================================================================= *)
(* Poisson summation for tensors on two copies of the adeles.                *)
(*                                                                           *)
(* Route. With F1 = f1(u1 * .) and F2 = f2(u2 * .) the left side is the sum  *)
(* over (a1,a2) of F1(a1) * F2(a1 * x0 + a2). The Poisson summation formula  *)
(* of FLT/adelicpoissonsb.ml in a2, at the translate a1 * x0, gives          *)
(* inv V times the sum over b2 of the transform of F2 at b2 times            *)
(* psi(b2 * a1 * x0). After the exchange of the two sums, the sum over a1 of *)
(* F1(a1) * psi(a1 * xi), xi = b2 * x0, is inv V times the sum over b1 of    *)
(* the transform of F1 at b1 - xi: this is the same Poisson formula, at the  *)
(* translate 0, for the function v |-> F1(v) * psi(v * xi), which is in the  *)
(* adelic Schwartz-Bruhat space by the section before this one and whose     *)
(* transform at b1 is the transform of F1 at b1 - xi.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Poisson summation formula with family_sum.                            *)
(* ------------------------------------------------------------------------- *)

let CBDRST_POISSON_TRANSLATE_FAMILY = prove
 (`!(k:A ring) (w:num->A) m (psi:rst_ad->complex) (f:rst_ad->complex) x.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f IN adelic_schwartz_bruhat k /\ x IN ring_carrier(adele_ring k)
     ==> family_summable (ring_carrier k)
           (\a. f(ring_add (adele_ring k) x (adele_map k a))) /\
         family_summable (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v) *
                psi(ring_mul (adele_ring k) (adele_map k a) x)) /\
         family_sum (ring_carrier k)
           (\a. f(ring_add (adele_ring k) x (adele_map k a))) =
         inv(Cx(measure_value m (adelic_box k w))) *
         family_sum (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v) *
                psi(ring_mul (adele_ring k) (adele_map k a) x))`,
  REWRITE_TAC[] THEN
  MATCH_ACCEPT_TAC ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_TRANSLATE);;

(* ------------------------------------------------------------------------- *)
(* The sum of an adelic Schwartz-Bruhat function over k.                     *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PRINCIPAL_SUMMABLE = prove
 (`!(k:A ring) (f:rst_ad->complex).
     number_field k /\ f IN adelic_schwartz_bruhat k
     ==> family_summable (ring_carrier k) (\a. f(adele_map k a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:rst_ad->complex`]
    ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real`
   (MP_TAC o SPEC `ring_0(adele_ring (k:A ring))`)) THEN
  REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  EXISTS_TAC `b:real` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> b <= c ==> a <= c`) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `adele_map k (a:A) IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(t:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_ADD_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The Poisson summation formula with a character in the sum.                *)
(* ------------------------------------------------------------------------- *)

let CBDRST_TWISTED_POISSON = prove
 (`!(k:A ring) (w:num->A) m (psi:rst_ad->complex) (f:rst_ad->complex) z0.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f IN adelic_schwartz_bruhat k /\ z0 IN ring_carrier(adele_ring k)
     ==> family_summable (ring_carrier k)
           (\a. f(adele_map k a) *
                psi(ring_mul (adele_ring k) (adele_map k a) z0)) /\
         family_summable (ring_carrier k)
           (\b. measure_integral m
                 (\v. psi(ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v
                          (ring_sub (adele_ring k) (adele_map k b) z0))) *
                      f v)) /\
         family_sum (ring_carrier k)
           (\a. f(adele_map k a) *
                psi(ring_mul (adele_ring k) (adele_map k a) z0)) =
         inv(Cx(measure_value m (adelic_box k w))) *
         family_sum (ring_carrier k)
           (\b. measure_integral m
                 (\v. psi(ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v
                          (ring_sub (adele_ring k) (adele_map k b) z0))) *
                      f v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CBDRST_HAAR_MEASURE_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [adelic_additive_character]) THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> (f:rst_ad->complex)
              (ring_add (adele_ring k) (ring_0(adele_ring k))
                        (adele_map k a)) *
              psi(ring_mul (adele_ring k)
                    (ring_add (adele_ring k) (ring_0(adele_ring k))
                              (adele_map k a)) z0) =
              f(adele_map k a) *
              psi(ring_mul (adele_ring k) (adele_map k a) z0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER; RING_ADD_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k
          ==> measure_integral m
               (\v. (psi:rst_ad->complex)
                    (ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v (adele_map k a))) *
                    (f:rst_ad->complex) v *
                    psi(ring_mul (adele_ring k) v z0)) *
              psi(ring_mul (adele_ring k) (adele_map k a)
                    (ring_0(adele_ring k))) =
              measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v
                        (ring_sub (adele_ring k) (adele_map k a) z0))) *
                    f v)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `adele_map k (a:A) IN ring_carrier(adele_ring k)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC APSB_INTEQ THEN X_GEN_TAC `v:rst_ad` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `v:rst_ad`; `adele_map k (a:A)`; `z0:rst_ad`]
     (RING_RULE
       `!r (v:A) p z.
          ring_neg r (ring_mul r v (ring_sub r p z)) =
          ring_add r (ring_neg r (ring_mul r v p)) (ring_mul r v z)`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:num->A`; `m:(rst_ad)measure_space`;
    `psi:rst_ad->complex`;
    `\v:rst_ad. (f:rst_ad->complex) v * psi(ring_mul (adele_ring k) v z0)`;
    `ring_0(adele_ring (k:A ring))`] CBDRST_POISSON_TRANSLATE_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0] THEN
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_MUL_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
   (CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "pe"))) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_EQ THEN
    USE_THEN "s1" (fun th ->
      EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FAMILY_SUMMABLE_EQ THEN
    USE_THEN "s2" (fun th ->
      EXISTS_TAC(rand(concl th)) THEN REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN
    USE_THEN "pe" (fun th -> EXISTS_TAC(lhand(concl th))) THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FAMILY_SUM_EQ THEN
      ASM_REWRITE_TAC[];
      USE_THEN "pe" SUBST1_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC FAMILY_SUM_EQ THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Summability over a product from bounds of the sums along the second       *)
(* (first) coordinate and of the sum of the bounds (FAMILY_SUMMABLE_PRODUCT  *)
(* of Multivariate/family_sums.ml with the two coordinates exchanged, and    *)
(* both with a factorized bound).                                            *)
(* ------------------------------------------------------------------------- *)

let FAMILY_SUMMABLE_PRODUCT_SND = prove
 (`!(s:A->bool) (t:B->bool) (f:A#B->real^N) gb b.
     (!j u. j IN t /\ FINITE u /\ u SUBSET s
            ==> sum u (\i. norm(f(i,j))) <= gb j) /\
     (!js. FINITE js /\ js SUBSET t ==> sum js gb <= b)
     ==> family_summable (s CROSS t) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`t:B->bool`; `s:A->bool`; `\(j:B,i:A). (f:A#B->real^N)(i,j)`;
    `gb:B->real`; `b:real`] FAMILY_SUMMABLE_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\(i:A,j:B). (j,i)`; `(s:A->bool) CROSS (t:B->bool)`;
    `\(j:B,i:A). (f:A#B->real^N)(i,j)`] FAMILY_SUMMABLE_REINDEX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\(i:A,j:B). (j,i)) (s CROSS t) = t CROSS s`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PAIR_THM; EXISTS_PAIR_THM;
                IN_CROSS; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\(j:B,i:A). (f:A#B->real^N)(i,j)) o (\(i:A,j:B). (j,i)) = f`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]; ALL_TAC] THEN
  MESON_TAC[]);;

let CBDRST_PRODUCT_SUMMABLE_FST = prove
 (`!(s:A->bool) (t:B->bool) (f:A#B->real^N) p c1 c2.
     (!js. FINITE js /\ js SUBSET s ==> sum js p <= c1) /\
     (!i. i IN s ==> &0 <= p i) /\
     (!i u. i IN s /\ FINITE u /\ u SUBSET t
            ==> sum u (\j. norm(f(i,j))) <= p i * c2)
     ==> family_summable (s CROSS t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT THEN
  MAP_EVERY EXISTS_TAC [`\i:A. (p:A->real) i * abs c2`; `c1 * abs c2`] THEN
  REWRITE_TAC[SUM_RMUL] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(p:A->real) i * c2` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS]]);;

let CBDRST_PRODUCT_SUMMABLE_SND = prove
 (`!(s:A->bool) (t:B->bool) (f:A#B->real^N) p c1 c2.
     (!js. FINITE js /\ js SUBSET t ==> sum js p <= c1) /\
     (!j. j IN t ==> &0 <= p j) /\
     (!j u. j IN t /\ FINITE u /\ u SUBSET s
            ==> sum u (\i. norm(f(i,j))) <= p j * c2)
     ==> family_summable (s CROSS t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT_SND THEN
  MAP_EVERY EXISTS_TAC [`\j:B. (p:B->real) j * abs c2`; `c1 * abs c2`] THEN
  REWRITE_TAC[SUM_RMUL] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(p:B->real) j * c2` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS]]);;

(* ------------------------------------------------------------------------- *)
(* The three families over k x k of the proof are summable.                  *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PAIR_SUMMABLE_LEFT = prove
 (`!(k:A ring) (f1:rst_ad->complex) (f2:rst_ad->complex) x0.
     number_field k /\ f1 IN adelic_schwartz_bruhat k /\
     f2 IN adelic_schwartz_bruhat k /\ x0 IN ring_carrier(adele_ring k)
     ==> family_summable (ring_carrier k CROSS ring_carrier k)
          (\(a1,a2). f1(adele_map k a1) *
                     f2(ring_add (adele_ring k)
                          (ring_mul (adele_ring k) (adele_map k a1) x0)
                          (adele_map k a2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[FAMILY_SUMMABLE_BOUNDED]
   (ISPECL [`k:A ring`; `f1:rst_ad->complex`]
     CBDRST_PRINCIPAL_SUMMABLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c1:real`) THEN
  MP_TAC(ISPECL [`k:A ring`; `f2:rst_ad->complex`]
    ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c2:real`) THEN
  MATCH_MP_TAC CBDRST_PRODUCT_SUMMABLE_FST THEN
  MAP_EVERY EXISTS_TAC
   [`\a:A. norm((f1:rst_ad->complex)(adele_map k a))`; `c1:real`;
    `c2:real`] THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `u:A->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]);;

let CBDRST_PAIR_SUMMABLE_MIXED = prove
 (`!(k:A ring) (psi:rst_ad->complex) (f1:rst_ad->complex)
    (g2:rst_ad->complex) x0.
     number_field k /\ adelic_additive_character k psi /\
     f1 IN adelic_schwartz_bruhat k /\ g2 IN adelic_schwartz_bruhat k /\
     x0 IN ring_carrier(adele_ring k)
     ==> family_summable (ring_carrier k CROSS ring_carrier k)
          (\(a1,b2). f1(adele_map k a1) *
                     g2(adele_map k b2) *
                     psi(ring_mul (adele_ring k) (adele_map k b2)
                           (ring_mul (adele_ring k) (adele_map k a1) x0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[FAMILY_SUMMABLE_BOUNDED]
   (ISPECL [`k:A ring`; `g2:rst_ad->complex`]
     CBDRST_PRINCIPAL_SUMMABLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real` (LABEL_TAC "c2")) THEN
  MP_TAC(REWRITE_RULE[FAMILY_SUMMABLE_BOUNDED]
   (ISPECL [`k:A ring`; `f1:rst_ad->complex`]
     CBDRST_PRINCIPAL_SUMMABLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c1:real`) THEN
  MATCH_MP_TAC CBDRST_PRODUCT_SUMMABLE_FST THEN
  MAP_EVERY EXISTS_TAC
   [`\a:A. norm((f1:rst_ad->complex)(adele_map k a))`; `c1:real`;
    `c2:real`] THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN
  MAP_EVERY X_GEN_TAC [`a1:A`; `u:A->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum u (\j:A. norm((g2:rst_ad->complex)(adele_map k j)))` THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `b2:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b2:A) IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A->bool) SUBSET ring_carrier k` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `psi:rst_ad->complex`;
    `ring_mul (adele_ring k) (adele_map k (b2:A))
       (ring_mul (adele_ring k) (adele_map k (a1:A)) x0)`]
   ADELIC_ADDITIVE_CHARACTER_NORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RID]]);;

let CBDRST_PAIR_SUMMABLE_RIGHT = prove
 (`!(k:A ring) (g1:rst_ad->complex) (g2:rst_ad->complex) x0.
     number_field k /\ g1 IN adelic_schwartz_bruhat k /\
     g2 IN adelic_schwartz_bruhat k /\ x0 IN ring_carrier(adele_ring k)
     ==> family_summable (ring_carrier k CROSS ring_carrier k)
          (\(b1,b2). g1(ring_sub (adele_ring k) (adele_map k b1)
                          (ring_mul (adele_ring k) (adele_map k b2) x0)) *
                     g2(adele_map k b2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[FAMILY_SUMMABLE_BOUNDED]
   (ISPECL [`k:A ring`; `g2:rst_ad->complex`]
     CBDRST_PRINCIPAL_SUMMABLE)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c1:real`) THEN
  MP_TAC(ISPECL [`k:A ring`; `g1:rst_ad->complex`]
    ADELIC_SCHWARTZ_BRUHAT_TRANSLATE_SUM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real` (LABEL_TAC "c2")) THEN
  MATCH_MP_TAC CBDRST_PRODUCT_SUMMABLE_SND THEN
  MAP_EVERY EXISTS_TAC
   [`\b:A. norm((g2:rst_ad->complex)(adele_map k b))`; `c1:real`;
    `c2:real`] THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN
  MAP_EVERY X_GEN_TAC [`b2:A`; `u:A->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; SUM_RMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (adele_map k (b2:A)) x0 IN
    ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum u (\i:A. norm((g1:rst_ad->complex)
                     (ring_add (adele_ring k)
                       (ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) (adele_map k (b2:A)) x0))
                       (adele_map k i))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "c2" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG]] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `b1:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r (p:A) z. ring_sub r p z = ring_add r (ring_neg r z) p`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC APSB_ADELE_MAP_CARRIER THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(u:A->bool) SUBSET ring_carrier k` THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sums along the rows and the columns.                                  *)
(* ------------------------------------------------------------------------- *)

let CBDRST_PAIR_ROW_SUM = prove
 (`!(k:A ring) (w:num->A) m (psi:rst_ad->complex) (f1:rst_ad->complex)
    (f2:rst_ad->complex) x0 a1.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f2 IN adelic_schwartz_bruhat k /\ x0 IN ring_carrier(adele_ring k) /\
     a1 IN ring_carrier k
     ==> family_sum (ring_carrier k)
           (\a2. f1(adele_map k a1) *
                 f2(ring_add (adele_ring k)
                      (ring_mul (adele_ring k) (adele_map k a1) x0)
                      (adele_map k a2))) =
         inv(Cx(measure_value m (adelic_box k w))) *
         family_sum (ring_carrier k)
           (\b2. f1(adele_map k a1) *
                 measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k b2))) *
                       f2 v) *
                 psi(ring_mul (adele_ring k) (adele_map k b2)
                       (ring_mul (adele_ring k) (adele_map k a1) x0)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (adele_map k (a1:A)) x0 IN
    ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:num->A`; `m:(rst_ad)measure_space`;
    `psi:rst_ad->complex`; `f2:rst_ad->complex`;
    `ring_mul (adele_ring k) (adele_map k (a1:A)) x0`]
   CBDRST_POISSON_TRANSLATE_FAMILY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `xa:rst_ad = ring_mul (adele_ring k) (adele_map k (a1:A)) x0` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`;
    `\a:A. (f2:rst_ad->complex)
           (ring_add (adele_ring k) xa (adele_map k a))`;
    `(f1:rst_ad->complex)(adele_map k (a1:A))`]
   FAMILY_SUM_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`;
    `\a:A. measure_integral m
            (\v. (psi:rst_ad->complex)
                 (ring_neg (adele_ring k)
                   (ring_mul (adele_ring k) v (adele_map k a))) *
                 (f2:rst_ad->complex) v) *
           psi(ring_mul (adele_ring k) (adele_map k a) xa)`;
    `(f1:rst_ad->complex)(adele_map k (a1:A))`]
   FAMILY_SUM_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

let CBDRST_PAIR_COLUMN_SUM = prove
 (`!(k:A ring) (w:num->A) m (psi:rst_ad->complex) (f1:rst_ad->complex)
    (g2:complex) x0 b2.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f1 IN adelic_schwartz_bruhat k /\ x0 IN ring_carrier(adele_ring k) /\
     b2 IN ring_carrier k
     ==> family_sum (ring_carrier k)
           (\a1. f1(adele_map k a1) * g2 *
                 psi(ring_mul (adele_ring k) (adele_map k b2)
                       (ring_mul (adele_ring k) (adele_map k a1) x0))) =
         inv(Cx(measure_value m (adelic_box k w))) *
         family_sum (ring_carrier k)
           (\b1. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v
                           (ring_sub (adele_ring k) (adele_map k b1)
                             (ring_mul (adele_ring k) (adele_map k b2)
                                x0)))) *
                       f1 v) *
                 g2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `adele_map k (b2:A) IN ring_carrier(adele_ring k) /\
    ring_mul (adele_ring k) (adele_map k (b2:A)) x0 IN
    ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:num->A`; `m:(rst_ad)measure_space`;
    `psi:rst_ad->complex`; `f1:rst_ad->complex`;
    `ring_mul (adele_ring k) (adele_map k (b2:A)) x0`]
   CBDRST_TWISTED_POISSON) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `zb:rst_ad = ring_mul (adele_ring k) (adele_map k (b2:A)) x0` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `family_sum (ring_carrier k)
     (\a:A. (g2:complex) *
            (f1:rst_ad->complex)(adele_map k a) *
            (psi:rst_ad->complex)
            (ring_mul (adele_ring k) (adele_map k a) zb))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC `a1:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) (adele_map k (b2:A))
        (ring_mul (adele_ring k) (adele_map k (a1:A)) x0) =
      ring_mul (adele_ring k) (adele_map k a1) zb`
    SUBST1_TAC THENL
     [EXPAND_TAC "zb" THEN
      MATCH_MP_TAC(RING_RULE
       `!r (p:A) q x.
          ring_mul r p (ring_mul r q x) = ring_mul r q (ring_mul r p x)`)
      THEN ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`;
    `\a:A. (f1:rst_ad->complex)(adele_map k a) *
           (psi:rst_ad->complex)
           (ring_mul (adele_ring k) (adele_map k a) zb)`;
    `g2:complex`] FAMILY_SUM_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`;
    `\b:A. measure_integral m
            (\v. (psi:rst_ad->complex)
                 (ring_neg (adele_ring k)
                   (ring_mul (adele_ring k) v
                     (ring_sub (adele_ring k) (adele_map k b) zb))) *
                 (f1:rst_ad->complex) v)`;
    `g2:complex`] FAMILY_SUM_COMPLEX_RMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The formula for two Schwartz-Bruhat functions without ideles.             *)
(* ------------------------------------------------------------------------- *)

let CBDRST_POISSON_PAIR_CORE = prove
 (`!(k:A ring) (w:num->A) m (psi:rst_ad->complex) (f1:rst_ad->complex)
    (f2:rst_ad->complex) x0.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f1 IN adelic_schwartz_bruhat k /\ f2 IN adelic_schwartz_bruhat k /\
     x0 IN ring_carrier(adele_ring k)
     ==> family_summable (ring_carrier k CROSS ring_carrier k)
          (\(a1,a2). f1(adele_map k a1) *
                     f2(ring_add (adele_ring k)
                          (ring_mul (adele_ring k) (adele_map k a1) x0)
                          (adele_map k a2))) /\
         family_summable (ring_carrier k CROSS ring_carrier k)
          (\(b1,b2).
              measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v
                        (ring_sub (adele_ring k) (adele_map k b1)
                          (ring_mul (adele_ring k) (adele_map k b2) x0)))) *
                    f1 v) *
              measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                          (ring_mul (adele_ring k) v (adele_map k b2))) *
                    f2 v)) /\
         family_sum (ring_carrier k CROSS ring_carrier k)
          (\(a1,a2). f1(adele_map k a1) *
                     f2(ring_add (adele_ring k)
                          (ring_mul (adele_ring k) (adele_map k a1) x0)
                          (adele_map k a2))) =
         inv(Cx(measure_value m (adelic_box k w))) pow 2 *
         family_sum (ring_carrier k CROSS ring_carrier k)
          (\(b1,b2).
              measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v
                        (ring_sub (adele_ring k) (adele_map k b1)
                          (ring_mul (adele_ring k) (adele_map k b2) x0)))) *
                    f1 v) *
              measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                          (ring_mul (adele_ring k) v (adele_map k b2))) *
                    f2 v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w. measure_integral m
          (\v. (psi:rst_ad->complex)
               (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
               (f1:rst_ad->complex) v)) IN adelic_schwartz_bruhat k /\
    (\w. measure_integral m
          (\v. (psi:rst_ad->complex)
               (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
               (f2:rst_ad->complex) v)) IN adelic_schwartz_bruhat k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ADELIC_FOURIER_SCHWARTZ_BRUHAT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f1:rst_ad->complex`; `f2:rst_ad->complex`; `x0:rst_ad`]
   CBDRST_PAIR_SUMMABLE_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\w. measure_integral m
          (\v. (psi:rst_ad->complex)
               (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
               (f1:rst_ad->complex) v)`;
    `\w. measure_integral m
          (\v. (psi:rst_ad->complex)
               (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
               (f2:rst_ad->complex) v)`;
    `x0:rst_ad`] CBDRST_PAIR_SUMMABLE_RIGHT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `psi:rst_ad->complex`; `f1:rst_ad->complex`;
    `\w. measure_integral m
          (\v. (psi:rst_ad->complex)
               (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
               (f2:rst_ad->complex) v)`;
    `x0:rst_ad`] CBDRST_PAIR_SUMMABLE_MIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  ABBREV_TAC
   `pm = \(a1:A,b2:A).
            (f1:rst_ad->complex)(adele_map k a1) *
            measure_integral m
             (\v. (psi:rst_ad->complex)
                  (ring_neg (adele_ring k)
                    (ring_mul (adele_ring k) v (adele_map k b2))) *
                  (f2:rst_ad->complex) v) *
            psi(ring_mul (adele_ring k) (adele_map k b2)
                  (ring_mul (adele_ring k) (adele_map k a1) x0))` THEN
  ABBREV_TAC
   `pq = \(b1:A,b2:A).
            measure_integral m
             (\v. (psi:rst_ad->complex)
                  (ring_neg (adele_ring k)
                    (ring_mul (adele_ring k) v
                      (ring_sub (adele_ring k) (adele_map k b1)
                        (ring_mul (adele_ring k) (adele_map k b2) x0)))) *
                  (f1:rst_ad->complex) v) *
            measure_integral m
             (\v. psi(ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v (adele_map k b2))) *
                  (f2:rst_ad->complex) v)` THEN
  ABBREV_TAC
   `pl = \(a1:A,a2:A).
            (f1:rst_ad->complex)(adele_map k a1) *
            (f2:rst_ad->complex)
            (ring_add (adele_ring k)
              (ring_mul (adele_ring k) (adele_map k a1) x0)
              (adele_map k a2))` THEN
  ABBREV_TAC `iv = inv(Cx(measure_value m (adelic_box (k:A ring) w)))` THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!a1 a2. (pl:A#A->complex)(a1,a2) =
             f1(adele_map k a1) *
             f2(ring_add (adele_ring k)
                  (ring_mul (adele_ring k) (adele_map k a1) x0)
                  (adele_map k a2))) /\
    (!a1 b2. (pm:A#A->complex)(a1,b2) =
             f1(adele_map k a1) *
             measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k b2))) *
                   f2 v) *
             psi(ring_mul (adele_ring k) (adele_map k b2)
                   (ring_mul (adele_ring k) (adele_map k a1) x0))) /\
    (!b1 b2. (pq:A#A->complex)(b1,b2) =
             measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) v
                       (ring_sub (adele_ring k) (adele_map k b1)
                         (ring_mul (adele_ring k) (adele_map k b2) x0)))) *
                   f1 v) *
             measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k b2))) *
                   f2 v))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["pl"; "pm"; "pq"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`; `ring_carrier (k:A ring)`;
    `pl:A#A->complex`] FAMILY_SUM_FST) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`; `ring_carrier (k:A ring)`;
    `pq:A#A->complex`] FAMILY_SUM_SND) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`; `ring_carrier (k:A ring)`;
    `pm:A#A->complex`] FAMILY_SUM_SWAP) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "sw")] THEN
  SUBGOAL_THEN
   `family_sum (ring_carrier k)
      (\i:A. family_sum (ring_carrier k)
               (\j:A. (pl:A#A->complex)(i,j))) =
    iv * family_sum (ring_carrier k)
           (\i:A. family_sum (ring_carrier k)
                    (\j:A. (pm:A#A->complex)(i,j)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `family_sum (ring_carrier k)
        (\i:A. iv * family_sum (ring_carrier k)
                      (\j:A. (pm:A#A->complex)(i,j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC `a1:A` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `w:num->A`; `m:(rst_ad)measure_space`;
        `psi:rst_ad->complex`; `f1:rst_ad->complex`; `f2:rst_ad->complex`;
        `x0:rst_ad`; `a1:A`] CBDRST_PAIR_ROW_SUM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`ring_carrier (k:A ring)`;
        `\i:A. family_sum (ring_carrier k)
                 (\j:A. (pm:A#A->complex)(i,j))`;
        `iv:complex`] FAMILY_SUM_COMPLEX_LMUL) THEN
      ANTS_TAC THENL
       [MP_TAC(ISPECL
         [`ring_carrier (k:A ring)`; `ring_carrier (k:A ring)`;
          `pm:A#A->complex`] FAMILY_SUMS_FST) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(ACCEPT_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE)];
        REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "sw" SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_POW_2; GSYM COMPLEX_MUL_ASSOC] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `family_sum (ring_carrier k)
      (\j:A. iv * family_sum (ring_carrier k)
                    (\i:A. (pq:A#A->complex)(i,j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC `b2:A` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:num->A`; `m:(rst_ad)measure_space`;
      `psi:rst_ad->complex`; `f1:rst_ad->complex`;
      `measure_integral m
        (\v. (psi:rst_ad->complex)
             (ring_neg (adele_ring k)
               (ring_mul (adele_ring k) v (adele_map k (b2:A)))) *
             (f2:rst_ad->complex) v)`;
      `x0:rst_ad`; `b2:A`] CBDRST_PAIR_COLUMN_SUM) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`ring_carrier (k:A ring)`;
      `\j:A. family_sum (ring_carrier k)
               (\i:A. (pq:A#A->complex)(i,j))`;
      `iv:complex`] FAMILY_SUM_COMPLEX_LMUL) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`ring_carrier (k:A ring)`; `ring_carrier (k:A ring)`;
        `pq:A#A->complex`] FAMILY_SUMS_SND) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE)];
      REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of a function composed with an idele.               *)
(* ------------------------------------------------------------------------- *)

let CBDRST_FOURIER_IDELE_SCALE = prove
 (`!(k:A ring) m (psi:rst_ad->complex) (f:rst_ad->complex) u w.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     ring_unit (adele_ring k) u /\ w IN ring_carrier(adele_ring k)
     ==> measure_integral m
          (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
               f(ring_mul (adele_ring k) u v)) =
         Cx(inv(idele_norm k u)) *
         measure_integral m
          (\v. psi(ring_neg (adele_ring k)
                 (ring_mul (adele_ring k) v
                   (ring_mul (adele_ring k) w (ring_inv (adele_ring k) u)))) *
               f v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
    `f:rst_ad->complex`; `u:rst_ad`; `w:rst_ad`]
   ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[HAAR_MODULUS_ADELE_MUL] THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring k) (ring_inv (adele_ring k) (u:rst_ad)) w =
    ring_mul (adele_ring k) w (ring_inv (adele_ring k) u)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER];
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_PAIR = prove
 (`!(k:A ring) (w:num->A) m (psi:rst_ad->complex)
    (f1:rst_ad->complex) (f2:rst_ad->complex) x0 u1 u2.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f1 IN adelic_schwartz_bruhat k /\ f2 IN adelic_schwartz_bruhat k /\
     x0 IN ring_carrier(adele_ring k) /\
     ring_unit (adele_ring k) u1 /\ ring_unit (adele_ring k) u2
     ==> family_summable (ring_carrier k CROSS ring_carrier k)
           (\(a1,a2). f1(ring_mul (adele_ring k) (adele_map k a1) (u1)) *
                      f2(ring_mul (adele_ring k)
                           (ring_add (adele_ring k)
                             (ring_mul (adele_ring k) (adele_map k a1) (x0))
                             (adele_map k a2)) (u2))) /\
         family_summable (ring_carrier k CROSS ring_carrier k)
           (\(b1,b2).
              measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v
                        (ring_mul (adele_ring k)
                          (ring_sub (adele_ring k) (adele_map k b1)
                            (ring_mul (adele_ring k) (adele_map k b2) (x0)))
                          (ring_inv (adele_ring k) (u1))))) * f1 v) *
              measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v
                        (ring_mul (adele_ring k) (adele_map k b2)
                          (ring_inv (adele_ring k) (u2))))) * f2 v)) /\
         family_sum (ring_carrier k CROSS ring_carrier k)
           (\(a1,a2). f1(ring_mul (adele_ring k) (adele_map k a1) (u1)) *
                      f2(ring_mul (adele_ring k)
                           (ring_add (adele_ring k)
                             (ring_mul (adele_ring k) (adele_map k a1) (x0))
                             (adele_map k a2)) (u2))) =
         inv(Cx(measure_value m (adelic_box k w))) pow 2 *
         inv(Cx(idele_norm k u1 * idele_norm k u2)) *
         family_sum (ring_carrier k CROSS ring_carrier k)
           (\(b1,b2).
              measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v
                        (ring_mul (adele_ring k)
                          (ring_sub (adele_ring k) (adele_map k b1)
                            (ring_mul (adele_ring k) (adele_map k b2) (x0)))
                          (ring_inv (adele_ring k) (u1))))) * f1 v) *
              measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                      (ring_mul (adele_ring k) v
                        (ring_mul (adele_ring k) (adele_map k b2)
                          (ring_inv (adele_ring k) (u2))))) * f2 v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `tla = \(a1:A,a2:A).
             (f1:rst_ad->complex)
             (ring_mul (adele_ring k) (adele_map k a1) u1) *
             (f2:rst_ad->complex)
             (ring_mul (adele_ring k)
               (ring_add (adele_ring k)
                 (ring_mul (adele_ring k) (adele_map k a1) x0)
                 (adele_map k a2)) u2)` THEN
  ABBREV_TAC
   `tra = \(b1:A,b2:A).
             measure_integral m
              (\v. (psi:rst_ad->complex)
                   (ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) v
                       (ring_mul (adele_ring k)
                         (ring_sub (adele_ring k) (adele_map k b1)
                           (ring_mul (adele_ring k) (adele_map k b2) x0))
                         (ring_inv (adele_ring k) u1)))) *
                   (f1:rst_ad->complex) v) *
             measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                     (ring_mul (adele_ring k) v
                       (ring_mul (adele_ring k) (adele_map k b2)
                         (ring_inv (adele_ring k) u2)))) *
                   (f2:rst_ad->complex) v)` THEN
  SUBGOAL_THEN
   `(u1:rst_ad) IN ring_carrier(adele_ring k) /\
    (u2:rst_ad) IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. (f1:rst_ad->complex)(ring_mul (adele_ring k) u1 z)) IN
    adelic_schwartz_bruhat k /\
    (\z. (f2:rst_ad->complex)(ring_mul (adele_ring k) u2 z)) IN
    adelic_schwartz_bruhat k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDRST_SCHWARTZ_BRUHAT_MUL_UNIT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(idele_norm k (u1:rst_ad)) = Cx(&0)) /\
    ~(Cx(idele_norm k (u2:rst_ad)) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:num->A`; `m:(rst_ad)measure_space`;
    `psi:rst_ad->complex`;
    `\z. (f1:rst_ad->complex)(ring_mul (adele_ring k) u1 z)`;
    `\z. (f2:rst_ad->complex)(ring_mul (adele_ring k) u2 z)`;
    `x0:rst_ad`] CBDRST_POISSON_PAIR_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  ABBREV_TAC
   `ql = \(a1:A,a2:A).
            (f1:rst_ad->complex)
            (ring_mul (adele_ring k) u1 (adele_map k a1)) *
            (f2:rst_ad->complex)
            (ring_mul (adele_ring k) u2
              (ring_add (adele_ring k)
                (ring_mul (adele_ring k) (adele_map k a1) x0)
                (adele_map k a2)))` THEN
  ABBREV_TAC
   `qr = \(b1:A,b2:A).
            measure_integral m
             (\v. (psi:rst_ad->complex)
                  (ring_neg (adele_ring k)
                    (ring_mul (adele_ring k) v
                      (ring_sub (adele_ring k) (adele_map k b1)
                        (ring_mul (adele_ring k) (adele_map k b2) x0)))) *
                  (f1:rst_ad->complex)(ring_mul (adele_ring k) u1 v)) *
            measure_integral m
             (\v. psi(ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v (adele_map k b2))) *
                  (f2:rst_ad->complex)(ring_mul (adele_ring k) u2 v))` THEN
  ABBREV_TAC `iv = inv(Cx(measure_value m (adelic_box (k:A ring) w)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e3"))) THEN
  SUBGOAL_THEN
   `!p:A#A. p IN ring_carrier k CROSS ring_carrier k
            ==> (ql:A#A->complex) p = tla p`
  (LABEL_TAC "el") THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`a1:A`; `a2:A`] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["ql"; "tla"] THEN REWRITE_TAC[] THEN
    BINOP_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; APSB_ADELE_MAP_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:A#A. p IN ring_carrier k CROSS ring_carrier k
            ==> Cx(idele_norm k u1 * idele_norm k u2) *
                (qr:A#A->complex) p = tra p`
  (LABEL_TAC "er") THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["qr"; "tra"] THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
      `f1:rst_ad->complex`; `u1:rst_ad`;
      `ring_sub (adele_ring k) (adele_map k (b1:A))
         (ring_mul (adele_ring k) (adele_map k (b2:A)) x0)`]
     CBDRST_FOURIER_IDELE_SCALE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL; APSB_ADELE_MAP_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
      `f2:rst_ad->complex`; `u2:rst_ad`; `adele_map k (b2:A)`]
     CBDRST_FOURIER_IDELE_SCALE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[APSB_ADELE_MAP_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[CX_MUL; CX_INV] THEN
    UNDISCH_TAC `~(Cx(idele_norm k (u1:rst_ad)) = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx(idele_norm k (u2:rst_ad)) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FAMILY_SUMMABLE_EQ THEN EXISTS_TAC `ql:A#A->complex` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FAMILY_SUMMABLE_EQ THEN
    EXISTS_TAC
     `\p:A#A. Cx(idele_norm (k:A ring) u1 * idele_norm k u2) *
              (qr:A#A->complex) p` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC FAMILY_SUMMABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `family_sum (ring_carrier k CROSS ring_carrier k)
        (tla:A#A->complex) =
      family_sum (ring_carrier k CROSS ring_carrier k) ql /\
      family_sum (ring_carrier k CROSS ring_carrier k)
        (tra:A#A->complex) =
      Cx(idele_norm k u1 * idele_norm k u2) *
      family_sum (ring_carrier k CROSS ring_carrier k) qr`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FAMILY_SUM_EQ THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC
         `family_sum (ring_carrier k CROSS ring_carrier k)
            (\p:A#A. Cx(idele_norm k u1 * idele_norm k u2) *
                     (qr:A#A->complex) p)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FAMILY_SUM_EQ THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC FAMILY_SUM_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    USE_THEN "e3" SUBST1_TAC THEN REWRITE_TAC[CX_MUL] THEN
    UNDISCH_TAC `~(Cx(idele_norm k (u1:rst_ad)) = Cx(&0))` THEN
    UNDISCH_TAC `~(Cx(idele_norm k (u2:rst_ad)) = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ========================================================================= *)
(* The Fourier transform of the Gaussian majorant of a Gaussian tensor.      *)
(*                                                                           *)
(* The next block of lemmas is a COPY of local lemmas of the proof of        *)
(* MIXED_SHAPE_FOURIER_INVERSION in FLT/adelicinversion.ml (the ones         *)
(* that its local lemma msi_ft_gau_c needs), renamed with the prefix         *)
(* CBDRST_: for every Haar measure of a mixed shape the Fourier transform of *)
(* exp(--(pi * Q)) is a positive constant times exp(--(pi * Q)). The text is *)
(* read with the numeral priorities of that file (real, int, num, complex).  *)
(* Thirteen lemmas of the copy, CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT *)
(* to CBDRST_MIXED_SCHWARTZ_CHAR_MUL, stand above, in the section on the     *)
(* multiplication by a character.                                            *)
(* ========================================================================= *)

prioritize_complex();;
prioritize_num();;
prioritize_int();;
prioritize_real();;

let CBDRST_ADH_L198_BOXCPT = prove
 (`!(rpl:I->bool) (cpl:I->bool) r.
     compact_in (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
      {y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) /\
           (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= r) /\
           (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= r)}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) /\
         (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= r) /\
         (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= r)} =
    cartesian_product ((rpl:I->bool)) (\v. real_interval[--r,r])
      CROSS
    cartesian_product ((cpl:I->bool)) (\w. cball(vec
      0:complex,r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM;
                TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                IN_REAL_INTERVAL; IN_CBALL_0; REAL_ABS_BOUNDS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[mixed_shape_topology; COMPACT_IN_CROSS;
              COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL;
              REAL_COMPACT_INTERVAL; COMPACT_IN_EUCLIDEAN; COMPACT_CBALL]);;

let CBDRST_ADH_L198_MIXSC =
  let SCR = prove
   (`second_countable euclideanreal`,
    MATCH_MP_TAC(ISPEC `drop` SECOND_COUNTABLE_OPEN_MAP_IMAGE) THEN
    EXISTS_TAC `euclidean:(real^1)topology` THEN
    REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN; CONTINUOUS_MAP_DROP;
                TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOMEOMORPHIC_IMP_OPEN_MAP THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN EXISTS_TAC `lift` THEN
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN MESON_TAC[LIFT_DROP]]) in
  prove
   (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
       (cpl:I->bool) ==> second_countable (mixed_shape_topology (rpl:I->bool)
           (cpl:I->bool))`,
    X_GEN_TAC `rpl:I->bool` THEN X_GEN_TAC `cpl:I->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                  FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[mixed_shape_topology] THEN MATCH_MP_TAC
      SECOND_COUNTABLE_PROD_TOPOLOGY THEN
    CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; SCR; SECOND_COUNTABLE_EUCLIDEAN]);;

let CBDRST_ADH_L198_MIXTOP =
  let TRR = prove
   (`topological_ring real_ring euclideanreal`,
    REWRITE_TAC[topological_ring; TOPSPACE_EUCLIDEANREAL;
                REAL_RING_CLAUSES] THEN
    MP_TAC(ISPECL [`euclideanreal`; `\x:real. x`] CONTINUOUS_MAP_REAL_NEG)
      THEN
    REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THEN
    (MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD ORELSE
     MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL) THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]) in
  prove
   (`!(rpl:I->bool) (cpl:I->bool). topological_ring (mixed_shape_ring
       (rpl:I->bool) (cpl:I->bool)) (mixed_shape_topology (rpl:I->bool)
           (cpl:I->bool))`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[mixed_shape_ring;
        mixed_shape_topology] THEN
    MATCH_MP_TAC TOPOLOGICAL_RING_PROD_RING THEN CONJ_TAC THEN
    MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN
    REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING; TRR]);;

let CBDRST_ADH_L198_RMUL = prove
 (`!(r:A ring) top a.
     topological_ring r top /\ ring_unit r a
     ==> group_automorphism (ring_additive_group r) (ring_mul r a) /\
         homeomorphic_map (top,top) (ring_mul r a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r /\ ring_inv r a IN ring_carrier r /\
                ring_mul r (ring_inv r a) a = ring_1 r /\
                ring_mul r a (ring_inv r a) = ring_1 r` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV];
     ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_automorphism; group_isomorphism] THEN
    EXISTS_TAC `ring_mul r (ring_inv r (a:A))` THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism; RING_ADDITIVE_GROUP]
      THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; RING_MUL; RING_MUL_RZERO;
                 RING_MUL_RNEG; RING_ADD_LDISTRIB; RING_MUL_ASSOC;
                   RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace top = ring_carrier (r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
  SUBGOAL_THEN `!b:A. b IN ring_carrier r ==> continuous_map (top,top)
    (ring_mul r b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x.
      (b,x))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID; ETA_AX]
       THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
      ASM_MESON_TAC[topological_ring]];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  EXISTS_TAC `ring_mul r (ring_inv r (a:A))` THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]);;

let CBDRST_ADH_L198_SCALE = prove
 (`!(rpl:I->bool) (cpl:I->bool) m r s.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
     haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) m /\
     &0 < r /\ s IN measure_sets m
     ==> IMAGE (ring_mul (mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                 (RESTRICTION ((rpl:I->bool)) (\v. r),
                  RESTRICTION ((cpl:I->bool)) (\v. Cx r))) s IN
                    measure_sets m /\
         measure_value m (IMAGE (ring_mul (mixed_shape_ring (rpl:I->bool)
             (cpl:I->bool))
                 (RESTRICTION ((rpl:I->bool)) (\v. r),
                  RESTRICTION ((cpl:I->bool)) (\v. Cx r))) s) =
         r pow (CARD((rpl:I->bool)) + 2 *
           CARD((cpl:I->bool))) *
         measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `w:(I->real)#(I->complex) =
    (RESTRICTION ((rpl:I->bool)) (\v. r),
     RESTRICTION ((cpl:I->bool)) (\v. Cx r))` THEN
  SUBGOAL_THEN `ring_unit (mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) w`
      ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    REWRITE_TAC[mixed_shape_ring; RING_UNIT_PROD_RING;
      RING_UNIT_PRODUCT_RING] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
      IN_ELIM_THM] THEN
    SIMP_TAC[RESTRICTION] THEN
    REWRITE_TAC[ring_unit; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV]
      THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [EXISTS_TAC `inv r:real` THEN ASM_SIMP_TAC[REAL_MUL_RINV;
       REAL_LT_IMP_NZ];
      EXISTS_TAC `Cx(inv r)` THEN
      ASM_SIMP_TAC[GSYM CX_MUL; REAL_MUL_RINV; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mixed_shape_ring (rpl:I->bool) (cpl:I->bool)`;
      `mixed_shape_topology (rpl:I->bool) (cpl:I->bool)`;
                 `w:(I->real)#(I->complex)`] CBDRST_ADH_L198_RMUL)
                   THEN
  ASM_REWRITE_TAC[CBDRST_ADH_L198_MIXTOP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_additive_group(mixed_shape_ring (rpl:I->bool)
      (cpl:I->bool))`;
                 `mixed_shape_topology (rpl:I->bool) (cpl:I->bool)`;
                 `m:((I->real)#(I->complex))measure_space`;
                 `ring_mul (mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) w`]
                     HAAR_MODULUS)
                   THEN
  ASM_SIMP_TAC[CBDRST_ADH_L198_MIXSC; HAAR_MODULUS_MIXED_SHAPE_MUL] THEN
  DISCH_THEN(MP_TAC o SPEC
    `s:((I->real)#(I->complex))->bool` o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN REWRITE_TAC[FST; SND]
    THEN
  SUBGOAL_THEN
   `product ((rpl:I->bool))
      (\v. abs(RESTRICTION ((rpl:I->bool)) (\v. r) v)) =
    product ((rpl:I->bool)) (\v. r) /\
    product ((cpl:I->bool))
      (\v. norm(RESTRICTION ((cpl:I->bool)) (\v. Cx r) v) pow 2) =
    product ((cpl:I->bool)) (\v. r pow 2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_NORM_CX; REAL_ABS_REFL; REAL_LT_IMP_LE;
                 REAL_POW2_ABS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_CONST] THEN REWRITE_TAC[REAL_POW_ADD; REAL_POW_POW]);;

let CBDRST_ADH_L198_BOXMEAS = prove
 (`!(rpl:I->bool) (cpl:I->bool) m r.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
     haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) m /\
     &0 < r
     ==> {y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
         /\
              (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= r) /\
              (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= r)}
         IN measure_finite m /\
         measure_value m
          {y | y IN topspace(mixed_shape_topology (rpl:I->bool)
              (cpl:I->bool)) /\
               (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= r) /\
               (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= r)} =
         r pow (CARD((rpl:I->bool)) + 2 *
           CARD((cpl:I->bool))) *
         measure_value m
          {y | y IN topspace(mixed_shape_topology (rpl:I->bool)
              (cpl:I->bool)) /\
               (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &1) /\
               (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &1)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(r:real) = r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `radon_measure (mixed_shape_topology (rpl:I->bool)
      (cpl:I->bool)) m`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. {y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
       /\
             (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= t) /\
             (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= t)}
        IN measure_finite m` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(prove
     (`!top (m:cvf measure_space) s.
         radon_measure top m /\ compact_in top s ==> s IN measure_finite m`,
      SIMP_TAC[radon_measure])) THEN
    EXISTS_TAC `mixed_shape_topology (rpl:I->bool) (cpl:I->bool)` THEN
    ASM_REWRITE_TAC[CBDRST_ADH_L198_BOXCPT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `m:((I->real)#(I->complex))measure_space`;
     `r:real`; `{y | y IN topspace(mixed_shape_topology (rpl:I->bool)
         (cpl:I->bool)) /\
               (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &1) /\
               (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &1)}`]
     CBDRST_ADH_L198_SCALE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_mul (mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      (RESTRICTION ((rpl:I->bool)) (\v. r),
       RESTRICTION ((cpl:I->bool)) (\v. Cx r)) =
    (\y. RESTRICTION ((rpl:I->bool)) (\v. r * FST y v),
         RESTRICTION ((cpl:I->bool)) (\v. Cx r * SND y v))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; mixed_shape_ring; PROD_RING;
                PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
                  PAIR_EQ] THEN
    SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
    EXISTS_PAIR_THM;
              PAIR_EQ; mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY;
              TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                o_THM;
              TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`x:I->real`; `y:I->complex`] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`RESTRICTION ((rpl:I->bool)) (\v. inv(r:real) * x v)`;
      `RESTRICTION ((cpl:I->bool)) (\v. Cx(inv r) * y
        v)`] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RESTRICTION; FUN_EQ_THM; REAL_ABS_MUL; COMPLEX_NORM_MUL;
                 COMPLEX_NORM_CX; REAL_ABS_INV; COMPLEX_MUL_ASSOC; GSYM
                   CX_MUL;
                 REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID;
                 COMPLEX_MUL_LID] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `z:I` THEN COND_CASES_TAC THEN
       ASM_SIMP_TAC[];
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID]];
    STRIP_TAC THEN ASM_REWRITE_TAC[REWRITE_RULE[IN]
      RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; REAL_ABS_MUL; COMPLEX_NORM_MUL;
      COMPLEX_NORM_CX] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let CBDRST_ADH_L198_GEO = prove
 (`!xvf cvf M n j.
     &0 <= xvf /\ &0 <= M /\ (&1 + M) pow n * xvf <= cvf /\ &2 pow j <= &2 *
       (&1 +
       M)
     ==> xvf <= abs cvf * &2 pow n * inv(&2 pow n) pow j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_POW_INV; REAL_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[GSYM REAL_POW_POW; REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN `&0 < ((&2:real) pow j) pow n` ASSUME_TAC THENL
  [SIMP_TAC[REAL_POW_LT; REAL_LT_POW2]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(xvf:real) * (&2 * (&1 + M)) pow
    n` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
   REWRITE_TAC[REAL_POW_MUL] THEN
   SUBGOAL_THEN `(xvf:real) * &2 pow n * (&1 + M) pow n = &2 pow n * ((&1 + M)
     pow n * xvf) /\
                 abs(cvf:real) * &2 pow n = &2 pow n * abs cvf` (CONJUNCTS_THEN
                   SUBST1_TAC) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
   MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [SIMP_TAC[REAL_POW_LE; REAL_POS]; ASM_REAL_ARITH_TAC]]);;

let CBDRST_ADH_L198_MEAS = prove
 (`!(top:A topology) m (q:A->real^N).
     radon_measure top m /\ continuous_map (top,euclidean) q
     ==> measure_measurable m q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_measurable] THEN
  STRIP_TAC THEN X_GEN_TAC `v:real^N->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `euclidean:(real^N)topology` THEN ASM_REWRITE_TAC[GSYM
    OPEN_IN]);;

let CBDRST_ADH_L198_POW2 = prove
 (`!x:real. &0 <= x ==> ?j. x <= &2 pow j /\ &2 pow j <= &2 * (&1 + x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `&1 + (x:real)` REAL_ARCH_POW2) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `j:num` THEN
  DISJ_CASES_TAC(SPEC `j:num` num_CASES) THENL
  [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[real_pow])
    THEN
   ASM_REAL_ARITH_TAC;
   FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[real_pow]) THEN REWRITE_TAC[LT; real_pow] THEN
   ASM_REAL_ARITH_TAC]);;

let CBDRST_ADH_L198_PLACES = prove
 (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
     (cpl:I->bool)
     ==> ~((rpl:I->bool) UNION (cpl:I->bool) = {})`,
  GEN_TAC THEN SIMP_TAC[mixed_shape_admissible]);;

let CBDRST_ADH_L198_SUPF = prove
 (`!(rpl:I->bool) (cpl:I->bool) (y:(I->real)#(I->complex)).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)
     ==> &0 <= sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                   {norm(SND y w) | w IN (cpl:I->bool)}) /\
         (!v. v IN (rpl:I->bool)
              ==> abs(FST y v) <= sup({abs(FST y v) | v IN
                (rpl:I->bool)} UNION
                                      {norm(SND y w) | w IN
                                        (cpl:I->bool)})) /\
         (!w. w IN (cpl:I->bool)
              ==> norm(SND y w) <= sup({abs(FST y v) | v IN
                (rpl:I->bool)} UNION
                                       {norm(SND y w) | w IN
                                         (cpl:I->bool)}))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
    FINITE((cpl:I->bool))`
  STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC[mixed_shape_admissible];
   ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE({abs(FST (y:(I->real)#(I->complex)) v) | v IN
     (rpl:I->bool)} UNION
           {norm(SND y w) | w IN (cpl:I->bool)}) /\
    ~({abs(FST y v) | v IN (rpl:I->bool)} UNION
      {norm(SND y w) | w IN (cpl:I->bool)} = {})`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`] CBDRST_ADH_L198_PLACES) THEN
        ASM_REWRITE_TAC[] THEN
      SET_TAC[]];
   ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_SUP_FINITE] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`] CBDRST_ADH_L198_PLACES) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_UNION] THEN
  MESON_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE]);;

let CBDRST_ADH_L198_MIXINT = prove
 (`!(rpl:I->bool) (cpl:I->bool) m (G:(I->real)#(I->complex)->complex) n cvf.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
     haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) m /\
     continuous_map (mixed_shape_topology (rpl:I->bool)
         (cpl:I->bool),euclidean) G /\
     CARD((rpl:I->bool)) + 2 * CARD((cpl:I->bool)) < n /\
     (!y. y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
          ==> (&1 + sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                        {norm(SND y w) | w IN (cpl:I->bool)}))
              pow n * norm(G y) <= cvf)
     ==> measure_integrable m G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "dec")))))
     THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
    THEN
  MP_TAC(GEN `j:num` (ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `m:((I->real)#(I->complex))measure_space`;
                              `(&2:real) pow j`] CBDRST_ADH_L198_BOXMEAS)) THEN
  ASM_REWRITE_TAC[REAL_LT_POW2] THEN
  ABBREV_TAC `d = CARD((rpl:I->bool)) + 2 *
    CARD((cpl:I->bool))` THEN
  ABBREV_TAC `b = measure_value
    (m:((I->real)#(I->complex))measure_space)
     {y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) /\
          (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &1) /\
          (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &1)}` THEN
  REPEAT DISCH_TAC THEN
(*STEP*)
  SUBGOAL_THEN `!j. &0 <= abs cvf * &2 pow n * inv(&2 pow n) pow j` ASSUME_TAC
    THENL
  [GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
   MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
   REWRITE_TAC[REAL_LE_INV_EQ] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
     REAL_ARITH_TAC;
   ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (&2:real) pow n` ASSUME_TAC THENL
  [MP_TAC(ISPECL [`0`; `n:num`; `&2:real`] REAL_POW_MONO_LT) THEN
   ANTS_TAC THENL [CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
     REWRITE_TAC[real_pow]];
   ALL_TAC] THEN
(*STEP*)
  SUBGOAL_THEN
   `!j. measure_real_integrable m
         (\y:(I->real)#(I->complex).
            (abs cvf * &2 pow n * inv(&2 pow n) pow j) *
            (if (!v. v IN (rpl:I->bool) ==> abs(FST y v)
              <= &2 pow j) /\
                (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2
                  pow j)
             then &1 else &0)) /\
        measure_real_integral m
         (\y. (abs cvf * &2 pow n * inv(&2 pow n) pow j) *
            (if (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &2 pow
              j) /\
                (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2
                  pow j)
             then &1 else &0)) =
        (abs cvf * &2 pow n * b) * (&2 pow d * inv(&2 pow n)) pow j`
  ASSUME_TAC THENL
  [GEN_TAC THEN
   MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
     `\y:(I->real)#(I->complex).
        (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &2 pow
          j) /\
        (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2 pow j)`;
     `abs(cvf:real) * &2 pow n * inv(&2 pow n) pow j`]
       MEASURE_REAL_INTEGRAL_CMUL_INDICATOR) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
   SUBGOAL_THEN `((&2:real) pow j) pow d = (&2 pow d) pow j` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
   REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC;
   ALL_TAC] THEN
(*STEP*)
  SUBGOAL_THEN
   `!y:(I->real)#(I->complex).
      real_summable (from 0)
       (\j. (abs cvf * &2 pow n * inv(&2 pow n) pow j) *
            (if (!v. v IN (rpl:I->bool) ==> abs(FST y v)
              <= &2 pow j) /\
                (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2
                  pow j)
             then &1 else &0))`
  ASSUME_TAC THENL
  [GEN_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
   EXISTS_TAC `\j. abs(cvf:real) * &2 pow n * inv(&2 pow n) pow j` THEN
     CONJ_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
    MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
    REWRITE_TAC[REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `0` THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO; REAL_ABS_0] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= (x:real) ==> abs x <= x`]];
   ALL_TAC] THEN
(*STEP*)
  MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
    `\j:num (y:(I->real)#(I->complex)).
        (abs cvf * &2 pow n * inv(&2 pow n) pow j) *
        (if (!v. v IN (rpl:I->bool) ==> abs(FST y v) <= &2
          pow j) /\
            (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2 pow j)
         then &1 else &0)`] MEASURE_REAL_INTEGRAL_SERIES_POS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
  [CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
    SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ; REAL_LT_POW2; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_POW_MONO_LT THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
   DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
(*STEP*)
  SUBGOAL_THEN `measure_measurable m
    (G:(I->real)#(I->complex)->complex)`
  ASSUME_TAC THENL
  [MATCH_MP_TAC CBDRST_ADH_L198_MEAS THEN EXISTS_TAC `mixed_shape_topology
      (rpl:I->bool) (cpl:I->bool)` THEN
   ASM_REWRITE_TAC[];
   ALL_TAC] THEN
(*STEP*)
  SUBGOAL_THEN
   `!y. y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
        ==> norm((G:(I->real)#(I->complex)->complex) y) <=
            real_infsum (from 0)
             (\j. (abs cvf * &2 pow n * inv(&2 pow n) pow j) *
                  (if (!v. v IN (rpl:I->bool) ==> abs(FST y v) <=
                    &2 pow j) /\
                      (!w. w IN (cpl:I->bool) ==> norm(SND y w)
                        <= &2 pow j)
                   then &1 else &0))`
  ASSUME_TAC THENL
  [X_GEN_TAC `y:(I->real)#(I->complex)` THEN DISCH_TAC THEN
   USE_THEN "dec" (MP_TAC o SPEC `y:(I->real)#(I->complex)`)
     THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`]
     CBDRST_ADH_L198_SUPF) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   ABBREV_TAC `M = sup({abs(FST (y:(I->real)#(I->complex))
     v) |
                        v IN (rpl:I->bool)} UNION
                       {norm(SND y w) | w IN (cpl:I->bool)})` THEN
   STRIP_TAC THEN DISCH_TAC THEN
   MP_TAC(SPEC `M:real` CBDRST_ADH_L198_POW2) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
   MATCH_MP_TAC REAL_LE_TRANS THEN
   EXISTS_TAC `(abs cvf * &2 pow n * inv(&2 pow n) pow j) *
               (if (!v. v IN (rpl:I->bool) ==>
                        abs(FST (y:(I->real)#(I->complex))
                          v) <= &2 pow j) /\
                   (!w. w IN (cpl:I->bool) ==> norm(SND y w) <=
                     &2 pow j)
                then &1 else &0)` THEN
   CONJ_TAC THENL
   [SUBGOAL_THEN `(!v. v IN (rpl:I->bool) ==>
                       abs(FST (y:(I->real)#(I->complex)) v)
                         <= &2 pow j) /\
                  (!w. w IN (cpl:I->bool) ==> norm(SND y w) <=
                    &2 pow j)`
    (fun th -> REWRITE_TAC[th; REAL_MUL_RID]) THENL
    [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
    MATCH_MP_TAC CBDRST_ADH_L198_GEO THEN EXISTS_TAC `M:real` THEN
      ASM_REWRITE_TAC[NORM_POS_LE];
    MP_TAC(ISPECL [`\j. (abs cvf * &2 pow n * inv(&2 pow n) pow j) *
               (if (!v. v IN (rpl:I->bool) ==>
                        abs(FST (y:(I->real)#(I->complex))
                          v) <= &2 pow j) /\
                   (!w. w IN (cpl:I->bool) ==> norm(SND y w) <=
                     &2 pow j)
                then &1 else &0)`; `j:num`] REAL_TERM_LE_INFSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC];
   ALL_TAC] THEN
(*STEP*)
  SUBGOAL_THEN `measure_real_integrable m
                 (\y.
                   norm((G:(I->real)#(I->complex)->complex)
                     y))`
  ASSUME_TAC THENL
  [MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
     `\y. norm((G:(I->real)#(I->complex)->complex) y)`;
     `\y:(I->real)#(I->complex). real_infsum (from 0)
       (\j. (abs cvf * &2 pow n * inv(&2 pow n) pow j) *
            (if (!v. v IN (rpl:I->bool) ==> abs(FST y v)
              <= &2 pow j) /\
                (!w. w IN (cpl:I->bool) ==> norm(SND y w) <= &2
                  pow j)
             then &1 else &0))`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
   ASM_SIMP_TAC[NORM_POS_LE] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `lift o (\y.
     norm((G:(I->real)#(I->complex)->complex) y)) =
                  (lift o (norm:complex->real)) o G` SUBST1_TAC THENL
    [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
    SIMP_TAC[]];
   ALL_TAC] THEN
(*STEP*)
  REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:((I->real)#(I->complex))measure_space`;
                 `G:(I->real)#(I->complex)->complex`; `i:num`]
         MEASURE_REAL_INTEGRABLE_COMPONENT_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `lift o (\x.
    (G:(I->real)#(I->complex)->complex) x$i) =
                (\v:complex. lift(v$i)) o G` SUBST1_TAC THENL
  [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN ASM_REWRITE_TAC[]
    THEN
  GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
    REWRITE_TAC[LINEAR_LIFT_COMPONENT]);;

let CBDRST_AP_LINE_BOUND = prove
 (`!(f:real^1->real^2) f' b.
     (!t. (f has_vector_derivative f' t) (at t)) /\ (!t. norm(f' t) <= b)
     ==> !s t. norm(f t - f s) <= b * norm(t - s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^1->real^2`; `\t h. drop h % (f':real^1->real^2) t`;
                 `(:real^1)`; `b:real`] DIFFERENTIABLE_BOUND) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM has_vector_derivative];
      X_GEN_TAC `t:real^1` THEN
      MP_TAC(ISPEC `\h:real^1. drop h % (f':real^1->real^2) t` ONORM) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN BETA_TAC THEN
        REWRITE_TAC[NORM_MUL; NORM_REAL; GSYM drop] THEN
        GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]];
    DISCH_THEN(fun th -> REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC th)]);;

let CBDRST_AP_MIXED_LINE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (d:((I->real)#(I->complex))list->
                  (I->real)#(I->complex)->complex) e x b.
     (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\
              x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
              ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION ((cpl:I->bool))
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
     x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
     (!z. z IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==>
         norm(d [e] z) <= b)
     ==> !t. norm(d [] (RESTRICTION ((rpl:I->bool))
                          (\v. FST x v + t * FST e v),
                        RESTRICTION ((cpl:I->bool))
                          (\v. SND x v + Cx t * SND e v)) - d [] x)
             <= b * abs t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `P = \t. (RESTRICTION ((rpl:I->bool))
               (\v. FST (x:(I->real)#(I->complex)) v +
                    t * FST (e:(I->real)#(I->complex)) v),
             RESTRICTION ((cpl:I->bool))
               (\v. SND x v + Cx t * SND e v))` THEN
  SUBGOAL_THEN `!t. (P:real->(I->real)#(I->complex)) t IN
                    ring_carrier(mixed_shape_ring (rpl:I->bool)
                        (cpl:I->bool))` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:real->(I->real)#(I->complex)) (&0) = x`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_RID; ETA_AX] THEN
    UNDISCH_TAC `(x:(I->real)#(I->complex)) IN
                 ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`
                     THEN
    SPEC_TAC(`x:(I->real)#(I->complex)`,
             `x:(I->real)#(I->complex)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV] THEN
    SIMP_TAC[RESTRICTION_FIXPOINT; IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t0. ((\t. (d:((I->real)#(I->complex))list->
                 (I->real)#(I->complex)->complex) []
                   ((P:real->(I->real)#(I->complex))
                      (drop t))) has_vector_derivative
          d [e] (P(drop t0))) (at t0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t0:real^1` THEN
    MP_TAC(ISPECL
     [`\t:real^1. t - t0`;
      `\s:real^1. (d:((I->real)#(I->complex))list->
                 (I->real)#(I->complex)->complex) []
                   ((P:real->(I->real)#(I->complex))
                         (drop t0 + drop s)):complex`;
      `vec 1:real^1`;
      `(d:((I->real)#(I->complex))list->
                 (I->real)#(I->complex)->complex) [e]
      ((P:real->(I->real)#(I->complex)) (drop t0)):complex`;
      `t0:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF; DROP_SUB; VECTOR_SUB_REFL; DROP_VEC; VECTOR_MUL_LID;
                REAL_SUB_ADD2] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. t`; `vec 1:real^1`; `\t:real^1. t0:real^1`;
                     `vec 0:real^1`; `at(t0:real^1)`]
             HAS_VECTOR_DERIVATIVE_SUB) THEN
      BETA_TAC THEN
      REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
                  VECTOR_SUB_RZERO];
      FIRST_ASSUM(MP_TAC o SPECL
       [`[]:((I->real)#(I->complex))list`;
        `e:(I->real)#(I->complex)`;
        `(P:real->(I->real)#(I->complex))(drop t0)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC
        THEN
      ABS_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[FST; SND; PAIR_EQ; RESTRICTION_EXTENSION] THEN
      SIMP_TAC[RESTRICTION; CX_ADD] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
      (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING)];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN
  MP_TAC(ISPECL
   [`\t:real^1. (d:((I->real)#(I->complex))list->
                 (I->real)#(I->complex)->complex) []
                   ((P:real->(I->real)#(I->complex))
                       (drop t)):complex`;
    `\t:real^1. (d:((I->real)#(I->complex))list->
                 (I->real)#(I->complex)->complex) [e]
                   ((P:real->(I->real)#(I->complex))
                        (drop t)):complex`; `b:real`] CBDRST_AP_LINE_BOUND)
                          THEN
  BETA_TAC THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`vec 0:real^1`; `lift t`]) THEN
  ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC; VECTOR_SUB_RZERO; NORM_LIFT] THEN
  EXPAND_TAC "P" THEN REWRITE_TAC[]);;

let CBDRST_AP_MIXED_STEP = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)) B w0
       w1 v.
     (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\
              x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
              ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION ((cpl:I->bool))
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     (!l v x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\
              (v IN (rpl:I->bool) \/ v IN (cpl:I->bool))
              ==> norm(d l x) <= B l v) /\
     w0 IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\ w1 IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
     (v IN (rpl:I->bool) \/ v IN (cpl:I->bool)) /\
     (!u. ~(u = v) ==> FST w1 u = FST w0 u /\ SND w1 u = SND w0 u)
     ==> norm(d [] w1 - d [] w0) <=
         B [(RESTRICTION ((rpl:I->bool)) (\u. if u = v then &1 else
           &0),
            RESTRICTION ((cpl:I->bool)) (\u. Cx(&0)))] v * abs(FST
              w1 v - FST w0 v) +
         B [(RESTRICTION ((rpl:I->bool)) (\u. &0),
            RESTRICTION ((cpl:I->bool)) (\u. if u = v then Cx(&1)
              else Cx(&0)))] v * abs(Re(SND w1 v - SND w0 v)) +
         B [(RESTRICTION ((rpl:I->bool)) (\u. &0),
            RESTRICTION ((cpl:I->bool)) (\u. if u = v then ii else
              Cx(&0)))] v * abs(Im(SND w1 v - SND w0 v))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `evf1:(I->real)#(I->complex) = (RESTRICTION
    ((rpl:I->bool)) (\u. if u = v then &1 else &0),
            RESTRICTION ((cpl:I->bool)) (\u. Cx(&0)))` THEN
  ABBREV_TAC `evf2:(I->real)#(I->complex) = (RESTRICTION
    ((rpl:I->bool)) (\u. &0),
            RESTRICTION ((cpl:I->bool)) (\u. if u = v then Cx(&1)
              else Cx(&0)))` THEN
  ABBREV_TAC `e3:(I->real)#(I->complex) = (RESTRICTION
    ((rpl:I->bool)) (\u. &0),
            RESTRICTION ((cpl:I->bool)) (\u. if u = v then ii else
              Cx(&0)))` THEN
  ABBREV_TAC `u1:(I->real)#(I->complex) = (RESTRICTION
    ((rpl:I->bool)) (\u. FST
      (w0:(I->real)#(I->complex)) u + (FST
        (w1:(I->real)#(I->complex)) v - FST
          (w0:(I->real)#(I->complex)) v) * FST
            (evf1:(I->real)#(I->complex)) u),
  RESTRICTION ((cpl:I->bool)) (\u. SND
    (w0:(I->real)#(I->complex)) u + Cx(FST
      (w1:(I->real)#(I->complex)) v - FST
        (w0:(I->real)#(I->complex)) v) * SND
          (evf1:(I->real)#(I->complex)) u))` THEN
  ABBREV_TAC `u2:(I->real)#(I->complex) = (RESTRICTION
    ((rpl:I->bool)) (\u. FST
      (u1:(I->real)#(I->complex)) u + (Re(SND
        (w1:(I->real)#(I->complex)) v - SND
          (w0:(I->real)#(I->complex)) v)) * FST
            (evf2:(I->real)#(I->complex)) u),
  RESTRICTION ((cpl:I->bool)) (\u. SND
    (u1:(I->real)#(I->complex)) u + Cx(Re(SND
      (w1:(I->real)#(I->complex)) v - SND
        (w0:(I->real)#(I->complex)) v)) * SND
          (evf2:(I->real)#(I->complex)) u))` THEN
  ABBREV_TAC `u3:(I->real)#(I->complex) = (RESTRICTION
    ((rpl:I->bool)) (\u. FST
      (u2:(I->real)#(I->complex)) u + (Im(SND
        (w1:(I->real)#(I->complex)) v - SND
          (w0:(I->real)#(I->complex)) v)) * FST
            (e3:(I->real)#(I->complex)) u),
  RESTRICTION ((cpl:I->bool)) (\u. SND
    (u2:(I->real)#(I->complex)) u + Cx(Im(SND
      (w1:(I->real)#(I->complex)) v - SND
        (w0:(I->real)#(I->complex)) v)) * SND
          (e3:(I->real)#(I->complex)) u))` THEN
  SUBGOAL_THEN `(evf1:(I->real)#(I->complex)) IN
    ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
      (evf2:(I->real)#(I->complex)) IN
        ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
                (e3:(I->real)#(I->complex)) IN
                  ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                      /\
                    (u1:(I->real)#(I->complex)) IN
                      ring_carrier(mixed_shape_ring (rpl:I->bool)
                          (cpl:I->bool)) /\
                (u2:(I->real)#(I->complex)) IN
                  ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                      /\
                    (u3:(I->real)#(I->complex)) IN
                      ring_carrier(mixed_shape_ring (rpl:I->bool)
                          (cpl:I->bool))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["evf1";"evf2";"e3";"u1";"u2";"u3"] THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u3:(I->real)#(I->complex)) = w1`
    SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(w1:(I->real)#(I->complex)) IN
     ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))` THEN
    UNDISCH_TAC `!u. ~(u = v) ==> FST
      (w1:(I->real)#(I->complex)) u = FST
        (w0:(I->real)#(I->complex)) u /\
                                  SND w1 u = SND w0 u` THEN
    MAP_EVERY EXPAND_TAC ["u3";"u2";"u1";"evf1";"evf2";"e3"] THEN
    SPEC_TAC(`w1:(I->real)#(I->complex)`,`w1:(I->real)#(I->complex)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND; PAIR_EQ] THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`y1:I->real`; `y2:I->complex`] THEN
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN SIMP_TAC[RESTRICTION] THEN
    X_GEN_TAC `u:I` THEN DISCH_TAC THEN
    ASM_CASES_TAC `u:I = v` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_CX;
                IM_MUL_CX; RE_II; IM_II; RE_SUB; IM_SUB] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
        `evf1:(I->real)#(I->complex)`;
          `w0:(I->real)#(I->complex)`;
                 `(B:((I->real)#(I->complex))list->I->
                   real) [evf1] v`] CBDRST_AP_MIXED_LINE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `FST
    (w1:(I->real)#(I->complex)) v - FST
      (w0:(I->real)#(I->complex)) v`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
        `evf2:(I->real)#(I->complex)`;
          `u1:(I->real)#(I->complex)`;
                 `(B:((I->real)#(I->complex))list->I->
                   real) [evf2] v`] CBDRST_AP_MIXED_LINE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Re(SND
    (w1:(I->real)#(I->complex)) v - SND
      (w0:(I->real)#(I->complex)) v)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
        `e3:(I->real)#(I->complex)`;
          `u2:(I->real)#(I->complex)`;
                 `(B:((I->real)#(I->complex))list->I->
                   real) [e3] v`] CBDRST_AP_MIXED_LINE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Im(SND
    (w1:(I->real)#(I->complex)) v - SND
      (w0:(I->real)#(I->complex)) v)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SMT_TAC[NORM_ARITH
   `!a b c x:real^2 w y z.
      norm(a - x) <= w /\ norm(b - a) <= y /\ norm(c - b) <= z
      ==> norm(c - x) <= w + y + z`]);;

let CBDRST_AP_MIXED_COORD_INDUCT = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))
       (B:(((I->real)#(I->complex))list->I->real))
    (x1:I->real) (x2:I->complex) y1 y2.
     (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\
              x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
              ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION ((cpl:I->bool))
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     (!l v x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\
              (v IN (rpl:I->bool) \/ v IN (cpl:I->bool))
              ==> norm(d l x) <= B l v) /\
     x1 IN EXTENSIONAL((rpl:I->bool)) /\ x2 IN
       EXTENSIONAL((cpl:I->bool)) /\
     y1 IN EXTENSIONAL((rpl:I->bool)) /\ y2 IN
       EXTENSIONAL((cpl:I->bool))
     ==> !s. FINITE s
             ==> s SUBSET ((rpl:I->bool) UNION
               (cpl:I->bool))
             ==> norm(d [] (RESTRICTION ((rpl:I->bool)) (\u. if u IN
               s then y1 u else x1 u),
         RESTRICTION ((cpl:I->bool)) (\u. if u IN s then y2 u else
           x2 u)) - d [] (x1,x2)) <=
                 sum s (\v. B [(RESTRICTION ((rpl:I->bool)) (\u. if u
                   = v then &1 else &0),
               RESTRICTION ((cpl:I->bool)) (\u. Cx(&0)))] v *
                 abs(y1 v - x1 v) +
             B [(RESTRICTION ((rpl:I->bool)) (\u. &0),
               RESTRICTION ((cpl:I->bool)) (\u. if u = v then
                 Cx(&1) else Cx(&0)))] v * abs(Re(y2 v - x2 v)) +
             B [(RESTRICTION ((rpl:I->bool)) (\u. &0),
               RESTRICTION ((cpl:I->bool)) (\u. if u = v then ii
                 else Cx(&0)))] v * abs(Im(y2 v - x2 v)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; SUM_CLAUSES; ETA_AX] THEN
    ASM_SIMP_TAC[MESON[RESTRICTION_FIXPOINT]
     `!s (f:B->cvf). f IN EXTENSIONAL s ==> RESTRICTION s f = f`] THEN
    REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:I`; `s:I->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[SUM_CLAUSES] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
        `(B:(((I->real)#(I->complex))list->I->real))`;
    `(RESTRICTION ((rpl:I->bool)) (\u. if u IN
      (s:I->bool) then (y1:I->real) u else x1 u),
         RESTRICTION ((cpl:I->bool)) (\u. if u IN
           (s:I->bool) then (y2:I->complex) u else x2 u))`;
    `(RESTRICTION ((rpl:I->bool)) (\u. if u IN (v INSERT
      (s:I->bool)) then (y1:I->real) u else x1 u),
         RESTRICTION ((cpl:I->bool)) (\u. if u IN (v INSERT
           (s:I->bool)) then (y2:I->complex) u else x2 u))`;
             `v:I`] CBDRST_AP_MIXED_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
       REAL_RING_CLAUSES;
                 COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                   IN_ELIM_THM;
                 IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
        REAL_RING_CLAUSES;
                 COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                   IN_ELIM_THM;
                 IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ASM_REWRITE_TAC[GSYM IN_UNION];
      X_GEN_TAC `u:I` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT]];
    ALL_TAC] THEN
  REWRITE_TAC[FST; SND; RESTRICTION; IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_EXTENSIONAL]) THEN
  SUBGOAL_THEN `(if v IN (rpl:I->bool) then (y1:I->real) v
    else ARB) -
                (if v IN (rpl:I->bool) then x1 v else ARB) = y1 v -
                  x1 v /\
                (if v IN (cpl:I->bool) then
                  (y2:I->complex) v else ARB) -
                (if v IN (cpl:I->bool) then x2 v else ARB) = y2 v
                  - x2 v`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SMT_TAC[NORM_ARITH
   `!a b c:real^2 p q. norm(c - b) <= p /\ norm(b - a) <= q
                       ==> norm(c - a) <= p + q`]);;

let CBDRST_AP_MIXED_COORD = prove
 (`!(rpl:I->bool) (cpl:I->bool) gvf.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
         mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf
     ==> ?b1 b2 b3.
           !x y. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
               (cpl:I->bool)) /\ y IN
             ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
                 ==> norm(gvf y - gvf x) <=
                     sum ((rpl:I->bool) UNION (cpl:I->bool))
                      (\v. b1 v * abs(FST y v - FST x v) +
                           b2 v * abs(Re(SND y v - SND x v)) +
                           b3 v * abs(Im(SND y v - SND x v)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`
        STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
    FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; mixed_shape_admissible;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l v. ?b. !x. x IN ring_carrier(mixed_shape_ring
      (rpl:I->bool) (cpl:I->bool)) /\
                    (v IN (rpl:I->bool) \/ v IN
                      (cpl:I->bool))
                    ==>
                      norm((d:(((I->real)#(I->complex))list->
                        (I->real)#(I->complex)->complex)) l x)
                          <= b`
  MP_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
     `v:I`] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`l:((I->real)#(I->complex))list`; `0`; `v:I`])
        THEN
    REWRITE_TAC[real_pow; REAL_MUL_LID] THEN MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC
      `(B:(((I->real)#(I->complex))list->I->real))`)]
        THEN
  MAP_EVERY EXISTS_TAC
   [`\v:I.
     (B:(((I->real)#(I->complex))list->I->real))
       [(RESTRICTION ((rpl:I->bool)) (\u. if u = v then &1 else &0),
                 RESTRICTION ((cpl:I->bool)) (\u. Cx(&0)))] v`;
    `\v:I.
      (B:(((I->real)#(I->complex))list->I->real))
        [(RESTRICTION ((rpl:I->bool)) (\u. &0),
                 RESTRICTION ((cpl:I->bool)) (\u. if u = v then
                   Cx(&1) else Cx(&0)))] v`;
    `\v:I.
      (B:(((I->real)#(I->complex))list->I->real))
        [(RESTRICTION ((rpl:I->bool)) (\u. &0),
                 RESTRICTION ((cpl:I->bool)) (\u. if u = v then ii
                   else Cx(&0)))] v`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`x1:I->real`; `x2:I->complex`;
                       `y1:I->real`; `y2:I->complex`] THEN
  REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
              COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product; IN_ELIM_THM;
              IN_UNIV] THEN
  DISCH_THEN(MAP_EVERY (ASSUME_TAC o ONCE_REWRITE_RULE[GSYM IN]) o
             CONJUNCTS) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(d:(((I->real)#(I->complex))list->(I->real)#(I->complex)->complex))`;
        `(B:(((I->real)#(I->complex))list->I->real))`;
                 `x1:I->real`; `x2:I->complex`;
                 `y1:I->real`; `y2:I->complex`]
         CBDRST_AP_MIXED_COORD_INDUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(rpl:I->bool) UNION (cpl:I->bool)`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; SUBSET_REFL] THEN
  (SUBGOAL_THEN
    `(RESTRICTION ((rpl:I->bool))
       (\u. if u IN (rpl:I->bool) UNION (cpl:I->bool)
            then (y1:I->real) u else x1 u),
      RESTRICTION ((cpl:I->bool))
       (\u. if u IN (rpl:I->bool) UNION (cpl:I->bool)
            then (y2:I->complex) u else x2 u)) = (y1,y2)`
    (fun th -> REWRITE_TAC[th]) THEN
   REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN
   MATCH_MP_TAC(SMT[RESTRICTION_UNIQUE; IN]
    `!(s:B->bool) (f:B->cvf) gvf.
       gvf IN EXTENSIONAL s /\ (!x. x IN s ==> f x = gvf x)
       ==> RESTRICTION s f = gvf`) THEN
   ASM_SIMP_TAC[IN_UNION]));;

let CBDRST_AP_PROJ_CONT = prove
 (`!(s:kvf->bool) (top:A topology) v.
     ARB IN topspace top
     ==> continuous_map (product_topology s (\v. top),top) (\z. z v)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(v:kvf) IN s` THENL
   [MP_TAC(ISPECL [`(\v:kvf. top:A topology)`; `s:kvf->bool`; `v:kvf`]
      CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN EXISTS_TAC `(\z:kvf->A. ARB:A)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; cartesian_product; IN_ELIM_THM;
                REWRITE_RULE[IN] IN_EXTENSIONAL] THEN
    ASM_MESON_TAC[IN]]);;

let CBDRST_AP_MIXED_CONTINUOUS = prove
 (`!(rpl:I->bool) (cpl:I->bool) (gvf:(I->real)#(I->complex)->complex).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
         mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf
     ==> continuous_map (mixed_shape_topology (rpl:I->bool)
         (cpl:I->bool),euclidean) gvf`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CBDRST_AP_MIXED_COORD) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:I->real`
   (X_CHOOSE_THEN `b2:I->real`
    (X_CHOOSE_THEN `b3:I->real` ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `FINITE((rpl:I->bool) UNION (cpl:I->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; mixed_shape_admissible; FINITE_UNION;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:I. continuous_map (mixed_shape_topology (rpl:I->bool)
       (cpl:I->bool),euclideanreal)
       (\y:(I->real)#(I->complex). FST y v)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(\y:(I->real)#(I->complex). FST y v) =
                  (\z. z v) o FST` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `product_topology ((rpl:I->bool)) (\v. euclideanreal)`
       THEN
    REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_FST] THEN
    MATCH_MP_TAC CBDRST_AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEANREAL;
      IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:I. continuous_map (mixed_shape_topology (rpl:I->bool)
       (cpl:I->bool),euclidean)
       (\y:(I->real)#(I->complex). SND y v)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(\y:(I->real)#(I->complex). SND y v) =
                  (\z. z v) o SND` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `product_topology ((cpl:I->bool))
        (\v. (euclidean:(complex)topology))` THEN
    REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_SND] THEN
    MATCH_MP_TAC CBDRST_AP_PROJ_CONT THEN REWRITE_TAC[TOPSPACE_EUCLIDEAN;
      IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:I x:(I->real)#(I->complex).
      continuous_map (mixed_shape_topology (rpl:I->bool)
          (cpl:I->bool),euclideanreal)
        (\y. (SND y v - SND x v)$1) /\
      continuous_map (mixed_shape_topology (rpl:I->bool)
          (cpl:I->bool),euclideanreal)
        (\y. (SND y v - SND x v)$2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `continuous_map (mixed_shape_topology (rpl:I->bool)
        (cpl:I->bool),euclidean)
       (\y:(I->real)#(I->complex).
          SND y v - SND (x:(I->real)#(I->complex)) v)`
    MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_SUB THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2; FORALL_2] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(I->real)#(I->complex).
      continuous_map (mixed_shape_topology (rpl:I->bool)
          (cpl:I->bool),euclideanreal)
       (\y. sum ((rpl:I->bool) UNION (cpl:I->bool))
             (\v. b1 v * abs(FST y v - FST x v) +
                  b2 v * abs(Re(SND y v - SND x v)) +
                  b3 v * abs(Im(SND y v - SND x v))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN REWRITE_TAC[RE_DEF; IM_DEF] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC; CONTINUOUS_MAP_TO_METRIC] THEN
  REWRITE_TAC[MBALL_EUCLIDEAN; IN_BALL; TOPSPACE_MIXED_SHAPE]
    THEN
  X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
  X_GEN_TAC `r:real` THEN DISCH_TAC THEN
  EXISTS_TAC
   `{y | y IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
         sum ((rpl:I->bool) UNION (cpl:I->bool))
             (\v. b1 v * abs(FST y v - FST x v) +
                  b2 v * abs(Re(SND y v - SND
                    (x:(I->real)#(I->complex)) v)) +
                  b3 v * abs(Im(SND y v - SND x v))) < r}` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:(I->real)#(I->complex)`)
     THEN
    REWRITE_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LT;
                TOPSPACE_MIXED_SHAPE] THEN
    SMT_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_REFL; COMPLEX_SUB_REFL; RE_CX;
      IM_CX;
                    REAL_ABS_NUM; REAL_MUL_RZERO; REAL_ADD_LID; SUM_0];
    REWRITE_TAC[IN_ELIM_THM; dist] THEN
    X_GEN_TAC `y:(I->real)#(I->complex)` THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN POP_ASSUM MP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> b < r ==> a < r`) THEN
    ASM_SIMP_TAC[]]);;

let CBDRST_AP_MIXED_DECAY = prove
 (`!(rpl:I->bool) (cpl:I->bool) gvf n.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
         mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf
     ==> ?cvf. &0 <= cvf /\
             !x R. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
                 (cpl:I->bool)) /\ &0 <= R /\
                   ((?v. v IN (rpl:I->bool) /\ R <= abs(FST x v)) \/
                    (?v. v IN (cpl:I->bool) /\
                         R <= norm(SND x v)))
                   ==> R pow n * norm(gvf x) <= cvf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
   `d:((I->real)#(I->complex))list->
      (I->real)#(I->complex)->complex` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`[]:((I->real)#(I->complex))list`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:I->real`) THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; mixed_shape_admissible;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `sum ((rpl:I->bool) UNION
                   (cpl:I->bool)) (\v. abs((b:I->real)
                     v))` THEN
  ASM_SIMP_TAC[SUM_POS_LE; REAL_ABS_POS; FINITE_UNION] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((b:I->real) v)` THEN
  (CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`{v:I}`;
      `(rpl:I->bool) UNION (cpl:I->bool)`;
      `\v. abs((b:I->real) v)`] SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[FINITE_UNION; SUM_SING; REAL_ABS_POS; SING_SUBSET;
      IN_UNION]])
  THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(FST (x:(I->real)#(I->complex)) v) pow n *
                norm((gvf:(I->real)#(I->complex)->complex) x)`
                  THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:I->real) v` THEN
      REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(SND (x:(I->real)#(I->complex)) v) pow n *
                norm((gvf:(I->real)#(I->complex)->complex) x)`
                  THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(b:I->real) v` THEN
      REWRITE_TAC[REAL_ABS_LE] THEN ASM_SMT_TAC[]]]);;

let CBDRST_AP_POW_DECAY_ARITH = prove
 (`!(M:real) a C0 C1 n.
     &0 <= M /\ &0 <= a /\ a <= C0 /\ M pow n * a <= C1 /\ &0 <= C1
     ==> (&1 + M) pow n * a <= &2 pow n * (C0 + C1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 * max (&1) M) pow n * (a:real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
    ASM_CASES_TAC `(M:real) <= &1` THENL
     [ASM_SIMP_TAC[REAL_ARITH `(M:real) <= &1 ==> max (&1) M = &1`;
       REAL_POW_ONE] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_ARITH `~((M:real) <= &1) ==> max (&1) M = M`] THEN
      ASM_REAL_ARITH_TAC]]);;

let CBDRST_AP_MIXED_SUP_DECAY = prove
 (`!(rpl:I->bool) (cpl:I->bool) (gvf:(I->real)#(I->complex)->complex) n.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
         mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf
     ==> ?cvf. !y. y IN topspace(mixed_shape_topology (rpl:I->bool)
         (cpl:I->bool))
                 ==> (&1 + sup({abs(FST y v) | v IN (rpl:I->bool)}
                   UNION
                               {norm(SND y w) | w IN (cpl:I->bool)}))
                     pow n * norm(gvf y) <= cvf`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TOPSPACE_MIXED_SHAPE] THEN
  ASM_CASES_TAC
   `(rpl:I->bool) = {} /\ (cpl:I->bool) = {}`
     THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[SIMPLE_IMAGE; IMAGE_CLAUSES; UNION_EMPTY] THEN
    EXISTS_TAC `(&1 + sup {}) pow n *
                norm((gvf:(I->real)#(I->complex)->complex)
                       ((\v:I. ARB:real),(\v:I. ARB:complex)))`
                         THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`y1:I->real`; `y2:I->complex`] THEN
    ASM_REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
                    cartesian_product; IN_ELIM_THM; NOT_IN_EMPTY;
                    REWRITE_RULE[IN] IN_EXTENSIONAL;
                    REWRITE_RULE[IN] NOT_IN_EMPTY] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `y1 = (\v:I. ARB:real) /\ y2 = (\v:I.
      ARB:complex)`
     (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
    ASM_REWRITE_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE((rpl:I->bool)) /\ FINITE((cpl:I->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
                 `gvf:(I->real)#(I->complex)->complex`; `0`]
                CBDRST_AP_MIXED_DECAY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "d0"))) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
                 `gvf:(I->real)#(I->complex)->complex`; `n:num`]
                CBDRST_AP_MIXED_DECAY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
    "d1"))) THEN
  EXISTS_TAC `&2 pow n * (C0 + C1:real)` THEN
  X_GEN_TAC `y:(I->real)#(I->complex)` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `{abs(FST (y:(I->real)#(I->complex)) v) |
                 v IN (rpl:I->bool)} UNION
                {norm(SND y w) | w IN (cpl:I->bool)}` SUP_FINITE)
                  THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_UNION; FINITE_IMAGE; EMPTY_UNION;
                 IMAGE_EQ_EMPTY];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC CBDRST_AP_POW_DECAY_ARITH THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN CONJ_TAC THENL
   [(USE_THEN "d0" (MP_TAC o SPECL
      [`y:(I->real)#(I->complex)`; `&0:real`]) THEN
     REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
     ASM_SMT_TAC[]);
    (USE_THEN "d1" MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
     ASM_MESON_TAC[REAL_LE_REFL]);
    (USE_THEN "d0" (MP_TAC o SPECL
      [`y:(I->real)#(I->complex)`; `&0:real`]) THEN
     REWRITE_TAC[real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE] THEN
     ASM_SMT_TAC[]);
    (USE_THEN "d1" MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
     ASM_MESON_TAC[REAL_LE_REFL])]);;

let CBDRST_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE = prove
 (`!(rpl:I->bool) (cpl:I->bool) mhaar gvf.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
   haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool)))
                (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mhaar /\
   mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf
   ==> continuous_map (mixed_shape_topology (rpl:I->bool)
       (cpl:I->bool),euclidean) gvf /\
       measure_integrable mhaar gvf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[CBDRST_AP_MIXED_CONTINUOUS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `gvf:(I->real)#(I->complex)->complex`;
                 `CARD((rpl:I->bool)) + 2 *
                   CARD((cpl:I->bool)) + 1`]
                     CBDRST_AP_MIXED_SUP_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `cvf:real`) THEN
  MATCH_MP_TAC CBDRST_ADH_L198_MIXINT THEN
  MAP_EVERY EXISTS_TAC [`rpl:I->bool`; `cpl:I->bool`; `CARD((rpl:I->bool)) + 2
    * CARD((cpl:I->bool)) + 1`; `cvf:real`] THEN
  ASM_SIMP_TAC[CBDRST_AP_MIXED_CONTINUOUS] THEN ARITH_TAC);;

let CBDRST_ITLIST_CMUL_HAS_VECTOR_DERIVATIVE = prove
 (`!(d:(B)list->cvf->complex) (p:real^1->cvf) a x.
     (!l. ((\t. d l (p t)) has_vector_derivative d (CONS a l) x) (at (vec 0)))
     ==> !L. ((\t. ITLIST (\q s. Cx(FST q) * d (SND q) (p t) + s) L (Cx(&0)))
          has_vector_derivative
          ITLIST (\q s. Cx(FST q) * d (SND q) x + s)
                 (MAP (\q. FST q,CONS a (SND q)) L) (Cx(&0))) (at (vec 0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; MAP; GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST; MAP] THEN BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let CBDRST_ITLIST_CMUL_NORM_BOUND = prove
 (`!(d:(B)list->cvf->complex) (s:real) (x:cvf) (B:(B)list->real).
     &0 <= s /\ (!l. s * norm(d l x) <= B l)
     ==> !L. s * norm(ITLIST (\q r. Cx(FST q) * d (SND q) x + r) L (Cx(&0)))
             <= ITLIST (\q r. abs(FST q) * B (SND q) + r) L (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; COMPLEX_NORM_0; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST] THEN BETA_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `s * (abs(FST(h:real#(B)list)) * norm((d:(B)list->cvf->complex) (SND h) x) +
         norm(ITLIST (\q r. Cx(FST q) * d (SND q) x + r)
                     (t:(real#(B)list)list) (Cx(&0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) = b ==> norm(a + y) <= b + norm y`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX];
    REWRITE_TAC[REAL_ADD_LDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `s * (a * b):real = a * (s * b)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let CBDRST_REAL_POW_MUL_LE_POW_ADD = prove
 (`!a:real b n. &0 <= a /\ &0 <= b
           ==> a pow n * b <= a pow (n + 1) + b pow (n + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADD1; real_pow] THEN
  MP_TAC(SPECL [`a:real`; `(a:real) pow n`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`b:real`; `(b:real) pow n`] REAL_LE_MUL) THEN
  ASM_SIMP_TAC[REAL_POW_LE] THEN
  DISJ_CASES_TAC(REAL_ARITH `a:real <= b \/ b <= a`) THENL
   [MP_TAC(SPECL [`(a:real) pow n`; `(b:real) pow n`; `b:real`]
     REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[REAL_POW_LE2];
    MP_TAC(SPECL [`(a:real) pow n`; `b:real`; `a:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_POW_LE]] THEN
  REAL_ARITH_TAC);;

let CBDRST_REAL_POW_MUL_DECAY_STEP = prove
 (`!svf:real A N b0 b1 n.
     &0 <= svf /\ &0 <= A /\ &0 <= N /\
     svf pow (n + 1) * N <= b0 /\ A pow (n + 1) * N <= b1
     ==> svf pow n * A * N <= b0 + b1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`svf:real`; `A:real`; `n:num`] CBDRST_REAL_POW_MUL_LE_POW_ADD)
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(svf:real) pow n * A`; `(svf:real) pow (n + 1) + A pow (n +
    1)`;
    `N:real`]
    REAL_LE_RMUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let CBDRST_MIXED_TRACE_MUL_DECAY = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) e
       (s:(I->real)#(I->complex)->real) l n.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
   (!x. &0 <= s x) /\
   (!m. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool)) ==> s x pow m * norm(d
     l x) <= b) /\
   (!m w. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool))
              ==> (w IN (rpl:I->bool)
                   ==> abs(FST x w) pow m * norm(d l x) <= b) /\
                  (w IN (cpl:I->bool)
                   ==> norm(SND x w) pow m * norm(d l x) <= b))
   ==> ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
               ==> s x pow n * norm(Cx(sum ((rpl:I->bool)) (\v. FST
                 x v * FST e v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) * d
         l x) <= b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o SPEC `n + 1`) (MP_TAC o SPEC `n + 1`)))) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:I->real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `sum ((rpl:I->bool))
                (\w. abs(FST (e:(I->real)#(I->complex)) w) *
                  (b0 + B w)) +
              sum ((cpl:I->bool))
                (\w. &2 * norm(SND e w) * (b0 + B w))` THEN
  X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ABBREV_TAC `N =
    norm((d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l
        x)` THEN
  SUBGOAL_THEN `&0 <= N:real` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `s (x:(I->real)#(I->complex)) pow n * (sum
     ((rpl:I->bool)) (\w. abs(FST
       (e:(I->real)#(I->complex)) w) * abs(FST
         (x:(I->real)#(I->complex)) w)) +
      sum ((cpl:I->bool)) (\w. &2 * norm(SND e w) * norm(SND x
        w))) * N` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `abs (a:real) <= c /\ abs b <= d ==> abs(a + b)
      <= c + d`) THEN
    CONJ_TAC THEN MATCH_MP_TAC SUM_ABS_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:I` THEN DISCH_TAC THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THENL
     [REAL_ARITH_TAC;
      MP_TAC(SPEC `SND (x:(I->real)#(I->complex)) w * SND
        (e:(I->real)#(I->complex)) w`
          COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[GSYM SUM_RMUL; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:I` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:(I->real)#(I->complex)`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:I`;
    `x:(I->real)#(I->complex)`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THENL
   [MP_TAC(SPECL [`s (x:(I->real)#(I->complex)):real`;
     `abs(FST (x:(I->real)#(I->complex)) w)`; `N:real`;
                  `b0:real`; `(B:I->real) w`; `n:num`]
                 CBDRST_REAL_POW_MUL_DECAY_STEP);
    MP_TAC(SPECL [`s (x:(I->real)#(I->complex)):real`;
      `norm(SND (x:(I->real)#(I->complex)) w)`; `N:real`;
                  `b0:real`; `(B:I->real) w`; `n:num`]
                 CBDRST_REAL_POW_MUL_DECAY_STEP)] THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`abs(FST (e:(I->real)#(I->complex)) w)`;
                  `s (x:(I->real)#(I->complex)) pow n *
                    abs(FST x w) * N`;
                  `b0 + (B:I->real) w`] REAL_LE_LMUL);
    MP_TAC(SPECL [`&2 * norm(SND (e:(I->real)#(I->complex))
      w)`;
                  `s (x:(I->real)#(I->complex)) pow n *
                    norm(SND x w) * N`;
                  `b0 + (B:I->real) w`] REAL_LE_LMUL)] THEN
  ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; REAL_LE_MUL; REAL_POS] THEN
  REAL_ARITH_TAC);;

let CBDRST_MIXED_TRACE_MUL_HAS_VECTOR_DERIVATIVE = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) e l a x.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
   a IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
   x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
   (!l. ((\t. d l (RESTRICTION ((rpl:I->bool)) (\v. FST x v + drop t
     * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v))) has_vector_derivative d (CONS a l) x) (at (vec 0)))
   ==> ((\t. Cx(sum ((rpl:I->bool)) (\v. FST (RESTRICTION
     ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v)) v * FST e v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND (RESTRICTION
         ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v)) v * SND e v))) * d l (RESTRICTION ((rpl:I->bool)) (\v.
              FST x v + drop t * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v)))
        has_vector_derivative
        Cx(sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) * d
         (CONS a l) x + Cx(sum ((rpl:I->bool)) (\v. FST a v * FST e
           v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND a v * SND e v))) * d
         l x) (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`( * ):complex->complex->complex`;
     `\t. Cx(sum ((rpl:I->bool)) (\v. FST (RESTRICTION
       ((rpl:I->bool)) (\v. FST
         (x:(I->real)#(I->complex)) v + drop t * FST
           (a:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v)) v * FST (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND (RESTRICTION
         ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v)) v * SND e v)))`;
     `\t.
       (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l
           (RESTRICTION ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v))`;
     `Cx(sum ((rpl:I->bool)) (\v. FST
       (a:(I->real)#(I->complex)) v * FST
         (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND a v * SND e v)))`;
     `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) (CONS
         a l) x`; `vec 0:real^1`]
    HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; CBDRST_MIXED_PATH_AT_0;
    CBDRST_MIXED_TRACE_PATH;
               CBDRST_CX_AFFINE_HAS_VECTOR_DERIVATIVE; DROP_VEC;
                 REAL_MUL_LZERO;
               REAL_ADD_RID]);;

let CBDRST_MIXED_SCHWARTZ_LINEAR_MUL = prove
 (`!(rpl:I->bool) (cpl:I->bool) gvf e.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ mixed_shape_schwartz
       (rpl:I->bool) (cpl:I->bool) gvf /\
   e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
   ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
        (\x. Cx(sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
                sum ((cpl:I->bool))
                    (\v. &2 * Re(SND x v * SND e v))) * gvf x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN
      `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
          STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC(prove_recursive_functions_exist list_RECURSION
   `(tw:((I->real)#(I->complex))list->(real#((I->real)#(I->
       complex))list)list) [] = [] /\
    (!a l. tw (CONS a l) =
           CONS (sum ((rpl:I->bool)) (\v. FST
             (a:(I->real)#(I->complex)) v * FST
               (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND a v * SND e v)),l)
                (MAP (\q. FST q,CONS a (SND q)) (tw l)))`) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `tw:((I->real)#(I->complex))list->(real#((I->real)#(I->
        complex))list)list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!s:(I->real)#(I->complex)->real.
      (!x. &0 <= s x) ==>
      (!l m. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
          (cpl:I->bool)) ==> s x pow m *
        norm((d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
            complex) l x) <= b)
      ==> !l n. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
          (cpl:I->bool))
                        ==> s x pow n * norm(Cx(sum ((rpl:I->bool))
                          (\v. FST x v * FST e v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) * d
         l x + ITLIST (\q r. Cx(FST q) * d (SND q) x + r) (tw l) (Cx(&0))) <=
           b`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "sdec") THEN
    MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
      `n:num`] THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`;
          `e:(I->real)#(I->complex)`;
            `s:(I->real)#(I->complex)->real`;
                   `l:((I->real)#(I->complex))list`; `n:num`]
                     CBDRST_MIXED_TRACE_MUL_DECAY) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b1:real`)] THEN
    USE_THEN "sdec" (MP_TAC o GEN
      `l:((I->real)#(I->complex))list` o SPECL
        [`l:((I->real)#(I->complex))list`; `n:num`]) THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC
      `B:((I->real)#(I->complex))list->real`) THEN
    EXISTS_TAC `b1 + ITLIST (\q r. abs(FST q) *
      (B:((I->real)#(I->complex))list->real) (SND q) + r)
                       ((tw:((I->real)#(I->complex))list->
                         (real#((I->real)#(I->complex))list)list) l) (&0)`
                             THEN
    X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
      [`d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`;
          `(s:(I->real)#(I->complex)->real) x pow n`;
            `x:(I->real)#(I->complex)`;
                   `B:((I->real)#(I->complex))list->real`]
                     CBDRST_ITLIST_CMUL_NORM_BOUND) THEN
    ASM_SIMP_TAC[REAL_POW_LE] THEN
    DISCH_THEN(MP_TAC o SPEC
      `(tw:((I->real)#(I->complex))list->(real#((I->real)#(I->
          complex))list)list) l`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:(I->real)#(I->complex)`)
      THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(&0:real) <= c /\ c * norm(a + z:complex) <= c * norm a + c * norm z
      ==> c * norm a <= b1 ==> c * norm z <= b2 ==> c * norm(a + z) <= b1 +
        b2`) THEN
    ASM_SIMP_TAC[REAL_POW_LE; GSYM REAL_ADD_LDISTRIB; REAL_LE_LMUL;
      NORM_TRIANGLE];
    ALL_TAC] THEN
  EXISTS_TAC `\l x. Cx(sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) *
         (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l
             x + ITLIST (\q r. Cx(FST q) * d
             (SND q) x + r)
               ((tw:((I->real)#(I->complex))list->(real#
                 ((I->real)#(I->complex))list)list) l)
                   (Cx(&0))` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[ITLIST; COMPLEX_ADD_RID];
    MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
      `a:(I->real)#(I->complex)`;
        `x:(I->real)#(I->complex)`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ITLIST] THEN BETA_TAC THEN REWRITE_TAC[FST; SND] THEN
    REWRITE_TAC[COMPLEX_ADD_ASSOC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[FST; SND]
        CBDRST_MIXED_TRACE_MUL_HAS_VECTOR_DERIVATIVE) THEN ASM_SIMP_TAC[];
      MP_TAC(BETA_RULE(ISPECL
        [`d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`;
            `\t:real^1. (RESTRICTION
            ((rpl:I->bool)) (\v. FST
              (x:(I->real)#(I->complex)) v + drop t * FST
                (a:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND a v))`;
                               `a:(I->real)#(I->complex)`;
                                 `x:(I->real)#(I->complex)`]
                              CBDRST_ITLIST_CMUL_HAS_VECTOR_DERIVATIVE)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
      `n:num`; `v:I`] THEN
    (let getb1 =
       FIRST_ASSUM(MP_TAC o
          REWRITE_RULE[REAL_ABS_POS] o BETA_RULE o
          SPEC `\x:(I->real)#(I->complex). abs(FST x v)`) THEN
       ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b1:real` o
                                        SPECL
                                          [`l:((I->real)#(I->complex))list`;
                                              `n:num`])]
     and getb2 =
       FIRST_ASSUM(MP_TAC o
          REWRITE_RULE[NORM_POS_LE] o BETA_RULE o
          SPEC `\x:(I->real)#(I->complex). norm(SND x
            v)`) THEN
       ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b2:real` o
                                        SPECL
                                          [`l:((I->real)#(I->complex))list`;
                                              `n:num`])] in
     (ASM_CASES_TAC `(v:I) IN (rpl:I->bool)` THEN
      ASM_CASES_TAC `(v:I) IN (cpl:I->bool)`) THENL
      [ASM_REWRITE_TAC[] THEN getb1 THEN getb2 THEN
       EXISTS_TAC `max (b1:real) b2` THEN ASM_SIMP_TAC[REAL_LE_MAX];
       ASM_REWRITE_TAC[] THEN getb1 THEN EXISTS_TAC `b1:real` THEN
       ASM_SIMP_TAC[];
       ASM_REWRITE_TAC[] THEN getb2 THEN EXISTS_TAC `b2:real` THEN
       ASM_SIMP_TAC[];
       ASM_REWRITE_TAC[] THEN MESON_TAC[]])]);;

let CBDRST_MIXED_SCHWARTZ_CMUL = prove
 (`!(rpl:I->bool) (cpl:I->bool) (c:complex)
   (gvf:(I->real)#(I->complex)->complex).
   mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf ==>
       mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (\x. c * gvf x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`
        STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\(l:((I->real)#(I->complex))list)
    (x:(I->real)#(I->complex)). c *
      (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l x`
          THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC
     CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT
     THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`l:((I->real)#(I->complex))list`;
      `n:num`; `v:I`] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `b:real` o SPECL
      [`l:((I->real)#(I->complex))list`; `n:num`;
        `v:I`]) THEN
    EXISTS_TAC `norm(c:complex) * b` THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_ARITH `(a:real) * c * d = c *
      a * d`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]]);;

let CBDRST_MIXED_SCHWARTZ_TRACE_CMUL = prove
 (`!(rpl:I->bool) (cpl:I->bool) (gvf:(I->real)#(I->complex)->complex)
   (e:(I->real)#(I->complex)).
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ mixed_shape_schwartz
       (rpl:I->bool) (cpl:I->bool) gvf /\ e IN ring_carrier(mixed_shape_ring
           (rpl:I->bool) (cpl:I->bool))
   ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (\x. --(Cx(&2 * pi) *
       ii * Cx(sum
     ((rpl:I->bool)) (\v. FST x v * FST e v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v)))) * gvf
         x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `gvf:(I->real)#(I->complex)->complex`;
      `e:(I->real)#(I->complex)`]
        CBDRST_MIXED_SCHWARTZ_LINEAR_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `--(Cx(&2 * pi) * ii)`]
    CBDRST_MIXED_SCHWARTZ_CMUL)) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let CBDRST_AU3_INTEGRABLE_IMP_MEASURABLE = prove
   (`!m (f:A->real^N). measure_integrable m f ==> measure_measurable m f`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[measure_integrable; MEASURE_MEASURABLE_COMPONENTWISE] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE) THEN
    REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_1] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `t:real`]) THEN
    REWRITE_TAC[LE_REFL; LIFT_COMPONENT; o_THM]);;

let CBDRST_AU3_REAL_INTEGRAL_ABS_LE = prove
   (`!m (f:A->real).
          measure_real_integrable m f
          ==> measure_real_integrable m (\x. abs(f x)) /\
              abs(measure_real_integral m f) <=
              measure_real_integral m (\x. abs(f x))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `measure_real_integrable (m:A measure_space)
                    (\x. abs((f:A->real) x))` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `f:A->real`]
      MEASURE_REAL_INTEGRAL_NEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= c /\ --a <= c ==> abs a <= c`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE;
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let CBDRST_AU3_INTEGRABLE_NORM = prove
   (`!m (f:A->real^N).
          measure_integrable m f
          ==> measure_real_integrable m (\x. norm(f x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x. norm((f:A->real^N) x)`;
      `\x. sum (1..dimindex(:N)) (\i. abs((f:A->real^N) x$i))`]
      MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `lift o (\x. norm((f:A->real^N) x)) = (lift o norm) o f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_SIMP_TAC[CBDRST_AU3_INTEGRABLE_IMP_MEASURABLE;
        CONTINUOUS_AT_LIFT_NORM];
      MP_TAC(ISPECL [`m:A measure_space`;
        `\i x. abs((f:A->real^N) x$i)`; `1..dimindex(:N)`]
        MEASURE_REAL_INTEGRAL_SUM) THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`m:A measure_space`; `\x. (f:A->real^N) x$i`]
          CBDRST_AU3_REAL_INTEGRAL_ABS_LE) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_MESON_TAC[measure_integrable]; SIMP_TAC[]];
        SIMP_TAC[ETA_AX]];
      REWRITE_TAC[NORM_POS_LE; NORM_LE_L1]]);;

let CBDRST_MIXED_FOURIER_HAS_VECTOR_DERIVATIVE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:((I->real)#(I->complex))measure_space)
   (gvf:(I->real)#(I->complex)->complex)
     (y:(I->real)#(I->complex))
       (e:(I->real)#(I->complex)).
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
       (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
     (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mhaar /\
         mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf /\ e IN
       ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
   ==> ((\t. measure_integral mhaar (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
     ((rpl:I->bool)) (\v. FST x v * FST (RESTRICTION
       ((rpl:I->bool)) (\v. FST
         (y:(I->real)#(I->complex)) v + drop t * FST
           (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
          SND e v)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (RESTRICTION ((rpl:I->bool)) (\v. FST
           (y:(I->real)#(I->complex)) v + drop t * FST
             (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
          SND e v)) v))))) * gvf x)) has_vector_derivative
        measure_integral mhaar (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
          ((rpl:I->bool)) (\v. FST x v * FST
            (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:(I->real)#(I->complex)) v))))) * (--(Cx(&2 * pi)
           * ii * Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
             (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (e:(I->real)#(I->complex)) v)))) * gvf x))) (at (vec
           0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!(x:(I->real)#(I->complex)) (t:real^1). (sum
    ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v * FST (RESTRICTION
        ((rpl:I->bool)) (\v. FST
          (y:(I->real)#(I->complex)) v + drop t * FST
            (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
          SND e v)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND
         (x:(I->real)#(I->complex)) v * SND (RESTRICTION
           ((rpl:I->bool)) (\v. FST
             (y:(I->real)#(I->complex)) v + drop t * FST
               (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
          SND e v)) v))) = (sum ((rpl:I->bool)) (\v. FST
            (x:(I->real)#(I->complex)) v * FST
              (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND
         (x:(I->real)#(I->complex)) v * SND
           (y:(I->real)#(I->complex)) v))) + drop t * (sum
             ((rpl:I->bool)) (\v. FST
               (x:(I->real)#(I->complex)) v * FST
                 (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND
         (x:(I->real)#(I->complex)) v * SND
           (e:(I->real)#(I->complex)) v)))`
   (ASSUME_TAC o REWRITE_RULE[]) THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`;
      `e:(I->real)#(I->complex)`;
        `x:(I->real)#(I->complex)`; `t:real^1`]
          CBDRST_MIXED_TRACE_PATH) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_SYM; COMPLEX_MUL_SYM] THEN
      SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(z:(I->real)#(I->complex))
    (h:(I->real)#(I->complex)->complex). mixed_shape_schwartz (rpl:I->bool)
        (cpl:I->bool) h
      ==> measure_integrable mhaar (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
        ((rpl:I->bool)) (\v. FST x v * FST
          (z:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (z:(I->real)#(I->complex)) v))))) * h x)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mhaar:((I->real)#(I->complex))measure_space`;
        `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii
          * Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
            (z:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (z:(I->real)#(I->complex)) v))))) *
           (h:(I->real)#(I->complex)->complex) x`]
      CBDRST_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
    ASM_SIMP_TAC[CBDRST_MIXED_SCHWARTZ_CHAR_MUL];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`mhaar:((I->real)#(I->complex))measure_space`; `\(t:real^1)
      (x:(I->real)#(I->complex)). cexp(--(Cx(&2 * pi) * ii *
        Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
          (RESTRICTION ((rpl:I->bool)) (\v. FST
            (y:(I->real)#(I->complex)) v + drop t * FST
              (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
          SND e v)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (RESTRICTION ((rpl:I->bool)) (\v. FST
           (y:(I->real)#(I->complex)) v + drop t * FST
             (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
          SND e v)) v))))) *
            (gvf:(I->real)#(I->complex)->complex) x`;
    `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
      Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
        (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:(I->real)#(I->complex)) v))))) * (--(Cx(&2 * pi)
           * ii * Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
             (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (e:(I->real)#(I->complex)) v)))) *
           (gvf:(I->real)#(I->complex)->complex) x)`;
    `\x:(I->real)#(I->complex). (&2 * pi) * norm(Cx(sum
      ((rpl:I->bool)) (\v. FST
        (x:(I->real)#(I->complex)) v * FST
          (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND
         (x:(I->real)#(I->complex)) v * SND
           (e:(I->real)#(I->complex)) v))) *
             (gvf:(I->real)#(I->complex)->complex) x)`; `vec
               0:real^1`; `&1:real`]
    HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL)) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CBDRST_MIXED_SCHWARTZ_TRACE_CMUL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`mhaar:((I->real)#(I->complex))measure_space`;
       `\x:(I->real)#(I->complex). norm(Cx(sum
         ((rpl:I->bool)) (\v. FST
           (x:(I->real)#(I->complex)) v * FST
             (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND
         (x:(I->real)#(I->complex)) v * SND
           (e:(I->real)#(I->complex)) v))) *
             (gvf:(I->real)#(I->complex)->complex) x)`; `&2 *
               pi`]
      MEASURE_REAL_INTEGRAL_LMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC CBDRST_AU3_INTEGRABLE_NORM THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `mhaar:((I->real)#(I->complex))measure_space`;
        `\x:(I->real)#(I->complex). Cx(sum
          ((rpl:I->bool)) (\v. FST
            (x:(I->real)#(I->complex)) v * FST
              (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND
         (x:(I->real)#(I->complex)) v * SND
           (e:(I->real)#(I->complex)) v))) *
             (gvf:(I->real)#(I->complex)->complex) x`]
      CBDRST_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
    ASM_SIMP_TAC[CBDRST_MIXED_SCHWARTZ_LINEAR_MUL];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC
    `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO;
    REAL_ADD_RID] THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
      VECTOR_SUB_RZERO] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(((a:real) * b) * (c * d)) * e = (a * b * c
      * e) * d`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE;
      CBDRST_CEXP_AFFINE_LIPSCHITZ];
    MP_TAC(ISPECL [`(sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v * FST
        (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND
         (x:(I->real)#(I->complex)) v * SND
           (y:(I->real)#(I->complex)) v)))`; `(sum
             ((rpl:I->bool)) (\v. FST
               (x:(I->real)#(I->complex)) v * FST
                 (e:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND
         (x:(I->real)#(I->complex)) v * SND
           (e:(I->real)#(I->complex)) v)))`]
             CBDRST_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE) THEN
    DISCH_THEN(MP_TAC o BETA_RULE o SPEC
      `(gvf:(I->real)#(I->complex)->complex) x` o
      MATCH_MP (ONCE_REWRITE_RULE[COMPLEX_MUL_SYM]
        CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC
      COMPLEX_RING]);;

let CBDRST_MIXED_PATH_HAS_VECTOR_DERIVATIVE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (d:((I->real)#(I->complex))list->
                  (I->real)#(I->complex)->complex) l e x t0.
     (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\
              x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
              ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION ((cpl:I->bool))
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
     x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
     ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                      (\v. FST x v + drop t * FST e v),
                    RESTRICTION ((cpl:I->bool))
                      (\v. SND x v + Cx(drop t) * SND e v)))
          has_vector_derivative
          d (CONS e l) (RESTRICTION ((rpl:I->bool))
                          (\v. FST x v + drop t0 * FST e v),
                        RESTRICTION ((cpl:I->bool))
                          (\v. SND x v + Cx(drop t0) * SND e v))) (at t0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. t - t0`;
    `\s:real^1. (d:((I->real)#(I->complex))list->
                 (I->real)#(I->complex)->complex) l
       (RESTRICTION ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v +
               (drop (t0:real^1) + drop s) *
               FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop t0 + drop s) * SND e v))`;
    `vec 1:real^1`;
    `(d:((I->real)#(I->complex))list->
         (I->real)#(I->complex)->complex) (CONS e l)
       (RESTRICTION ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v +
               drop (t0:real^1) *
               FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop t0) * SND e v))`;
    `t0:real^1`] VECTOR_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[o_DEF; DROP_SUB; VECTOR_SUB_REFL; DROP_VEC; VECTOR_MUL_LID;
              REAL_SUB_ADD2] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\t:real^1. t`; `vec 1:real^1`; `\t:real^1. t0:real^1`;
                   `vec 0:real^1`; `at(t0:real^1)`]
           HAS_VECTOR_DERIVATIVE_SUB) THEN
    BETA_TAC THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID; HAS_VECTOR_DERIVATIVE_CONST;
                VECTOR_SUB_RZERO];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`l:((I->real)#(I->complex))list`;
      `e:(I->real)#(I->complex)`;
      `(RESTRICTION ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v +
               drop (t0:real^1) *
               FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop t0) * SND e v))`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                      REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS;
                      cartesian_product; IN_ELIM_THM; IN_UNIV;
                      REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FST; SND; PAIR_EQ; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; CX_ADD] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    (REAL_ARITH_TAC ORELSE CONV_TAC COMPLEX_RING)]);;

let CBDRST_MIXED_PATH_SUP_LE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:(I->real)#(I->complex)) y e s.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ abs s <= &1 /\
     (!v. v IN (rpl:I->bool) ==> FST y v = FST x v + s * FST e v) /\
     (!w. w IN (cpl:I->bool)
          ==> SND y w = SND x w + Cx s * SND e w)
     ==> &1 + sup({abs(FST x v) | v IN (rpl:I->bool)} UNION
                  {norm(SND x w) | w IN (cpl:I->bool)}) <=
         (&1 + sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                   {norm(SND y w) | w IN (cpl:I->bool)})) *
         (&1 + sup({abs(FST e v) | v IN (rpl:I->bool)} UNION
                   {norm(SND e w) | w IN (cpl:I->bool)}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`]
         CBDRST_ADH_L198_SUPF) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `e:(I->real)#(I->complex)`]
         CBDRST_ADH_L198_SUPF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Sy = sup({abs(FST (y:(I->real)#(I->complex)) v) |
              v IN (rpl:I->bool)} UNION
             {norm(SND y w) | w IN (cpl:I->bool)})` THEN
  ABBREV_TAC
   `Se = sup({abs(FST (e:(I->real)#(I->complex)) v) |
              v IN (rpl:I->bool)} UNION
             {norm(SND e w) | w IN (cpl:I->bool)})` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `sx <= sy + se /\ (&0:real) <= sy * se ==> &1 + sx <= (&1 + sy) * (&1 +
     se)`) THEN
  ASM_SIMP_TAC[REAL_LE_MUL] THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[mixed_shape_admissible];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE({abs(FST (x:(I->real)#(I->complex)) v) | v IN
       (rpl:I->bool)} UNION
             {norm(SND x w) | w IN (cpl:I->bool)}) /\
    ~({abs(FST x v) | v IN (rpl:I->bool)} UNION
      {norm(SND x w) | w IN (cpl:I->bool)} = {})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`] CBDRST_ADH_L198_PLACES) THEN
          ASM_REWRITE_TAC[] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_SUP_LE_FINITE] THEN
  SUBGOAL_THEN `(!a b. abs a <= b ==> abs(s * a) <= b) /\
                (!z b. norm z <= b ==> norm(Cx s * z) <= b)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 * b:real` THEN
    (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_MUL_LID; REAL_LE_REFL]]) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `z:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `abs(FST (y:(I->real)#(I->complex)) v) <= Sy /\
      abs(s * FST (e:(I->real)#(I->complex)) v) <= Se /\
      FST y v = FST (x:(I->real)#(I->complex)) v +
                s * FST e v`
    MP_TAC THENL [ASM_SMT_TAC[]; REAL_ARITH_TAC];
    SUBGOAL_THEN
     `norm(SND (y:(I->real)#(I->complex)) w) <= Sy /\
      norm(Cx s * SND (e:(I->real)#(I->complex)) w) <= Se /\
      SND y w = SND (x:(I->real)#(I->complex)) w +
                Cx s * SND e w`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `SND (x:(I->real)#(I->complex)) w =
      SND (y:(I->real)#(I->complex)) w +
      --(Cx s * SND (e:(I->real)#(I->complex)) w)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC NORM_TRIANGLE_LE THEN REWRITE_TAC[NORM_NEG] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[]]);;

let CBDRST_REAL_POW_DECAY_TRANSFER = prove
 (`!a:real y e N cvf n.
     &1 <= a /\ &0 <= y /\ &0 <= e /\ &0 <= N /\ a <= y * e /\
     y pow n * N <= cvf
     ==> N <= (cvf * e pow n) * inv(a pow n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (a:real) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `N * (y * e:real) pow n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `N * (y * e) = (y * N) * e:real`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE]]);;

let CBDRST_VECTOR_DERIVATIVE_CONVEX_BOUND = prove
 (`!(f:real^1->real^2) f' s b.
     convex s /\
     (!t. t IN s ==> (f has_vector_derivative f' t) (at t)) /\
     (!t. t IN s ==> norm(f' t) <= b)
     ==> !u t. u IN s /\ t IN s ==> norm(f t - f u) <= b * norm(t - u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^1->real^2`; `f':real^1->real^2`; `s:real^1->bool`;
    `b:real`]
    VECTOR_DIFFERENTIABLE_BOUND) THEN
  ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_AT_WITHIN]);;

let CBDRST_MIXED_PATH_LIPSCHITZ =
  let SUPF0_TAC y =
    MATCH_MP_TAC(REAL_ARITH `(&0:real) <= s ==> &0 <= &1 + s`) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; y] CBDRST_ADH_L198_SUPF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1) in
  prove
 (`!(rpl:I->bool) (cpl:I->bool) (d:((I->real)#(I->complex))list->
                  (I->real)#(I->complex)->complex) e x n cvf t.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
     (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
         /\
              x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
              ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                               (\v. FST x v + drop t * FST e v),
                             RESTRICTION ((cpl:I->bool))
                               (\v. SND x v + Cx(drop t) * SND e v)))
                   has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
     e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
     x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
     (!y. y IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
          ==> (&1 + sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                        {norm(SND y w) | w IN (cpl:I->bool)}))
              pow n * norm(d [e] y) <= cvf) /\
     dist(t,vec 0) < &1
     ==> norm(d [] (RESTRICTION ((rpl:I->bool))
                      (\v. FST x v + drop t * FST e v),
                    RESTRICTION ((cpl:I->bool))
                      (\v. SND x v + Cx(drop t) * SND e v)) -
              d [] (RESTRICTION ((rpl:I->bool))
                      (\v. FST x v + drop(vec 0) * FST e v),
                    RESTRICTION ((cpl:I->bool))
                      (\v. SND x v + Cx(drop(vec 0)) * SND e v))) <=
         ((cvf * (&1 + sup({abs(FST e v) | v IN (rpl:I->bool)} UNION
                          {norm(SND e w) | w IN (cpl:I->bool)}))
               pow n) *
          inv((&1 + sup({abs(FST x v) | v IN (rpl:I->bool)} UNION
                        {norm(SND x w) | w IN (cpl:I->bool)}))
              pow n)) * norm(t - vec 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\t:real^1. (d:((I->real)#(I->complex))list->
                  (I->real)#(I->complex)->complex) []
       (RESTRICTION ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v +
               drop t * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop t) * SND e v))`;
    `\t:real^1. (d:((I->real)#(I->complex))list->
                  (I->real)#(I->complex)->complex) [e]
       (RESTRICTION ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v +
               drop t * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop t) * SND e v))`;
    `ball(vec 0:real^1,&1)`;
    `((cvf:real) *
      (&1 + sup({abs(FST (e:(I->real)#(I->complex)) v) |
                 v IN (rpl:I->bool)} UNION
                {norm(SND e w) | w IN (cpl:I->bool)})) pow n) *
     inv((&1 + sup({abs(FST (x:(I->real)#(I->complex)) v) |
                    v IN (rpl:I->bool)} UNION
                   {norm(SND x w) | w IN (cpl:I->bool)}))
         pow (n:num))`] CBDRST_VECTOR_DERIVATIVE_CONVEX_BOUND) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[CONVEX_BALL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`rpl:I->bool`; `cpl:I->bool`;
        `d:((I->real)#(I->complex))list->
           (I->real)#(I->complex)->complex`;
        `[]:((I->real)#(I->complex))list`;
        `e:(I->real)#(I->complex)`;
        `x:(I->real)#(I->complex)`; `u:real^1`]
       CBDRST_MIXED_PATH_HAS_VECTOR_DERIVATIVE) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `u:real^1` THEN REWRITE_TAC[IN_BALL_0; NORM_1] THEN
      DISCH_TAC THEN MATCH_MP_TAC CBDRST_REAL_POW_DECAY_TRANSFER THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `(RESTRICTION
          ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v +
               drop u * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop u) * SND e v))`] CBDRST_ADH_L198_SUPF) THEN
            ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        EXISTS_TAC (mk_comb(`(+) (&1:real)`, rand(concl(CONJUNCT1 th)))) THEN
        ASSUME_TAC(CONJUNCT1 th)) THEN
      REWRITE_TAC[NORM_POS_LE] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `(&0:real) <= s ==> &1 <= &1 + s`) THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
            `x:(I->real)#(I->complex)`]
               CBDRST_ADH_L198_SUPF) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
        ASM_SIMP_TAC[REAL_ARITH `(&0:real) <= s ==> &0 <= &1 + s`];
        SUPF0_TAC `e:(I->real)#(I->complex)`;
        MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
            `x:(I->real)#(I->complex)`;
                       `(RESTRICTION ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v +
               drop u * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop u) * SND e v))`;
            `e:(I->real)#(I->complex)`;
                       `drop u`] CBDRST_MIXED_PATH_SUP_LE) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [ASM_SIMP_TAC[REAL_LT_IMP_LE; RESTRICTION];
          DISCH_THEN(fun th -> MATCH_ACCEPT_TAC th)];
        FIRST_X_ASSUM(MP_TAC o SPEC `(RESTRICTION ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v +
               drop u * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop u) * SND e v))`) THEN REWRITE_TAC[] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                    REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS;
                    cartesian_product; IN_ELIM_THM; IN_UNIV;
                    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]]];
    DISCH_THEN(MP_TAC o SPECL [`vec 0:real^1`; `t:real^1`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_BALL; DIST_REFL; REAL_LT_01] THEN
      ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[]]]);;

let CBDRST_MIXED_PATH_RING_ADD = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:(I->real)#(I->complex)) e t.
     x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
     e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
     ==> (RESTRICTION ((rpl:I->bool)) (\v. drop t * FST e v),
          RESTRICTION ((cpl:I->bool))
            (\v. Cx(drop t) * SND e v)) IN ring_carrier(mixed_shape_ring
                (rpl:I->bool) (cpl:I->bool)) /\
         (RESTRICTION ((rpl:I->bool))
            (\v. FST x v + drop t * FST e v),
          RESTRICTION ((cpl:I->bool))
            (\v. SND x v + Cx(drop t) * SND e v)) =
         ring_add (mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
          (RESTRICTION ((rpl:I->bool)) (\v. drop t * FST e v),
           RESTRICTION ((cpl:I->bool))
             (\v. Cx(drop t) * SND e v)) x`,
  REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
              IN_CROSS; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; PAIR_EQ;
              cartesian_product; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
              IN_UNIV] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `v:I` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[REAL_ADD_SYM; COMPLEX_ADD_SYM]);;

let CBDRST_MIXED_SUP_SET_IMAGE = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     DISJOINT (rpl:I->bool) (cpl:I->bool) ==>
     !(y:(I->real)#(I->complex)).
      {abs(FST y v) | v IN (rpl:I->bool)} UNION
      {norm(SND y w) | w IN (cpl:I->bool)} =
      IMAGE (\i. if i IN (rpl:I->bool) then abs(FST y i)
                 else norm(SND y i))
            ((rpl:I->bool) UNION (cpl:I->bool))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER;
      NOT_IN_EMPTY] THEN
  DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `z:real` THEN EQ_TAC THENL
   [STRIP_TAC THENL [EXISTS_TAC `v:I`; EXISTS_TAC `w:I`] THEN
    ASM_REWRITE_TAC[] THEN TRY COND_CASES_TAC THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `i:I` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `(i:I) IN (rpl:I->bool)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]]);;

let CBDRST_MIXED_SUP_CONTINUOUS = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)
     ==> continuous_map (mixed_shape_topology (rpl:I->bool)
         (cpl:I->bool),euclideanreal)
          (\y:(I->real)#(I->complex).
             sup({abs(FST y v) | v IN (rpl:I->bool)} UNION
                 {norm(SND y w) | w IN (cpl:I->bool)}))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[mixed_shape_admissible];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISJOINT (rpl:I->bool) (cpl:I->bool)`
    (fun th -> REWRITE_TAC[MATCH_MP CBDRST_MIXED_SUP_SET_IMAGE th]) THENL
  [ASM_MESON_TAC[mixed_shape_admissible]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mixed_shape_topology (rpl:I->bool) (cpl:I->bool)`;
    `\(y:(I->real)#(I->complex)) (i:I).
       if i IN (rpl:I->bool) then abs(FST y i)
       else norm(SND y i)`;
    `(rpl:I->bool) UNION (cpl:I->bool)`]
   CONTINUOUS_MAP_SUP) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[FINITE_UNION] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(i:I) IN (rpl:I->bool)` THEN
  ASM_REWRITE_TAC[mixed_shape_topology] THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS THEN
    REWRITE_TAC[CONTINUOUS_MAP_OF_FST] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`(\v. euclideanreal):I->real topology`;
                   `(rpl:I->bool)`; `i:I`]
           CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    REWRITE_TAC[CONTINUOUS_MAP_OF_SND] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`(\v. euclidean):I->complex topology`;
                   `(cpl:I->bool)`; `i:I`]
           CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]]]);;

let CBDRST_MIXED_SUP_POW_INV_INTEGRABLE = prove
 (`!(rpl:I->bool) (cpl:I->bool) mhaar n kvf.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
     haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
         (cpl:I->bool)))
                  (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mhaar /\
     CARD((rpl:I->bool)) + 2 * CARD((cpl:I->bool)) < n
     ==> measure_real_integrable mhaar
          (\y:(I->real)#(I->complex).
             kvf * inv((&1 + sup({abs(FST y v) | v IN (rpl:I->bool)}
                               UNION
                               {norm(SND y w) | w IN (cpl:I->bool)}))
                     pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rpl:I->bool`; `cpl:I->bool`;
     `mhaar:((I->real)#(I->complex))measure_space`;
    `\y:(I->real)#(I->complex).
       Cx((kvf:real) *
          inv((&1 + sup({abs(FST y v) | v IN (rpl:I->bool)}
                        UNION
                        {norm(SND y w) | w IN (cpl:I->bool)}))
              pow (n:num)))`;
    `n:num`; `abs(kvf:real)`] CBDRST_ADH_L198_MIXINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CX_EUCLIDEANREAL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
        MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_CONST; CBDRST_MIXED_SUP_CONTINUOUS];
        X_GEN_TAC `y:(I->real)#(I->complex)` THEN
        DISCH_TAC THEN MATCH_MP_TAC REAL_POW_NZ THEN
        MATCH_MP_TAC(REAL_ARITH `(&0:real) <= s ==> ~(&1 + s = &0)`) THEN
        MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
            `y:(I->real)#(I->complex)`]
               CBDRST_ADH_L198_SUPF) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      X_GEN_TAC `y:(I->real)#(I->complex)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`]
             CBDRST_ADH_L198_SUPF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ABBREV_TAC
       `s = sup({abs(FST (y:(I->real)#(I->complex)) v) |
                 v IN (rpl:I->bool)} UNION
                {norm(SND y w) | w IN (cpl:I->bool)})` THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_INV;
        REAL_ABS_POW] THEN
      ASM_SIMP_TAC[REAL_ARITH `(&0:real) <= s ==> abs(&1 + s) = &1 + s`] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `a * (b * c) = b * (a * c):real`] THEN
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_POW_NZ; REAL_MUL_RID; REAL_LE_REFL;
                   REAL_ARITH `(&0:real) <= s ==> ~(&1 + s = &0)`]];
    REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
                GSYM IM_DEF; RE_CX; IM_CX] THEN
    SIMP_TAC[]]);;

let CBDRST_MIXED_TOWER_INTEGRAL_DERIVATIVE_ZERO = prove
 (`!(rpl:I->bool) (cpl:I->bool) mhaar gvf d e.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
   haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool)))
                (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mhaar /\
   d [] = gvf /\
   (!l e x.
      e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
      x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      ==> ((\t. d l (RESTRICTION ((rpl:I->bool))
                       (\v. FST x v + drop t * FST e v),
                     RESTRICTION ((cpl:I->bool))
                       (\v. SND x v + Cx(drop t) * SND e v)))
           has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
   (!l. mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (d l)) /\
   e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
   ==> measure_integral mhaar (d [e]) = Cx(&0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ABBREV_TAC `n0 = CARD((rpl:I->bool)) +
                   2 * CARD((cpl:I->bool)) + 1` THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) [e]`;
        `n0:num`] CBDRST_AP_MIXED_SUP_DECAY) THEN
  ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE] THEN
  DISCH_THEN(X_CHOOSE_TAC `cvf:real`) THEN
  SUBGOAL_THEN `measure_carrier
    (mhaar:((I->real)#(I->complex))measure_space) =
      ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
                left_invariant_measure (ring_additive_group(mixed_shape_ring
                    (rpl:I->bool) (cpl:I->bool))) mhaar`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring
       (rpl:I->bool) (cpl:I->bool)))
                  (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
                    (mhaar:((I->real)#(I->complex))measure_space)` THEN
    SIMP_TAC[haar_measure; radon_measure;
      TOPSPACE_MIXED_SHAPE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(mhaar:((I->real)#(I->complex))measure_space)`;
      `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []`]
         CBDRST_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(mhaar:((I->real)#(I->complex))measure_space)`;
      `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) [e]`]
         CBDRST_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:real^1. measure_integrable
     (mhaar:((I->real)#(I->complex))measure_space) (\x.
       (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []
           (RESTRICTION ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v + drop
            (t:real^1) * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop t) * SND e v))) /\
               measure_integral mhaar (\x. d [] (RESTRICTION
                 ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v + drop
            (t:real^1) * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop t) * SND e v))) =
               measure_integral mhaar (d [])`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real^1` THEN
    SUBGOAL_THEN `(RESTRICTION ((rpl:I->bool))
          (\v. drop (t:real^1) * FST
            (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. Cx(drop t) * SND e v)) IN ring_carrier(mixed_shape_ring
              (rpl:I->bool) (cpl:I->bool))`
    ASSUME_TAC THENL
     [REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                  REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS;
                  cartesian_product; IN_ELIM_THM; IN_UNIV;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_additive_group(mixed_shape_ring (rpl:I->bool)
        (cpl:I->bool))`;
      `(mhaar:((I->real)#(I->complex))measure_space)`;
                   `(RESTRICTION ((rpl:I->bool))
          (\v. drop (t:real^1) * FST
            (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. Cx(drop t) * SND e v))`;
            `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                complex) []`]
                CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
      [`(mhaar:((I->real)#(I->complex))measure_space)`; `\x.
        (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []
            (RESTRICTION
            ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v + drop
            (t:real^1) * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop t) * SND e v))`;
                   `\x.
                     (d:((I->real)#(I->complex))list->(I->real)#(I->
                         complex)->complex) []
                         (group_mul
                      (ring_additive_group(mixed_shape_ring (rpl:I->bool)
                          (cpl:I->bool)))
                      (RESTRICTION ((rpl:I->bool))
          (\v. drop (t:real^1) * FST
            (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. Cx(drop t) * SND e v)) x)`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN X_GEN_TAC
       `y:(I->real)#(I->complex)` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `y:(I->real)#(I->complex)`;
        `e:(I->real)#(I->complex)`; `t:real^1`]
             CBDRST_MIXED_PATH_RING_ADD) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(mhaar:((I->real)#(I->complex))measure_space)`;
     `\(t:real^1) (x:(I->real)#(I->complex)).
       (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []
           (RESTRICTION ((rpl:I->bool))
          (\v. FST (x:(I->real)#(I->complex)) v + drop
            (t:real^1) * FST (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool))
          (\v. SND x v + Cx(drop t) * SND e v))`;
            `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->
                complex) [e]`;
    `\x:(I->real)#(I->complex). ((cvf:real) * (&1 +
      sup({abs(FST (e:(I->real)#(I->complex)) v) | v IN
        (rpl:I->bool)} UNION
            {norm(SND e w) | w IN (cpl:I->bool)})) pow n0) *
                 inv((&1 + sup({abs(FST
                   (x:(I->real)#(I->complex)) v) | v IN
                     (rpl:I->bool)} UNION
            {norm(SND x w) | w IN (cpl:I->bool)})) pow n0)`;
    `vec 0:real^1`; `&1:real`] HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDRST_MIXED_SUP_POW_INV_INTEGRABLE THEN ASM_REWRITE_TAC[]
        THEN
      EXPAND_TAC "n0" THEN ARITH_TAC;
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDRST_MIXED_PATH_LIPSCHITZ THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`[]:((I->real)#(I->complex))list`;
         `e:(I->real)#(I->complex)`;
           `x:(I->real)#(I->complex)`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  EXISTS_TAC `\t:real^1. measure_integral
    (mhaar:((I->real)#(I->complex))measure_space)
      ((d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) [])`
          THEN
  EXISTS_TAC `vec 0:real^1` THEN
  ASM_REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST]);;

let CBDRST_MIXED_FOURIER_TOWER_DUAL = prove
 (`!(rpl:I->bool) (cpl:I->bool) mhaar (gvf:(I->real)#(I->complex)->complex)
   (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
       (e:(I->real)#(I->complex))
       (y:(I->real)#(I->complex)).
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
       (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
     (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mhaar /\
   d [] = gvf /\
   (!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
       /\ x IN
     ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
      ==> ((\t. d l (RESTRICTION ((rpl:I->bool)) (\v. FST
        (x:(I->real)#(I->complex)) v + drop t * FST
          (e:(I->real)#(I->complex)) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
          SND e v)))
           has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
   (!l n v. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool))
      ==> (v IN (rpl:I->bool) ==> abs(FST x v) pow n * norm(d l x)
        <= b) /\
          (v IN (cpl:I->bool) ==> norm(SND x v) pow n * norm(d l
            x) <= b)) /\
   e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
   ==> measure_integral mhaar (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
     ((rpl:I->bool)) (\v. FST x v * FST
       (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:(I->real)#(I->complex)) v))))) * d [e] x) =
       Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v. FST e
         v * FST (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
         (y:(I->real)#(I->complex)) v))) * measure_integral
           mhaar (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v.
             FST
               x v * FST
               (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:(I->real)#(I->complex)) v))))) * gvf x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
      Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
        (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:(I->real)#(I->complex)) v)))))`;
           `\e:(I->real)#(I->complex). --(Cx(&2 * pi) * ii *
             Cx(sum ((rpl:I->bool)) (\v. FST e v * FST
               (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
         (y:(I->real)#(I->complex)) v))))`;
    `gvf:(I->real)#(I->complex)->complex`;
      `d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`]
          CBDRST_MIXED_SCHWARTZ_WEIGHT_TOWER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CBDRST_NORM_CEXP_TRACE_CHAR] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[] CBDRST_MIXED_TRACE_PATH;
      CBDRST_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex` (fun
        th ->
    MP_TAC(CONJUNCT1 th) THEN MP_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    STRIP_ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN `!l. measure_integrable mhaar
    ((dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l)`
        ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
     `mhaar:((I->real)#(I->complex))measure_space`;
       `(dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) l`]
      CBDRST_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `mhaar:((I->real)#(I->complex))measure_space`;
      `(dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []`;
          `dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex`;
              `e:(I->real)#(I->complex)`]
    CBDRST_MIXED_TOWER_INTEGRAL_DERIVATIVE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(fun h1 -> DISCH_THEN(fun h0 ->
    SUBGOAL_THEN `(\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
      ((rpl:I->bool)) (\v. FST x v * FST
        (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:(I->real)#(I->complex)) v))))) *
           (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
               [e] x) =
                  (\x.
                    (dh:((I->real)#(I->complex))list->(I->real)#(I->
                        complex)->complex) [e] x -
                        --(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v. FST
                            e v * FST
                            (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
         (y:(I->real)#(I->complex)) v)))) * dh [] x) /\
                  (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum
                    ((rpl:I->bool)) (\v. FST x v * FST
                      (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
         (y:(I->real)#(I->complex)) v))))) *
           (gvf:(I->real)#(I->complex)->complex) x) = dh []`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[h0; SPEC `e:(I->real)#(I->complex)` h1;
       FUN_EQ_THM] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC])) THEN
  MP_TAC(BETA_RULE(ISPECL
    [`mhaar:((I->real)#(I->complex))measure_space`;
      `(dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
          [e]`;
    `\x:(I->real)#(I->complex). --(Cx(&2 * pi) * ii * Cx(sum
      ((rpl:I->bool)) (\v. FST e v * FST
        (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
         (y:(I->real)#(I->complex)) v)))) *
           (dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)
               [] x`]
               MEASURE_INTEGRAL_SUB)) THEN
  MP_TAC(ISPECL [`mhaar:((I->real)#(I->complex))measure_space`;
    `(dh:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex) []`;
        `--(Cx(&2 * pi) * ii * Cx(sum
        ((rpl:I->bool)) (\v. FST e v * FST
          (y:(I->real)#(I->complex)) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND
         (y:(I->real)#(I->complex)) v))))`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let CBDRST_MSI_SQNORM = prove
 (`!a b s. norm(a + Cx s * b) pow 2 =
           norm a pow 2 + &2 * s * Re(a * cnj b) + s pow 2 * norm b pow 2`,
  REWRITE_TAC[COMPLEX_SQNORM; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX;
              complex_mul; RE; IM; cnj] THEN REAL_ARITH_TAC);;

let CBDRST_MSI_GAU_PATH = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:(I->real)#(I->complex)) e.
     mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)
     ==> ((\t. (\y:(I->real)#(I->complex).
                 Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST y v
                   pow 2) +
                                 sum ((cpl:I->bool))
                                     (\v. &2 * norm(SND y v) pow 2))))))
               (RESTRICTION ((rpl:I->bool))
                  (\v. FST x v + drop t * FST e v),
                RESTRICTION ((cpl:I->bool))
                  (\v. SND x v + Cx(drop t) * SND e v)))
          has_vector_derivative
          (Cx(--(&2 * pi) *
              (sum ((rpl:I->bool)) (\v. FST x v * FST e v) +
               sum ((cpl:I->bool))
                   (\v. &2 * Re(SND x v * cnj(SND e v))))) *
           Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2) +
                           sum ((cpl:I->bool))
                               (\v. &2 * norm(SND x v) pow 2)))))))
         (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `A = sum ((rpl:I->bool)) (\v. FST x v pow 2) +
                  sum ((cpl:I->bool))
                      (\v. &2 * norm(SND
                        (x:(I->real)#(I->complex)) v) pow
                        2)` THEN
  ABBREV_TAC `B = sum ((rpl:I->bool)) (\v. FST x v * FST e
    v) +
                  sum ((cpl:I->bool))
                      (\v. &2 * Re(SND
                        (x:(I->real)#(I->complex)) v *
                        cnj(SND e v)))` THEN
  ABBREV_TAC `cvf = sum ((rpl:I->bool)) (\v. FST e v pow 2) +
                  sum ((cpl:I->bool))
                      (\v. &2 * norm(SND
                        (e:(I->real)#(I->complex)) v) pow
                        2)` THEN
  SUBGOAL_THEN
   `!s. sum ((rpl:I->bool))
          (\v. RESTRICTION ((rpl:I->bool))
                 (\v. FST (x:(I->real)#(I->complex)) v + s *
                   FST e v) v pow 2) +
        sum ((cpl:I->bool))
          (\v. &2 * norm(RESTRICTION ((cpl:I->bool))
                 (\v. SND x v + Cx s * SND e v) v) pow 2) =
        A + &2 * s * B + s pow 2 * cvf`
  ASSUME_TAC THENL
   [GEN_TAC THEN MAP_EVERY EXPAND_TAC ["A"; "B"; "cvf"] THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_MUL_ASSOC] THEN
    REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(a:real) = c + e + gvf /\ b = d + f + h ==> a + b = (c + d) + (e + f) +
       (gvf + h)`) THEN
    CONJ_TAC THEN ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; CBDRST_MSI_SQNORM] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN
   `(\t:real^1. Cx(exp(--(pi * (A + &2 * drop t * B + drop t pow 2 * cvf))))) =
    (\t. (\z. cexp(--(Cx pi * (Cx A + Cx(&2) * z * Cx B + z pow 2 * Cx cvf))))
         (Cx(drop t)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CX_EXP; CX_NEG; CX_MUL; CX_ADD; CX_POW];
     ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN REWRITE_TAC[DROP_VEC] THEN CONV_TAC
    NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `Cx A + Cx(&2) * Cx(&0) * Cx B + Cx(&0) pow 2 * Cx cvf = Cx A`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[CX_EXP; CX_NEG; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let CBDRST_MSI_EXP_POLY = prove
 (`!N. ?b. !q. &0 <= q ==> (&1 + q) pow N * exp(--(pi * q)) <= b`,
  GEN_TAC THEN EXISTS_TAC `(&2 * (&N + &1) / pi + &1) pow N` THEN
  X_GEN_TAC `q:real` THEN DISCH_TAC THEN
  ABBREV_TAC `kvf = &2 * (&N + &1) / pi + &1` THEN
  ABBREV_TAC `x = pi * q / (&2 * (&N + &1))` THEN
  SUBGOAL_THEN `&0 < pi /\ &0 < &2 * (&N + (&1:real))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PI_POS] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= (kvf:real) /\ q = (&2 * (&N + &1) / pi) * x`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["kvf"; "x"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) ==> &1 <= a + &1`) THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS;
        REAL_LE_ADD];
      UNDISCH_TAC `&0 < pi` THEN UNDISCH_TAC `&0 < &2 * (&N + (&1:real))` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (x:real)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 + q <= kvf * exp x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(kvf:real) * (&1 + x)` THEN
     CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [th]) THEN
      EXPAND_TAC "kvf" THEN
      SUBGOAL_THEN `&0 <= &2 * (&N + &1) / pi` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POS;
         REAL_LE_ADD]; ALL_TAC] THEN
      UNDISCH_TAC `&0 <= (x:real)` THEN
      SPEC_TAC(`&2 * (&N + &1) / pi`,`a:real`) THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (a:real) /\ &0 <= x ==> &1 + a * x <= (a
        + &1) * (&1 + x)`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_EXP_LE_X] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `kvf pow N * exp(&N * x) * exp(--(pi * q))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_N; GSYM REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_EXP_ADD; GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) <= b ==> a + --b <= &0`) THEN
    SUBGOAL_THEN `&N * x = (pi * q) * (&N / (&2 * (&N + &1)))`
      SUBST1_TAC THENL
     [EXPAND_TAC "x" THEN UNDISCH_TAC `&0 < &2 * (&N + (&1:real))` THEN
      CONV_TAC REAL_FIELD; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC]]);;

let CBDRST_MSI_CLOSURE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (gvf:(I->real)#(I->complex)->complex) s.
     gvf IN s /\
     (!f e. f IN s
            ==> ?f'. f' IN s /\
                     !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
                         (cpl:I->bool))
                         ==> ((\t. f (RESTRICTION ((rpl:I->bool))
                                        (\v. FST x v + drop t * FST e v),
                                      RESTRICTION ((cpl:I->bool))
                                        (\v. SND x v + Cx(drop t) * SND e v)))
                              has_vector_derivative f' x) (at (vec 0))) /\
     (!f n v. f IN s
              ==> ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
                  (cpl:I->bool))
                          ==> (v IN (rpl:I->bool)
                               ==> abs(FST x v) pow n * norm(f x) <= b) /\
                              (v IN (cpl:I->bool)
                               ==> norm(SND x v) pow n * norm(f x) <= b))
     ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) gvf`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    ASSUME_TAC)) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `D:((I->real)#(I->complex)->complex)->
      (I->real)#(I->complex)->
      (I->real)#(I->complex)->complex`) THEN
  REWRITE_TAC[mixed_shape_schwartz] THEN
  MP_TAC(prove_recursive_functions_exist list_RECURSION
   `(d:((I->real)#(I->complex))list->
       (I->real)#(I->complex)->complex) [] = gvf /\
    (!e l. d (CONS e l) = D (d l) e)`) THEN
  DISCH_THEN(X_CHOOSE_THEN
   `d:((I->real)#(I->complex))list->
      (I->real)#(I->complex)->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `d:((I->real)#(I->complex))list->
      (I->real)#(I->complex)->complex` THEN
  SUBGOAL_THEN
   `!l. (d:((I->real)#(I->complex))list->
          (I->real)#(I->complex)->complex) l IN s`
  ASSUME_TAC THENL [LIST_INDUCT_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let cbdrst_lst_tac = GEN_TAC THEN STRIP_TAC THEN
  REPEAT(CONJ_TAC ORELSE FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE FIRST_ASSUM
    MATCH_MP_TAC);;

let CBDRST_MSI_GPOL_DERIV = prove
 (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
     (cpl:I->bool) ==>
   !h:(I->real)#(I->complex)->complex.
   (!svf:((I->real)#(I->complex)->complex)->bool.
   ((\x:(I->real)#(I->complex). Cx(exp(--(pi * (sum
   ((rpl:I->bool)) (\v. FST x v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) IN svf /\
   (!p q. p IN svf /\ q IN svf ==> (\x. p x + q x) IN svf) /\ (!c:complex p. p
     IN svf
   ==> (\x. c * p x) IN svf) /\ (!f:(I->real)#(I->complex) p. p
   IN svf ==> (\x. Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
   f v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND f v))) *
   p x) IN svf)) ==> h IN svf) ==> (!e:(I->real)#(I->complex).
   ?h1:(I->real)#(I->complex)->complex.
   (!svf:((I->real)#(I->complex)->complex)->bool.
   ((\x:(I->real)#(I->complex). Cx(exp(--(pi * (sum
   ((rpl:I->bool)) (\v. FST x v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) IN svf /\
   (!p q. p IN svf /\ q IN svf ==> (\x. p x + q x) IN svf) /\ (!c:complex p. p
     IN svf
   ==> (\x. c * p x) IN svf) /\ (!f:(I->real)#(I->complex) p. p
   IN svf ==> (\x. Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
   f v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND f v))) *
   p x) IN svf)) ==> h1 IN svf) /\ (!x:(I->real)#(I->complex). x
   IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> ((\t. h
       (RESTRICTION
   ((rpl:I->bool)) (\v. FST x v + drop t * FST e v),
   RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND e
   v))) has_vector_derivative h1 x) (at (vec 0))))`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC
    `{h:(I->real)#(I->complex)->complex |
    (!svf:((I->real)#(I->complex)->complex)->bool.
    ((\x:(I->real)#(I->complex). Cx(exp(--(pi * (sum
    ((rpl:I->bool)) (\v. FST x v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) IN svf /\
    (!p q. p IN svf /\ q IN svf ==> (\x. p x + q x) IN svf) /\ (!c:complex p.
      p IN
    svf ==> (\x. c * p x) IN svf) /\ (!f:(I->real)#(I->complex)
    p. p IN svf ==> (\x. Cx(sum ((rpl:I->bool)) (\v. FST x v
    * FST f v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND f
    v))) * p x) IN svf)) ==> h IN svf) /\
    (!e:(I->real)#(I->complex).
    ?h1:(I->real)#(I->complex)->complex.
    (!svf:((I->real)#(I->complex)->complex)->bool.
    ((\x:(I->real)#(I->complex). Cx(exp(--(pi * (sum
    ((rpl:I->bool)) (\v. FST x v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) IN svf /\
    (!p q. p IN svf /\ q IN svf ==> (\x. p x + q x) IN svf) /\ (!c:complex p.
      p IN
    svf ==> (\x. c * p x) IN svf) /\ (!f:(I->real)#(I->complex)
    p. p IN svf ==> (\x. Cx(sum ((rpl:I->bool)) (\v. FST x v
    * FST f v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND f
    v))) * p x) IN svf)) ==> h1 IN svf) /\
    (!x:(I->real)#(I->complex). x IN
    ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> ((\t. h
        (RESTRICTION
    ((rpl:I->bool)) (\v. FST x v + drop t * FST e v),
    RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND e
    v))) has_vector_derivative h1 x) (at (vec 0))))}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `p ==> (p ==> q /\ r) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC]] THENL
  [CONJ_TAC THENL [cbdrst_lst_tac; ALL_TAC] THEN
   X_GEN_TAC `e:(I->real)#(I->complex)` THEN
   EXISTS_TAC `\x:(I->real)#(I->complex). Cx(--(&2 * pi)) *
     (Cx(sum ((rpl:I->bool)) (\v. FST x v * FST (FST
     (e:(I->real)#(I->complex)), \v. cnj(SND e v)) v) + sum
     ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND (FST
     (e:(I->real)#(I->complex)), \v. cnj(SND e v)) v))) *
     Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow
     2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow
     2))))))` THEN
   CONJ_TAC THENL [cbdrst_lst_tac; ALL_TAC] THEN
   X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
   MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `x:(I->real)#(I->complex)`;
     `e:(I->real)#(I->complex)`] CBDRST_MSI_GAU_PATH) THEN
   ASM_REWRITE_TAC[] THEN BETA_TAC THEN
   REWRITE_TAC[FST; SND; CX_MUL; COMPLEX_MUL_ASSOC] THEN BETA_TAC THEN
   DISCH_THEN ACCEPT_TAC;
   MAP_EVERY X_GEN_TAC [`p:(I->real)#(I->complex)->complex`;
     `q:(I->real)#(I->complex)->complex`] THEN STRIP_TAC THEN
   CONJ_TAC THENL [cbdrst_lst_tac; ALL_TAC] THEN X_GEN_TAC
     `e:(I->real)#(I->complex)` THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN
     `q1:(I->real)#(I->complex)->complex` STRIP_ASSUME_TAC o
     SPEC `e:(I->real)#(I->complex)`) THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN
     `p1:(I->real)#(I->complex)->complex` STRIP_ASSUME_TAC o
     SPEC `e:(I->real)#(I->complex)`) THEN
   EXISTS_TAC `\x:(I->real)#(I->complex).
     (p1:(I->real)#(I->complex)->complex) x + q1 x` THEN
   CONJ_TAC THENL [cbdrst_lst_tac; ALL_TAC] THEN
   REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC
     HAS_VECTOR_DERIVATIVE_ADD THEN
   ASM_SIMP_TAC[];
   MAP_EVERY X_GEN_TAC [`c:complex`;
     `p:(I->real)#(I->complex)->complex`] THEN STRIP_TAC THEN
   CONJ_TAC THENL [cbdrst_lst_tac; ALL_TAC] THEN X_GEN_TAC
     `e:(I->real)#(I->complex)` THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN
     `p1:(I->real)#(I->complex)->complex` STRIP_ASSUME_TAC o
     SPEC `e:(I->real)#(I->complex)`) THEN
   EXISTS_TAC `\x:(I->real)#(I->complex). (c:complex) *
     (p1:(I->real)#(I->complex)->complex) x` THEN
   CONJ_TAC THENL [cbdrst_lst_tac; ALL_TAC] THEN
   REPEAT STRIP_TAC THEN BETA_TAC THEN
   MATCH_MP_TAC CBDRST_COMPLEX_LMUL_HAS_VECTOR_DERIVATIVE_AT THEN
     ASM_SIMP_TAC[];
   MAP_EVERY X_GEN_TAC [`f:(I->real)#(I->complex)`;
     `p:(I->real)#(I->complex)->complex`] THEN STRIP_TAC THEN
   CONJ_TAC THENL [cbdrst_lst_tac; ALL_TAC] THEN X_GEN_TAC
     `e:(I->real)#(I->complex)` THEN
   FIRST_X_ASSUM(X_CHOOSE_THEN
     `p1:(I->real)#(I->complex)->complex` STRIP_ASSUME_TAC o
     SPEC `e:(I->real)#(I->complex)`) THEN
   EXISTS_TAC `\x:(I->real)#(I->complex). Cx(sum
     ((rpl:I->bool)) (\v. FST x v * FST f v) + sum
     ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND f v))) * p1 x +
     Cx(sum ((rpl:I->bool)) (\v. FST e v * FST f v) + sum
     ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND f v))) * p x` THEN
   CONJ_TAC THENL [cbdrst_lst_tac; ALL_TAC] THEN
   X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
     BETA_TAC THEN
   MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                  `\t. Cx(sum ((rpl:I->bool)) (\v. FST
                    (RESTRICTION ((rpl:I->bool)) (\v. FST
                    (x:(I->real)#(I->complex)) v + drop t *
                    FST (e:(I->real)#(I->complex)) v),
                    RESTRICTION ((cpl:I->bool)) (\v. SND
                    (x:(I->real)#(I->complex)) v + Cx(drop t)
                    * SND (e:(I->real)#(I->complex)) v)) v *
                    FST (f:(I->real)#(I->complex)) v) + sum
                    ((cpl:I->bool)) (\v. &2 * Re(SND (RESTRICTION
                    ((rpl:I->bool)) (\v. FST
                    (x:(I->real)#(I->complex)) v + drop t *
                    FST (e:(I->real)#(I->complex)) v),
                    RESTRICTION ((cpl:I->bool)) (\v. SND
                    (x:(I->real)#(I->complex)) v + Cx(drop t)
                    * SND (e:(I->real)#(I->complex)) v)) v *
                    SND (f:(I->real)#(I->complex)) v)))`;
                    `\t. (p:(I->real)#(I->complex)->complex)
                    (RESTRICTION ((rpl:I->bool)) (\v. FST x
                    v + drop t * FST e v), RESTRICTION
                    ((cpl:I->bool)) (\v. SND x v + Cx(drop t) *
                    SND e v))`;
                  `Cx(sum ((rpl:I->bool)) (\v. FST e v *
                    FST f v) + sum ((cpl:I->bool)) (\v. &2 *
                    Re(SND e v * SND f v)))`;
                    `(p1:(I->real)#(I->complex)->complex) x`;
                    `vec 0:real^1`]
     HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
   ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; CBDRST_MIXED_PATH_AT_0;
     CBDRST_MIXED_TRACE_PATH;
                REWRITE_RULE[FST; SND] CBDRST_MIXED_TRACE_PATH;
                CBDRST_CX_AFFINE_HAS_VECTOR_DERIVATIVE; DROP_VEC;
                  REAL_MUL_LZERO;
                REAL_ADD_RID]]);;

let CBDRST_MSI_COORD_BOUND = prove
 (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
     (cpl:I->bool) ==> !x:(I->real)#(I->complex).
   &0 <= (sum ((rpl:I->bool)) (\v. FST
   (x:(I->real)#(I->complex)) v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND
   (x:(I->real)#(I->complex)) v) pow 2)) /\ (!v. v IN
   (rpl:I->bool) ==> abs(FST x v) <= &1 + (sum ((rpl:I->bool)) (\v. FST
       (x:(I->real)#(I->complex)) v pow 2) +
   sum ((cpl:I->bool)) (\v. &2 * norm(SND
   (x:(I->real)#(I->complex)) v) pow 2))) /\ (!v. v IN
   (cpl:I->bool) ==> norm(SND x v) <= &1 + (sum
   ((rpl:I->bool)) (\v. FST
   (x:(I->real)#(I->complex)) v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND
   (x:(I->real)#(I->complex)) v) pow 2)))`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sum ((rpl:I->bool)) (\v. FST
    (x:(I->real)#(I->complex)) v pow 2) /\ &0 <= sum
    ((cpl:I->bool)) (\v. &2 * norm(SND
    (x:(I->real)#(I->complex)) v) pow 2)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
    ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LE_MUL; REAL_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    SUBGOAL_THEN `FST (x:(I->real)#(I->complex)) v pow 2 <=
      sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2)` MP_TAC THENL
     [MP_TAC(ISPECL [`\v:I. FST
       (x:(I->real)#(I->complex)) v pow 2`;
                     `(rpl:I->bool)`; `v:I`]
                       SUM_DELETE) THEN
      MP_TAC(ISPECL [`\v:I. FST
        (x:(I->real)#(I->complex)) v pow 2`;
                     `(rpl:I->bool) DELETE v`] (GEN_ALL
                       SUM_POS_LE)) THEN
      ASM_SIMP_TAC[FINITE_DELETE; REAL_LE_POW_2] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `FST (x:(I->real)#(I->complex)) v`
      REAL_POW2_ABS) THEN
    MP_TAC(SPEC `abs(FST (x:(I->real)#(I->complex)) v) - &1`
      REAL_LE_SQUARE) THEN
    MP_TAC(SPEC `FST (x:(I->real)#(I->complex)) v`
      REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&2 * norm(SND (x:(I->real)#(I->complex)) v)
      pow 2 <= sum ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2)` MP_TAC THENL
     [MP_TAC(ISPECL [`\v:I. &2 * norm(SND
       (x:(I->real)#(I->complex)) v) pow 2`;
                     `(cpl:I->bool)`; `v:I`]
                       SUM_DELETE) THEN
      MP_TAC(ISPECL [`\v:I. &2 * norm(SND
        (x:(I->real)#(I->complex)) v) pow 2`;
                     `(cpl:I->bool) DELETE v`] (GEN_ALL
                       SUM_POS_LE)) THEN
      ASM_SIMP_TAC[FINITE_DELETE; REAL_LE_POW_2; REAL_LE_MUL; REAL_POS] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `norm(SND (x:(I->real)#(I->complex)) v) - &1`
      REAL_LE_SQUARE) THEN
    MP_TAC(SPEC `norm(SND (x:(I->real)#(I->complex)) v)`
      REAL_LE_SQUARE) THEN
    MP_TAC(ISPEC `SND (x:(I->real)#(I->complex)) v`
      NORM_POS_LE) THEN ASM_REAL_ARITH_TAC]);;

let CBDRST_MSI_TR_BOUND = prove
 (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
     (cpl:I->bool) ==> !f:(I->real)#(I->complex).
   ?c. &0 <= c /\ !x:(I->real)#(I->complex). abs(sum
   ((rpl:I->bool)) (\v. FST x v * FST f v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND f v))) <= c * (&1 +
   (sum ((rpl:I->bool)) (\v. FST x v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                  REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `(sum ((rpl:I->bool)) (\v. abs(FST
    (f:(I->real)#(I->complex)) v)) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND
    (f:(I->real)#(I->complex)) v)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_LE_MUL; REAL_POS; NORM_POS_LE];
      ALL_TAC] THEN
  X_GEN_TAC `x:(I->real)#(I->complex)` THEN
  MP_TAC(SPEC `x:(I->real)#(I->complex)` (MATCH_MP
    CBDRST_MSI_COORD_BOUND (ASSUME `mixed_shape_admissible (rpl:I->bool)
        (cpl:I->bool)`))) THEN
  STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum ((rpl:I->bool)) (\v. abs(FST
    (x:(I->real)#(I->complex)) v * FST
    (f:(I->real)#(I->complex)) v)) + sum
    ((cpl:I->bool)) (\v. abs(&2 * Re(SND
    (x:(I->real)#(I->complex)) v * SND
    (f:(I->real)#(I->complex)) v)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `abs(a:real) <= a' /\ abs b <= b' ==> abs(a + b)
     <= a' + b'`) THEN
    CONJ_TAC THEN MATCH_MP_TAC SUM_ABS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= c1 * q /\ b <= c2 * q ==> a + b <= (c1 + c2)
    * q:real`) THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN CONJ_TAC THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    BETA_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN GEN_REWRITE_TAC RAND_CONV
     [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_ABS_POS];
    TRANS_TAC REAL_LE_TRANS `&2 * norm(SND
      (x:(I->real)#(I->complex)) v) * norm(SND
      (f:(I->real)#(I->complex)) v)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; GSYM COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[COMPLEX_NORM_GE_RE_IM;
        REAL_POS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`norm(SND (x:(I->real)#(I->complex)) v)`;
      `&1 + (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))`; `norm(SND
      (f:(I->real)#(I->complex)) v)`]
      REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC]);;

let CBDRST_MSI_GPOL_BOUND = prove
 (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
     (cpl:I->bool) ==>
   !h:(I->real)#(I->complex)->complex.
   (!svf:((I->real)#(I->complex)->complex)->bool.
   ((\x:(I->real)#(I->complex). Cx(exp(--(pi * (sum
   ((rpl:I->bool)) (\v. FST x v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) IN svf /\
   (!p q. p IN svf /\ q IN svf ==> (\x. p x + q x) IN svf) /\ (!c:complex p. p
     IN svf
   ==> (\x. c * p x) IN svf) /\ (!f:(I->real)#(I->complex) p. p
   IN svf ==> (\x. Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
   f v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND f v))) *
   p x) IN svf)) ==> h IN svf) ==> (?c N. &0 <= c /\
   !x:(I->real)#(I->complex). norm(h x) <= c * (&1 + (sum
   ((rpl:I->bool)) (\v. FST x v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2))) pow N *
   exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2) +
   sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!c a b e:real. &0 <= c /\ a <= b /\ &0 <= e ==> c * a * e <=
    c * b * e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
     ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:(I->real)#(I->complex). &1 <= &1 + (sum
    ((rpl:I->bool)) (\v. FST
    (x:(I->real)#(I->complex)) v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND
    (x:(I->real)#(I->complex)) v) pow 2)) /\ &0 <= exp(--(pi
    * (sum ((rpl:I->bool)) (\v. FST
    (x:(I->real)#(I->complex)) v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND
    (x:(I->real)#(I->complex)) v) pow 2))))` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(SPEC `x:(I->real)#(I->complex)` (MATCH_MP
      CBDRST_MSI_COORD_BOUND (ASSUME `mixed_shape_admissible (rpl:I->bool)
          (cpl:I->bool)`))) THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC
    `{h:(I->real)#(I->complex)->complex | ?c N. &0 <= c /\
    !x:(I->real)#(I->complex). norm(h x) <= c * (&1 + (sum
    ((rpl:I->bool)) (\v. FST x v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2))) pow N *
    exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2) +
    sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2))))}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC]] THENL
  [MAP_EVERY EXISTS_TAC [`&1:real`; `0`] THEN BETA_TAC THEN
   REWRITE_TAC[real_pow; REAL_MUL_LID; COMPLEX_NORM_CX; REAL_ABS_EXP;
     REAL_POS;
               REAL_LE_REFL];
   MAP_EVERY X_GEN_TAC [`p:(I->real)#(I->complex)->complex`;
     `q:(I->real)#(I->complex)->complex`] THEN
   DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `c2:real` (X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC))) THEN
   MAP_EVERY EXISTS_TAC [`c1 + c2:real`; `N1 + N2:num`] THEN
   ASM_SIMP_TAC[REAL_LE_ADD] THEN X_GEN_TAC
     `x:(I->real)#(I->complex)` THEN BETA_TAC THEN
   TRANS_TAC REAL_LE_TRANS
     `norm((p:(I->real)#(I->complex)->complex) x) +
     norm((q:(I->real)#(I->complex)->complex) x)` THEN
   REWRITE_TAC[NORM_TRIANGLE] THEN
   TRANS_TAC REAL_LE_TRANS
    `c1 * (&1 + (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))) pow N1 *
      exp(--(pi * (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2)))) + c2 * (&1 +
      (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))) pow N2 *
      exp(--(pi * (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))))` THEN
   CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   MATCH_MP_TAC(REAL_ARITH `a <= c1 * m * e /\ b <= c2 * m * e
     ==> a + b <= (c1 + c2) * m * e:real`) THEN
   CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
   ASM_SIMP_TAC[REAL_POW_MONO; LE_ADD; LE_ADDR];
   MAP_EVERY X_GEN_TAC [`c:complex`;
     `p:(I->real)#(I->complex)->complex`] THEN
   DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `N1:num`
     STRIP_ASSUME_TAC)) THEN
   MAP_EVERY EXISTS_TAC [`norm(c:complex) * c1`; `N1:num`] THEN
   ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE] THEN X_GEN_TAC
     `x:(I->real)#(I->complex)` THEN BETA_TAC THEN
   REWRITE_TAC[COMPLEX_NORM_MUL; GSYM REAL_MUL_ASSOC] THEN
   MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
   MAP_EVERY X_GEN_TAC [`f:(I->real)#(I->complex)`;
     `p:(I->real)#(I->complex)->complex`] THEN
   DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `N1:num`
     STRIP_ASSUME_TAC)) THEN
   MP_TAC(SPEC `f:(I->real)#(I->complex)` (MATCH_MP
     CBDRST_MSI_TR_BOUND (ASSUME `mixed_shape_admissible (rpl:I->bool)
         (cpl:I->bool)`))) THEN
   DISCH_THEN(X_CHOOSE_THEN `cf:real` STRIP_ASSUME_TAC) THEN
   MAP_EVERY EXISTS_TAC [`cf * c1:real`; `SUC N1`] THEN
   ASM_SIMP_TAC[REAL_LE_MUL] THEN X_GEN_TAC
     `x:(I->real)#(I->complex)` THEN BETA_TAC THEN
   REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; real_pow] THEN
   TRANS_TAC REAL_LE_TRANS
    `(cf * (&1 + (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2)))) * (c1 * (&1 +
      (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))) pow N1 *
      exp(--(pi * (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2)))))` THEN
   CONJ_TAC THENL
    [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE];
     REAL_ARITH_TAC]]);;

let CBDRST_MSI_GAU_SCHWARTZ = prove
 (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible (rpl:I->bool)
     (cpl:I->bool) ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
   (\y:(I->real)#(I->complex). Cx(exp(--(pi * (sum
   ((rpl:I->bool)) (\v. FST y v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2))))))`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CBDRST_MSI_CLOSURE THEN
  EXISTS_TAC `{h:(I->real)#(I->complex)->complex |
    !svf:((I->real)#(I->complex)->complex)->bool.
    ((\x:(I->real)#(I->complex). Cx(exp(--(pi * (sum
    ((rpl:I->bool)) (\v. FST x v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) IN svf /\
    (!p q. p IN svf /\ q IN svf ==> (\x. p x + q x) IN svf) /\ (!c:complex p.
      p IN
    svf ==> (\x. c * p x) IN svf) /\ (!f:(I->real)#(I->complex)
    p. p IN svf ==> (\x. Cx(sum ((rpl:I->bool)) (\v. FST x v
    * FST f v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND f
    v))) * p x) IN svf)) ==> h IN svf}` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [cbdrst_lst_tac;
    MAP_EVERY X_GEN_TAC [`f:(I->real)#(I->complex)->complex`;
      `e:(I->real)#(I->complex)`] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPEC
      `e:(I->real)#(I->complex)` (MATCH_MP (MATCH_MP
      CBDRST_MSI_GPOL_DERIV
      (ASSUME `mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)`)) th)))
          THEN
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`f:(I->real)#(I->complex)->complex`;
      `n:num`; `v:I`] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP (MATCH_MP CBDRST_MSI_GPOL_BOUND
      (ASSUME `mixed_shape_admissible (rpl:I->bool) (cpl:I->bool)`)) th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `N:num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC `n + N:num` CBDRST_MSI_EXP_POLY) THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `c * b:real` THEN
    X_GEN_TAC `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
    MP_TAC(SPEC `x:(I->real)#(I->complex)` (MATCH_MP
      CBDRST_MSI_COORD_BOUND (ASSUME `mixed_shape_admissible (rpl:I->bool)
          (cpl:I->bool)`))) THEN
    STRIP_TAC THEN CONJ_TAC THEN (DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(&1 + (sum ((rpl:I->bool))
      (\v. FST (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))) pow n * c * (&1
      + (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))) pow N *
      exp(--(pi * (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; NORM_POS_LE; REAL_POW_LE2];
        ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))) pow n * c * (&1
      + (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2))) pow N *
      exp(--(pi * (sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v pow 2) + sum
      ((cpl:I->bool)) (\v. &2 * norm(SND
      (x:(I->real)#(I->complex)) v) pow 2)))) =
                  c * ((&1 + (sum ((rpl:I->bool)) (\v. FST
                    (x:(I->real)#(I->complex)) v pow 2) + sum
                    ((cpl:I->bool)) (\v. &2 * norm(SND
                    (x:(I->real)#(I->complex)) v) pow 2)))
                    pow (n + N) * exp(--(pi * (sum ((rpl:I->bool)) (\v. FST
                    (x:(I->real)#(I->complex)) v pow 2) + sum
                    ((cpl:I->bool)) (\v. &2 * norm(SND
                    (x:(I->real)#(I->complex)) v) pow 2)))))`
                    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[])]);;

let CBDRST_MSI_CJ = prove
 (`!(rpl:I->bool) (cpl:I->bool) (e:(I->real)#(I->complex)). e IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> (FST
   (e:(I->real)#(I->complex)),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\
   (!x:(I->real)#(I->complex). (sum ((rpl:I->bool)) (\v. FST x v * FST (FST
   (e:(I->real)#(I->complex)),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND (FST
   (e:(I->real)#(I->complex)),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v))) = (sum
   ((rpl:I->bool)) (\v. FST x v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * cnj(SND e v))))) /\
   (!y:(I->real)#(I->complex). (sum ((rpl:I->bool)) (\v. FST (FST
   (e:(I->real)#(I->complex)),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v * FST y v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND (FST
   (e:(I->real)#(I->complex)),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v * SND y v))) = (sum
   ((rpl:I->bool)) (\v. FST y v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND y v * cnj(SND e v))))) /\
   (!x:(I->real)#(I->complex). (sum ((rpl:I->bool)) (\v. FST x v * FST (FST
   (e:(I->real)#(I->complex)),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * cnj(SND (FST
   (e:(I->real)#(I->complex)),RESTRICTION
   ((cpl:I->bool)) (\v. cnj(SND e v))) v)))) = (sum
   ((rpl:I->bool)) (\v. FST x v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN
    REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
                COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
                  IN_ELIM_THM;
                IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    SPEC_TAC(`e:(I->real)#(I->complex)`,`e:(I->real)#(I->complex)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN SIMP_TAC[];
    GEN_TAC THEN REWRITE_TAC[FST; SND] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION];
    GEN_TAC THEN REWRITE_TAC[FST; SND] THEN BINOP_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION; REAL_MUL_SYM;
      COMPLEX_MUL_SYM];
    GEN_TAC THEN REWRITE_TAC[FST; SND] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION; CNJ_CNJ]]);;

let CBDRST_MSI_GAU_TOWER = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex).
       mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ d [] =
   (\y:(I->real)#(I->complex). Cx(exp(--(pi * (sum
   ((rpl:I->bool)) (\v. FST y v pow 2) + sum
   ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2)))))) /\ (!l
   (e:(I->real)#(I->complex))
   (x:(I->real)#(I->complex)). e IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\ x IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> ((\t. d l
       (RESTRICTION
   ((rpl:I->bool)) (\v. FST x v + drop t * FST e v),
   RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND e
   v))) has_vector_derivative d (CONS e l) x) (at (vec 0))) ==>
   !(e:(I->real)#(I->complex))
   (x:(I->real)#(I->complex)). e IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\ x IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> d [e] x =
       Cx(--(&2 * pi) *
   (sum ((rpl:I->bool)) (\v. FST x v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * cnj(SND e v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`[]:((I->real)#(I->complex))list`;
    `e:(I->real)#(I->complex)`;
    `x:(I->real)#(I->complex)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `x:(I->real)#(I->complex)`;
    `e:(I->real)#(I->complex)`] CBDRST_MSI_GAU_PATH) THEN
    ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[VECTOR_DERIVATIVE_UNIQUE_AT]);;

let CBDRST_MSI_LMUL = prove
 (`!m (f:A->complex) a.
        measure_integral m (\x. a * f x) = a * measure_integral m f`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]; ALL_TAC] THEN
  ASM_CASES_TAC `a = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~measure_integrable m (\x:A. a * f x)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (a:complex) * (f:A->complex)
      x`;
                 `inv a:complex`]
      MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
                 ETA_AX];
    ASM_REWRITE_TAC[measure_integral] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

let CBDRST_MSI_FT_DERIV = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:((I->real)#(I->complex))measure_space)
   (y:(I->real)#(I->complex))
   (e:(I->real)#(I->complex)). mixed_shape_admissible (rpl:I->bool)
       (cpl:I->bool) /\ haar_measure
   (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
           (mhaar:((I->real)#(I->complex))measure_space) /\ y IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) /\ e IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> ((\t.
       measure_integral mhaar
   (\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
   Cx(sum ((rpl:I->bool)) (\v. FST x v * FST (RESTRICTION
   ((rpl:I->bool)) (\v. FST y v + drop t * FST e v),
   RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) * SND e
   v)) v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND
   (RESTRICTION ((rpl:I->bool)) (\v. FST y v + drop t * FST
   e v), RESTRICTION ((cpl:I->bool)) (\v. SND y v + Cx(drop t) *
   SND e v)) v))))) * Cx(exp(--(pi * (sum ((rpl:I->bool))
   (\v. FST x v pow 2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND x
   v) pow 2))))))) has_vector_derivative (Cx(--(&2 * pi) * (sum
   ((rpl:I->bool)) (\v. FST y v * FST e v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND y v * cnj(SND e v))))) *
   measure_integral mhaar (\x:(I->real)#(I->complex).
   cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v.
   FST x v * FST y v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v
   * SND y v))))) * Cx(exp(--(pi * (sum ((rpl:I->bool))
   (\v. FST x v pow 2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND x
   v) pow 2)))))))) (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier
    (mhaar:((I->real)#(I->complex))measure_space) =
    ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))` ASSUME_TAC
        THENL
   [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring
       (rpl:I->bool) (cpl:I->bool))) (mixed_shape_topology (rpl:I->bool)
           (cpl:I->bool))
     (mhaar:((I->real)#(I->complex))measure_space)` THEN
    SIMP_TAC[haar_measure; radon_measure;
      TOPSPACE_MIXED_SHAPE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`] CBDRST_MSI_GAU_SCHWARTZ) THEN
      ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `mhaar:((I->real)#(I->complex))measure_space`;
    `(\y:(I->real)#(I->complex). Cx(exp(--(pi * (sum
    ((rpl:I->bool)) (\v. FST y v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2))))))`;
    `y:(I->real)#(I->complex)`;
    `e:(I->real)#(I->complex)`]
    CBDRST_MIXED_FOURIER_HAS_VECTOR_DERIVATIVE) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[] `!f (a:complex) b n. a = b ==> (f
    has_vector_derivative a) n ==> (f has_vector_derivative b) n`) THEN
  UNDISCH_TAC `mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
    (\y:(I->real)#(I->complex). Cx(exp(--(pi * (sum
    ((rpl:I->bool)) (\v. FST y v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2))))))` THEN
    REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)`
        STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `e:(I->real)#(I->complex)`]
    CBDRST_MSI_CJ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)`]
        CBDRST_MSI_GAU_TOWER) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `mhaar:((I->real)#(I->complex))measure_space`;
    `(\y:(I->real)#(I->complex). Cx(exp(--(pi * (sum
    ((rpl:I->bool)) (\v. FST y v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2))))))`;
    `(d:((I->real)#(I->complex))list->(I->real)#(I->complex)->complex)`; `(FST
    (e:(I->real)#(I->complex)),RESTRICTION
    ((cpl:I->bool)) (\v. cnj(SND e v)))`;
    `y:(I->real)#(I->complex)`]
    CBDRST_MIXED_FOURIER_TOWER_DUAL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  TRANS_TAC EQ_TRANS `measure_integral mhaar
    (\x:(I->real)#(I->complex). ii * (cexp(--(Cx(&2 * pi) *
    ii * Cx(sum ((rpl:I->bool)) (\v. FST x v * FST y v) +
    sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND y v))))) * d
    [(FST (e:(I->real)#(I->complex)),RESTRICTION
    ((cpl:I->bool)) (\v. cnj(SND e v)))] x))` THEN CONJ_TAC THENL
   [
   MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!(m:((I->real)#(I->complex))measure_space)
     (f:(I->real)#(I->complex)->complex) gvf. (!x. x IN
     measure_carrier m ==> f x = gvf x) ==> measure_integral m f =
     measure_integral m gvf`) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC
      `x:(I->real)#(I->complex)` THEN DISCH_TAC THEN
      MATCH_MP_TAC(prove(`!(evf:complex) (T:real) (G:complex) (ddv:complex).
        ddv
      = Cx(--(&2 * pi) * T) * G ==> evf * --(Cx(&2 * pi) * ii * Cx T) * G = ii
      * evf * ddv`,
      REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CX_MUL;
        CX_NEG] THEN CONV_TAC COMPLEX_RING)) THEN
    ASM_SIMP_TAC[];

    ASM_REWRITE_TAC[CBDRST_MSI_LMUL] THEN REWRITE_TAC[CX_MUL; CX_NEG;
      COMPLEX_MUL_ASSOC] THEN
    REWRITE_TAC[COMPLEX_RING `ii * Cx(&2) * Cx pi * ii * z = (ii * ii) *
      Cx(&2) * Cx pi * z`; COMPLEX_POW_II_2; GSYM COMPLEX_POW_2] THEN
    CONV_TAC COMPLEX_RING]);;

let CBDRST_MSI_ODE = prove
 (`!(gvf:real^1->complex) (Q:real).
     (!s. (gvf has_vector_derivative (Cx(--(&2 * pi) * drop s * Q) * gvf s))
       (at
       s))
     ==> !s. gvf s = gvf (vec 0) * Cx(exp(--(pi * drop s pow 2 * Q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s:real^1. (gvf:real^1->complex) s * cexp(Cx pi * Cx(drop s)
    pow 2 * Cx Q)`;
                 `(:real^1)`] HAS_DERIVATIVE_ZERO_CONSTANT) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN ANTS_TAC THENL
   [X_GEN_TAC `s:real^1` THEN
    SUBGOAL_THEN `(\h:real^1. vec 0:complex) = (\h. drop h % vec 0)`
      SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_MUL_RZERO]; ALL_TAC] THEN
    REWRITE_TAC[GSYM has_vector_derivative] THEN
    SUBGOAL_THEN
     `vec 0:complex =
      (gvf:real^1->complex) s * (Cx(&2) * Cx pi * Cx(drop s) * Cx Q * cexp(Cx
        pi * Cx(drop s) pow 2 * Cx Q)) +
      (Cx(--(&2 * pi) * drop s * Q) * gvf s) * cexp(Cx pi * Cx(drop s) pow 2 *
        Cx Q)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL; CX_NEG; COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING;
       ALL_TAC] THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `gvf:real^1->complex`;
                   `\s:real^1. cexp(Cx pi * Cx(drop s) pow 2 * Cx Q)`;
                   `Cx(--(&2 * pi) * drop s * Q) * (gvf:real^1->complex) s`;
                   `Cx(&2) * Cx pi * Cx(drop s) * Cx Q * cexp(Cx pi * Cx(drop
                     s) pow 2 * Cx Q)`;
                   `s:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `(\s:real^1. cexp(Cx pi * Cx(drop s) pow 2 * Cx Q)) =
                  (\s. (\z. cexp(Cx pi * z pow 2 * Cx Q)) (Cx(drop s)))`
    SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
    COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN(X_CHOOSE_TAC `c:complex`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:real^1`) THEN FIRST_X_ASSUM(MP_TAC o SPEC
      `vec 0:real^1`) THEN
    REWRITE_TAC[DROP_VEC; COMPLEX_POW_2; COMPLEX_MUL_LZERO;
      COMPLEX_MUL_RZERO; CEXP_0;
                COMPLEX_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CX_EXP; CX_NEG; CX_MUL; CX_POW; GSYM COMPLEX_MUL_ASSOC;
      COMPLEX_POW_2] THEN
    REWRITE_TAC[CEXP_NEG_RMUL; COMPLEX_MUL_RID]]);;

let CBDRST_MSI_VD_SHIFT = prove
 (`!(f:real^1->complex) f' s.
     ((\t. f(s + t)) has_vector_derivative f') (at (vec 0))
     ==> (f has_vector_derivative f') (at s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_VECTOR_DERIVATIVE_AT_1D] THEN
  ONCE_REWRITE_TAC[LIM_AT_ZERO] THEN
  REWRITE_TAC[VECTOR_ADD_LID; VECTOR_ADD_RID; VECTOR_SUB_RZERO;
    VECTOR_ADD_SUB]);;

let CBDRST_MSI_FT_LINE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:((I->real)#(I->complex))measure_space)
   (y:(I->real)#(I->complex)). mixed_shape_admissible (rpl:I->bool)
       (cpl:I->bool) /\ haar_measure
   (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
           (mhaar:((I->real)#(I->complex))measure_space) /\ y IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==> !s:real^1.
       measure_integral
   mhaar (\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
   Cx(sum ((rpl:I->bool)) (\v. FST x v * FST (RESTRICTION
   ((rpl:I->bool)) (\v. drop(s) * FST
   (y:(I->real)#(I->complex)) v), RESTRICTION
   ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND (RESTRICTION
   ((rpl:I->bool)) (\v. drop(s) * FST
   (y:(I->real)#(I->complex)) v), RESTRICTION
   ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) =
   measure_integral mhaar (\x:(I->real)#(I->complex).
   cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v.
   FST x v * FST (RESTRICTION ((rpl:I->bool)) (\v. drop(vec
   0) * FST (y:(I->real)#(I->complex)) v), RESTRICTION
   ((cpl:I->bool)) (\v. Cx(drop(vec 0)) * SND y v)) v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND (RESTRICTION
   ((rpl:I->bool)) (\v. drop(vec 0) * FST
   (y:(I->real)#(I->complex)) v), RESTRICTION
   ((cpl:I->bool)) (\v. Cx(drop(vec 0)) * SND y v)) v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) *
   Cx(exp(--(pi * drop s pow 2 * (sum ((rpl:I->bool)) (\v.
   FST y v pow 2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND y v)
   pow 2)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\s:real^1. measure_integral mhaar
    (\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
    Cx(sum ((rpl:I->bool)) (\v. FST x v * FST (RESTRICTION
    ((rpl:I->bool)) (\v. drop(s) * FST
    (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v) + sum
    ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND (RESTRICTION
    ((rpl:I->bool)) (\v. drop(s) * FST
    (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v))))) *
    Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
    + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2))))))`;
    `(sum ((rpl:I->bool)) (\v. FST
    (y:(I->real)#(I->complex)) v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND
    (y:(I->real)#(I->complex)) v) pow 2))`] CBDRST_MSI_ODE) THEN
    BETA_TAC THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `s:real^1` THEN MATCH_MP_TAC
    CBDRST_MSI_VD_SHIFT THEN BETA_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `mhaar:((I->real)#(I->complex))measure_space`; `(RESTRICTION
    ((rpl:I->bool)) (\v. drop(s) * FST
    (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v))`;
    `y:(I->real)#(I->complex)`] CBDRST_MSI_FT_DERIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(prove(`!s:real^1. (RESTRICTION ((rpl:I->bool))
      (\v. drop(s) * FST (y:(I->real)#(I->complex)) v),
      RESTRICTION ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) IN
      ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`, GEN_TAC
          THEN
      REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
      REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CROSS; cartesian_product;
      IN_ELIM_THM; IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]))
      THEN SIMP_TAC[];
    ALL_TAC] THEN
  PURE_REWRITE_TAC[prove(`!t:real^1. (RESTRICTION ((rpl:I->bool)) (\v. FST
      (RESTRICTION ((rpl:I->bool)) (\v.
    drop(s) * FST (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v + drop t * FST
    y v), RESTRICTION ((cpl:I->bool)) (\v. SND (RESTRICTION
    ((rpl:I->bool)) (\v. drop(s) * FST
    (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v + Cx(drop t) *
    SND y v)) = (RESTRICTION ((rpl:I->bool)) (\v. drop(s +
    t) * FST (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(s + t)) * SND y v))`,
    GEN_TAC THEN REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; DROP_ADD; CX_ADD; REAL_ADD_RDISTRIB;
      COMPLEX_ADD_RDISTRIB])] THEN
  PURE_REWRITE_TAC[prove(`(sum ((rpl:I->bool)) (\v. FST
    (RESTRICTION ((rpl:I->bool)) (\v. drop(s) * FST
    (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v * FST y v) +
    sum ((cpl:I->bool)) (\v. &2 * Re(SND (RESTRICTION
    ((rpl:I->bool)) (\v. drop(s) * FST
    (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(s)) * SND y v)) v * cnj(SND y
    v)))) = drop s * (sum ((rpl:I->bool)) (\v. FST y v pow
    2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2))`,
    REWRITE_TAC[REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN BINOP_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN
    SIMP_TAC[RESTRICTION; GSYM COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; GSYM
      CX_POW; GSYM CX_MUL; RE_CX] THEN REPEAT STRIP_TAC THEN
      REAL_ARITH_TAC)] THEN
  DISCH_THEN ACCEPT_TAC);;

let CBDRST_MSI_FT_GAU = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:((I->real)#(I->complex))measure_space)
   (y:(I->real)#(I->complex)). mixed_shape_admissible (rpl:I->bool)
       (cpl:I->bool) /\ haar_measure
   (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
       (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
           (mhaar:((I->real)#(I->complex))measure_space) /\ y IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==>
       measure_integral mhaar
   (\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
   Cx(sum ((rpl:I->bool)) (\v. FST x v * FST y v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND y v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) =
   measure_integral mhaar (\x:(I->real)#(I->complex).
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST y v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `mhaar:((I->real)#(I->complex))measure_space`;
    `y:(I->real)#(I->complex)`] CBDRST_MSI_FT_LINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC
    `lift(&1)`)] THEN
  PURE_REWRITE_TAC[MP (SPEC `y:(I->real)#(I->complex)`
    (prove(`!y:(I->real)#(I->complex). y IN
    ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==>
        (RESTRICTION
    ((rpl:I->bool)) (\v. drop(lift(&1)) * FST
    (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(lift(&1))) * SND y v)) = y`,
      REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC[mixed_shape_ring;
        PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES;
        IN_CROSS; cartesian_product; IN_ELIM_THM; IN_UNIV; REWRITE_RULE[IN]
        RESTRICTION_IN_EXTENSIONAL] THEN
      REWRITE_TAC[IN_CROSS; IN_ELIM_THM; PAIR_EQ; RESTRICTION_UNIQUE;
        LIFT_DROP; REAL_MUL_LID;
                  COMPLEX_MUL_LID] THEN SIMP_TAC[])))
    (ASSUME `y IN ring_carrier(mixed_shape_ring (rpl:I->bool)
        (cpl:I->bool))`)] THEN
  PURE_REWRITE_TAC[prove(`measure_integral mhaar
    (\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
    Cx(sum ((rpl:I->bool)) (\v. FST x v * FST (RESTRICTION
    ((rpl:I->bool)) (\v. drop(vec 0) * FST
    (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(vec 0)) * SND y v)) v) + sum
    ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND (RESTRICTION
    ((rpl:I->bool)) (\v. drop(vec 0) * FST
    (y:(I->real)#(I->complex)) v), RESTRICTION
    ((cpl:I->bool)) (\v. Cx(drop(vec 0)) * SND y v)) v))))) *
    Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
    + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) =
    measure_integral mhaar (\x:(I->real)#(I->complex).
    Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
    + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2))))))`,
    AP_TERM_TAC THEN ABS_TAC THEN REWRITE_TAC[DROP_VEC] THEN
    SUBGOAL_THEN `sum ((rpl:I->bool)) (\v. FST
      (x:(I->real)#(I->complex)) v * RESTRICTION
      ((rpl:I->bool)) (\v. &0 * FST
      (y:(I->real)#(I->complex)) v) v) + sum
      ((cpl:I->bool)) (\v. &2 * Re(SND x v * RESTRICTION
      ((cpl:I->bool)) (\v. Cx(&0) * SND y v) v)) = &0` (fun th ->
      REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC(REAL_ARITH `(a:real) = &0 /\ b = &0 ==> a + b = &0`) THEN
       CONJ_TAC THEN
      MATCH_MP_TAC SUM_EQ_0 THEN
      SIMP_TAC[RESTRICTION; REAL_MUL_LZERO; REAL_MUL_RZERO;
        COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; RE_CX];
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
        COMPLEX_MUL_LID]])] THEN
  REWRITE_TAC[LIFT_DROP; REAL_POW_ONE; REAL_MUL_LID]);;

let CBDRST_MSI_INT_POS = prove
   (`!(m:A measure_space) (gvf:A->real) u c.
       measure_real_integrable m gvf /\
       (!x. x IN measure_carrier m ==> &0 <= gvf x) /\
       u IN measure_finite m /\ u SUBSET measure_carrier m /\
       ~measure_null m u /\ &0 < c /\ (!x. x IN u ==> c <= gvf x)
       ==> &0 < measure_real_integral m gvf`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`m:A measure_space`; `\x:A. x IN u`; `c:real`]
      MEASURE_REAL_INTEGRAL_CMUL_INDICATOR)) THEN
    SUBGOAL_THEN `{x:A | x IN measure_carrier m /\ x IN u} = u`
    SUBST1_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < measure_value (m:A measure_space) u` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`m:A measure_space`; `u:A->bool`] MEASURE_VALUE_POS) THEN
      UNDISCH_TAC `~measure_null (m:A measure_space) u` THEN
      ASM_REWRITE_TAC[measure_null] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LTE_TRANS `c * measure_value (m:A measure_space) u` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    MATCH_MP_TAC MEASURE_REAL_INTEGRAL_LE_AE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    BETA_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_RZERO]);;

let CBDRST_MSI_INT_POS_STRICT = prove
 (`!(m:A measure_space) (gvf:A->real).
     measure_real_integrable m gvf /\ (!x. x IN measure_carrier m ==> &0 < gvf
       x)
       /\
     ~measure_null m (measure_carrier m)
     ==> &0 < measure_real_integral m gvf`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN measure_carrier m ==> &0 <= (gvf:A->real) x`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `?n. ~measure_null m {x | x IN measure_carrier m /\ inv(&n +
    &1) < (gvf:A->real) x}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\n. {x | x IN measure_carrier m /\ inv(&n + &1) <
                     (gvf:A->real) x}`]
      MEASURE_NULL_COUNTABLE_UNIONS) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `UNIONS {{x | x IN measure_carrier m /\ inv(&n + &1) <
      (gvf:A->real) x} |
                          n IN (:num)} = measure_carrier m` (fun th ->
                            ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[SIMPLE_IMAGE; UNIONS_IMAGE; EXTENSION; IN_ELIM_THM;
      IN_UNIV] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC `!x. x IN measure_carrier m ==> &0 < (gvf:A->real) x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN MATCH_MP_TAC MONO_EXISTS
      THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN TRANS_TAC REAL_LET_TRANS `inv(&n)` THEN
      ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; LE_1] THEN
      REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CBDRST_MSI_INT_POS THEN
  MAP_EVERY EXISTS_TAC [`{x | x IN measure_carrier m /\ inv(&n + &1) <
    (gvf:A->real) x}`; `inv(&n + &1)`] THEN
  ASM_SIMP_TAC[MEASURE_REAL_MARKOV_POS; REAL_LT_INV_EQ; REAL_ARITH `!n. &0 <
    &n + (&1:real)`; SUBSET;
               IN_ELIM_THM; REAL_LT_IMP_LE]);;

let CBDRST_MSI_FT_GAU_C = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mhaar:((I->real)#(I->complex))measure_space).
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ haar_measure
       (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
           (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
   (mhaar:((I->real)#(I->complex))measure_space) ==> ?c:real. &0
   < (c:real) /\ !y:(I->real)#(I->complex). y IN
   ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) ==>
       measure_integral mhaar
   (\x:(I->real)#(I->complex). cexp(--(Cx(&2 * pi) * ii *
   Cx(sum ((rpl:I->bool)) (\v. FST x v * FST y v) + sum
   ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND y v))))) *
   Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST x v pow 2)
   + sum ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))) = Cx
   c * Cx(exp(--(pi * (sum ((rpl:I->bool)) (\v. FST y v pow
   2) + sum ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2)))))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `measure_real_integral
    (mhaar:((I->real)#(I->complex))measure_space)
    (\x:(I->real)#(I->complex). exp(--(pi * (sum
    ((rpl:I->bool)) (\v. FST x v pow 2) + sum
    ((cpl:I->bool)) (\v. &2 * norm(SND x v) pow 2)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDRST_MSI_INT_POS_STRICT THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
       `(mhaar:((I->real)#(I->complex))measure_space)`;
       `(\y:(I->real)#(I->complex). Cx(exp(--(pi * (sum
       ((rpl:I->bool)) (\v. FST y v pow 2) + sum
       ((cpl:I->bool)) (\v. &2 * norm(SND y v) pow 2))))))`]
       CBDRST_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE) THEN
      ASM_SIMP_TAC[CBDRST_MSI_GAU_SCHWARTZ] THEN
      REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN
      DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT2) THEN
      REWRITE_TAC[ARITH; GSYM RE_DEF; RE_CX; ETA_AX];
      REWRITE_TAC[REAL_EXP_POS_LT];
      SUBGOAL_THEN `measure_carrier
        (mhaar:((I->real)#(I->complex))measure_space) =
        ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`
            ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure (ring_additive_group(mixed_shape_ring
       (rpl:I->bool) (cpl:I->bool))) (mixed_shape_topology (rpl:I->bool)
           (cpl:I->bool))
     (mhaar:((I->real)#(I->complex))measure_space)` THEN
    SIMP_TAC[haar_measure; radon_measure;
      TOPSPACE_MIXED_SHAPE]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `haar_measure
        (ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)))
        (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
        (mhaar:((I->real)#(I->complex))measure_space)` THEN
      SIMP_TAC[haar_measure; RING_ADDITIVE_GROUP]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CBDRST_MSI_FT_GAU;
      MEASURE_INTEGRAL_CX]]);;

prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
(* ------------------------------------------------------------------------- *)
(* A function of a Schwartz-Bruhat function that fixes 0 is Schwartz-Bruhat. *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_BRUHAT_POSTCOMPOSE = prove
 (`!(top:A topology) h (p:complex->complex).
     schwartz_bruhat top h /\ p(Cx(&0)) = Cx(&0)
     ==> schwartz_bruhat top (\y. p(h y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{c:complex | (p:complex->complex) c IN s}`)
    THEN REWRITE_TAC[IN_ELIM_THM];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC
     `top closure_of {x:A | x IN topspace top /\ ~(h x = Cx(&0))}` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MONO THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The transform of the Gaussian tensor with parameter pi for a character    *)
(* with standard infinite part: a constant times the same Gaussian times the *)
(* finite transform of the indicator (APSB_MSI_PT_INNER of FLT/              *)
(* adelicpoissonsb.ml and the transform of the Gaussian above).              *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_TENSOR_FOURIER_STANDARD = prove
 (`!(k:A ring) m (psi:rst_ad->complex) d (p0:rst_fa).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ?cm hf.
           &0 < cm /\
           schwartz_bruhat (finite_adele_topology (ring_of_integers k)) hf /\
           !w. w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v w)) *
                         Cx(exp(--pi * sum (complex_embeddings k)
                                           (\e. norm(FST v e) pow 2))) *
                         (if ?z. z IN integral_finite_adeles
                                       (ring_of_integers k) /\
                                 SND v =
                                 ring_add
                                  (finite_adele_ring(ring_of_integers k)) p0
                                  (ring_mul
                                    (finite_adele_ring(ring_of_integers k))
                                    d z)
                          then Cx(&1) else Cx(&0))) =
                   Cx cm *
                   Cx(exp(--pi * sum (complex_embeddings k)
                                     (\e. norm(FST w e) pow 2))) *
                   hf(SND w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `mi:((A->complex)->complex)measure_space` o
    MATCH_MP INFINITE_ADELE_RING_HAAR) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `nu:(rst_fa)measure_space`
    (ASSUME_TAC o CONJUNCT1) o MATCH_MP FINITE_ADELE_RING_HAAR) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`;
    `mi:((A->complex)->complex)measure_space`; `nu:(rst_fa)measure_space`;
    `psi:rst_ad->complex`] APSB_MSI_PT_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pt"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:((A->complex)->complex)measure_space`]
   APSB_MSI_MU_HAAR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `mq = pushforward_measure (mixed_space_map (k:A ring))
           (ring_carrier(mixed_space_ring k))
           (mi:((A->complex)->complex)measure_space)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`real_infinite_places (k:A ring)`; `complex_infinite_places (k:A ring)`;
    `mq:(((A->real)->real)#((A->real)->complex))measure_space`]
   CBDRST_MSI_FT_GAU_C) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_MIXED_SHAPE; GSYM MIXED_SPACE_RING_SHAPE;
                 GSYM MIXED_SPACE_TOPOLOGY_SHAPE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MIXED_SPACE_RING_SHAPE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ga"))) THEN
  ABBREV_TAC
   `hind = \y:rst_fa.
      if ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
             y = ring_add (finite_adele_ring(ring_of_integers k)) p0
                   (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
      then Cx(&1) else Cx(&0)` THEN
  SUBGOAL_THEN
   `schwartz_bruhat (finite_adele_topology (ring_of_integers (k:A ring)))
                    (hind:rst_fa->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "hind" THEN
    MATCH_MP_TAC SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`c0 * c1:real`;
    `\u:rst_fa.
       measure_integral (nu:(rst_fa)measure_space)
        (\v. (psi:rst_ad->complex)
             (ring_0 (infinite_adele_ring k),
              ring_neg (finite_adele_ring(ring_of_integers k))
                (ring_mul (finite_adele_ring(ring_of_integers k)) v u)) *
             (hind:rst_fa->complex) v)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `nu:(rst_fa)measure_space`; `psi:rst_ad->complex`;
      `hind:rst_fa->complex`] FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:rst_ad` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\v:rst_ad.
        (psi:rst_ad->complex)
        (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
        (\x:((A->real)->real)#((A->real)->complex).
           Cx(exp(--(pi * (sum (real_infinite_places k)
                               (\v. FST x v pow 2) +
                           sum (complex_infinite_places k)
                               (\v. &2 * norm(SND x v) pow 2))))))
        (mixed_space_map k (FST v)) *
        (hind:rst_fa->complex)(SND v))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN X_GEN_TAC `v:rst_ad` THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CBDRST_HAAR_MEASURE_CARRIER th]) THEN
    DISCH_TAC THEN EXPAND_TAC "hind" THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[REAL_MUL_LNEG] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INFINITE_ADELE_NORM_SUM_MIXED THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPECL
   [`\x:((A->real)->real)#((A->real)->complex).
       Cx(exp(--(pi * (sum (real_infinite_places (k:A ring))
                           (\v. FST x v pow 2) +
                       sum (complex_infinite_places k)
                           (\v. &2 * norm(SND x v) pow 2)))))`;
    `hind:rst_fa->complex`; `w:rst_ad`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `pi`; `&2 * pi`] MIXED_SCHWARTZ_GAUSSIAN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PI_POS] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  USE_THEN "ga" (MP_TAC o SPEC `mixed_space_map k (FST(w:rst_ad))`) THEN
  SUBGOAL_THEN
   `FST(w:rst_ad) IN ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(w:rst_ad) IN ring_carrier(adele_ring k)` THEN
    GEN_REWRITE_TAC LAND_CONV [CBDRST_ADELE_PARTS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(w:rst_ad)`]
    INFINITE_ADELE_NORM_SUM_MIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[REAL_MUL_LNEG; CX_MUL; COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The same for every nontrivial character: its infinite part is standard    *)
(* after multiplication by a nonzero a of k (ADELIC_ADDITIVE_CHARACTER_      *)
(* INFINITE_STANDARD of FLT/adelicinversion.ml).                             *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_TENSOR_FOURIER_PI = prove
 (`!(k:A ring) m (psi:rst_ad->complex) d (p0:rst_fa).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ?cm b hf.
           &0 < cm /\ ring_unit (adele_ring k) b /\
           schwartz_bruhat (finite_adele_topology (ring_of_integers k)) hf /\
           !w. w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v w)) *
                         Cx(exp(--pi * sum (complex_embeddings k)
                                           (\e. norm(FST v e) pow 2))) *
                         (if ?z. z IN integral_finite_adeles
                                       (ring_of_integers k) /\
                                 SND v =
                                 ring_add
                                  (finite_adele_ring(ring_of_integers k)) p0
                                  (ring_mul
                                    (finite_adele_ring(ring_of_integers k))
                                    d z)
                          then Cx(&1) else Cx(&0))) =
                   Cx cm *
                   Cx(exp(--pi * sum (complex_embeddings k)
                        (\e. norm(FST(ring_mul (adele_ring k) b w) e)
                             pow 2))) *
                   hf(SND(ring_mul (adele_ring k) b w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `psi:rst_ad->complex`]
    ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "std")))) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (adele_map k (ring_inv k (a:A)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC
   `psa = \y:rst_ad. (psi:rst_ad->complex)
                     (ring_mul (adele_ring k) (adele_map k (a:A)) y)` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`; `psa:rst_ad->complex`;
    `d:rst_fa`; `p0:rst_fa`] CBDRST_GAUSSIAN_TENSOR_FOURIER_STANDARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "psa" THEN
      MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_FIELD_MUL THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
      EXPAND_TAC "psa" THEN
      MP_TAC(ISPECL
       [`k:A ring`; `psi:rst_ad->complex`; `a:A`;
        `z:(A->complex)->complex`] APSB_FIELD_MUL_CHAR_INFINITE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "std" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:real` (X_CHOOSE_THEN `hf:rst_fa->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "st"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`cm:real`; `adele_map k (ring_inv k (a:A))`; `hf:rst_fa->complex`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:rst_ad` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
    `\v:rst_ad.
       Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                         (\e. norm(FST v e) pow 2))) *
       (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
               SND v =
               ring_add (finite_adele_ring(ring_of_integers k)) p0
                 (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
        then Cx(&1) else Cx(&0))`;
    `a:A`; `w:rst_ad`] ADELIC_FOURIER_INTEGRAL_CHAR_FIELD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "st" (MP_TAC o SPEC
   `ring_mul (adele_ring k) (adele_map k (ring_inv k (a:A))) w`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  EXPAND_TAC "psa" THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The majorant for the parameter pi.                                        *)
(* ------------------------------------------------------------------------- *)

let CBDRST_GAUSSIAN_TENSOR_FOURIER_MAJORANT_PI = prove
 (`!(k:A ring) m (psi:rst_ad->complex) d (p0:rst_fa).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ?c' h.
           &0 < c' /\ (!y. &0 <= h y) /\
           schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                           (\y. Cx(h y)) /\
           !w. w IN ring_carrier(adele_ring k)
               ==> norm(measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v w)) *
                         Cx(exp(--pi * sum (complex_embeddings k)
                                           (\e. norm(FST v e) pow 2))) *
                         (if ?z. z IN integral_finite_adeles
                                       (ring_of_integers k) /\
                                 SND v =
                                 ring_add
                                  (finite_adele_ring(ring_of_integers k)) p0
                                  (ring_mul
                                    (finite_adele_ring(ring_of_integers k))
                                    d z)
                          then Cx(&1) else Cx(&0)))) <=
                   exp(--c' * sum (complex_embeddings k)
                                  (\e. norm(FST w e) pow 2)) *
                   h(SND w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
    `d:rst_fa`; `p0:rst_fa`] CBDRST_GAUSSIAN_TENSOR_FOURIER_PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:real` (X_CHOOSE_THEN `b:rst_ad`
   (X_CHOOSE_THEN `hf:rst_fa->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fp"))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `{b:rst_ad}`]
    THSM_IDELE_COMPACT_LOWER_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPACT_IN_SING; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `b:rst_ad`))) THEN
  REWRITE_TAC[IN_SING] THEN DISCH_THEN(LABEL_TAC "lb") THEN
  EXISTS_TAC `pi * dl pow 2` THEN
  EXISTS_TAC
   `\y:rst_fa.
      cm * norm((hf:rst_fa->complex)
                (ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
                   (SND(b:rst_ad)) y))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[PI_POS; REAL_POW_LT];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
    MP_TAC(ISPECL
     [`finite_adele_topology (ring_of_integers (k:A ring))`;
      `\y:rst_fa.
         (hf:rst_fa->complex)
         (ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
            (SND(b:rst_ad)) y)`;
      `\z:complex. Cx(cm * norm z)`] SCHWARTZ_BRUHAT_POSTCOMPOSE) THEN
    REWRITE_TAC[COMPLEX_NORM_0; REAL_MUL_RZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`finite_adele_topology (ring_of_integers (k:A ring))`;
      `hf:rst_fa->complex`;
      `\a:rst_fa. ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
                    (SND(b:rst_ad)) a`;
      `\a:rst_fa. ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
                    (ring_inv (finite_adele_ring(ring_of_integers k))
                       (SND(b:rst_ad))) a`]
     SCHWARTZ_BRUHAT_COMPOSE_HOMEOMORPHIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CBDRST_TOPOLOGICAL_RING_MUL_UNIT THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; ADELE_RING_UNIT_SND];
    ALL_TAC] THEN
  X_GEN_TAC `w:rst_ad` THEN DISCH_TAC THEN
  USE_THEN "fp" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP;
              CBDRST_ADELE_PARTS] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `c * e * n = e * c * n:real`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE]] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_ARITH
   `--p * s1 <= --(p * d2) * s2 <=> p * (d2 * s2) <= p * s1`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC[PI_POS_LE] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[INFINITE_ADELE_RING] THEN ASM_SIMP_TAC[RESTRICTION] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_POW_MUL] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The main statement: the Gaussian tensor with parameter c is the one with  *)
(* parameter pi composed with the scalar idele of sqrt(c / pi).              *)
(* ------------------------------------------------------------------------- *)

let ADELIC_GAUSSIAN_TENSOR_FOURIER_MAJORANT = prove
 (`!(k:A ring) m (psi:rst_ad->complex) c d (p0:rst_fa).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     &0 < c /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ?c' h.
           &0 < c' /\ (!y. &0 <= h y) /\
           schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                           (\y. Cx(h y)) /\
           !w. w IN ring_carrier(adele_ring k)
               ==> norm(measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v (w))) *
                         (\x:rst_ad.
                            (Cx(exp(--c * sum (complex_embeddings k)
                                             (\e. norm(FST(x) e) pow 2))) *
                             (if ?z. z IN integral_finite_adeles
                                           (ring_of_integers k) /\
                                     SND(x) =
                                     ring_add
                                      (finite_adele_ring(ring_of_integers k))
                                      p0
                                      (ring_mul
                                        (finite_adele_ring
                                          (ring_of_integers k)) d z)
                              then Cx(&1) else Cx(&0)))) v)) <=
                   exp(--c' * sum (complex_embeddings k)
                                  (\e. norm(FST(w) e) pow 2)) *
                   h(SND(w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < sqrt(c / pi) /\ pi * sqrt(c / pi) pow 2 = c`
  MP_TAC THENL
   [SUBGOAL_THEN `&0 < c / pi` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; PI_POS]; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE; REAL_DIV_LMUL;
                 PI_NZ];
    ALL_TAC] THEN
  ABBREV_TAC `lam = sqrt(c / pi)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
    `d:rst_fa`; `p0:rst_fa`] CBDRST_GAUSSIAN_TENSOR_FOURIER_MAJORANT_PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `h1:rst_fa->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mp")))))) THEN
  EXISTS_TAC `c1 * inv lam pow 2` THEN
  EXISTS_TAC
   `\y:rst_fa. inv(lam pow CARD(complex_embeddings (k:A ring))) *
               (h1:rst_fa->real) y` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_INV_EQ];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE];
    MP_TAC(ISPECL
     [`finite_adele_topology (ring_of_integers (k:A ring))`;
      `\y:rst_fa. Cx((h1:rst_fa->real) y)`;
      `\z:complex.
         Cx(inv(lam pow CARD(complex_embeddings (k:A ring)))) * z`]
     SCHWARTZ_BRUHAT_POSTCOMPOSE) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; CX_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `w:rst_ad` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `lam:real`] CBDRST_SCALAR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o CONJUNCT1) THEN
  SUBGOAL_THEN
   `measure_integral m
     (\v. (psi:rst_ad->complex)
          (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
          Cx(exp(--c * sum (complex_embeddings k)
                           (\e. norm(FST v e) pow 2))) *
          (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                  SND v =
                  ring_add (finite_adele_ring(ring_of_integers k)) p0
                    (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
           then Cx(&1) else Cx(&0))) =
    measure_integral m
     (\v. (psi:rst_ad->complex)
          (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
          (\x:rst_ad.
             Cx(exp(--pi * sum (complex_embeddings k)
                              (\e. norm(FST x e) pow 2))) *
             (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                     SND x =
                     ring_add (finite_adele_ring(ring_of_integers k)) p0
                       (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
              then Cx(&1) else Cx(&0)))
          (ring_mul (adele_ring k)
            (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx lam),
             ring_1(finite_adele_ring(ring_of_integers k))) v))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN X_GEN_TAC `v:rst_ad` THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CBDRST_HAAR_MEASURE_CARRIER th]) THEN
    DISCH_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k)
        (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx lam),
         ring_1(finite_adele_ring(ring_of_integers k))) (v:rst_ad) =
      ring_mul (adele_ring k) v
        (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx lam),
         ring_1(finite_adele_ring(ring_of_integers k)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `lam:real`; `v:rst_ad`]
      CBDRST_SCALAR_IDELE_MUL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `sum (complex_embeddings k)
        (\e. norm(FST(ring_mul (adele_ring k) (v:rst_ad)
               (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx lam),
                ring_1(finite_adele_ring(ring_of_integers k)))) e) pow 2) =
      lam pow 2 * sum (complex_embeddings k) (\e. norm(FST v e) pow 2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL;
                  REAL_POW2_ABS] THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC `pi * lam pow 2 = c` THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(rst_ad)measure_space`; `psi:rst_ad->complex`;
    `\x:rst_ad.
       Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                        (\e. norm(FST x e) pow 2))) *
       (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
               SND x =
               ring_add (finite_adele_ring(ring_of_integers k)) p0
                 (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
        then Cx(&1) else Cx(&0))`;
    `lam:real`; `w:rst_ad`] CBDRST_FOURIER_SCALAR_IDELE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV;
              REAL_ABS_POW] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `e * i * n = i * e * n:real`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE] THEN
  MP_TAC(ISPECL [`k:A ring`; `inv lam:real`; `w:rst_ad`]
    CBDRST_SCALAR_IDELE_MUL) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN STRIP_TAC THEN
  USE_THEN "mp" (MP_TAC o SPEC
   `ring_mul (adele_ring k) (w:rst_ad)
      (RESTRICTION (complex_embeddings k) (\e:A->complex. Cx(inv lam)),
       ring_1(finite_adele_ring(ring_of_integers k)))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `sum (complex_embeddings k)
      (\e. norm(FST(ring_mul (adele_ring k) (w:rst_ad)
             (RESTRICTION (complex_embeddings k)
                (\e:A->complex. Cx(inv lam)),
              ring_1(finite_adele_ring(ring_of_integers k)))) e) pow 2) =
    inv lam pow 2 * sum (complex_embeddings k) (\e. norm(FST w e) pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_POW_MUL;
                REAL_POW2_ABS] THEN
    REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

remove_type_abbrev "rst_ad";;
remove_type_abbrev "rst_fa";;
remove_type_abbrev "rst_ms";;

the_interface := cbd_rs_lattice_saved_interface;;
type_invention_error := cbd_rs_lattice_saved_tie;;
