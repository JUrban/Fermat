(* ========================================================================= *)
(* The local inverse of the Abel-Jacobi map of a compact complex curve.      *)
(*                                                                           *)
(* Let b 0, .., b (n - 1) be a basis of the regular differentials of the     *)
(* curve (so n is the genus). At n suitable places P j the sums of local     *)
(* integrals z |-> (sum over j of Phi j i (z j)), where Phi j i is a         *)
(* primitive of b i read in the chart at P j, form a map from a product of n *)
(* chart balls to n-tuples of complex numbers that is one to one and open:   *)
(* a polydisc of n-tuples of points of the curve on which the Abel-Jacobi    *)
(* map is inverted, as an identity of complex numbers and without periods.   *)
(*                                                                           *)
(*   curve_abel_polydisc    the data (P,s,Phi) of such a polydisc            *)
(*                                                                           *)
(*   CURVE_ABEL_POLYDISC: a polydisc exists (inverse function theorem for    *)
(*     maps with separated variables, at n places where the matrix of the    *)
(*     values of the b i is invertible).                                     *)
(*   CURVE_SIMPLE_ZEROS_MOVE: if the zeros of f - t0 are simple and lie at   *)
(*     points of given chart balls with primitives, then for t near t0 the   *)
(*     zeros of f - t are points of the same balls, the sum of the           *)
(*     differences of the primitives between the old and the new points is   *)
(*     0, and the new points minus the old ones are the divisor of           *)
(*     (f - t) / (f - t0).                                                   *)
(*   CURVE_ABEL_POLYDISC_NO_PENCIL: a function whose poles are at most       *)
(*     simple and lie among the n points of a point of the polydisc is       *)
(*     constant (otherwise its level sets would move the n points with the   *)
(*     same sums of integrals).                                              *)
(*   CURVE_ABEL_POLYDISC_ONE_POINT: adding a point of a further chart ball   *)
(*     and changing the sums of integrals by the integral between two points *)
(*     q, q' of that ball gives linearly equivalent divisors of degree       *)
(*     n + 1 (Riemann's inequality gives a pencil through such a divisor;    *)
(*     the classes of the equivalence relation on the ball are open).        *)
(*                                                                           *)
(* The first section holds general lemmas.                                   *)
(* ========================================================================= *)

let curveabelinverse_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvelocalabel.ml";;
type_invention_error := false;;
needs "Multivariate/complex_field.ml";;
type_invention_error := false;;
needs "FLT/complexseparated.ml";;

let curveabelinverse_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The centre of a chart, and the chart map inverted on its source.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COMPLEX_CHARTS_CENTRE = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv (v:B->bool).
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        curve_place (complex_ring,l) h v
        ==> v IN src v /\ cinv v (cmap v v) = v /\
            (!u. u IN src v ==> cinv v (cmap v u) = u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_complex_charts; complex_charted_space] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `v:B->bool`)) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (STRIP_ASSUME_TAC o MATCH_MP PARTIAL_HOMEOMORPHISM_IMP)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of a basis of the regular differentials are regular          *)
(* differentials, and their number is the genus.                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_REGULAR_DIFFERENTIALS_BASIS_REGULAR = prove
 (`!(l:B ring) (h:complex->B) (x:B) (n:num) (b:num->(B->B)->bool).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       module_basis complex_ring
        (submodule_generated complex_ring
          (FST(kahler_module (complex_ring,l) h),
           \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
          {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                !w. curve_place (complex_ring,l) h w
                    ==> ?f. f IN w /\
                            om = SND(kahler_module (complex_ring,l) h) f
                                  (kahler_d (complex_ring,l) h
                                    (curve_uniformizer l w))})
        (IMAGE b {i | i < n})
       ==> !i. i < n
               ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h))
                   /\
                   !w. curve_place (complex_ring,l) h w
                       ==> ?f. f IN w /\
                               b i = SND(kahler_module (complex_ring,l) h) f
                                      (kahler_d (complex_ring,l) h
                                        (curve_uniformizer l w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field complex_ring /\ (x:B) IN ring_carrier l /\
    algebraic_extension (subfield_generated l
      (x INSERT IMAGE h (ring_carrier complex_ring)),l) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; PERFECT_FIELD_CHAR_0;
                 RING_CHAR_COMPLEX_RING; FIELD_COMPLEX_RING] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (prove
   (`!r M (s:B->bool). module_basis (r:A ring) M s
       ==> s SUBSET group_carrier(FST M)`,
    REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_BASIS_SUBSET]))) THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`]
    CURVE_REGULAR_DIFFS_SPAN_SELF) THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`]
    CURVE_REGULAR_DIFFS_SET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    KAHLER_MODULE_RESTRICT_SCALARS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP CARRIER_SUBMODULE_GENERATED th])
    THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let CURVE_GENUS_REGULAR_DIFFERENTIALS_BASIS = prove
 (`!(l:B ring) (h:complex->B) (x:B) (n:num) (b:num->(B->B)->bool).
       field_extension (complex_ring,l) h /\
       transcendental_over (complex_ring,l) h x /\
       finite_extension
        (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
         l) I /\
       curve_over (complex_ring,l) h /\
       curve_has_canonical_divisor (complex_ring,l) h /\
       (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
       module_basis complex_ring
        (submodule_generated complex_ring
          (FST(kahler_module (complex_ring,l) h),
           \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
          {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                !w. curve_place (complex_ring,l) h w
                    ==> ?f. f IN w /\
                            om = SND(kahler_module (complex_ring,l) h) f
                                  (kahler_d (complex_ring,l) h
                                    (curve_uniformizer l w))})
        (IMAGE b {i | i < n})
       ==> curve_genus (complex_ring,l) h = n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `finitely_generated_extension (complex_ring,l) (h:complex->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN EXISTS_TAC `x:B` THEN
    ASM_REWRITE_TAC[] THEN FIRST_ASSUM(ACCEPT_TAC o MATCH_MP
      TRANSCENDENTAL_OVER_IN_CARRIER);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    CURVE_REGULAR_DIFFERENTIALS_DIMENSION) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC(prove
   (`!r (M:B group#(A->B->B)) s n.
        field r /\ module r M /\ module_basis r M s /\ s HAS_SIZE n
        ==> module_dimension r M = n`,
    REWRITE_TAC[FORALL_PAIR_THM; MODULE_DIMENSION_UNIQUE])) THEN
  EXISTS_TAC `IMAGE (b:num->(B->B)->bool) {i | i < n}` THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    MATCH_MP_TAC KAHLER_MODULE_RESTRICT_SCALARS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The orders of f - c and f - c' at a place, for two constants c, c': at a  *)
(* pole of f - c the order is the same, at a zero of f - c the function      *)
(* f - c' has order 0.                                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_SUB_CONST_SHIFT = prove
 (`!k l (h:A->B) w f c c'.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        f IN ring_carrier l /\ c IN ring_carrier k /\ c' IN ring_carrier k /\
        ~(c = c') /\ ~(ring_sub l f (h c) = ring_0 l) /\
        ~(curve_ord l w (ring_sub l f (h c)) = &0)
        ==> curve_ord l w (ring_sub l f (h c')) =
            min (curve_ord l w (ring_sub l f (h c))) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) c IN ring_carrier l /\ h c' IN ring_carrier l /\
    ring_sub k c c' IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_CARRIER; RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) (ring_sub k c c') = ring_sub l (h c) (h c')`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l ((h:A->B) c) (h c') IN ring_carrier l /\
    ~(ring_sub l (h c) (h c') = ring_0 l) /\
    curve_ord l (w:B->bool) (ring_sub l (h c) (h c')) = &0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FIELD_EXTENSION_CARRIER];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_sub k c c':A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0];
      MATCH_MP_TAC CURVE_ORD_CONST THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l f ((h:A->B) c') =
    ring_add l (ring_sub l f (h c)) (ring_sub l (h c) (h c'))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_sub (r:B ring) x z =
      ring_add r (ring_sub r x y) (ring_sub r y z)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (INT_ARITH
   `~(x:int = &0) ==> x < &0 \/ &0 < x`)) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l f ((h:A->B) c)`;
                   `ring_sub l ((h:A->B) c) (h c')`]
      CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_sub l ((h:A->B) c) (h c')`;
                   `ring_sub l f ((h:A->B) c)`]
      CURVE_ORD_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    SUBGOAL_THEN
     `ring_add l (ring_sub l ((h:A->B) c) (h c')) (ring_sub l f (h c)) =
      ring_add l (ring_sub l f (h c)) (ring_sub l (h c) (h c'))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Riemann's inequality as an existence statement: an effective divisor d of *)
(* degree larger than the genus has a nonconstant function f with            *)
(* div f + d >= 0.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_LSPACE_NONCONSTANT = prove
 (`!k l (h:A->B) d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> &0 <= dest_frag d w) /\
        &(curve_genus (k,l) h) < curve_divisor_degree (k,l) h d
        ==> ?f. f IN ring_carrier l /\ ~(f IN IMAGE h (ring_carrier k)) /\
                !w. curve_place (k,l) h w
                    ==> &0 <= curve_ord l w f + dest_frag d w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_LSPACE_ZERO_DIMENSION_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM)
   (X_CHOOSE_THEN `kc:(B->bool)frag`
     (MP_TAC o SPEC `d:(B->bool)frag` o CONJUNCT2))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rr") THEN
  SUBGOAL_THEN
   `?f. f IN curve_lspace (k,l) (h:A->B) d /\
        ~(f IN curve_lspace (k,l) h frag_0)`
  STRIP_ASSUME_TAC THENL
   [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    SUBGOAL_THEN
     `curve_lspace (k,l) (h:A->B) d = curve_lspace (k,l) h frag_0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[SUBSET];
        MATCH_MP_TAC CURVE_LSPACE_MONO THEN ASM_REWRITE_TAC[DEST_FRAG_0]];
      ALL_TAC] THEN
    REMOVE_THEN "rr" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH
     `&0 <= m /\ g < e ==> ~(&1 - m:int = e + &1 - g)`) THEN
    ASM_REWRITE_TAC[INT_POS];
    ALL_TAC] THEN
  EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(f:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_0 l IN curve_lspace (k,l) (h:A->B) frag_0)` THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM; RING_0];
    ALL_TAC] THEN
  UNDISCH_TAC `(f:B) IN curve_lspace (k,l) (h:A->B) d` THEN
  ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The uniformizer of a place, read in the chart at that place, has nonzero  *)
(* derivative at the centre.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_UNIFORMIZER_READ_DERIVATIVE_NONZERO = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv (v:B->bool).
       field_extension (complex_ring,l) h /\ curve_over (complex_ring,l) h /\
       curve_complex_charts l h (tp,src,cmap,cinv) /\
       complex_manifold (tp,src,cmap,cinv) /\ hausdorff_space tp /\
       curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
       curve_place (complex_ring,l) h v
       ==> ~(complex_derivative
              (\u. curve_eval (complex_ring,l) h (cinv v u)
                     (curve_uniformizer l v))
              (cmap v v) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l (curve_uniformizer l (v:B->bool)) ((h:complex->B) (Cx(&0))) =
    curve_uniformizer l v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
      RING_HOMOMORPHISM_0) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `0`;
    `(\i. {}):num->(B->B)->bool`; `curve_uniformizer l (v:B->bool)`;
    `Cx(&0)`; `(\i. ring_0 l):num->B`; `topspace (tp:(B->bool)topology)`;
    `v:B->bool`; `&1:real`] CURVE_SIMPLE_ZERO_LOCAL_INVERSE) THEN
  ASM_REWRITE_TAC[LT; OPEN_IN_TOPSPACE; REAL_LT_01] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `curve_ord l (v:B->bool) (curve_uniformizer l v) = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1
       (GEN_REWRITE_RULE I [curve_complex_charts] th)]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `e:real`
   (X_CHOOSE_THEN `psi:complex->complex` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL]);;

(* ------------------------------------------------------------------------- *)
(* Sums of indicator functions, and finite sums in a free Abelian group.     *)
(* ------------------------------------------------------------------------- *)

let ISUM_INDICATOR = prove
 (`!(s:A->bool) a.
        isum s (\x. if a = x then &1 else &0) = if a IN s then &1 else &0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\x:A. if a = x then &1 else &0:int) = (\x. if x = a then &1 else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `x:A = a` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ISUM_DELTA]]);;

let ISUM_INDICATOR_INJ = prove
 (`!(f:A->B) s a.
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> isum s (\x. if a = f x then &1 else &0) =
            if ?x. x IN s /\ a = f x then &1 else &0`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS `isum s (\x:A. if x = x0 then &1 else &0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[];
      ASM_REWRITE_TAC[ISUM_DELTA]];
    MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let FREE_ABELIAN_GROUP_ITERATE = prove
 (`!(s:A->bool) (f:K->A frag) k.
        (!i. i IN k ==> f i IN group_carrier(free_abelian_group s))
        ==> iterate frag_add k f IN group_carrier(free_abelian_group s)`,
  REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC SUBSET_TRANS
   `UNIONS {frag_support((f:K->A frag) i) | i IN k}` THEN
  REWRITE_TAC[FRAG_SUPPORT_SUM; UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Linear equivalence of divisors is symmetric and transitive.               *)
(* ------------------------------------------------------------------------- *)

let CURVE_PRINCIPAL_DIVISORS_SUB_EQUIVALENCE = prove
 (`!k l (h:A->B).
        field l
        ==> (!d e. frag_sub d e IN curve_principal_divisors (k,l) h
                   ==> frag_sub e d IN curve_principal_divisors (k,l) h) /\
            (!d e c. frag_sub d e IN curve_principal_divisors (k,l) h /\
                     frag_sub e c IN curve_principal_divisors (k,l) h
                     ==> frag_sub d c IN curve_principal_divisors (k,l) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_PRINCIPAL_DIVISORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B)`;
      `frag_sub (d:(B->bool)frag) e`] IN_SUBGROUP_INV);
    MP_TAC(ISPECL
     [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
      `curve_principal_divisors (k,l) (h:A->B)`;
      `frag_sub (d:(B->bool)frag) e`; `frag_sub (e:(B->bool)frag) c`]
     IN_SUBGROUP_MUL)] THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC FRAG_MODULE);;

(* ========================================================================= *)
(* The polydisc.                                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The data of a polydisc on which sums of integrals are inverted: P j are n *)
(* places with pairwise disjoint chart discs of radius s on which the        *)
(* uniformizer of P j and the coefficients of the b i are regular, Phi j i   *)
(* is a primitive of b i read in the chart at P j, and the map               *)
(* z |-> (sum over j of Phi j i (z j)) is one to one on the product of the   *)
(* balls and open at each of its points.                                     *)
(* ------------------------------------------------------------------------- *)

let curve_abel_polydisc = new_definition
 `curve_abel_polydisc (l:B ring) (h:complex->B)
    (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
     cmap:(B->bool)->(B->bool)->complex,cinv:(B->bool)->complex->(B->bool))
    (n:num) (b:num->(B->B)->bool)
    (P:num->B->bool,s:real,Phi:num->num->complex->complex) <=>
        &0 < s /\
        (!j. j < n
             ==> curve_place (complex_ring,l) h (P j) /\
                 ball(cmap (P j) (P j),s) SUBSET
                 IMAGE (cmap (P j)) (src (P j))) /\
        (!j y. j < n /\ y IN ball(cmap (P j) (P j),s)
               ==> curve_place (complex_ring,l) h (cinv (P j) y) /\
                   cinv (P j) y IN src (P j) /\
                   cmap (P j) (cinv (P j) y) = y /\
                   curve_uniformizer l (P j) IN cinv (P j) y /\
                   !i. i < n
                       ==> curve_kahler_coeff (complex_ring,l) h
                            (curve_uniformizer l (P j)) (b i) IN
                           cinv (P j) y) /\
        (!j k y y'. j < n /\ k < n /\ y IN ball(cmap (P j) (P j),s) /\
                    y' IN ball(cmap (P k) (P k),s) /\
                    cinv (P j) y = cinv (P k) y'
                    ==> j = k) /\
        (!j i y. j < n /\ i < n /\ y IN ball(cmap (P j) (P j),s)
                 ==> (Phi j i has_complex_derivative
                      curve_read_differential l h (tp,src,cmap,cinv)
                        (P j) (b i) y) (at y)) /\
        (!z z'. (!j. j < n
                     ==> z j IN ball(cmap (P j) (P j),s) /\
                         z' j IN ball(cmap (P j) (P j),s)) /\
                (!i. i < n
                     ==> vsum {j | j < n} (\j. Phi j i (z j)) =
                         vsum {j | j < n} (\j. Phi j i (z' j)))
                ==> !j. j < n ==> z j = z' j) /\
        (!a e. (!j. j < n ==> a j IN ball(cmap (P j) (P j),s)) /\ &0 < e
               ==> ?d. &0 < d /\
                       !w. (!i. i < n
                                ==> norm(w i -
                                         vsum {j | j < n}
                                              (\j. Phi j i (a j))) < d)
                           ==> ?z. (!j. j < n
                                        ==> z j IN
                                            ball(cmap (P j) (P j),s) /\
                                            norm(z j - a j) < e) /\
                                   (!i. i < n
                                        ==> vsum {j | j < n}
                                              (\j. Phi j i (z j)) = w i))`;;

(* ------------------------------------------------------------------------- *)
(* A polydisc exists. The places P j are n places at which the matrix of the *)
(* values of the coefficients of the b i is invertible; their chart balls    *)
(* are taken inside pairwise disjoint open sets; the derivative of the sums  *)
(* of the primitives at the centre is that matrix with its columns           *)
(* multiplied by the derivatives of the uniformizers, which are not 0.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_POLYDISC =
  let detmul = prove
   (`!n (E:num->num->complex) (D:num->complex).
       ~(ring_det complex_ring {i | i < n} E = ring_0 complex_ring) /\
       (!j. j < n ==> ~(D j = Cx(&0)))
       ==> ~(ring_det complex_ring {i | i < n} (\i j. E i j * D j) =
             ring_0 complex_ring)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`; `D:num->complex`;
                   `E:num->num->complex`] RING_DET_COLUMNS_MUL) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[COMPLEX_ENTIRE] THEN
    MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`; `D:num->complex`]
      INTEGRAL_DOMAIN_PRODUCT_EQ_0) THEN
    ASM_REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING; FINITE_NUMSEG_LT;
                    COMPLEX_RING_CLAUSES; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]) in
  let gb = ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `(v:num->B->bool) j`;
    `(O:(B->bool)->(B->bool)->bool) ((v:num->B->bool) j)`]
    CURVE_CHART_GOOD_BALL in
  let gbhy = mk_forall(`j:num`,mk_imp(`(j:num) < n`,lhand(concl gb))) in
  let gbj k j ttac = USE_THEN "gb" (fun th ->
    ttac (el (k - 1) (CONJUNCTS (MP (SPEC j th)
      (ASSUME (vsubst [j,`j:num`] `(j:num) < n`)))))) in
  prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        ~(n = 0)
        ==> ?P s Phi.
              curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co can ch man cpt hau con mer inj bas n0" THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `n:num`;
                 `b:num->(B->B)->bool`]
    CURVE_REGULAR_DIFFERENTIALS_BASIS_REGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "reg")] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `n:num`;
                 `b:num->(B->B)->bool`]
    CURVE_REGULAR_DIFFERENTIALS_EVAL_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `v:num->B->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2 (LABEL_TAC "vinj")
       (LABEL_TAC "det" o CONJUNCT1))))] THEN
  USE_THEN "ch" (LABEL_TAC "top" o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  MP_TAC(ISPECL [`tp:(B->bool)topology`;
                 `IMAGE (v:num->B->bool) {j | j < n}`]
    HAUSDORFF_SPACE_FINITE_DISJOINT_OPEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `O:(B->bool)->(B->bool)->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "O1") (LABEL_TAC "O2")))] THEN
  SUBGOAL_THEN gbhy (fun hth ->
    MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
     (GEN `j:num` (DISCH `(j:num) < n`
       (MATCH_MP gb (UNDISCH(SPEC `j:num` hth))))))) THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "O1" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:num->real`
   (X_CHOOSE_THEN `Phi:num->num->complex->complex` (LABEL_TAC "gb"))) THEN
  MP_TAC(ISPECL
   [`n:num`;
    `\j. (cmap:(B->bool)->(B->bool)->complex) ((v:num->B->bool) j) (v j)`;
    `rho:num->real`; `Phi:num->num->complex->complex`;
    `\(j:num) (i:num) (z:complex).
        curve_read_differential l (h:complex->B)
         ((tp:(B->bool)topology),src,cmap,cinv) ((v:num->B->bool) j)
         ((b:num->(B->B)->bool) i) z`]
    COMPLEX_SEPARATED_INVERSE_FUNCTION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN gbj 1 `j:num` ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`j:num`; `i:num`; `z:complex`] THEN STRIP_TAC THEN
      gbj 6 `j:num` MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`n:num`;
        `\i j. curve_eval (complex_ring,l) (h:complex->B)
                ((v:num->B->bool) j)
                (curve_kahler_coeff (complex_ring,l) h
                  (curve_uniformizer l (v j)) ((b:num->(B->B)->bool) i))`;
        `\j. complex_derivative
              (\u. curve_eval (complex_ring,l) (h:complex->B)
                     ((cinv:(B->bool)->complex->(B->bool))
                        ((v:num->B->bool) j) u)
                     (curve_uniformizer l (v j)))
              ((cmap:(B->bool)->(B->bool)->complex) (v j) (v j))`]
        detmul) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [USE_THEN "det" ACCEPT_TAC; ALL_TAC] THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC CURVE_UNIFORMIZER_READ_DERIVATIVE_NONZERO THEN
        MAP_EVERY EXISTS_TAC
         [`tp:(B->bool)topology`; `src:(B->bool)->(B->bool)->bool`] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN MATCH_MP_TAC RING_DET_EQ THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      REWRITE_TAC[IN_ELIM_THM; curve_read_differential] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`;
        `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `(v:num->B->bool) j`]
        CURVE_COMPLEX_CHARTS_CENTRE) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (CONJUNCTS_THEN2 (LABEL_TAC "s0")
   (CONJUNCTS_THEN2 (LABEL_TAC "sr") (CONJUNCTS_THEN2 (LABEL_TAC "inj1")
     (LABEL_TAC "open1"))))) THEN
  SUBGOAL_THEN
   `!j y. j < n /\
          y IN ball((cmap:(B->bool)->(B->bool)->complex)
                      ((v:num->B->bool) j) (v j),s)
          ==> y IN ball(cmap (v j) (v j),rho j)`
  (LABEL_TAC "sub") THENL
   [REWRITE_TAC[IN_BALL] THEN REPEAT STRIP_TAC THEN
    USE_THEN "sr" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(j:num) < n`))) THEN
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`v:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`] THEN
  REWRITE_TAC[curve_abel_polydisc] THEN
  USE_THEN "inj1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "open1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "s0" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [gbj 2 `j:num` ACCEPT_TAC; ALL_TAC] THEN
    TRANS_TAC SUBSET_TRANS
     `ball((cmap:(B->bool)->(B->bool)->complex) ((v:num->B->bool) j) (v j),
           rho j)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_BALL THEN
      USE_THEN "sr" (fun th ->
        ACCEPT_TAC(MATCH_MP th (ASSUME `(j:num) < n`)));
      gbj 3 `j:num` ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`j:num`; `y:complex`] THEN STRIP_TAC THEN
    gbj 4 `j:num` MATCH_MP_TAC THEN
    USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `k:num`; `y:complex`; `y':complex`] THEN
    STRIP_TAC THEN ASM_CASES_TAC `j:num = k` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "O2" (MP_TAC o SPECL
     [`(v:num->B->bool) j`; `(v:num->B->bool) k`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
       [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN USE_THEN "vinj" (fun th -> MP_TAC(MATCH_MP th
         (CONJ (ASSUME `(j:num) < n`) (CONJ (ASSUME `(k:num) < n`)
           (ASSUME `(v:num->B->bool) j = v k`))))) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
      `(cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) j) y` o
      REWRITE_RULE[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY]) THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [gbj 5 `j:num` MATCH_MP_TAC THEN USE_THEN "sub" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN gbj 5 `k:num` MATCH_MP_TAC THEN
      USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`j:num`; `i:num`; `y:complex`] THEN STRIP_TAC THEN
    gbj 6 `j:num` MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Moving the zeros of a function inside chart balls.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inverse of a nonconstant function is in the field, and none of its    *)
(* translates by constants is 0.                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_INV_NONCONSTANT = prove
 (`!(l:B ring) (h:complex->B) (f:B).
        field_extension (complex_ring,l) h /\ f IN ring_carrier l /\
        (!c. ~(f = h c))
        ==> ~(f = ring_0 l) /\ ring_inv l f IN ring_carrier l /\
            ring_sub l (ring_inv l f) (h (Cx(&0))) = ring_inv l f /\
            (!t. ~(ring_sub l (ring_inv l f) (h t) = ring_0 l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ ring_homomorphism (complex_ring,l) (h:complex->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. (h:complex->B) c IN ring_carrier l` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:complex->B) (Cx(&0)) = ring_0 l` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(f:B = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; RING_SUB_RZERO; RING_SUB_EQ_0] THEN
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  UNDISCH_TAC `!c. ~(f = (h:complex->B) c)` THEN
  DISCH_THEN(MP_TAC o SPEC `inv(t:complex)`) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
                  COMPLEX_RING_INV] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* The moving lemma. For k in a finite set J let v k be a place with a chart *)
(* ball of radius r k on which the uniformizer and the coefficients of the   *)
(* b i are regular, Phi k i primitives of the b i read in that chart, z k a  *)
(* point of the ball and eps k > 0; let the places cinv (v k) (z k) be       *)
(* distinct. If all zeros of f - t0 are simple and lie at such places, then  *)
(* there are e > 0 and points y t k of the same balls, within eps k of z k,  *)
(* for t in ball(t0,e) such that: the sum over J of                          *)
(* Phi k i (y t k) - Phi k i (z k) is 0; the divisor of the places           *)
(* cinv (v k) (y t k) minus that of the places cinv (v k) (z k) is           *)
(* principal (it is the divisor of (f - t) / (f - t0)); at a zero of f - t0  *)
(* the point y t k differs from z k unless t = t0; and there t |-> y t k     *)
(* covers a neighbourhood of z k. The points that are zeros of f - t0 move   *)
(* to the zeros of f - t in their chart balls (the local theorem of Abel),   *)
(* the others stay.                                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_SIMPLE_ZEROS_MOVE =
  let cnt = prove
   (`!(a:int) (b:int) p q.
        (p <=> &0 < a) /\ (q <=> &0 < b) /\
        (&0 < a ==> a = &1) /\ (&0 < b ==> b = &1) /\
        (a = b \/
         (~(a = &0) ==> b = min a (&0)) /\ (~(b = &0) ==> a = min b (&0)))
        ==> a - b = (if p then &1 else &0) - (if q then &1 else &0)`,
    REPEAT GEN_TAC THEN
    MAP_EVERY ASM_CASES_TAC [`p:bool`; `q:bool`] THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC) in
  let args =
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`] in
  let l2 = ISPECL (args @ [`w:B->bool`; `topspace (tp:(B->bool)topology)`])
    CURVE_CHART_GOOD_BALL in
  let l2hy = mk_forall(`w:B->bool`,
    mk_imp(`(w:B->bool) IN Z0`,lhand(concl l2))) in
  let l3 = SPEC `e3:real` (ISPECL (args @
   [`(v:num->B->bool) ((ix:(B->bool)->num) w)`;
    `(r:num->real) ((ix:(B->bool)->num) w)`;
    `(Phi:num->num->complex->complex) ((ix:(B->bool)->num) w)`;
    `(z:num->complex) ((ix:(B->bool)->num) w)`; `w:B->bool`;
    `(rr:(B->bool)->real) w`; `(Psi:(B->bool)->num->complex->complex) w`])
    CURVE_CHART_PRIMITIVE_COMPARE) in
  let l3h = list_mk_conj(butlast(conjuncts(lhand(concl l3)))) in
  let l3s = GEN `e3:real` (DISCH l3h (DISCH `&0 < (e3:real)`
    (MP l3 (end_itlist CONJ
      (CONJUNCTS(ASSUME l3h) @ [ASSUME `&0 < (e3:real)`]))))) in
  let l3hy = mk_forall(`w:B->bool`,mk_imp(`(w:B->bool) IN Z0`,l3h)) in
  prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (J:num->bool) (v:num->B->bool) (r:num->real)
    (Phi:num->num->complex->complex) (z:num->complex) (eps:num->real)
    (f:B) (t0:complex).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i. i < n
             ==> b i IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?g. g IN w /\
                             b i = SND(kahler_module (complex_ring,l) h) g
                                    (kahler_d (complex_ring,l) h
                                      (curve_uniformizer l w))) /\
        FINITE J /\
        (!k. k IN J
             ==> &0 < r k /\ curve_place (complex_ring,l) h (v k) /\
                 ball(cmap (v k) (v k),r k) SUBSET
                 IMAGE (cmap (v k)) (src (v k)) /\
                 (!y. y IN ball(cmap (v k) (v k),r k)
                      ==> curve_place (complex_ring,l) h (cinv (v k) y) /\
                          cinv (v k) y IN src (v k) /\
                          cmap (v k) (cinv (v k) y) = y /\
                          curve_uniformizer l (v k) IN cinv (v k) y /\
                          !i. i < n
                              ==> curve_kahler_coeff (complex_ring,l) h
                                   (curve_uniformizer l (v k)) (b i) IN
                                  cinv (v k) y) /\
                 (!i y. i < n /\ y IN ball(cmap (v k) (v k),r k)
                        ==> (Phi k i has_complex_derivative
                             curve_read_differential l h (tp,src,cmap,cinv)
                               (v k) (b i) y) (at y)) /\
                 z k IN ball(cmap (v k) (v k),r k) /\ &0 < eps k) /\
        (!j k. j IN J /\ k IN J /\ cinv (v j) (z j) = cinv (v k) (z k)
               ==> j = k) /\
        f IN ring_carrier l /\ (!t. ~(ring_sub l f (h t) = ring_0 l)) /\
        (!w. curve_place (complex_ring,l) h w /\
             &0 < curve_ord l w (ring_sub l f (h t0))
             ==> curve_ord l w (ring_sub l f (h t0)) = &1 /\
                 ?k. k IN J /\ cinv (v k) (z k) = w)
        ==> ?e y. &0 < e /\
                  (!t k. t IN ball(t0,e) /\ k IN J
                         ==> y t k IN ball(cmap (v k) (v k),r k) /\
                             norm(y t k - z k) < eps k) /\
                  (!t i. t IN ball(t0,e) /\ i < n
                         ==> vsum J (\k. Phi k i (y t k) - Phi k i (z k)) =
                             Cx(&0)) /\
                  (!t. t IN ball(t0,e)
                       ==> frag_sub
                            (iterate frag_add J
                              (\k. frag_of (cinv (v k) (y t k))))
                            (iterate frag_add J
                              (\k. frag_of (cinv (v k) (z k)))) IN
                           curve_principal_divisors (complex_ring,l) h) /\
                  (!t k. t IN ball(t0,e) /\ k IN J /\
                         &0 < curve_ord l (cinv (v k) (z k))
                                (ring_sub l f (h t0)) /\
                         y t k = z k
                         ==> t = t0) /\
                  (!k. k IN J /\
                       &0 < curve_ord l (cinv (v k) (z k))
                              (ring_sub l f (h t0))
                       ==> ?d. &0 < d /\
                               !q. norm(q - z k) < d
                                   ==> ?t. t IN ball(t0,e) /\ y t k = q)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe tr fin co ch man cpt hau mer reg finJ loc inj fc nc zer" THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. (h:complex->B) c IN ring_carrier l` (LABEL_TAC "hc") THENL
   [GEN_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN
    EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  USE_THEN "ch" (LABEL_TAC "top" o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_complex_charts]) THEN
  SUBGOAL_THEN
   `?Z0. !w. curve_place (complex_ring,l) (h:complex->B) w /\
             &0 < curve_ord l w (ring_sub l f (h (t0:complex))) <=>
             w IN Z0`
  (X_CHOOSE_THEN `Z0:(B->bool)->bool` (LABEL_TAC "zd")) THENL
   [EXISTS_TAC
     `{w | curve_place (complex_ring,l) (h:complex->B) w /\
           &0 < curve_ord l w (ring_sub l f (h (t0:complex)))}` THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B->bool. w IN Z0 ==> curve_place (complex_ring,l) (h:complex->B) w`
  (LABEL_TAC "zp") THENL
   [USE_THEN "zd" (fun th -> SIMP_TAC[GSYM th]); ALL_TAC] THEN
  USE_THEN "zd" (fun zd -> USE_THEN "zer" (LABEL_TAC "zz" o
    REWRITE_RULE[zd])) THEN
  USE_THEN "zz" (fun th -> LABEL_TAC "z1"
   (GEN `w:B->bool` (DISCH `(w:B->bool) IN Z0`
     (CONJUNCT1(UNDISCH(SPEC `w:B->bool` th)))))) THEN
  USE_THEN "zz" (fun th -> X_CHOOSE_THEN `ix:(B->bool)->num` (LABEL_TAC "ix")
   (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
     (GEN `w:B->bool` (DISCH `(w:B->bool) IN Z0`
       (CONJUNCT2(UNDISCH(SPEC `w:B->bool` th))))))) THEN
  SUBGOAL_THEN l2hy (fun hth ->
    MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
     (GEN `w:B->bool` (DISCH `(w:B->bool) IN Z0`
       (MATCH_MP l2 (UNDISCH(SPEC `w:B->bool` hth))))))) THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[OPEN_IN_TOPSPACE] THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:(B->bool)->real`
   (X_CHOOSE_THEN `Psi:(B->bool)->num->complex->complex`
     (LABEL_TAC "loc2"))) THEN
  SUBGOAL_THEN l3hy (LABEL_TAC "h22") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ix" (fun th -> STRIP_ASSUME_TAC
      (MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))) THEN
    USE_THEN "loc" (fun th -> STRIP_ASSUME_TAC
      (MATCH_MP th (ASSUME `(ix:(B->bool)->num) w IN J`))) THEN
    USE_THEN "loc2" (fun th -> STRIP_ASSUME_TAC
      (MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:B->bool. w IN Z0 ==> &0 < (eps:num->real) (ix w)`
  (LABEL_TAC "epos") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ix" (fun th -> ASSUME_TAC
      (CONJUNCT1(MATCH_MP th (ASSUME `(w:B->bool) IN Z0`)))) THEN
    USE_THEN "loc" (fun th -> ACCEPT_TAC(el 6 (CONJUNCTS
      (MATCH_MP th (ASSUME `(ix:(B->bool)->num) w IN J`)))));
    ALL_TAC] THEN
  USE_THEN "h22" (fun hth -> USE_THEN "epos" (fun eth ->
    MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]
     (GEN `w:B->bool` (DISCH `(w:B->bool) IN Z0`
       (CONJUNCT1(MP
         (MP (SPEC `(eps:num->real) ((ix:(B->bool)->num) w)` l3s)
             (UNDISCH(SPEC `w:B->bool` hth)))
         (UNDISCH(SPEC `w:B->bool` eth))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `dw:(B->bool)->real` (LABEL_TAC "l3")) THEN
  MP_TAC(ISPECL (args @
   [`f:B`; `t0:complex`; `Z0:(B->bool)->bool`; `dw:(B->bool)->real`])
    CURVE_SIMPLE_FIBRE_LOCAL_ABEL) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 12 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "zd" (fun th -> REWRITE_TAC[th]);
      USE_THEN "z1" ACCEPT_TAC;
      X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      USE_THEN "l3" (fun th -> ACCEPT_TAC(CONJUNCT1
        (MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))))];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "finZ")
   (X_CHOOSE_THEN `e:real` (X_CHOOSE_THEN `r4:(B->bool)->real`
     (X_CHOOSE_THEN `a4:(B->bool)->complex->complex` (fun th ->
        MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
         (zip ["e0"; "c1"; "c2"; "c3"; "c4"; "c5"; "c6"; "c7"; "c8"; "c9"]
              (CONJUNCTS th))))))) THEN
  SUBGOAL_THEN
   `!(w:B->bool) (y':complex).
        w IN Z0 /\ y' IN ball((cmap:(B->bool)->(B->bool)->complex) w w,r4 w)
        ==> y' IN ball(cmap w w,dw w) /\ y' IN ball(cmap w w,rr w)`
  (LABEL_TAC "in4") THENL
   [REWRITE_TAC[IN_BALL] THEN REPEAT STRIP_TAC THEN
    USE_THEN "c1" (fun th -> MP_TAC(CONJUNCT1(CONJUNCT2
      (MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))))) THEN
    USE_THEN "l3" (fun th -> MP_TAC(CONJUNCT1(CONJUNCT2
      (MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))))) THEN
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN J /\
        (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k) IN Z0
        ==> (ix:(B->bool)->num) (cinv (v k) (z k)) = k`
  (LABEL_TAC "ixk") THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "ix" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN J /\
        &0 < curve_ord l
              ((cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k))
              (ring_sub l f ((h:complex->B) t0))
        ==> cinv (v k) (z k) IN Z0`
  (LABEL_TAC "pz") THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    USE_THEN "zd" (fun th -> REWRITE_TAC[GSYM th]) THEN CONJ_TAC THENL
     [USE_THEN "loc" (fun th ->
        let cs = CONJUNCTS(MATCH_MP th (ASSUME `(k:num) IN J`)) in
        MP_TAC(MATCH_MP (el 3 cs) (el 5 cs))) THEN
      SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y:complex->num->complex.
      (!t k. (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
             IN Z0
             ==> y t k = (cmap:(B->bool)->(B->bool)->complex) (v k)
                           (cinv (cinv (v k) (z k))
                                 ((a4:(B->bool)->complex->complex)
                                    (cinv (v k) (z k)) t))) /\
      (!t k. ~(cinv (v k) (z k) IN Z0) ==> y t k = z k)`
  (X_CHOOSE_THEN `y:complex->num->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "y1") (LABEL_TAC "y0"))) THENL
   [EXISTS_TAC
     `\(t:complex) (k:num).
        if (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
           IN Z0
        then (cmap:(B->bool)->(B->bool)->complex) (v k)
               (cinv (cinv (v k) (z k))
                     ((a4:(B->bool)->complex->complex) (cinv (v k) (z k)) t))
        else z k` THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t k. t IN ball(t0,e) /\ k IN J /\
          (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
          IN Z0
          ==> (y:complex->num->complex) t k IN
              ball((cmap:(B->bool)->(B->bool)->complex) (v k) (v k),r k) /\
              norm(y t k - z k) < eps k /\
              cinv (v k) (y t k) =
              cinv (cinv (v k) (z k))
                   ((a4:(B->bool)->complex->complex) (cinv (v k) (z k)) t) /\
              (!i. i < n
                   ==> (Phi:num->num->complex->complex) k i (y t k) -
                       Phi k i (z k) =
                       (Psi:(B->bool)->num->complex->complex)
                         (cinv (v k) (z k)) i (a4 (cinv (v k) (z k)) t) -
                       Psi (cinv (v k) (z k)) i
                           (cmap (cinv (v k) (z k)) (cinv (v k) (z k))))`
  (LABEL_TAC "key") THENL
   [MAP_EVERY X_GEN_TAC [`t:complex`; `k:num`] THEN STRIP_TAC THEN
    USE_THEN "y1" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
     `(cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
      IN Z0`)]) THEN
    USE_THEN "ixk" (fun th -> ASSUME_TAC(MATCH_MP th (CONJ
     (ASSUME `(k:num) IN J`)
     (ASSUME `(cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
              IN Z0`)))) THEN
    USE_THEN "loc" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
      (MATCH_MP th (ASSUME `(k:num) IN J`))))) THEN
    ABBREV_TAC
     `w = (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)` THEN
    USE_THEN "c5" (fun th -> ASSUME_TAC(CONJUNCT1(MATCH_MP th (CONJ
     (ASSUME `(w:B->bool) IN Z0`) (ASSUME `(t:complex) IN ball(t0,e)`))))) THEN
    USE_THEN "in4" (fun th -> ASSUME_TAC(CONJUNCT1(MATCH_MP th (CONJ
     (ASSUME `(w:B->bool) IN Z0`)
     (ASSUME `(a4:(B->bool)->complex->complex) w t IN
              ball((cmap:(B->bool)->(B->bool)->complex) w w,r4 w)`))))) THEN
    USE_THEN "l3" (fun th -> MP_TAC(MATCH_MP
     (CONJUNCT2(CONJUNCT2(MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))))
     (ASSUME `(a4:(B->bool)->complex->complex) w t IN
              ball((cmap:(B->bool)->(B->bool)->complex) w w,dw w)`))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `(v:num->B->bool) k`]
      CURVE_COMPLEX_CHARTS_CENTRE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`e:real`; `y:complex->num->complex`] THEN
  USE_THEN "e0" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:complex`; `k:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `(cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
      IN Z0`
    THENL
     [USE_THEN "key" (fun th -> MP_TAC(MATCH_MP th (CONJ
       (ASSUME `(t:complex) IN ball(t0,e)`) (CONJ (ASSUME `(k:num) IN J`)
       (ASSUME `(cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k)
                  (z k) IN Z0`))))) THEN
      SIMP_TAC[];
      USE_THEN "y0" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `~((cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
          IN Z0)`)]) THEN
      REWRITE_TAC[VECTOR_SUB_REFL; NORM_0] THEN
      USE_THEN "loc" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(k:num) IN J`))) THEN
      SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "p1")] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:complex`; `i:num`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {k | k IN J /\
                (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k)
                  (z k) IN Z0}
           (\k. (Phi:num->num->complex->complex) k i
                  ((y:complex->num->complex) t k) - Phi k i (z k))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_SUPERSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      USE_THEN "y0" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
       `~((cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
          IN Z0)`)]) THEN
      REWRITE_TAC[VECTOR_SUB_REFL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum Z0 (\w. (Psi:(B->bool)->num->complex->complex) w i
                     ((a4:(B->bool)->complex->complex) w t) -
                   Psi w i ((cmap:(B->bool)->(B->bool)->complex) w w))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
      MAP_EVERY EXISTS_TAC
       [`\k. (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k)
               ((z:num->complex) k)`;
        `ix:(B->bool)->num`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
        USE_THEN "ix" (fun th -> STRIP_ASSUME_TAC
          (MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `k:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [USE_THEN "ixk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN
        USE_THEN "key" (fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS
         (MATCH_MP th (CONJ
           (ASSUME `(t:complex) IN ball(t0,e)`) (CONJ (ASSUME `(k:num) IN J`)
           (ASSUME `(cinv:(B->bool)->complex->(B->bool))
                      ((v:num->B->bool) k) (z k) IN Z0`))))))) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "c9" (MP_TAC o SPEC
      `Psi:(B->bool)->num->complex->complex`) THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`w:B->bool`; `i':num`; `y':complex`] THEN
      STRIP_TAC THEN
      USE_THEN "loc2" (fun th -> MATCH_MP_TAC(el 5 (CONJUNCTS
        (MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))))) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "in4" (fun th -> ACCEPT_TAC(CONJUNCT2(MATCH_MP th (CONJ
       (ASSUME `(w:B->bool) IN Z0`)
       (ASSUME `(y':complex) IN
                ball((cmap:(B->bool)->(B->bool)->complex) w w,r4 w)`)))));
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[FREE_ABELIAN_GROUP_CLOSURE]
       `(d:A frag) IN group_carrier(free_abelian_group s) /\
        d' IN group_carrier(free_abelian_group s)
        ==> frag_sub d d' IN group_carrier(free_abelian_group s)`) THEN
      CONJ_TAC THEN MATCH_MP_TAC FREE_ABELIAN_GROUP_ITERATE THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM] THENL
       [USE_THEN "p1" (fun p1 -> USE_THEN "loc" (fun th ->
          MP_TAC(MATCH_MP
           (el 3 (CONJUNCTS(MATCH_MP th (ASSUME `(k:num) IN J`))))
           (CONJUNCT1(MATCH_MP p1 (CONJ
             (ASSUME `(t:complex) IN ball(t0,e)`)
             (ASSUME `(k:num) IN J`))))))) THEN
        SIMP_TAC[];
        USE_THEN "loc" (fun th ->
          let cs = CONJUNCTS(MATCH_MP th (ASSUME `(k:num) IN J`)) in
          MP_TAC(MATCH_MP (el 3 cs) (el 5 cs))) THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_div l (ring_sub l f ((h:complex->B) t)) (ring_sub l f (h t0))` THEN
    SUBGOAL_THEN
     `ring_sub l f ((h:complex->B) t) IN ring_carrier l /\
      ring_sub l f (h (t0:complex)) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_DIV]; ASM_SIMP_TAC[FIELD_DIV_EQ_0]; ALL_TAC] THEN
    X_GEN_TAC `u:B->bool` THEN DISCH_THEN(LABEL_TAC "pu") THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `u:B->bool`;
                   `ring_sub l f ((h:complex->B) t)`;
                   `ring_sub l f ((h:complex->B) t0)`] CURVE_ORD_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "finJ" (fun th ->
      SIMP_TAC[th; DEST_FRAG_SUB; DEST_FRAG_SUM; DEST_FRAG_OF]) THEN
    SUBGOAL_THEN
     `isum J (\k. if u = (cinv:(B->bool)->complex->(B->bool))
                           ((v:num->B->bool) k)
                           ((y:complex->num->complex) t k)
                  then &1 else &0) -
      isum J (\k. if u = cinv (v k) ((z:num->complex) k) then &1 else &0) =
      isum Z0 (\w. if u = cinv w ((a4:(B->bool)->complex->complex) w t)
                   then &1 else &0) -
      isum Z0 (\w. if u = w then &1 else &0)`
    (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "finJ" (fun fj -> USE_THEN "finZ" (fun fz ->
        SIMP_TAC[GSYM ISUM_SUB; fj; fz])) THEN
      TRANS_TAC EQ_TRANS
       `isum {k | k IN J /\
                  (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k)
                    (z k) IN Z0}
             (\k. (if u = cinv (v k) ((y:complex->num->complex) t k)
                   then &1 else &0) -
                  (if u = cinv (v k) (z k) then &1 else &0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_SUPERSET THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN X_GEN_TAC `k:num` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        USE_THEN "y0" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
         `~((cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
            IN Z0)`)]) THEN
        REWRITE_TAC[INT_SUB_REFL];
        ALL_TAC] THEN
      MATCH_MP_TAC ISUM_EQ_GENERAL_INVERSES THEN
      MAP_EVERY EXISTS_TAC
       [`\k. (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k)
               ((z:num->complex) k)`;
        `ix:(B->bool)->num`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
        USE_THEN "ix" (fun th -> STRIP_ASSUME_TAC
          (MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))) THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `k:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [USE_THEN "ixk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "key" (fun th -> REWRITE_TAC[el 2 (CONJUNCTS
         (MATCH_MP th (CONJ
           (ASSUME `(t:complex) IN ball(t0,e)`) (CONJ (ASSUME `(k:num) IN J`)
           (ASSUME `(cinv:(B->bool)->complex->(B->bool))
                      ((v:num->B->bool) k) (z k) IN Z0`)))))])];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\w. (cinv:(B->bool)->complex->(B->bool)) w
             ((a4:(B->bool)->complex->complex) w t)`;
      `Z0:(B->bool)->bool`; `u:B->bool`] ISUM_INDICATOR_INJ) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`w1:B->bool`; `w2:B->bool`] THEN STRIP_TAC THEN
      USE_THEN "c3" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`(a4:(B->bool)->complex->complex) w1 t`;
        `(a4:(B->bool)->complex->complex) w2 t`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "c5" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th (CONJ
         (ASSUME `(w1:B->bool) IN Z0`)
         (ASSUME `(t:complex) IN ball(t0,e)`)))));
        USE_THEN "c5" (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP th (CONJ
         (ASSUME `(w2:B->bool) IN Z0`)
         (ASSUME `(t:complex) IN ball(t0,e)`)))))];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REWRITE_TAC[ISUM_INDICATOR] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC cnt THEN REPEAT CONJ_TAC THENL
     [USE_THEN "pu" (fun pu -> USE_THEN "c7" (fun th ->
        REWRITE_TAC[MATCH_MP th (CONJ
          (ASSUME `(t:complex) IN ball(t0,e)`) pu)]));
      USE_THEN "zd" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "pu" (fun th -> REWRITE_TAC[th]);
      USE_THEN "pu" (fun pu -> USE_THEN "c7" (fun th ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP th (CONJ
          (ASSUME `(t:complex) IN ball(t0,e)`) pu)))));
      DISCH_TAC THEN
      USE_THEN "pu" (fun pu -> USE_THEN "zer" (fun th ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP th (CONJ pu
          (ASSUME `&0 < curve_ord l (u:B->bool)
                         (ring_sub l f ((h:complex->B) t0))`))))));
      ASM_CASES_TAC `t:complex = t0` THENL
       [DISJ1_TAC THEN ASM_REWRITE_TAC[];
        DISJ2_TAC THEN CONJ_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC CURVE_ORD_SUB_CONST_SHIFT THEN
        EXISTS_TAC `complex_ring` THEN
        ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]]];
    MAP_EVERY X_GEN_TAC [`t:complex`; `k:num`] THEN STRIP_TAC THEN
    USE_THEN "pz" (fun th -> ASSUME_TAC(MATCH_MP th (CONJ
     (ASSUME `(k:num) IN J`)
     (ASSUME `&0 < curve_ord l
                     ((cinv:(B->bool)->complex->(B->bool))
                        ((v:num->B->bool) k) (z k))
                     (ring_sub l f ((h:complex->B) t0))`)))) THEN
    USE_THEN "key" (fun th -> MP_TAC(el 2 (CONJUNCTS(MATCH_MP th (CONJ
     (ASSUME `(t:complex) IN ball(t0,e)`) (CONJ (ASSUME `(k:num) IN J`)
     (ASSUME `(cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k)
                (z k) IN Z0`))))))) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `w = (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)` THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `(t0:complex) IN ball(t0,e)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CENTRE_IN_BALL]; ALL_TAC] THEN
    USE_THEN "c5" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th (CONJ
     (ASSUME `(w:B->bool) IN Z0`) (ASSUME `(t:complex) IN ball(t0,e)`))))) THEN
    USE_THEN "c5" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th (CONJ
     (ASSUME `(w:B->bool) IN Z0`)
     (ASSUME `(t0:complex) IN ball(t0,e)`))))) THEN
    USE_THEN "c4" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(w:B->bool) IN Z0`)]) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`]
      CURVE_COMPLEX_CHARTS_CENTRE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    USE_THEN "pz" (fun th -> ASSUME_TAC(MATCH_MP th (CONJ
     (ASSUME `(k:num) IN J`)
     (ASSUME `&0 < curve_ord l
                     ((cinv:(B->bool)->complex->(B->bool))
                        ((v:num->B->bool) k) (z k))
                     (ring_sub l f ((h:complex->B) t0))`)))) THEN
    USE_THEN "ixk" (fun th -> ASSUME_TAC(MATCH_MP th (CONJ
     (ASSUME `(k:num) IN J`)
     (ASSUME `(cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
              IN Z0`)))) THEN
    USE_THEN "y1" (fun th -> LABEL_TAC "yk" (MATCH_MP th (ASSUME
     `(cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)
      IN Z0`))) THEN
    ABBREV_TAC
     `w = (cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k) (z k)` THEN
    USE_THEN "c8" (fun th -> X_CHOOSE_THEN `d4:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ev")))
     (MATCH_MP th (ASSUME `(w:B->bool) IN Z0`))) THEN
    USE_THEN "h22" (fun hth -> MP_TAC(CONJUNCT2
     (MP (MP (SPEC `d4:real` l3s)
             (MP (SPEC `w:B->bool` hth) (ASSUME `(w:B->bool) IN Z0`)))
         (ASSUME `&0 < (d4:real)`)))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d5:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "back"))) THEN
    EXISTS_TAC `d5:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:complex` THEN DISCH_TAC THEN
    USE_THEN "back" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
     (ASSUME `norm((q:complex) - (z:num->complex) k) < (d5:real)`))) THEN
    ABBREV_TAC
     `yq = (cmap:(B->bool)->(B->bool)->complex) w
             ((cinv:(B->bool)->complex->(B->bool)) ((v:num->B->bool) k)
                q)` THEN
    SUBGOAL_THEN
     `yq IN ball((cmap:(B->bool)->(B->bool)->complex) w w,d4) /\
      yq IN ball(cmap w w,r4 w)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_BALL] THEN
      UNDISCH_TAC
       `norm((yq:complex) - (cmap:(B->bool)->(B->bool)->complex) w w) <
        (d4:real)` THEN
      UNDISCH_TAC `(d4:real) <= r4 (w:B->bool)` THEN
      CONV_TAC NORM_ARITH;
      ALL_TAC] THEN
    EXISTS_TAC
     `curve_eval (complex_ring,l) (h:complex->B)
       ((cinv:(B->bool)->complex->(B->bool)) w yq) f` THEN
    CONJ_TAC THENL
     [USE_THEN "ev" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(a4:(B->bool)->complex->complex) w
       (curve_eval (complex_ring,l) (h:complex->B) (cinv w yq) f) = yq`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "c6" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "ev" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(cinv:(B->bool)->complex->(B->bool)) w yq =
      cinv ((v:num->B->bool) k) q`
    SUBST1_TAC THENL
     [EXPAND_TAC "yq" THEN
      MP_TAC(ISPECL
       [`l:B ring`; `h:complex->B`; `tp:(B->bool)topology`;
        `src:(B->bool)->(B->bool)->bool`;
        `cmap:(B->bool)->(B->bool)->complex`;
        `cinv:(B->bool)->complex->(B->bool)`; `w:B->bool`]
        CURVE_COMPLEX_CHARTS_CENTRE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "loc" (fun th -> MP_TAC(MATCH_MP
     (el 3 (CONJUNCTS(MATCH_MP th (ASSUME `(k:num) IN J`))))
     (ASSUME `(q:complex) IN
              ball((cmap:(B->bool)->(B->bool)->complex)
                     ((v:num->B->bool) k) (v k),r k)`))) THEN
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* No pencil inside the polydisc, and the lemma of one point.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function whose poles are at most simple and lie among the n points      *)
(* cinv (P j) (z j) of a point z of the polydisc is constant. Otherwise the  *)
(* zeros of 1 / f - t, t near 0, would be points y t of the polydisc with    *)
(* the same sums of primitives as z, so y t = z; but the points at the poles *)
(* of f move with t.                                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_POLYDISC_NO_PENCIL = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi (z:num->complex) (f:B).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi) /\
        (!j. j < n ==> z j IN ball(cmap (P j) (P j),s)) /\
        f IN ring_carrier l /\
        (!w. curve_place (complex_ring,l) h w
             ==> (if ?j. j < n /\ cinv (P j) (z j) = w then -- &1 else &0) <=
                 curve_ord l w f)
        ==> ?c. f = h c`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fe tr fin co can ch man cpt hau con mer inj bas pd zin fc pol" THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `n:num`;
                 `b:num->(B->B)->bool`]
    CURVE_REGULAR_DIFFERENTIALS_BASIS_REGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "reg")] THEN
  USE_THEN "pd" (fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["s0"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"]
          (CONJUNCTS(REWRITE_RULE[curve_abel_polydisc] th)))) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "ncf" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `f:B`] CURVE_INV_NONCONSTANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (CONJUNCTS_THEN2
   (LABEL_TAC "gc") (CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "gnc")))) THEN
  SUBGOAL_THEN
   `!w. curve_place (complex_ring,l) (h:complex->B) w /\
        &0 < curve_ord l w (ring_sub l (ring_inv l f) (h (Cx(&0))))
        ==> curve_ord l w (ring_sub l (ring_inv l f) (h (Cx(&0)))) = &1 /\
            ?k. k IN {j | j < n} /\
                (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) k)
                  ((z:num->complex) k) = w`
  (LABEL_TAC "zer") THENL
   [X_GEN_TAC `w:B->bool` THEN
    USE_THEN "g0" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "pos")) THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w:B->bool`;
                   `f:B`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E") THEN
    USE_THEN "pw" (fun pw -> USE_THEN "pol" (fun th ->
      MP_TAC(MATCH_MP th pw))) THEN
    COND_CASES_TAC THEN DISCH_THEN(LABEL_TAC "lo") THENL
     [REWRITE_TAC[]; MATCH_MP_TAC(TAUT `F ==> p`)] THEN
    REMOVE_THEN "lo" MP_TAC THEN REMOVE_THEN "pos" MP_TAC THEN
    REMOVE_THEN "E" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `{j:num | j < n}`; `P:num->B->bool`; `(\j. s):num->real`;
    `Phi:num->num->complex->complex`; `z:num->complex`;
    `(\j. &1):num->real`; `ring_inv l (f:B)`; `Cx(&0)`]
    CURVE_SIMPLE_ZEROS_MOVE)) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 10 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL [REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; REAL_LT_01] THEN X_GEN_TAC `k:num` THEN
      DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "s0" ACCEPT_TAC;
        USE_THEN "d2" (fun th -> ACCEPT_TAC(CONJUNCT1
          (MATCH_MP th (ASSUME `(k:num) < n`))));
        USE_THEN "d2" (fun th -> ACCEPT_TAC(CONJUNCT2
          (MATCH_MP th (ASSUME `(k:num) < n`))));
        X_GEN_TAC `y':complex` THEN DISCH_TAC THEN
        USE_THEN "d3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`i:num`; `y':complex`] THEN STRIP_TAC THEN
        USE_THEN "d5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "zin" (fun th -> ACCEPT_TAC
          (MATCH_MP th (ASSUME `(k:num) < n`)))];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
      USE_THEN "d4" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`(z:num->complex) j`; `(z:num->complex) k`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "zin" (fun th -> ACCEPT_TAC
          (MATCH_MP th (ASSUME `(j:num) < n`)));
        USE_THEN "zin" (fun th -> ACCEPT_TAC
          (MATCH_MP th (ASSUME `(k:num) < n`)))];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` (X_CHOOSE_THEN `y:complex->num->complex`
   (fun th -> MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["e0"; "m1"; "m2"; "m3"; "m4"; "m5"] (CONJUNCTS th))))) THEN
  SUBGOAL_THEN
   `?w. curve_place (complex_ring,l) (h:complex->B) w /\
        curve_ord l w f < &0`
  (X_CHOOSE_THEN `w0:B->bool` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `x:B`]
      CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[EXTENSION; curve_lspace; IN_ELIM_THM; IN_IMAGE; DEST_FRAG_0;
                INT_ADD_RID; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(MP_TAC o SPEC `f:B`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; INT_NOT_LE];
    ALL_TAC] THEN
  USE_THEN "pol" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `curve_place (complex_ring,l) (h:complex->B) w0`))) THEN
  COND_CASES_TAC THENL
   [DISCH_THEN(K ALL_TAC);
    UNDISCH_TAC `curve_ord l (w0:B->bool) (f:B) < &0` THEN INT_ARITH_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `k0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `Cx(e / &2) IN ball(Cx(&0),e) /\ ~(Cx(e / &2) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG; COMPLEX_NORM_CX;
                CX_INJ] THEN
    USE_THEN "e0" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "d6" (MP_TAC o SPECL
   [`(y:complex->num->complex) (Cx(e / &2))`; `z:num->complex`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REMOVE_THEN "m1" (MP_TAC o SPECL [`Cx(e / &2)`; `j:num`]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      USE_THEN "zin" (fun th -> ACCEPT_TAC
        (MATCH_MP th (ASSUME `(j:num) < n`)));
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REMOVE_THEN "m2" (MP_TAC o SPECL [`Cx(e / &2)`; `i:num`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT; COMPLEX_SUB_0]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k0:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REMOVE_THEN "m4" (MP_TAC o SPECL [`Cx(e / &2)`; `k0:num`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `w0:B->bool`;
                 `f:B`] CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `curve_ord l (w0:B->bool) (f:B) < &0` THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The local step of the lemma of one point. Let z1 be a point of the        *)
(* polydisc and q1 a point of a chart ball at a further place Q0 with        *)
(* primitives Phi0, such that the n + 1 places are distinct. Then every      *)
(* point z2 of the polydisc and every q2 near q1 with the same sums          *)
(* (sum over j of Phi j i (z2 j)) + Phi0 i q2 give a linearly equivalent     *)
(* divisor of degree n + 1. By Riemann's inequality (the number n of the     *)
(* differentials is the genus) there is a nonconstant f with poles at most   *)
(* simple and among the n + 1 places; it has a pole at the place of q1,      *)
(* since there is no pencil inside the polydisc; the zeros of 1 / f - t are  *)
(* n + 1 such points with the same sums, by the moving lemma, and they are   *)
(* all the points near the given ones with these sums, by the polydisc.      *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_POLYDISC_ONE_POINT_LOCAL = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi (Q0:B->bool) rho0
    (Phi0:num->complex->complex) (z1:num->complex) (q1:complex).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi) /\
        &0 < rho0 /\ curve_place (complex_ring,l) h Q0 /\
        ball(cmap Q0 Q0,rho0) SUBSET IMAGE (cmap Q0) (src Q0) /\
        (!y. y IN ball(cmap Q0 Q0,rho0)
             ==> curve_place (complex_ring,l) h (cinv Q0 y) /\
                 cinv Q0 y IN src Q0 /\
                 cmap Q0 (cinv Q0 y) = y /\
                 curve_uniformizer l Q0 IN cinv Q0 y /\
                 !i. i < n
                     ==> curve_kahler_coeff (complex_ring,l) h
                          (curve_uniformizer l Q0) (b i) IN cinv Q0 y) /\
        (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho0)
               ==> (Phi0 i has_complex_derivative
                    curve_read_differential l h (tp,src,cmap,cinv) Q0 (b i) y)
                   (at y)) /\
        (!j. j < n ==> z1 j IN ball(cmap (P j) (P j),s)) /\
        q1 IN ball(cmap Q0 Q0,rho0) /\
        (!j. j < n ==> ~(cinv (P j) (z1 j) = cinv Q0 q1))
        ==> ?d. &0 < d /\
                !q2 z2.
                   norm(q2 - q1) < d /\
                   (!j. j < n ==> z2 j IN ball(cmap (P j) (P j),s)) /\
                   (!i. i < n
                        ==> vsum {j | j < n} (\j. Phi j i (z2 j)) +
                            Phi0 i q2 =
                            vsum {j | j < n} (\j. Phi j i (z1 j)) +
                            Phi0 i q1)
                   ==> frag_sub
                        (frag_add (iterate frag_add {j | j < n}
                                     (\j. frag_of (cinv (P j) (z2 j))))
                                  (frag_of (cinv Q0 q2)))
                        (frag_add (iterate frag_add {j | j < n}
                                     (\j. frag_of (cinv (P j) (z1 j))))
                                  (frag_of (cinv Q0 q1))) IN
                       curve_principal_divisors (complex_ring,l) h`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fe tr fin co can ch man cpt hau con mer inj bas pd " ^
             "g1 g2 g3 g4 pr0 z1s q1b dq") THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `x:B`; `n:num`;
                 `b:num->(B->B)->bool`]
    CURVE_REGULAR_DIFFERENTIALS_BASIS_REGULAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "reg")] THEN
  USE_THEN "pd" (fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["s0"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"]
          (CONJUNCTS(REWRITE_RULE[curve_abel_polydisc] th)))) THEN
  SUBGOAL_THEN
   `(!j. j < n
         ==> curve_place (complex_ring,l) (h:complex->B)
              ((cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
                 ((z1:num->complex) j))) /\
    curve_place (complex_ring,l) h (cinv (Q0:B->bool) (q1:complex))`
  (CONJUNCTS_THEN2 (LABEL_TAC "pj") (LABEL_TAC "pq1")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "z1s" (fun zs -> USE_THEN "d3" (fun th -> MP_TAC(MATCH_MP th
       (CONJ (ASSUME `(j:num) < n`)
             (MATCH_MP zs (ASSUME `(j:num) < n`)))))) THEN
      SIMP_TAC[];
      USE_THEN "q1b" (fun qb -> USE_THEN "g4" (fun th ->
        MP_TAC(MATCH_MP th qb))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j k. j < n /\ k < n /\
          (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
            ((z1:num->complex) j) = cinv (P k) (z1 k)
          ==> j = k`
  (LABEL_TAC "pinj") THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN
    USE_THEN "d4" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(z1:num->complex) j`; `(z1:num->complex) k`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "z1s" (fun th -> ACCEPT_TAC
        (MATCH_MP th (ASSUME `(j:num) < n`)));
      USE_THEN "z1s" (fun th -> ACCEPT_TAC
        (MATCH_MP th (ASSUME `(k:num) < n`)))];
    ALL_TAC] THEN
  ABBREV_TAC
   `d1 = frag_add
          (iterate frag_add {j | j < n}
            (\j. frag_of ((cinv:(B->bool)->complex->(B->bool))
                            ((P:num->B->bool) j) ((z1:num->complex) j))))
          (frag_of (cinv (Q0:B->bool) (q1:complex)))` THEN
  SUBGOAL_THEN
   `!u. dest_frag (d1:(B->bool)frag) u =
        (if ?j. j < n /\
                (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
                  ((z1:num->complex) j) = u
         then &1 else &0) +
        (if u = cinv (Q0:B->bool) (q1:complex) then &1 else &0)`
  (LABEL_TAC "dT") THENL
   [X_GEN_TAC `u:B->bool` THEN EXPAND_TAC "d1" THEN
    SIMP_TAC[DEST_FRAG_ADD; DEST_FRAG_SUM; FINITE_NUMSEG_LT;
             DEST_FRAG_OF] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`\j:num. (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
                 ((z1:num->complex) j)`;
      `{j:num | j < n}`; `u:B->bool`] ISUM_INDICATOR_INJ) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [USE_THEN "pinj" ACCEPT_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`;
                 `d1:(B->bool)frag`] CURVE_LSPACE_NONCONSTANT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tr" (ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "d1" THEN
      MATCH_MP_TAC(MESON[FREE_ABELIAN_GROUP_CLOSURE]
       `(d:A frag) IN group_carrier(free_abelian_group s) /\
        d' IN group_carrier(free_abelian_group s)
        ==> frag_add d d' IN group_carrier(free_abelian_group s)`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FREE_ABELIAN_GROUP_ITERATE THEN
        REWRITE_TAC[IN_ELIM_THM; FRAG_OF_IN_FREE_ABELIAN_GROUP] THEN
        USE_THEN "pj" ACCEPT_TAC;
        REWRITE_TAC[FRAG_OF_IN_FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
        USE_THEN "pq1" ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
      USE_THEN "dT" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_genus (complex_ring,l) (h:complex->B) = n`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CURVE_GENUS_REGULAR_DIFFERENTIALS_BASIS THEN
      MAP_EVERY EXISTS_TAC [`x:B`; `b:num->(B->B)->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_divisor_degree (complex_ring,l) (h:complex->B) d1 = &n + &1`
    SUBST1_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
    EXPAND_TAC "d1" THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_OF] THEN
    SIMP_TAC[CURVE_DIVISOR_DEGREE_ITERATE; FINITE_NUMSEG_LT;
             CURVE_DIVISOR_DEGREE_OF] THEN
    BINOP_TAC THENL
     [TRANS_TAC EQ_TRANS `isum {j:num | j < n} (\j. &1)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC CURVE_PLACE_DEGREE_COMPLEX THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "pj" (fun th -> ACCEPT_TAC
          (MATCH_MP th (ASSUME `(j:num) < n`)));
        SIMP_TAC[ISUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                 INT_MUL_RID]];
      AP_TERM_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_COMPLEX THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 (LABEL_TAC "fc")
   (CONJUNCTS_THEN2
     (LABEL_TAC "ncf" o REWRITE_RULE
       [IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV; NOT_EXISTS_THM])
     (LABEL_TAC "fo")))) THEN
  SUBGOAL_THEN
   `curve_ord l ((cinv:(B->bool)->complex->(B->bool)) (Q0:B->bool)
                   (q1:complex)) (f:B) < &0`
  (LABEL_TAC "pq") THENL
   [REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
      `src:(B->bool)->(B->bool)->bool`;
      `cmap:(B->bool)->(B->bool)->complex`;
      `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
      `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`;
      `z1:num->complex`; `f:B`] CURVE_ABEL_POLYDISC_NO_PENCIL) THEN
    ANTS_TAC THENL
     [REPLICATE_TAC 14 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      CONJ_TAC THENL [USE_THEN "z1s" ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "fc" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
      USE_THEN "fo" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `curve_place (complex_ring,l) (h:complex->B) u`))) THEN
      USE_THEN "dT" (fun th -> REWRITE_TAC[th]) THEN
      ASM_CASES_TAC `(u:B->bool) = cinv (Q0:B->bool) (q1:complex)` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN
         `~(?j. j < n /\
                (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
                  ((z1:num->complex) j) = cinv (Q0:B->bool) (q1:complex))`
        (fun th -> REWRITE_TAC[th]) THENL
         [REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
          USE_THEN "dq" ACCEPT_TAC;
          ALL_TAC] THEN
        DISCH_THEN(K ALL_TAC) THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `c:complex` MP_TAC) THEN
      USE_THEN "ncf" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `h:complex->B`; `f:B`] CURVE_INV_NONCONSTANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (CONJUNCTS_THEN2
   (LABEL_TAC "gc") (CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "gnc")))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `n INSERT {j:num | j < n}`;
    `\k:num. if k = n then (Q0:B->bool) else (P:num->B->bool) k`;
    `\k:num. if k = n then (rho0:real) else s`;
    `\k:num. if k = n then (Phi0:num->complex->complex)
             else (Phi:num->num->complex->complex) k`;
    `\k:num. if k = n then (q1:complex) else (z1:num->complex) k`;
    `(\k. &1):num->real`; `ring_inv l (f:B)`; `Cx(&0)`]
    CURVE_SIMPLE_ZEROS_MOVE)) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 10 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_INSERT; FINITE_NUMSEG_LT]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_INSERT; IN_ELIM_THM; REAL_LT_01] THEN
      X_GEN_TAC `k:num` THEN
      DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
       [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LT_IMP_NE th]) THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "s0" ACCEPT_TAC;
          USE_THEN "d2" (fun th -> ACCEPT_TAC(CONJUNCT1
            (MATCH_MP th (ASSUME `(k:num) < n`))));
          USE_THEN "d2" (fun th -> ACCEPT_TAC(CONJUNCT2
            (MATCH_MP th (ASSUME `(k:num) < n`))));
          X_GEN_TAC `y':complex` THEN DISCH_TAC THEN
          USE_THEN "d3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MAP_EVERY X_GEN_TAC [`i:num`; `y':complex`] THEN STRIP_TAC THEN
          USE_THEN "d5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "z1s" (fun th -> ACCEPT_TAC
            (MATCH_MP th (ASSUME `(k:num) < n`)))]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
      ASM_CASES_TAC `j:num = n` THEN ASM_CASES_TAC `k:num = n` THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      USE_THEN "dq" (fun th ->
        FIRST_ASSUM(fun lt -> MP_TAC(MATCH_MP th lt))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "gc" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "gnc" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `u:B->bool` THEN
    USE_THEN "g0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pu") (LABEL_TAC "pos")) THEN
    MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`; `u:B->bool`;
                   `f:B`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "E") THEN
    USE_THEN "pu" (fun pu -> USE_THEN "fo" (fun th ->
      MP_TAC(MATCH_MP th pu))) THEN
    USE_THEN "dT" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `(u:B->bool) = cinv (Q0:B->bool) (q1:complex)` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN
       `~(?j. j < n /\
              (cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
                ((z1:num->complex) j) = cinv (Q0:B->bool) (q1:complex))`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
        USE_THEN "dq" ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(LABEL_TAC "lo") THEN CONJ_TAC THENL
       [REMOVE_THEN "lo" MP_TAC THEN REMOVE_THEN "pos" MP_TAC THEN
        REMOVE_THEN "E" MP_TAC THEN INT_ARITH_TAC;
        EXISTS_TAC `n:num` THEN REWRITE_TAC[IN_INSERT]];
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      DISCH_THEN(LABEL_TAC "lo") THENL
       [CONJ_TAC THENL
         [ALL_TAC;
          FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
          EXISTS_TAC `j:num` THEN
          FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LT_IMP_NE th]) THEN
          ASM_REWRITE_TAC[IN_INSERT; IN_ELIM_THM]];
        MATCH_MP_TAC(TAUT `F ==> p`)] THEN
      REMOVE_THEN "lo" MP_TAC THEN REMOVE_THEN "pos" MP_TAC THEN
      REMOVE_THEN "E" MP_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` (X_CHOOSE_THEN `y:complex->num->complex`
   (fun th -> MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["e0"; "m1"; "m2"; "m3"; "m4"; "m5"] (CONJUNCTS th))))) THEN
  REMOVE_THEN "m5" (MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[IN_INSERT] THEN
  USE_THEN "g0" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `l:B ring`; `h:complex->B`;
      `(cinv:(B->bool)->complex->(B->bool)) (Q0:B->bool) (q1:complex)`;
      `f:B`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pq" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "onto"))) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`q2:complex`; `z2:num->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nq") (CONJUNCTS_THEN2
   (LABEL_TAC "z2s") (LABEL_TAC "sum"))) THEN
  USE_THEN "nq" (fun nq -> USE_THEN "onto" (fun th ->
    X_CHOOSE_THEN `t:complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "tb") (LABEL_TAC "ytn"))
     (MATCH_MP th nq))) THEN
  SUBGOAL_THEN
   `!k. k < n
        ==> (y:complex->num->complex) t k IN
            ball((cmap:(B->bool)->(B->bool)->complex) ((P:num->B->bool) k)
                   (P k),s)`
  (LABEL_TAC "j1") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REMOVE_THEN "m1" (MP_TAC o SPECL [`t:complex`; `k:num`]) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LT_IMP_NE th]) THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> vsum {j | j < n}
              (\j. (Phi:num->num->complex->complex) j i
                     ((y:complex->num->complex) t j)) =
            vsum {j | j < n} (\j. Phi j i ((z2:num->complex) j))`
  (LABEL_TAC "j2") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "sum" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
    REMOVE_THEN "m2" (MP_TAC o SPECL [`t:complex`; `i:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    USE_THEN "ytn" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `vsum {j | j < n}
        (\k. (if k = n then (Phi0:num->complex->complex)
              else (Phi:num->num->complex->complex) k) i
               ((y:complex->num->complex) t k) -
             (if k = n then Phi0 else Phi k) i
               (if k = n then (q1:complex) else (z1:num->complex) k)) =
      vsum {j | j < n} (\j. Phi j i (y t j)) -
      vsum {j | j < n} (\j. Phi j i (z1 j))`
    (fun th -> REWRITE_TAC[th]) THENL
     [SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SIMP_TAC[LT_IMP_NE];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_RING
     `c + (vt - v1) = Cx(&0) <=> vt = v1 - c`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_RING
     `(v2:complex) + c2 = v1 + c1 <=> v1 = (v2 + c2) - c1`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC(COMPLEX_RING
     `(v:complex) = v' ==> ((v + c2) - c1) - (c2 - c1) = v'`) THEN
    REFL_TAC;
    ALL_TAC] THEN
  USE_THEN "d6" (MP_TAC o SPECL
   [`(y:complex->num->complex) t`; `z2:num->complex`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "j1" (fun th -> ACCEPT_TAC
          (MATCH_MP th (ASSUME `(j:num) < n`)));
        USE_THEN "z2s" (fun th -> ACCEPT_TAC
          (MATCH_MP th (ASSUME `(j:num) < n`)))];
      USE_THEN "j2" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "eq")] THEN
  REMOVE_THEN "m3" (MP_TAC o SPEC `t:complex`) THEN
  USE_THEN "tb" (fun th -> REWRITE_TAC[th]) THEN
  EXPAND_TAC "d1" THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[MATCH_MP ITERATE_CLAUSES MONOIDAL_FRAG_ADD; FINITE_NUMSEG_LT;
           IN_ELIM_THM; LT_REFL] THEN
  USE_THEN "ytn" (fun th -> REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `frag_sub
     (frag_add (frag_of ((cinv:(B->bool)->complex->(B->bool)) (Q0:B->bool)
                           (q2:complex)))
               (iterate frag_add {j | j < n}
                 (\j. frag_of (cinv ((P:num->B->bool) j)
                                    ((z2:num->complex) j)))))
     (frag_add (frag_of (cinv Q0 (q1:complex)))
               (iterate frag_add {j | j < n}
                 (\j. frag_of (cinv (P j) ((z1:num->complex) j)))))` THEN
  CONJ_TAC THENL
   [BINOP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LT_IMP_NE th]) THEN
    USE_THEN "eq" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(k:num) < n`)]);
    CONV_TAC FRAG_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The lemma of one point. Let the image of the product of the balls         *)
(* ball(a j,rho) of the polydisc contain the 2r-neighbourhood of the image   *)
(* of a, and let Q0 be a place with a chart ball of radius rho0 that meets   *)
(* none of the discs over the balls ball(a j,rho), with primitives Phi0      *)
(* that vary by less than r / 2 on it. If z and z' are the points of the     *)
(* polydisc with the images w and w + (Phi0 q - Phi0 q'), where w is within  *)
(* r of the image of a, then the divisors of z with cinv Q0 q and of z'      *)
(* with cinv Q0 q' are linearly equivalent. For q'' in the ball let yy q''   *)
(* be the point with the image w + (Phi0 q - Phi0 q''); linear equivalence   *)
(* of the divisors of yy q'' with cinv Q0 q'' is an equivalence relation on  *)
(* the ball whose classes are open by the local step, and the ball is        *)
(* connected.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_ABEL_POLYDISC_ONE_POINT = prove
 (`!(l:B ring) (h:complex->B) (x:B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) P s Phi (a:num->complex) rho r (Q0:B->bool) rho0
    (Phi0:num->complex->complex) (w:num->complex) q q' (z:num->complex)
    (z':num->complex).
        field_extension (complex_ring,l) h /\
        transcendental_over (complex_ring,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier complex_ring)),
          l) I /\
        curve_over (complex_ring,l) h /\
        curve_has_canonical_divisor (complex_ring,l) h /\
        curve_complex_charts l h (tp,src,cmap,cinv) /\
        complex_manifold (tp,src,cmap,cinv) /\
        compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
        curve_charts_meromorphic l h (tp,src,cmap,cinv) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module (complex_ring,l) h),
            \c y. SND(kahler_module (complex_ring,l) h) (h c) y)
           {om | om IN group_carrier(FST(kahler_module (complex_ring,l) h)) /\
                 !w. curve_place (complex_ring,l) h w
                     ==> ?f. f IN w /\
                             om = SND(kahler_module (complex_ring,l) h) f
                                   (kahler_d (complex_ring,l) h
                                     (curve_uniformizer l w))})
         (IMAGE b {i | i < n}) /\
        curve_abel_polydisc l h (tp,src,cmap,cinv) n b (P,s,Phi) /\
        &0 < rho /\ &0 < r /\
        (!j. j < n ==> ball(a j,rho) SUBSET ball(cmap (P j) (P j),s)) /\
        (!u. (!i. i < n
                  ==> norm(u i - vsum {j | j < n} (\j. Phi j i (a j))) <
                      &2 * r)
             ==> ?y. (!j. j < n ==> y j IN ball(a j,rho)) /\
                     (!i. i < n
                          ==> vsum {j | j < n} (\j. Phi j i (y j)) = u i)) /\
        &0 < rho0 /\ curve_place (complex_ring,l) h Q0 /\
        ball(cmap Q0 Q0,rho0) SUBSET IMAGE (cmap Q0) (src Q0) /\
        (!y. y IN ball(cmap Q0 Q0,rho0)
             ==> curve_place (complex_ring,l) h (cinv Q0 y) /\
                 cinv Q0 y IN src Q0 /\
                 cmap Q0 (cinv Q0 y) = y /\
                 curve_uniformizer l Q0 IN cinv Q0 y /\
                 !i. i < n
                     ==> curve_kahler_coeff (complex_ring,l) h
                          (curve_uniformizer l Q0) (b i) IN cinv Q0 y) /\
        (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho0)
               ==> (Phi0 i has_complex_derivative
                    curve_read_differential l h (tp,src,cmap,cinv) Q0 (b i) y)
                   (at y)) /\
        (!i y. i < n /\ y IN ball(cmap Q0 Q0,rho0)
               ==> norm(Phi0 i y - Phi0 i (cmap Q0 Q0)) < r / &2) /\
        (!j y y'. j < n /\ y IN ball(a j,rho) /\ y' IN ball(cmap Q0 Q0,rho0)
                  ==> ~(cinv (P j) y = cinv Q0 y')) /\
        (!i. i < n
             ==> norm(w i - vsum {j | j < n} (\j. Phi j i (a j))) < r) /\
        q IN ball(cmap Q0 Q0,rho0) /\ q' IN ball(cmap Q0 Q0,rho0) /\
        (!j. j < n
             ==> z j IN ball(cmap (P j) (P j),s) /\
                 z' j IN ball(cmap (P j) (P j),s)) /\
        (!i. i < n ==> vsum {j | j < n} (\j. Phi j i (z j)) = w i) /\
        (!i. i < n
             ==> vsum {j | j < n} (\j. Phi j i (z' j)) =
                 w i + (Phi0 i q - Phi0 i q'))
        ==> frag_sub
             (frag_add (iterate frag_add {j | j < n}
                          (\j. frag_of (cinv (P j) (z j))))
                       (frag_of (cinv Q0 q)))
             (frag_add (iterate frag_add {j | j < n}
                          (\j. frag_of (cinv (P j) (z' j))))
                       (frag_of (cinv Q0 q'))) IN
            curve_principal_divisors (complex_ring,l) h`,
  REPEAT GEN_TAC THEN
  INTRO_TAC ("fe tr fin co can ch man cpt hau con mer inj bas pd rhop rp " ^
             "sub sur g1 g2 g3 g4 pr0 sm dis wn qa qb zin gza gzb") THEN
  USE_THEN "pd" (fun th ->
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
     (zip ["s0"; "d2"; "d3"; "d4"; "d5"; "d6"; "d7"]
          (CONJUNCTS(REWRITE_RULE[curve_abel_polydisc] th)))) THEN
  SUBGOAL_THEN `field (l:B ring)` (LABEL_TAC "fl") THENL
   [USE_THEN "fe" MP_TAC THEN SIMP_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j (y':complex).
        j < n /\ y' IN ball((a:num->complex) j,rho)
        ==> y' IN ball((cmap:(B->bool)->(B->bool)->complex)
                         ((P:num->B->bool) j) (P j),s)`
  (LABEL_TAC "aj") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "sub" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(j:num) < n`))) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q'':complex.
        q'' IN ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,rho0)
        ==> ?y. (!j. j < n ==> y j IN ball((a:num->complex) j,rho)) /\
                (!i. i < n
                     ==> vsum {j | j < n}
                           (\j. (Phi:num->num->complex->complex) j i (y j)) =
                         (w:num->complex) i +
                         ((Phi0:num->complex->complex) i q - Phi0 i q''))`
  (X_CHOOSE_THEN `yy:complex->num->complex` (LABEL_TAC "yy") o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `q'':complex` THEN DISCH_TAC THEN
    USE_THEN "sur" (MP_TAC o SPEC
     `\i:num. (w:num->complex) i +
              ((Phi0:num->complex->complex) i q - Phi0 i q'')`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "wn" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(i:num) < n`))) THEN
    USE_THEN "sm" (fun th -> MP_TAC(MATCH_MP th (CONJ
     (ASSUME `(i:num) < n`)
     (ASSUME `(q:complex) IN
              ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
                   rho0)`)))) THEN
    USE_THEN "sm" (fun th -> MP_TAC(MATCH_MP th (CONJ
     (ASSUME `(i:num) < n`)
     (ASSUME `(q'':complex) IN
              ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
                   rho0)`)))) THEN
    CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. j < n ==> (z:num->complex) j = (yy:complex->num->complex) q j) /\
    (!j. j < n ==> (z':num->complex) j = yy (q':complex) j)`
  (CONJUNCTS_THEN2 (LABEL_TAC "zya") (LABEL_TAC "zyb")) THENL
   [CONJ_TAC THEN USE_THEN "d6" MATCH_MP_TAC THENL
     [USE_THEN "yy" (fun th ->
        let th1 = MATCH_MP th
         (ASSUME `(q:complex) IN
                  ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
                       rho0)`) in
        LABEL_TAC "yj" (CONJUNCT1 th1) THEN LABEL_TAC "yg" (CONJUNCT2 th1));
      USE_THEN "yy" (fun th ->
        let th1 = MATCH_MP th
         (ASSUME `(q':complex) IN
                  ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
                       rho0)`) in
        LABEL_TAC "yj" (CONJUNCT1 th1) THEN
        LABEL_TAC "yg" (CONJUNCT2 th1))] THEN
    (CONJ_TAC THENL
      [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
        [USE_THEN "zin" (fun th -> MP_TAC(MATCH_MP th
           (ASSUME `(j:num) < n`))) THEN
         SIMP_TAC[];
         USE_THEN "aj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
         USE_THEN "yj" (fun th -> ACCEPT_TAC
           (MATCH_MP th (ASSUME `(j:num) < n`)))];
       X_GEN_TAC `i:num` THEN DISCH_TAC THEN
       USE_THEN "gza" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(i:num) < n`)]) THEN
       USE_THEN "gzb" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(i:num) < n`)]) THEN
       USE_THEN "yg" (fun th -> REWRITE_TAC[MATCH_MP th
         (ASSUME `(i:num) < n`)]) THEN
       CONV_TAC COMPLEX_RING]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterate frag_add {j | j < n}
      (\j. frag_of ((cinv:(B->bool)->complex->(B->bool)) ((P:num->B->bool) j)
                      ((z:num->complex) j))) =
    iterate frag_add {j | j < n}
      (\j. frag_of (cinv (P j) ((yy:complex->num->complex) q j))) /\
    iterate frag_add {j | j < n}
      (\j. frag_of (cinv (P j) ((z':num->complex) j))) =
    iterate frag_add {j | j < n}
      (\j. frag_of (cinv (P j) (yy (q':complex) j)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "zya" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]) THEN
    USE_THEN "zyb" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?dv. !q1:complex.
        frag_add
         (iterate frag_add {j | j < n}
           (\j. frag_of ((cinv:(B->bool)->complex->(B->bool))
                           ((P:num->B->bool) j)
                           ((yy:complex->num->complex) q1 j))))
         (frag_of (cinv (Q0:B->bool) q1)) = dv q1`
  (X_CHOOSE_THEN `dv:complex->(B->bool)frag` (LABEL_TAC "dv")) THENL
   [EXISTS_TAC
     `\q1:complex.
        frag_add
         (iterate frag_add {j | j < n}
           (\j. frag_of ((cinv:(B->bool)->complex->(B->bool))
                           ((P:num->B->bool) j)
                           ((yy:complex->num->complex) q1 j))))
         (frag_of (cinv (Q0:B->bool) q1))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dv" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`complex_ring`; `l:B ring`; `h:complex->B`]
    CURVE_PRINCIPAL_DIVISORS_SUB_EQUIVALENCE) THEN
  ANTS_TAC THENL
   [USE_THEN "fl" ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sym") (LABEL_TAC "trans"))] THEN
  MP_TAC(ISPECL
   [`\(q1:complex) (q2:complex).
        frag_sub ((dv:complex->(B->bool)frag) q1) (dv q2) IN
        curve_principal_divisors (complex_ring,l) (h:complex->B)`;
    `ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,rho0)`]
    CONNECTED_EQUIVALENCE_RELATION) THEN
  REWRITE_TAC[CONNECTED_BALL] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL [`q:complex`; `q':complex`]) THEN
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN USE_THEN "sym" MATCH_ACCEPT_TAC;
    REPEAT GEN_TAC THEN USE_THEN "trans" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `q1:complex` THEN DISCH_TAC THEN
  USE_THEN "yy" (fun th ->
    let th1 = MATCH_MP th
     (ASSUME `(q1:complex) IN
              ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
                   rho0)`) in
    LABEL_TAC "y1j" (CONJUNCT1 th1) THEN LABEL_TAC "y1g" (CONJUNCT2 th1)) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `h:complex->B`; `x:B`; `tp:(B->bool)topology`;
    `src:(B->bool)->(B->bool)->bool`; `cmap:(B->bool)->(B->bool)->complex`;
    `cinv:(B->bool)->complex->(B->bool)`; `n:num`; `b:num->(B->B)->bool`;
    `P:num->B->bool`; `s:real`; `Phi:num->num->complex->complex`;
    `Q0:B->bool`; `rho0:real`; `Phi0:num->complex->complex`;
    `(yy:complex->num->complex) q1`; `q1:complex`]
    CURVE_ABEL_POLYDISC_ONE_POINT_LOCAL) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 19 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "aj" MATCH_MP_TAC THEN
      USE_THEN "y1j" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(j:num) < n`)]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "dis" MATCH_MP_TAC THEN
    USE_THEN "y1j" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "near"))) THEN
  EXISTS_TAC
   `ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,rho0) INTER
    ball(q1:complex,d)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_OPEN_INTER THEN REWRITE_TAC[OPEN_BALL];
    ASM_REWRITE_TAC[IN_INTER; CENTRE_IN_BALL];
    ALL_TAC] THEN
  X_GEN_TAC `q2:complex` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  USE_THEN "sym" MATCH_MP_TAC THEN
  USE_THEN "dv" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "near" MATCH_MP_TAC THEN
  USE_THEN "yy" (fun th ->
    let th2 = MATCH_MP th
     (ASSUME `(q2:complex) IN
              ball((cmap:(B->bool)->(B->bool)->complex) (Q0:B->bool) Q0,
                   rho0)`) in
    LABEL_TAC "y2j" (CONJUNCT1 th2) THEN LABEL_TAC "y2g" (CONJUNCT2 th2)) THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(q2:complex) IN ball(q1,d)` THEN REWRITE_TAC[IN_BALL] THEN
    CONV_TAC NORM_ARITH;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN USE_THEN "aj" MATCH_MP_TAC THEN
    USE_THEN "y2j" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(j:num) < n`)]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "y1g" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(i:num) < n`)]) THEN
    USE_THEN "y2g" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(i:num) < n`)]) THEN
    CONV_TAC COMPLEX_RING]);;

the_interface := curveabelinverse_saved_interface;;
type_invention_error := curveabelinverse_saved_tie;;
