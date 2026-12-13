(* ========================================================================= *)
(* THE REDUCTION OF TRACES AND NORMS ALONG AN EXTENSION OF VALUATION RINGS   *)
(* WITHOUT RAMIFICATION AND WITHOUT DEFECT, AND THE NORM TO FIRST ORDER.     *)
(*                                                                           *)
(* Nothing in this file is special to curves.                                *)
(*                                                                           *)
(* A. DETERMINANTS NEAR THE IDENTITY. For an ideal J of a commutative ring   *)
(*    that holds c c, the determinant of 1 + c M is 1 + c tr M modulo J      *)
(*    (RING_DET_ONE_ADD_CONGRUENCE; RING_DET_ONE_ADD_NILSQUARE is the case   *)
(*    c c = 0, where a permutation other than the identity contributes two   *)
(*    factors c M).                                                          *)
(* B. THE NORM TO FIRST ORDER. For an algebra l over k with a free basis:    *)
(*    N(1 + c x) = 1 + c tr x + c c y for some y of k                        *)
(*    (ALGEBRA_NORM_ONE_ADD_FIRST_ORDER).                                    *)
(* C. A family of n independent elements of a field extension of degree n    *)
(*    is a free basis (FREE_BASIS_INDEPENDENT_DEGREE); a free basis is a     *)
(*    matter of the first n members of the family (FREE_BASIS_EQ_FAMILY).    *)
(* D. TWO VALUATION RINGS OVER ONE. Let j embed a field l0 in a field l of   *)
(*    degree n, w0 a valuation ring of l0 and wa, wb valuation rings of l    *)
(*    that hold j w0, with residue maps r0, ra, rb onto fields fb0, fba,     *)
(*    fbb (ring homomorphisms whose kernels are the non-units), compatible   *)
(*    through homomorphisms pha, phb of fb0 into fba, fbb. Suppose fba and   *)
(*    fbb have free bases over fb0 of sizes fa and fb with fa + fb = n       *)
(*    (no ramification, no defect), and some e of wa INTER wb has residues   *)
(*    1 and 0 (the two rings are different). Then:                           *)
(*      every pair of residues is taken on wa INTER wb                       *)
(*      (VALUATION_RESIDUES_APPROXIMATION; VALUATION_RESIDUES_SEPARATING_    *)
(*      ELEMENT finds such an e from two families of elements of the         *)
(*      intersection);                                                       *)
(*      lifts of the two residue bases form a free basis of l over l0 and    *)
(*      of wa INTER wb over w0 (VALUATION_RESIDUES_INTEGRAL_BASIS);          *)
(*      for x in wa INTER wb the trace and the norm of x lie in w0, the      *)
(*      residue of the trace is the sum of the traces of the two residues    *)
(*      of x and the residue of the norm is the product of their norms       *)
(*      (ALGEBRA_TRACE_NORM_VALUATION_RESIDUES);                             *)
(*      N(1 + j c x) = 1 + c tr x + c c y with y in w0, for c in w0          *)
(*      (ALGEBRA_NORM_ONE_ADD_VALUATION_RESIDUES).                           *)
(*    The proofs: a finite family of l0 has a member that divides the        *)
(*    others in w0 (VALUATION_SUBRING_PIVOT); a combination of the lifts     *)
(*    with coefficients in w0 whose two residues vanish has coefficients of  *)
(*    residue 0; dividing by the pivot gives independence over l0 and the    *)
(*    integrality of the coordinates of an element of wa INTER wb. The       *)
(*    statements on traces and norms then follow from the theorems of        *)
(*    Library/ring_det.ml on homomorphic images of free bases                *)
(*    (ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE, for the inclusion and for the   *)
(*    reduction into prod_ring fba fbb, whose free basis is                  *)
(*    FREE_BASIS_PROD_RING of ANT/trace_form.ml) and on products of algebras *)
(*    (ALGEBRA_TRACE_NORM_PROD_RING).                                        *)
(*                                                                           *)
(* The two needs lines bring Library/fieldtheory.ml and Library/ring_det.ml. *)
(* The file pins the numeral priorities after them and restores the          *)
(* interface and the type invention flag at its end.                         *)
(* ========================================================================= *)

let mg_norm_reduce_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
type_invention_error := false;;
needs "ANT/trace_form.ml";;

let mg_norm_reduce_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* A. DETERMINANTS NEAR THE IDENTITY.                                        *)
(* ========================================================================= *)

(* The product of the 1 + c f(i) when c c = 0.                               *)

let RING_PRODUCT_ONE_ADD_NILSQUARE = prove
 (`!(r:B ring) c (f:A->B) s.
        FINITE s /\ c IN ring_carrier r /\ ring_mul r c c = ring_0 r /\
        (!i. i IN s ==> f i IN ring_carrier r)
        ==> ring_product r s
              (\i. ring_add r (ring_1 r) (ring_mul r c (f i))) =
            ring_add r (ring_1 r) (ring_mul r c (ring_sum r s f))`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(c:B) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ring_mul r c c:B = ring_0 r` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; RING_ADD; RING_1;
               RING_MUL] THEN
  MATCH_MP_TAC(RING_RULE
   `c IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
    ring_mul r c c = ring_0 r
    ==> ring_mul r (ring_add r (ring_1 r) (ring_mul r c x))
                   (ring_add r (ring_1 r) (ring_mul r c y)):B =
        ring_add r (ring_1 r) (ring_mul r c (ring_add r x y))`) THEN
  ASM_SIMP_TAC[RING_SUM]);;

(* The determinant of 1 + c M when c c = 0: only the identity permutation    *)
(* contributes.                                                              *)

let RING_DET_ONE_ADD_NILSQUARE = prove
 (`!(r:B ring) (s:A->bool) c (m:A->A->B).
        FINITE s /\ c IN ring_carrier r /\ ring_mul r c c = ring_0 r /\
        (!i j. i IN s /\ j IN s ==> m i j IN ring_carrier r)
        ==> ring_det r s
              (\i j. ring_add r (if i = j then ring_1 r else ring_0 r)
                                (ring_mul r c (m i j))) =
            ring_add r (ring_1 r)
                       (ring_mul r c (ring_sum r s (\i. m i i)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_det] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {p:A->A | p permutes s}
      (\p. if p = I
           then ring_add r (ring_1 r)
                  (ring_mul r c (ring_sum r s (\i. (m:A->A->B) i i)))
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; PERMUTES_I] THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_SUM]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:A->A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_SIGN_I; I_THM] THENL
   [MP_TAC(ISPECL [`r:B ring`; `c:B`; `\i:A. (m:A->A->B) i i`; `s:A->bool`]
      RING_PRODUCT_ONE_ADD_NILSQUARE) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_ADD; RING_1; RING_MUL; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i:A. i IN s /\ ~(p i = i)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [FUN_EQ_THM]) THEN
    REWRITE_TAC[I_THM; NOT_FORALL_THM] THEN ASM_SMT_TAC[permutes];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:A->A) i IN s /\ p(p i) IN s /\ ~(i = p i) /\ ~(p i = p(p i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE]; ALL_TAC] THEN
  ABBREV_TAC
   `pf = \i:A. ring_add r (if i = p i then ring_1 r else ring_0 r)
                         (ring_mul r c ((m:A->A->B) i (p i)))` THEN
  SUBGOAL_THEN
   `(pf:A->B) i = ring_mul r c (m i (p i)) /\
    pf (p i) = ring_mul r c (m (p i) (p(p i)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pf" THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_product r s (pf:A->B) = ring_0 r` SUBST1_TAC THENL
   [ALL_TAC; SIMP_TAC[RING_MUL_RZERO; RING_SIGN]] THEN
  MP_TAC(ISPECL [`r:B ring`; `pf:A->B`; `s:A->bool`; `i:A`]
    RING_PRODUCT_DELETE) THEN
  MP_TAC(ISPECL [`r:B ring`; `pf:A->B`; `s DELETE (i:A)`; `(p:A->A) i`]
    RING_PRODUCT_DELETE) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(RING_RULE
   `c IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
    z IN ring_carrier r /\ ring_mul r c c = ring_0 r
    ==> ring_mul r (ring_mul r c x)
                   (ring_mul r (ring_mul r c y) z):B = ring_0 r`) THEN
  ASM_SIMP_TAC[RING_PRODUCT]);;

(* Modulo an ideal that holds c c.                                           *)

let RING_DET_ONE_ADD_CONGRUENCE = prove
 (`!(r:B ring) jd (s:A->bool) c (m:A->A->B).
        ring_ideal r jd /\ FINITE s /\ c IN ring_carrier r /\
        ring_mul r c c IN jd /\
        (!a b. a IN s /\ b IN s ==> m a b IN ring_carrier r)
        ==> ring_sub r
             (ring_det r s
               (\a b. ring_add r (if a = b then ring_1 r else ring_0 r)
                                 (ring_mul r c (m a b))))
             (ring_add r (ring_1 r)
                         (ring_mul r c (ring_sum r s (\a. m a a)))) IN jd`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
  SUBGOAL_THEN
   `ring_coset r jd
     (ring_det r s
       (\a b. ring_add r (if a = b then ring_1 r else ring_0 r)
                         (ring_mul r c ((m:A->A->B) a b)))) =
    ring_coset r jd
     (ring_add r (ring_1 r) (ring_mul r c (ring_sum r s (\a. m a a))))`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_COSET_EQ; RING_DET; RING_ADD; RING_1; RING_MUL;
                 RING_SUM]] THEN
  MP_TAC(ISPECL
   [`r:B ring`; `quotient_ring r (jd:B->bool)`; `ring_coset r (jd:B->bool)`;
    `s:A->bool`;
    `\a b:A. ring_add r (if a = b then ring_1 r else ring_0 r)
                        (ring_mul r c ((m:A->A->B) a b))`]
    RING_DET_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_det (quotient_ring r jd) s
     (\a b:A. ring_add (quotient_ring r jd)
               (if a = b then ring_1 (quotient_ring r jd)
                else ring_0 (quotient_ring r jd))
               (ring_mul (quotient_ring r jd)
                 (ring_coset r jd c)
                 (ring_coset r jd ((m:A->A->B) a b))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_1 th;
                   MATCH_MP RING_HOMOMORPHISM_0 th;
                   RING_1; RING_0; RING_MUL]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring r (jd:B->bool)`; `s:A->bool`;
    `ring_coset r (jd:B->bool) c`;
    `\a b:A. ring_coset r (jd:B->bool) ((m:A->A->B) a b)`]
    RING_DET_ONE_ADD_NILSQUARE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_MUL];
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_1 th;
                 RING_1; RING_MUL; RING_SUM]) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(ISPECL [`\a:A. (m:A->A->B) a a`; `s:A->bool`]
      (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
  ASM_SIMP_TAC[o_DEF]);;

(* ========================================================================= *)
(* B. THE NORM TO FIRST ORDER IN A FREE BASIS.                               *)
(* ========================================================================= *)

let ALGEBRA_NORM_ONE_ADD_FIRST_ORDER = prove
 (`!(h:A->B) k l n bs c x.
        ring_homomorphism(k,l) h /\ free_basis (k,l) h n bs /\
        c IN ring_carrier k /\ x IN ring_carrier l
        ==> ?y. y IN ring_carrier k /\
                algebra_norm(k,l) h
                  (ring_add l (ring_1 l) (ring_mul l (h c) x)) =
                ring_add k
                 (ring_add k (ring_1 k)
                             (ring_mul k c (algebra_trace(k,l) h x)))
                 (ring_mul k (ring_mul k c c) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                 `ring_add l (ring_1 l) (ring_mul l ((h:A->B) c) x)`]
    ALGEBRA_NORM_FREE_BASIS) THEN
  ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`;
                 `x:B`] ALGEBRA_TRACE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `m = mul_matrix (k,l) (h:A->B) n bs x` THEN
  SUBGOAL_THEN
   `!i j. i IN {i:num | i < n} /\ j IN {i:num | i < n}
          ==> (m:num->num->A) i j IN ring_carrier k`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MUL_MATRIX_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_det k {i:num | i < n}
      (mul_matrix (k,l) (h:A->B) n bs
         (ring_add l (ring_1 l) (ring_mul l (h c) x))) =
    ring_det k {i:num | i < n}
      (\i j. ring_add k (if i = j then ring_1 k else ring_0 k)
                        (ring_mul k c (m i j)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    EXPAND_TAC "m" THEN
    ASM_SIMP_TAC[MUL_MATRIX_ADD; MUL_MATRIX_1; MUL_MATRIX_LMUL; RING_1;
                 RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ideal_generated k {ring_mul k c c:A}`; `{i:num | i < n}`;
    `c:A`; `m:num->num->A`] RING_DET_ONE_ADD_CONGRUENCE) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; FINITE_NUMSEG_LT] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SELF; IN_IDEAL_GENERATED_SING_EQ;
               RING_DIVIDES_REFL; RING_MUL] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `d IN ring_carrier r /\ t IN ring_carrier r /\ z IN ring_carrier r /\
    ring_sub r d t = z
    ==> d:A = ring_add r t z`) THEN
  ASM_SIMP_TAC[RING_DET; RING_ADD; RING_1; RING_MUL; RING_SUM]);;

(* ========================================================================= *)
(* C. FREE BASES: INDEPENDENT FAMILIES OF FULL SIZE.                         *)
(* ========================================================================= *)

let FREE_BASIS_INDEPENDENT_DEGREE = prove
 (`!(h:A->B) k l n bs.
        finite_extension(k,l) h /\ extension_degree(k,l) h = n /\
        (!i. i < n ==> bs i IN ring_carrier l) /\
        (!c. (!i. i < n ==> c i IN ring_carrier k) /\
             ring_sum l {i | i < n} (\i. ring_mul l (h(c i)) (bs i)) =
             ring_0 l
             ==> !i. i < n ==> c i = ring_0 k)
        ==> free_basis (k,l) h n bs`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ind")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!i j. i < n /\ j < n /\ (bs:num->B) i = bs j ==> i = j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `p:num = q` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o GSYM) THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\m:num. if m = p then ring_1 k
              else if m = q then ring_neg k (ring_1 (k:A ring))
              else ring_0 k`) THEN
    REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REPEAT COND_CASES_TAC THEN SIMP_TAC[RING_1; RING_0; RING_NEG];
      TRANS_TAC EQ_TRANS
       `ring_sum l {p:num,q}
         (\m. ring_mul l ((h:A->B)
               (if m = p then ring_1 k
                else if m = q then ring_neg k (ring_1 k)
                else ring_0 k)) (bs m))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN
        REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM; IN_INSERT;
                    NOT_IN_EMPTY; DE_MORGAN_THM] THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
        ASM_SIMP_TAC[RING_MUL_LZERO];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
        MATCH_MP RING_HOMOMORPHISM_NEG th;
        RING_1; RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
        RING_SUM_SING; RING_MUL_LID; RING_MUL_LNEG; RING_ADD_RNEG; RING_NEG;
        RING_MUL]);
      DISCH_THEN(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_independent (k,l) (h:A->B) (IMAGE (bs:num->B) {i | i < n})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `bs:num->B`]
      FREE_BASIS_INDEPENDENT_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN USE_THEN "ind" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_matroid (k,l) (h:A->B)`;
                 `IMAGE (bs:num->B) {i | i < n}`]
    MATROID_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_SIMP_TAC[RING_MATROID_INDEPENDENT; RING_MATROID_BASIS] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(b:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_matroid (k,l) (h:A->B)`; `b:B->bool`]
      MATROID_FINITE_DIMENSIONAL_ANY) THEN
    ASM_SIMP_TAC[RING_MATROID_BASIS; RING_MATROID_FINITE_DIMENSIONAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B->bool`]
    EXTENSION_DEGREE_EQ_CARD_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `IMAGE (bs:num->B) {i | i < n} = b` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`bs:num->B`; `{i:num | i < n}`] CARD_IMAGE_INJ) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FREE_BASIS_FIELD] THEN FIRST_ASSUM ACCEPT_TAC);;

(* A free basis is a matter of the first n members of the family.            *)

let FREE_BASIS_EQ_FAMILY = prove
 (`!(h:A->B) k l n bs bs'.
        (!i. i < n ==> bs' i = bs i)
        ==> (free_basis (k,l) h n bs' <=> free_basis (k,l) h n bs)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[free_basis] THEN
  SUBGOAL_THEN
   `!c. ring_sum l {i | i < n} (\i. ring_mul l ((h:A->B)(c i)) (bs' i)) =
        ring_sum l {i | i < n} (\i. ring_mul l (h(c i)) (bs i))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* D. TWO VALUATION RINGS OVER ONE.                                          *)
(* ========================================================================= *)

(* A residue map of a valuation ring w of a field l: a homomorphism of the   *)
(* ring w. What it says elementwise.                                         *)

let VALUATION_RESIDUE_MAP = prove
 (`!(l:A ring) w (r:A->B) fb.
        valuation_subring l w /\
        ring_homomorphism(subring_generated l w,fb) r
        ==> field l /\ w subring_of l /\ w SUBSET ring_carrier l /\
            ring_0 l IN w /\ ring_1 l IN w /\
            r(ring_0 l) = ring_0 fb /\ r(ring_1 l) = ring_1 fb /\
            (!x. x IN w ==> r x IN ring_carrier fb) /\
            (!x. x IN w ==> r(ring_neg l x) = ring_neg fb (r x)) /\
            (!x y. x IN w /\ y IN w
                   ==> r(ring_add l x y) = ring_add fb (r x) (r y)) /\
            (!x y. x IN w /\ y IN w
                   ==> r(ring_sub l x y) = ring_sub fb (r x) (r y)) /\
            (!x y. x IN w /\ y IN w
                   ==> r(ring_mul l x y) = ring_mul fb (r x) (r y)) /\
            (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
                 ==> x IN w \/ ring_inv l x IN w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IN_SUBRING_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IN_SUBRING_1) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED;
               CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
               FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ring_sub] THEN
  ASM_SIMP_TAC[IN_SUBRING_NEG]);;

(* The residue field is not trivial; an element with residue other than 0 is *)
(* a unit of w; a non-unit of w has residue 0.                               *)

let VALUATION_RESIDUE_UNIT = prove
 (`!(l:A ring) w (r:A->B) fb.
        valuation_subring l w /\
        ring_homomorphism(subring_generated l w,fb) r /\
        (!x. x IN w
             ==> (r x = ring_0 fb <=>
                  x = ring_0 l \/ ~(ring_inv l x IN w)))
        ==> ~(ring_1 fb = ring_0 fb) /\
            (!x. x IN w /\ ~(r x = ring_0 fb)
                 ==> ~(x = ring_0 l) /\ ring_inv l x IN w /\
                     ring_mul fb (r x) (r(ring_inv l x)) = ring_1 fb) /\
            (!x. x IN w /\ ~(ring_inv l x IN w) ==> r x = ring_0 fb)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker"))) THEN
  MP_TAC(ISPECL [`l:A ring`; `w:A->bool`; `r:A->B`; `fb:B ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "ker" (MP_TAC o SPEC `ring_1 l:A`) THEN
    REMOVE_THEN "ker" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[RING_INV_1] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(x:A = ring_0 l) /\ ring_inv l x IN w`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "ker" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l x (ring_inv l x):A = ring_1 l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `r:A->B`) THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[]]);;

(* Powers.                                                                   *)

let VALUATION_RESIDUE_POW = prove
 (`!(l:A ring) w (r:A->B) fb x n.
        valuation_subring l w /\
        ring_homomorphism(subring_generated l w,fb) r /\ x IN w
        ==> ring_pow l x n IN w /\
            r(ring_pow l x n) = ring_pow fb (r x) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `w:A->bool`; `r:A->B`; `fb:B ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; IN_SUBRING_MUL]);;

(* A finite family of a field with a valuation ring w, not all 0, has a      *)
(* member that divides all the others in w.                                  *)

let VALUATION_SUBRING_PIVOT = prove
 (`!(l:A ring) w n (c:num->A).
        valuation_subring l w /\
        (!i. i < n ==> c i IN ring_carrier l) /\
        (?i. i < n /\ ~(c i = ring_0 l))
        ==> ?m. m < n /\ ~(c m = ring_0 l) /\
                !i. i < n ==> ring_div l (c i) (c m) IN w`,
  let alg1 = prove
   (`!f x y z:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ~(y = ring_0 f) /\ ~(z = ring_0 f)
        ==> ring_div f x z = ring_mul f (ring_div f x y) (ring_div f y z)`,
    FIELD_TAC)
  and alg2 = prove
   (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(x = ring_0 f) /\ ~(y = ring_0 f)
        ==> ring_inv f (ring_div f x y) = ring_div f y x`,
    FIELD_TAC)
  and alg3 = prove
   (`!f x:A.
        field f /\ x IN ring_carrier f /\ ~(x = ring_0 f)
        ==> ring_div f x x = ring_1 f`,
    FIELD_TAC) in
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `valuation_subring (l:A ring) w` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "val"))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IN_SUBRING_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IN_SUBRING_1) THEN
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  X_GEN_TAC `c:num->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (LABEL_TAC "nz")) THEN
  SUBGOAL_THEN
   `(c:num->A) n IN ring_carrier l /\ !i. i < n ==> c i IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LT]; ALL_TAC] THEN
  ASM_CASES_TAC `?i. i < n /\ ~((c:num->A) i = ring_0 l)` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `c:num->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(c:num->A) m IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `ring_div l ((c:num->A) n) (c m) IN w` THENL
     [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[LT] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((c:num->A) n = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_div l ((c:num->A) n) (c m) IN w)` THEN
      ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_div l ((c:num->A) n) (c m) = ring_0 l)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ring_div; FIELD_MUL_EQ_0; FIELD_INV_EQ_0; RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_div l ((c:num->A) m) (c n) IN w` ASSUME_TAC THENL
     [REMOVE_THEN "val" (MP_TAC o SPEC `ring_div l ((c:num->A) n) (c m)`) THEN
      ASM_SIMP_TAC[RING_DIV; alg2];
      ALL_TAC] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[LT] THEN
    X_GEN_TAC `i:num` THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
     [ASM_SIMP_TAC[alg3]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:A ring`; `(c:num->A) i`; `(c:num->A) m`;
                   `(c:num->A) n`] alg1) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] o
   check (is_neg o concl)) THEN
  SUBGOAL_THEN `~((c:num->A) n = ring_0 l)` ASSUME_TAC THENL
   [USE_THEN "nz" MP_TAC THEN REWRITE_TAC[LT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[LT] THEN
  X_GEN_TAC `i:num` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [ASM_SIMP_TAC[alg3];
    ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV]]);;

(* Approximation for two valuation rings of one field with residue maps ra,  *)
(* rb, when some e in both has residues 1 and 0: every residue on the first  *)
(* is taken by an element of both whose second residue is 0.                 *)

let VALUATION_RESIDUES_APPROXIMATION = prove
 (`!(l:A ring) wa (ra:A->B) fba wb (rb:A->C) fbb e y.
        valuation_subring l wa /\ valuation_subring l wb /\
        ring_homomorphism(subring_generated l wa,fba) ra /\
        ring_homomorphism(subring_generated l wb,fbb) rb /\
        IMAGE ra wa = ring_carrier fba /\
        (!x. x IN wa
             ==> (ra x = ring_0 fba <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wa))) /\
        (!x. x IN wb
             ==> (rb x = ring_0 fbb <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wb))) /\
        e IN wa /\ e IN wb /\ ra e = ring_1 fba /\ rb e = ring_0 fbb /\
        y IN ring_carrier fba
        ==> ?x. x IN wa /\ x IN wb /\ ra x = y /\ rb x = ring_0 fbb`,
  let alg = prove
   (`!f t y d:A.
        field f /\ t IN ring_carrier f /\ y IN ring_carrier f /\
        d IN ring_carrier f /\ ~(t = ring_0 f) /\ ~(d = ring_0 f) /\
        ring_mul f t y = d
        ==> ring_inv f t = ring_mul f y (ring_inv f d)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "va vb ha hb sa ka kb ea eb rae rbe yc" THEN
  MP_TAC(ISPECL [`l:A ring`; `wb:A->bool`; `rb:A->C`; `fbb:C ring`]
    VALUATION_RESIDUE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ub") (LABEL_TAC "nb"))) THEN
  MP_TAC(ISPECL [`l:A ring`; `wa:A->bool`; `ra:A->B`; `fba:B ring`]
    VALUATION_RESIDUE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ua") (LABEL_TAC "na"))) THEN
  REMOVE_THEN "ka" (K ALL_TAC) THEN REMOVE_THEN "kb" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`l:A ring`; `wb:A->bool`; `rb:A->C`; `fbb:C ring`]
    VALUATION_RESIDUE_MAP) THEN
  MP_TAC(ISPECL [`l:A ring`; `wa:A->bool`; `ra:A->B`; `fba:B ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?yl:A. yl IN wa /\ (ra:A->B) yl = y` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(y:B) IN IMAGE (ra:A->B) wa` MP_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(yl:A) IN wb` THENL
   [EXISTS_TAC `ring_mul l e yl:A` THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL; RING_MUL_LID; RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(yl:A) IN ring_carrier l /\ (e:A) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(yl:A = ring_0 l)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (yl:A) IN wb` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l (yl:A) IN ring_carrier l /\
    ring_mul l yl (ring_inv l yl) = ring_1 l /\
    ring_inv l (ring_inv l yl) = yl`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_INV_INV; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rb:A->C) (ring_inv l yl) = ring_0 fbb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `yi:A = ring_inv l yl` THEN
  ABBREV_TAC
   `tu:A = ring_add l (ring_mul l e yi) (ring_sub l (ring_1 l) e)` THEN
  ABBREV_TAC
   `du:A = ring_add l e (ring_mul l (ring_sub l (ring_1 l) e) yl)` THEN
  SUBGOAL_THEN `(tu:A) IN wb /\ (rb:A->C) tu = ring_1 fbb`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tu" THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_SUB;
                 RING_MUL_LZERO; RING_SUB_RZERO; RING_ADD_LZERO; RING_1;
                 RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(du:A) IN wa /\ (ra:A->B) du = ring_1 fba`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "du" THEN
    ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_SUB;
                 RING_SUB_REFL; RING_MUL_LZERO; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  REMOVE_THEN "ub" (MP_TAC o SPEC `tu:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REMOVE_THEN "ua" (MP_TAC o SPEC `du:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(ra:A->B) (ring_inv l du) = ring_1 fba` ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[RING_MUL_LID]
     `x IN ring_carrier r /\ ring_mul r (ring_1 r) x = ring_1 r
      ==> x:B = ring_1 r`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l e (ring_inv l tu) IN wa /\
    (ra:A->B) (ring_mul l e (ring_inv l tu)) = y`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_inv l (tu:A) = ring_mul l yl (ring_inv l du)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC alg THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[SUBSET];
        ASM_MESON_TAC[SUBSET];
        MAP_EVERY EXPAND_TAC ["tu"; "du"] THEN
        MATCH_MP_TAC(RING_RULE
         `e IN ring_carrier r /\ y IN ring_carrier r /\
          z IN ring_carrier r /\ ring_mul r y z = ring_1 r
          ==> ring_mul r (ring_add r (ring_mul r e z)
                                     (ring_sub r (ring_1 r) e)) y:A =
              ring_add r e (ring_mul r (ring_sub r (ring_1 r) e) y)`) THEN
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[IN_SUBRING_MUL; RING_MUL_LID; RING_MUL_RID]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul l e (ring_inv l tu):A` THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; RING_MUL_LZERO]);;

(* A separating element. If every residue of the first ring is taken on the *)
(* intersection, and the second residue map is onto on a set ts of elements  *)
(* of the intersection whose first residues miss some u, then some e of the  *)
(* intersection has residues 1 and 0. (Take uu in both with first residue u, *)
(* t in ts with the second residue of uu: x = uu - t is a unit of the first  *)
(* ring and a non-unit of the second, so 1/x lies in the first ring only;    *)
(* move its first residue to 0, add 1 and invert.)                           *)

let VALUATION_RESIDUES_SEPARATING_ELEMENT = prove
 (`!(l:A ring) wa (ra:A->B) fba wb (rb:A->C) fbb ts u.
        valuation_subring l wa /\ valuation_subring l wb /\
        ring_homomorphism(subring_generated l wa,fba) ra /\
        ring_homomorphism(subring_generated l wb,fbb) rb /\
        (!x. x IN wa
             ==> (ra x = ring_0 fba <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wa))) /\
        (!x. x IN wb
             ==> (rb x = ring_0 fbb <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wb))) /\
        (!y. y IN ring_carrier fba ==> ?t. t IN wa /\ t IN wb /\ ra t = y) /\
        (!t. t IN ts ==> t IN wa /\ t IN wb /\ ~(ra t = u)) /\
        (!y. y IN ring_carrier fbb ==> ?t. t IN ts /\ rb t = y) /\
        u IN ring_carrier fba
        ==> ?e. e IN wa /\ e IN wb /\ ra e = ring_1 fba /\ rb e = ring_0 fbb`,
  REPEAT GEN_TAC THEN INTRO_TAC "va vb ha hb ka kb s1 s2 s3 uc" THEN
  MP_TAC(ISPECL [`l:A ring`; `wb:A->bool`; `rb:A->C`; `fbb:C ring`]
    VALUATION_RESIDUE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "nb"))) THEN
  MP_TAC(ISPECL [`l:A ring`; `wa:A->bool`; `ra:A->B`; `fba:B ring`]
    VALUATION_RESIDUE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ua") (K ALL_TAC))) THEN
  REMOVE_THEN "ka" (K ALL_TAC) THEN REMOVE_THEN "kb" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`l:A ring`; `wb:A->bool`; `rb:A->C`; `fbb:C ring`]
    VALUATION_RESIDUE_MAP) THEN
  MP_TAC(ISPECL [`l:A ring`; `wa:A->bool`; `ra:A->B`; `fba:B ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  USE_THEN "s1" (MP_TAC o SPEC `u:B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "s3" (MP_TAC o SPEC `(rb:A->C) uu`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A` STRIP_ASSUME_TAC) THEN
  USE_THEN "s2" (MP_TAC o SPEC `t0:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  ABBREV_TAC `x:A = ring_sub l uu t0` THEN
  SUBGOAL_THEN
   `(x:A) IN wa /\ x IN wb /\ x IN ring_carrier l /\
    (rb:A->C) x = ring_0 fbb /\ ~((ra:A->B) x = ring_0 fba)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; RING_SUB_REFL; RING_SUB_EQ_0] THEN
    ASM_SMT_TAC[SUBSET; IN_SUBRING_SUB];
    ALL_TAC] THEN
  USE_THEN "ua" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~(ring_inv l (x:A) IN wb)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul l x (ring_inv l x):A = ring_1 l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `rb:A->C`) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "s1" (MP_TAC o SPEC `(ra:A->B) (ring_inv l x)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_inv l (x:A) IN ring_carrier l /\ (t1:A) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `yv:A = ring_add l (ring_1 l) (ring_sub l (ring_inv l x) t1)` THEN
  SUBGOAL_THEN
   `(yv:A) IN wa /\ (ra:A->B) yv = ring_1 fba /\ ~(yv IN wb)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "yv" THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_SUB];
      ASM_SIMP_TAC[IN_SUBRING_SUB; RING_SUB_REFL; RING_ADD_RZERO; RING_1];
      DISCH_TAC THEN UNDISCH_TAC `~(ring_inv l (x:A) IN wb)` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_inv l (x:A) =
        ring_add l
         (ring_sub l
           (ring_add l (ring_1 l) (ring_sub l (ring_inv l x) t1))
           (ring_1 l)) t1`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `a IN ring_carrier r /\ t IN ring_carrier r
          ==> a:A =
              ring_add r
               (ring_sub r (ring_add r (ring_1 r) (ring_sub r a t))
                           (ring_1 r)) t`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_SUB]]];
    ALL_TAC] THEN
  REMOVE_THEN "ua" (MP_TAC o SPEC `yv:A`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv l (yv:A) IN wb` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(yv:A) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(yv:A) IN wa` THEN
    UNDISCH_TAC `(wa:A->bool) SUBSET ring_carrier l` THEN SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv l yv:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[RING_MUL_LID]
     `x IN ring_carrier r /\ ring_mul r (ring_1 r) x = ring_1 r
      ==> x:B = ring_1 r`) THEN
    ASM_SIMP_TAC[];
    REMOVE_THEN "nb" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT]]);;

(* THE INTEGRAL BASIS. In the setting of the head of the file: lifts of the  *)
(* two residue bases to wa INTER wb form a free basis of l over l0 and of    *)
(* wa INTER wb over w0, and the pair of residue maps carries it to the free  *)
(* basis of the product of the two residue fields.                           *)

let VALUATION_RESIDUES_INTEGRAL_BASIS = prove
 (`!(j:A->B) l0 l w0 (r0:A->C) fb0 wa (ra:B->D) fba wb (rb:B->E) fbb
    (pha:C->D) (phb:C->E) na nb ga gb e.
        finite_extension(l0,l) j /\ extension_degree(l0,l) j = na + nb /\
        valuation_subring l0 w0 /\
        ring_homomorphism(subring_generated l0 w0,fb0) r0 /\
        (!x. x IN w0
             ==> (r0 x = ring_0 fb0 <=>
                  x = ring_0 l0 \/ ~(ring_inv l0 x IN w0))) /\
        valuation_subring l wa /\
        ring_homomorphism(subring_generated l wa,fba) ra /\
        IMAGE ra wa = ring_carrier fba /\
        (!x. x IN wa
             ==> (ra x = ring_0 fba <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wa))) /\
        valuation_subring l wb /\
        ring_homomorphism(subring_generated l wb,fbb) rb /\
        IMAGE rb wb = ring_carrier fbb /\
        (!x. x IN wb
             ==> (rb x = ring_0 fbb <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wb))) /\
        ring_homomorphism(fb0,fba) pha /\ ring_homomorphism(fb0,fbb) phb /\
        free_basis (fb0,fba) pha na ga /\ free_basis (fb0,fbb) phb nb gb /\
        (!x. x IN w0 ==> j x IN wa /\ ra(j x) = pha(r0 x)) /\
        (!x. x IN w0 ==> j x IN wb /\ rb(j x) = phb(r0 x)) /\
        e IN wa /\ e IN wb /\ ra e = ring_1 fba /\ rb e = ring_0 fbb
        ==> ?bs. free_basis (l0,l) j (na + nb) bs /\
                 free_basis (subring_generated l0 w0,
                             subring_generated l (wa INTER wb)) j
                            (na + nb) bs /\
                 free_basis (fb0,prod_ring fba fbb) (\a. pha a,phb a)
                            (na + nb) ((\x. ra x,rb x) o bs) /\
                 ring_homomorphism
                  (subring_generated l0 w0,
                   subring_generated l (wa INTER wb)) j /\
                 ring_homomorphism
                  (subring_generated l (wa INTER wb),prod_ring fba fbb)
                  (\x. ra x,rb x) /\
                 (wa INTER wb) subring_of l /\ w0 subring_of l0 /\
                 (!a. a IN w0 ==> ra(j a) = pha(r0 a) /\
                                  rb(j a) = phb(r0 a)) /\
                 (!z. z IN wa /\ z IN wb
                      ==> algebra_trace (l0,l) j z =
                          algebra_trace
                           (subring_generated l0 w0,
                            subring_generated l (wa INTER wb)) j z /\
                          algebra_norm (l0,l) j z =
                          algebra_norm
                           (subring_generated l0 w0,
                            subring_generated l (wa INTER wb)) j z)`,
  let alg1 = prove
   (`!f a m:A.
        field f /\ a IN ring_carrier f /\ m IN ring_carrier f /\
        ~(m = ring_0 f)
        ==> ring_div f a m = ring_mul f (ring_inv f m) a`,
    FIELD_TAC)
  and alg2 = prove
   (`!f m:A.
        field f /\ m IN ring_carrier f /\ ~(m = ring_0 f)
        ==> ring_div f m m = ring_1 f /\ ring_inv f (ring_inv f m) = m`,
    FIELD_TAC)
  and alg3 = prove
   (`!f a m:A.
        field f /\ a IN ring_carrier f /\ m IN ring_carrier f /\
        ~(m = ring_0 f)
        ==> ring_mul f (ring_div f a m) m = a`,
    FIELD_TAC)
  and sumin = prove
   (`!(r:A ring) w (t:K->A) s.
        w subring_of r /\ (!i. i IN s ==> t i IN w)
        ==> ring_sum (subring_generated r w) s t = ring_sum r s t`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]) in
  let homsum = prove
   (`!(r:A ring) w (f:A->B) r' (t:K->A) s.
        w subring_of r /\ ring_homomorphism(subring_generated r w,r') f /\
        FINITE s /\ (!i. i IN s ==> t i IN w)
        ==> f(ring_sum r s t) = ring_sum r' s (\i. f(t i))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `w:A->bool`; `t:K->A`; `s:K->bool`]
      sumin) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o ISPECL [`t:K->A`; `s:K->bool`] o
      MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; o_DEF]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fin deg v0 h0 k0 va ha sa ka vb hb sb kb rest" THEN
  REMOVE_THEN "rest"
   (DESTRUCT_TAC "pa pb fga fgb ca cb ea eb rae rbe") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(LABEL_TAC "hj" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l0 ==> (j:A->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l0:A ring`; `w0:A->bool`; `r0:A->C`; `fb0:C ring`]
    VALUATION_RESIDUE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "n0"))) THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["k0"] THEN
  MP_TAC(ISPECL [`l0:A ring`; `w0:A->bool`; `r0:A->C`; `fb0:C ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `wa:B->bool`; `ra:B->D`; `fba:D ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `wb:B->bool`; `rb:B->E`; `fbb:E ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub l (ring_1 l) e IN wb /\ ring_sub l (ring_1 l) e IN wa /\
    (rb:B->E) (ring_sub l (ring_1 l) e) = ring_1 fbb /\
    (ra:B->D) (ring_sub l (ring_1 l) e) = ring_0 fba`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "ka" (K ALL_TAC) THEN REMOVE_THEN "kb" (K ALL_TAC) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; RING_SUB_RZERO; RING_SUB_REFL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?bs:num->B. !i. i < na + nb
        ==> bs i IN wa /\ bs i IN wb /\
            (ra:B->D) (bs i) = (if i < na then ga i else ring_0 fba) /\
            (rb:B->E) (bs i) = (if i < na then ring_0 fbb else gb (i - na))`
  (X_CHOOSE_THEN `bs:num->B` (LABEL_TAC "lift")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i < na + nb` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `i:num < na` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL
       [`l:B ring`; `wa:B->bool`; `ra:B->D`; `fba:D ring`; `wb:B->bool`;
        `rb:B->E`; `fbb:E ring`; `e:B`; `(ga:num->D) i`]
        VALUATION_RESIDUES_APPROXIMATION) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]; MESON_TAC[]];
      SUBGOAL_THEN `i - na < nb` ASSUME_TAC THENL
       [MP_TAC(ARITH_RULE `i < na + nb /\ ~(i < na) ==> i - na < nb`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`l:B ring`; `wb:B->bool`; `rb:B->E`; `fbb:E ring`; `wa:B->bool`;
        `ra:B->D`; `fba:D ring`; `ring_sub l (ring_1 l) e:B`;
        `(gb:num->E) (i - na)`]
        VALUATION_RESIDUES_APPROXIMATION) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER]; MESON_TAC[]]];
    ALL_TAC] THEN
  REMOVE_THEN "ka" (K ALL_TAC) THEN REMOVE_THEN "kb" (K ALL_TAC) THEN
  SUBGOAL_THEN `!i. i < na + nb ==> (bs:num->B) i IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(wa INTER wb) subring_of (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBRING_OF_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated l0 w0,subring_generated l (wa INTER wb)) (j:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_BETWEEN_SUBRINGS THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated l (wa INTER wb),prod_ring fba fbb)
     (\x. (ra:B->D) x,(rb:B->E) x)`
  (LABEL_TAC "hpair") THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_PAIRED] THEN
    REWRITE_TAC[ring_homomorphism] THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                 FORALL_IN_IMAGE; IN_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (fb0,prod_ring fba fbb)
      (\a. (pha:C->D) a,(phb:C->E) a) (na + nb)
      ((\x. (ra:B->D) x,(rb:B->E) x) o (bs:num->B))`
  (LABEL_TAC "fbp") THENL
   [MP_TAC(ISPECL
     [`fb0:C ring`; `fba:D ring`; `fbb:E ring`; `pha:C->D`; `phb:C->E`;
      `na:num`; `nb:num`; `ga:num->D`; `gb:num->E`]
      FREE_BASIS_PROD_RING) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EQ_FAMILY THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    REMOVE_THEN "lift" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!i. i < na + nb ==> a i IN w0) /\
        (ra:B->D) (ring_sum l {i | i < na + nb}
                    (\i. ring_mul l ((j:A->B) (a i)) (bs i))) = ring_0 fba /\
        (rb:B->E) (ring_sum l {i | i < na + nb}
                    (\i. ring_mul l (j (a i)) (bs i))) = ring_0 fbb
        ==> !i. i < na + nb ==> (r0:A->C) (a i) = ring_0 fb0`
  (LABEL_TAC "core") THENL
   [X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\a. (pha:C->D) a,(phb:C->E) a`; `fb0:C ring`;
      `prod_ring (fba:D ring) (fbb:E ring)`; `na + nb`;
      `(\x. (ra:B->D) x,(rb:B->E) x) o (bs:num->B)`;
      `\i:num. (r0:A->C) (a i)`] FREE_BASIS_INDEPENDENT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(\x. (ra:B->D) x,(rb:B->E) x)
      (ring_sum l {i | i < na + nb}
         (\i. ring_mul l ((j:A->B) (a i)) (bs i)))` THEN
    CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[PROD_RING] THEN ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`l:B ring`; `wa INTER wb:B->bool`; `\x. (ra:B->D) x,(rb:B->E) x`;
      `prod_ring (fba:D ring) (fbb:E ring)`;
      `\i:num. ring_mul l ((j:A->B) (a i)) (bs i)`;
      `{i:num | i < na + nb}`] homsum) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; IN_INTER] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; PROD_RING] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a m. (!i. i < na + nb ==> a i IN ring_carrier l0) /\
          m < na + nb /\ ~(a m = ring_0 l0)
          ==> ring_mul l ((j:A->B) (ring_inv l0 (a m)))
                (ring_sum l {i | i < na + nb}
                   (\i. ring_mul l (j (a i)) (bs i))) =
              ring_sum l {i | i < na + nb}
                (\i. ring_mul l (j (ring_div l0 (a i) (a m))) (bs i))`
  (LABEL_TAC "scale") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv l0 ((a:num->A) m) IN ring_carrier l0 /\
      (j:A->B) (ring_inv l0 (a m)) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `\i:num. ring_mul l ((j:A->B) (a i)) (bs i)`;
      `(j:A->B) (ring_inv l0 (a (m:num)))`; `{i:num | i < na + nb}`]
      RING_SUM_LMUL) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l0:A ring`; `(a:num->A) i`; `(a:num->A) m`] alg1) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "hj" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!i. i < na + nb ==> a i IN ring_carrier l0) /\
        ring_sum l {i | i < na + nb}
          (\i. ring_mul l ((j:A->B) (a i)) (bs i)) = ring_0 l
        ==> !i. i < na + nb ==> a i = ring_0 l0`
  (LABEL_TAC "ind") THENL
   [X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `!i. i < na + nb ==> (a:num->A) i = ring_0 l0` THEN
    ASM_REWRITE_TAC[] THEN
    POP_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`l0:A ring`; `w0:A->bool`; `na + nb`; `a:num->A`]
      VALUATION_SUBRING_PIVOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(a:num->A) m IN ring_carrier l0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "core" (MP_TAC o SPEC
     `\i:num. ring_div l0 ((a:num->A) i) (a m)`) THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "scale" (MP_TAC o SPECL [`a:num->A`; `m:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV] THEN
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_SIMP_TAC[alg2];
    ALL_TAC] THEN
  SUBGOAL_THEN `free_basis (l0,l) (j:A->B) (na + nb) bs` ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_INDEPENDENT_DEGREE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!i. i < na + nb ==> a i IN ring_carrier l0) /\
        ring_sum l {i | i < na + nb}
          (\i. ring_mul l ((j:A->B) (a i)) (bs i)) IN wa /\
        ring_sum l {i | i < na + nb}
          (\i. ring_mul l (j (a i)) (bs i)) IN wb
        ==> !i. i < na + nb ==> a i IN w0`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `!i. i < na + nb ==> (a:num->A) i IN w0` THEN
    ASM_REWRITE_TAC[] THEN
    POP_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?i. i < na + nb /\ ~((a:num->A) i = ring_0 l0)`
    ASSUME_TAC THENL
     [EXISTS_TAC `i0:num` THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l0:A ring`; `w0:A->bool`; `na + nb`; `a:num->A`]
      VALUATION_SUBRING_PIVOT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(a:num->A) m IN ring_carrier l0 /\ a (i0:num) IN ring_carrier l0`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((a:num->A) m IN w0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((a:num->A) i0 IN w0)` THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l0:A ring`; `(a:num->A) i0`; `(a:num->A) m`]
        alg3) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l0 ((a:num->A) m) IN w0` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(r0:A->C) (ring_inv l0 ((a:num->A) m)) = ring_0 fb0`
    ASSUME_TAC THENL
     [REMOVE_THEN "n0" MATCH_MP_TAC THEN ASM_SIMP_TAC[alg2]; ALL_TAC] THEN
    REMOVE_THEN "core" (MP_TAC o SPEC
     `\i:num. ring_div l0 ((a:num->A) i) (a m)`) THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "scale" (MP_TAC o SPECL [`a:num->A`; `m:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [USE_THEN "pa" (fun tha -> USE_THEN "pb" (fun thb ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 tha;
                     MATCH_MP RING_HOMOMORPHISM_0 thb; RING_MUL_LZERO]));
      DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_SIMP_TAC[alg2]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (subring_generated l0 w0,subring_generated l (wa INTER wb))
               (j:A->B) (na + nb) bs`
  ASSUME_TAC THENL
   [REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER];
      X_GEN_TAC `x:B` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER] THEN
      STRIP_TAC THEN
      EXISTS_TAC `basis_coordinates (l0,l) (j:A->B) (na + nb) bs x` THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`j:A->B`; `l0:A ring`; `l:B ring`; `na + nb`;
                     `bs:num->B`; `x:B`] BASIS_COORDINATES_EXPAND) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!i. i < na + nb
            ==> basis_coordinates (l0,l) (j:A->B) (na + nb) bs x i IN w0`
      ASSUME_TAC THENL
       [REMOVE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      MP_TAC(ISPECL
       [`l:B ring`; `wa INTER wb:B->bool`;
        `\i:num. ring_mul l
           ((j:A->B) (basis_coordinates (l0,l) j (na + nb) bs x i)) (bs i)`;
        `{i:num | i < na + nb}`] sumin) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[IN_SUBRING_MUL];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `c:num->A` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED] THEN
      STRIP_TAC THEN REMOVE_THEN "ind" MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`l:B ring`; `wa INTER wb:B->bool`;
        `\i:num. ring_mul l ((j:A->B) (c i)) (bs i)`;
        `{i:num | i < na + nb}`] sumin) THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[IN_SUBRING_MUL];
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN wa /\ z IN wb
        ==> algebra_trace (l0,l) (j:A->B) z =
            algebra_trace
             (subring_generated l0 w0,subring_generated l (wa INTER wb))
             j z /\
            algebra_norm (l0,l) j z =
            algebra_norm
             (subring_generated l0 w0,subring_generated l (wa INTER wb))
             j z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`j:A->B`; `j:A->B`; `\x:A. x`; `\x:B. x`;
      `subring_generated l0 (w0:A->bool)`;
      `subring_generated l (wa INTER wb:B->bool)`;
      `l0:A ring`; `l:B ring`; `na + nb`; `bs:num->B`; `z:B`]
      ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[o_DEF; ETA_AX; RING_HOMOMORPHISM_INCLUSION] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER];
    ALL_TAC] THEN
  EXISTS_TAC `bs:num->B` THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* THE REDUCTION OF TRACES AND NORMS. For x in wa INTER wb the trace and the *)
(* norm of x over l0 lie in w0; the residue of the trace is the sum of the   *)
(* traces of the two residues of x, the residue of the norm the product of   *)
(* their norms.                                                              *)

let ALGEBRA_TRACE_NORM_VALUATION_RESIDUES = prove
 (`!(j:A->B) l0 l w0 (r0:A->C) fb0 wa (ra:B->D) fba wb (rb:B->E) fbb
    (pha:C->D) (phb:C->E) na nb ga gb e x.
        finite_extension(l0,l) j /\ extension_degree(l0,l) j = na + nb /\
        valuation_subring l0 w0 /\
        ring_homomorphism(subring_generated l0 w0,fb0) r0 /\
        (!x. x IN w0
             ==> (r0 x = ring_0 fb0 <=>
                  x = ring_0 l0 \/ ~(ring_inv l0 x IN w0))) /\
        valuation_subring l wa /\
        ring_homomorphism(subring_generated l wa,fba) ra /\
        IMAGE ra wa = ring_carrier fba /\
        (!x. x IN wa
             ==> (ra x = ring_0 fba <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wa))) /\
        valuation_subring l wb /\
        ring_homomorphism(subring_generated l wb,fbb) rb /\
        IMAGE rb wb = ring_carrier fbb /\
        (!x. x IN wb
             ==> (rb x = ring_0 fbb <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wb))) /\
        ring_homomorphism(fb0,fba) pha /\ ring_homomorphism(fb0,fbb) phb /\
        free_basis (fb0,fba) pha na ga /\ free_basis (fb0,fbb) phb nb gb /\
        (!x. x IN w0 ==> j x IN wa /\ ra(j x) = pha(r0 x)) /\
        (!x. x IN w0 ==> j x IN wb /\ rb(j x) = phb(r0 x)) /\
        e IN wa /\ e IN wb /\ ra e = ring_1 fba /\ rb e = ring_0 fbb /\
        x IN wa /\ x IN wb
        ==> algebra_trace (l0,l) j x IN w0 /\
            algebra_norm (l0,l) j x IN w0 /\
            r0(algebra_trace (l0,l) j x) =
            ring_add fb0 (algebra_trace (fb0,fba) pha (ra x))
                         (algebra_trace (fb0,fbb) phb (rb x)) /\
            r0(algebra_norm (l0,l) j x) =
            ring_mul fb0 (algebra_norm (fb0,fba) pha (ra x))
                         (algebra_norm (fb0,fbb) phb (rb x))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fin deg v0 h0 k0 va ha sa ka vb hb sb kb rest" THEN
  REMOVE_THEN "rest"
   (DESTRUCT_TAC "pa pb fga fgb ca cb ea eb rae rbe xa xb") THEN
  MP_TAC(ISPECL
   [`j:A->B`; `l0:A ring`; `l:B ring`; `w0:A->bool`; `r0:A->C`;
    `fb0:C ring`; `wa:B->bool`; `ra:B->D`; `fba:D ring`; `wb:B->bool`;
    `rb:B->E`; `fbb:E ring`; `pha:C->D`; `phb:C->E`; `na:num`; `nb:num`;
    `ga:num->D`; `gb:num->E`; `e:B`] VALUATION_RESIDUES_INTEGRAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:num->B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["k0"; "ka"; "kb"] THEN
  MP_TAC(ISPECL [`l:B ring`; `wb:B->bool`; `rb:B->E`; `fbb:E ring`]
    VALUATION_RESIDUE_MAP) THEN
  MP_TAC(ISPECL [`l:B ring`; `wa:B->bool`; `ra:B->D`; `fba:D ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "z")) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism (fb0,prod_ring fba fbb)
      (\a. (pha:C->D) a,(phb:C->E) a)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_HOMOMORPHISM_PAIRED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`j:A->B`; `\a. (pha:C->D) a,(phb:C->E) a`; `r0:A->C`;
    `\x. (ra:B->D) x,(rb:B->E) x`; `subring_generated l0 (w0:A->bool)`;
    `subring_generated l (wa INTER wb:B->bool)`; `fb0:C ring`;
    `prod_ring (fba:D ring) (fbb:E ring)`; `na + nb`; `bs:num->B`; `x:B`]
    ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`pha:C->D`; `phb:C->E`; `fb0:C ring`; `fba:D ring`; `fbb:E ring`;
    `(ra:B->D) x`; `(rb:B->E) x`] ALGEBRA_TRACE_NORM_PROD_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
      ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`j:A->B`; `subring_generated l0 (w0:A->bool)`;
    `subring_generated l (wa INTER wb:B->bool)`; `x:B`]
    ALGEBRA_TRACE_NORM_IN_CARRIER) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

(* THE NORM TO FIRST ORDER. For x in wa INTER wb and c in w0: the norm of    *)
(* 1 + c x is 1 + c tr x + c c y for some y of w0.                           *)

let ALGEBRA_NORM_ONE_ADD_VALUATION_RESIDUES = prove
 (`!(j:A->B) l0 l w0 (r0:A->C) fb0 wa (ra:B->D) fba wb (rb:B->E) fbb
    (pha:C->D) (phb:C->E) na nb ga gb e x c.
        finite_extension(l0,l) j /\ extension_degree(l0,l) j = na + nb /\
        valuation_subring l0 w0 /\
        ring_homomorphism(subring_generated l0 w0,fb0) r0 /\
        (!x. x IN w0
             ==> (r0 x = ring_0 fb0 <=>
                  x = ring_0 l0 \/ ~(ring_inv l0 x IN w0))) /\
        valuation_subring l wa /\
        ring_homomorphism(subring_generated l wa,fba) ra /\
        IMAGE ra wa = ring_carrier fba /\
        (!x. x IN wa
             ==> (ra x = ring_0 fba <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wa))) /\
        valuation_subring l wb /\
        ring_homomorphism(subring_generated l wb,fbb) rb /\
        IMAGE rb wb = ring_carrier fbb /\
        (!x. x IN wb
             ==> (rb x = ring_0 fbb <=>
                  x = ring_0 l \/ ~(ring_inv l x IN wb))) /\
        ring_homomorphism(fb0,fba) pha /\ ring_homomorphism(fb0,fbb) phb /\
        free_basis (fb0,fba) pha na ga /\ free_basis (fb0,fbb) phb nb gb /\
        (!x. x IN w0 ==> j x IN wa /\ ra(j x) = pha(r0 x)) /\
        (!x. x IN w0 ==> j x IN wb /\ rb(j x) = phb(r0 x)) /\
        e IN wa /\ e IN wb /\ ra e = ring_1 fba /\ rb e = ring_0 fbb /\
        x IN wa /\ x IN wb /\ c IN w0
        ==> ?y. y IN w0 /\
                algebra_norm (l0,l) j
                  (ring_add l (ring_1 l) (ring_mul l (j c) x)) =
                ring_add l0
                 (ring_add l0 (ring_1 l0)
                    (ring_mul l0 c (algebra_trace (l0,l) j x)))
                 (ring_mul l0 (ring_mul l0 c c) y)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fin deg v0 h0 k0 va ha sa ka vb hb sb kb rest" THEN
  REMOVE_THEN "rest"
   (DESTRUCT_TAC "pa pb fga fgb ca cb ea eb rae rbe xa xb cw") THEN
  MP_TAC(ISPECL
   [`j:A->B`; `l0:A ring`; `l:B ring`; `w0:A->bool`; `r0:A->C`;
    `fb0:C ring`; `wa:B->bool`; `ra:B->D`; `fba:D ring`; `wb:B->bool`;
    `rb:B->E`; `fbb:E ring`; `pha:C->D`; `phb:C->E`; `na:num`; `nb:num`;
    `ga:num->D`; `gb:num->E`; `e:B`] VALUATION_RESIDUES_INTEGRAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:num->B` STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["k0"; "ka"; "kb"] THEN
  MP_TAC(ISPECL [`l:B ring`; `wb:B->bool`; `rb:B->E`; `fbb:E ring`]
    VALUATION_RESIDUE_MAP) THEN
  MP_TAC(ISPECL [`l:B ring`; `wa:B->bool`; `ra:B->D`; `fba:D ring`]
    VALUATION_RESIDUE_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`j:A->B`; `subring_generated l0 (w0:A->bool)`;
    `subring_generated l (wa INTER wb:B->bool)`; `na + nb`; `bs:num->B`;
    `c:A`; `x:B`] ALGEBRA_NORM_ONE_ADD_FIRST_ORDER) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_INTER;
               CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add l (ring_1 l) (ring_mul l ((j:A->B) c) x) IN wa /\
    ring_add l (ring_1 l) (ring_mul l (j c) x) IN wb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       fst(dest_var(fst(dest_forall(concl th)))) = "z"
    then MP_TAC(SPEC `x:B` th) THEN
         MP_TAC(SPEC `ring_add l (ring_1 l) (ring_mul l ((j:A->B) c) x)` th)
    else failwith "not the transfer clause") THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_norm_reduce_saved_interface;;
type_invention_error := mg_norm_reduce_saved_tie;;
